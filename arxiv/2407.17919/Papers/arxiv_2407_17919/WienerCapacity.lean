module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Bonetto, "Bounds and Phase
   Transitions for Phonons in Complex Network Structures", arXiv:2407.17919 (v1),
   https://arxiv.org/abs/2407.17919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2407_17919.LaplacianGraph
import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equilibrium Measures, Wiener Capacity, and Kirchhoff Index

This module formalizes equilibrium measures on simple graphs, vertex and average Wiener capacity,
the Kirchhoff resistance index, and exact closed-form evaluations for complete graphs and path
graphs from Riccardo Bonetto, *Bounds and Phase Transitions for Phonons in Complex Network
Structures* (`arXiv:2407.17919v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17919.IsEquilibriumMeasure`, `equilibriumMeasure`,
  `isEquilibriumMeasure_equilibriumMeasure`, `isEquilibriumMeasure_unique`,
  `equilibriumMeasure_eq_of_isEquilibriumMeasure`, `existsUnique_equilibriumMeasure`:
  existence, uniqueness, and Moore–Penrose pseudoinverse formula for the equilibrium measure
  solving `L v_i = 1 - n e_i` with `(v_i)_i = 0` on a connected simple graph.
- `Papers.arxiv_2407_17919.wienerCapacity`, `wienerCapacity_eq_sq_mul_pseudoInverse_diag`,
  `avgWienerCapacity`, `avgWienerCapacity_eq_mul_trace_pseudoInverse`, `kirchhoffIndex`,
  `kirchhoffIndex_eq_avgWienerCapacity`, `kirchhoffIndex_eq_sum_effectiveResistance`,
  `avgWienerCapacity_nonneg`, `avgWienerCapacity_pos`, `avgWienerCapacity_fin_one`: vertex Wiener
  capacity `cap(i)`, average Wiener capacity `cap̄(G) = n tr(L⁺)`, equality with the Kirchhoff
  index `R(G) = n ∑_{i=1}^{n-1} λ_i⁻¹` and with half the sum of canonical unit-resistor effective
  resistances `G.effectiveResistance 1 i j`, and positivity for `n ≥ 2`.
- `Papers.arxiv_2407_17919.connected_completeGraph`, `equilibriumMeasure_completeGraph`,
  `wienerCapacity_completeGraph`, `avgWienerCapacity_completeGraph`,
  `laplacianEigenvalues_completeGraph_of_ne_zero`: complete graph `K_n` equilibrium measure,
  Wiener capacity `n - 1`, and nonzero Laplacian eigenvalues `λ_i = n`.
- `Papers.arxiv_2407_17919.connected_pathGraph`, `equilibriumMeasure_pathGraph`,
  `avgWienerCapacity_pathGraph`: path graph `P_n` closed-form equilibrium measure and average
  Wiener capacity `(n - 1) n (n + 1) / 6`.

## Source correspondence

- `sections/statistics.tex`:
  - Definition of equilibrium measure and vertex Wiener capacity (L41–50):
    `IsEquilibriumMeasure`, `equilibriumMeasure`, `isEquilibriumMeasure_equilibriumMeasure`,
    `isEquilibriumMeasure_unique`, `existsUnique_equilibriumMeasure`, `wienerCapacity`.
  - Average Wiener capacity, Kirchhoff index `\eqref{eq:xiao}`, identity `\eqref{eq:bend}`, and
    pseudoinverse trace formula `\eqref{eq:cap_vs_Lplus}` (L52–92, L133):
    `avgWienerCapacity`, `kirchhoffIndex`, `kirchhoffIndex_eq_avgWienerCapacity`,
    `kirchhoffIndex_eq_sum_effectiveResistance`, `avgWienerCapacity_eq_mul_trace_pseudoInverse`.
  - Example 1 on the complete graph `K_n` (L114–120): `connected_completeGraph`,
    `equilibriumMeasure_completeGraph`, `wienerCapacity_completeGraph`,
    `avgWienerCapacity_completeGraph`, `avgWienerCapacity_completeGraph_div`,
    `laplacianEigenvalues_completeGraph_of_ne_zero`.
  - Example 2 on the path graph `P_n` (L122–129): `connected_pathGraph`,
    `equilibriumMeasure_pathGraph`, `avgWienerCapacity_pathGraph`,
    `avgWienerCapacity_pathGraph_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17919

open scoped BigOperators Matrix

/-! ### Equilibrium measures on connected simple graphs -/

section EquilibriumMeasure

/-- Predicate asserting that `v : Fin n → ℝ` is the equilibrium measure on the complement of
vertex `i` in `G`, satisfying `L v = 1 - n e_i` and `v i = 0`. -/
def IsEquilibriumMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (v : Fin n → ℝ) : Prop :=
  laplacianMatrix G *ᵥ v = (1 : Fin n → ℝ) - (n : ℝ) • Pi.single i (1 : ℝ) ∧ v i = 0

/-- Definitional unfolding of `IsEquilibriumMeasure`. -/
theorem isEquilibriumMeasure_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (v : Fin n → ℝ) :
    IsEquilibriumMeasure G i v ↔
      laplacianMatrix G *ᵥ v = (1 : Fin n → ℝ) - (n : ℝ) • Pi.single i (1 : ℝ) ∧ v i = 0 :=
  Iff.rfl

/-- Characterization of `IsEquilibriumMeasure` by the Laplacian linear system and vanishing at
vertex `i`. -/
@[simp]
theorem isEquilibriumMeasure_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (v : Fin n → ℝ) :
    IsEquilibriumMeasure G i v ↔
      laplacianMatrix G *ᵥ v = (1 : Fin n → ℝ) - (n : ℝ) • Pi.single i (1 : ℝ) ∧ v i = 0 :=
  Iff.rfl

/-- Closed-form equilibrium measure on the complement of vertex `i` in a connected simple graph
`G` on `Fin n`, constructed from the Moore–Penrose pseudoinverse `L⁺` of the Laplacian. -/
noncomputable def equilibriumMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) : Fin n → ℝ :=
  fun j ↦ (n : ℝ) * (laplacianPseudoInverse G hG i i - laplacianPseudoInverse G hG j i)

/-- Definitional unfolding of `equilibriumMeasure`. -/
theorem equilibriumMeasure_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) :
    equilibriumMeasure G hG i =
      fun j ↦ (n : ℝ) * (laplacianPseudoInverse G hG i i - laplacianPseudoInverse G hG j i) :=
  Eq.trans rfl rfl

/-- Entrywise evaluation of `equilibriumMeasure` in terms of `laplacianPseudoInverse`. -/
@[simp]
theorem equilibriumMeasure_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i j : Fin n) :
    equilibriumMeasure G hG i j =
      (n : ℝ) * (laplacianPseudoInverse G hG i i - laplacianPseudoInverse G hG j i) :=
  Eq.trans rfl rfl

/-- The equilibrium measure associated with vertex `i` vanishes at `i`. -/
theorem equilibriumMeasure_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) :
    equilibriumMeasure G hG i i = 0 := by
  simp

/-- Pointwise expansion of the Laplacian quadratic action `(L *ᵥ u) k` as a sum of differences
across neighbors of `k`. -/
private theorem laplacianMatrix_mulVec_apply {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin n → ℝ) (k : Fin n) :
    (laplacianMatrix G *ᵥ u) k = ∑ j : Fin n, adjMatrix G k j * (u k - u j) := by
  rw [laplacianMatrix_eq_deg_sub_adj, Matrix.sub_mulVec, Pi.sub_apply]
  have hdeg : (degMatrix G *ᵥ u) k = ∑ j : Fin n, adjMatrix G k j * u k := by
    rw [degMatrix_def, Matrix.mulVec_diagonal, vertexDegree_eq_sum_adjMatrix, Finset.sum_mul]
  have hadj : (adjMatrix G *ᵥ u) k = ∑ j : Fin n, adjMatrix G k j * u j := rfl
  rw [hdeg, hadj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `equilibriumMeasure G hG i` satisfies the equilibrium measure equations `L v = 1 - n e_i` and
`v i = 0`. -/
theorem isEquilibriumMeasure_equilibriumMeasure {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (i : Fin n) :
    IsEquilibriumMeasure G i (equilibriumMeasure G hG i) := by
  rw [isEquilibriumMeasure_iff]
  refine ⟨?_, by simp⟩
  have hdecomp :
      equilibriumMeasure G hG i =
        ((n : ℝ) * laplacianPseudoInverse G hG i i) • (1 : Fin n → ℝ) -
          (n : ℝ) • fun j ↦ laplacianPseudoInverse G hG j i := by
    ext j
    simp [equilibriumMeasure_apply, mul_sub]
  rw [hdecomp, Matrix.mulVec_sub, Matrix.mulVec_smul, laplacianMatrix_mulVec_one, smul_zero,
    zero_sub, Matrix.mulVec_smul]
  ext k
  have hcol :
      (laplacianMatrix G *ᵥ fun j ↦ laplacianPseudoInverse G hG j i) k =
        (laplacianMatrix G * laplacianPseudoInverse G hG) k i := rfl
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Pi.neg_apply, Pi.smul_apply, hcol, laplacianMatrix_mul_pseudoInverse_apply,
    Pi.sub_apply, Pi.one_apply, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne k i with rfl | hki
  · simp [mul_sub, hn]
  · simp [hki, hn]

/-- The equilibrium measure on the complement of vertex `i` in a connected graph is unique. -/
theorem isEquilibriumMeasure_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {i : Fin n} {v w : Fin n → ℝ}
    (hv : IsEquilibriumMeasure G i v) (hw : IsEquilibriumMeasure G i w) :
    v = w := by
  rw [isEquilibriumMeasure_iff] at hv hw
  have hker : laplacianMatrix G *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hv.1, hw.1, sub_self]
  obtain ⟨c, hc⟩ := (laplacianMatrix_mulVec_eq_zero_iff_const hG (v - w)).mp hker
  have hc0 : c = 0 := by
    have hi := congr_fun hc i
    simp [hv.2, hw.2] at hi
    exact hi.symm
  have hsub : v - w = 0 := by
    rw [hc, hc0]
    rfl
  exact sub_eq_zero.mp hsub

/-- Any vector satisfying `IsEquilibriumMeasure G i v` equals `equilibriumMeasure G hG i`. -/
theorem equilibriumMeasure_eq_of_isEquilibriumMeasure {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {i : Fin n} {v : Fin n → ℝ}
    (hv : IsEquilibriumMeasure G i v) :
    v = equilibriumMeasure G hG i :=
  isEquilibriumMeasure_unique hG hv (isEquilibriumMeasure_equilibriumMeasure G hG i)

/-- For every vertex `i` of a connected graph `G`, there exists a unique equilibrium measure on
the complement of `i`. -/
theorem existsUnique_equilibriumMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) :
    ∃! v : Fin n → ℝ, IsEquilibriumMeasure G i v :=
  ⟨equilibriumMeasure G hG i, isEquilibriumMeasure_equilibriumMeasure G hG i,
    fun _ hv ↦ equilibriumMeasure_eq_of_isEquilibriumMeasure hG hv⟩

end EquilibriumMeasure

/-! ### Wiener capacity, average Wiener capacity, and Kirchhoff index -/

section WienerAndKirchhoff

/-- The Wiener capacity of vertex `i` in a connected simple graph `G`, defined as the sum of
entries of the equilibrium measure associated with `i`. -/
noncomputable def wienerCapacity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) : ℝ :=
  ∑ j : Fin n, equilibriumMeasure G hG i j

/-- Definitional unfolding of `wienerCapacity`. -/
theorem wienerCapacity_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (i : Fin n) :
    wienerCapacity G hG i = ∑ j : Fin n, equilibriumMeasure G hG i j :=
  Eq.trans rfl rfl

/-- The Wiener capacity of vertex `i` equals `n²` times the `i`-th diagonal entry of the
Moore–Penrose pseudoinverse `L⁺`. -/
theorem wienerCapacity_eq_sq_mul_pseudoInverse_diag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (i : Fin n) :
    wienerCapacity G hG i = (n : ℝ) ^ 2 * laplacianPseudoInverse G hG i i := by
  rw [wienerCapacity_def]
  simp_rw [equilibriumMeasure_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_laplacianPseudoInverse_row G hG i, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The average Wiener capacity of a connected simple graph on `Fin n`, defined as the arithmetic
mean of the vertex Wiener capacities. -/
noncomputable def avgWienerCapacity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, wienerCapacity G hG i

/-- Definitional unfolding of `avgWienerCapacity`. -/
theorem avgWienerCapacity_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    avgWienerCapacity G hG = (n : ℝ)⁻¹ * ∑ i : Fin n, wienerCapacity G hG i :=
  Eq.trans rfl rfl

/-- The average Wiener capacity of a connected graph equals `n` times the trace of the Laplacian
Moore–Penrose pseudoinverse `L⁺`. -/
theorem avgWienerCapacity_eq_mul_trace_pseudoInverse {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    avgWienerCapacity G hG = (n : ℝ) * (laplacianPseudoInverse G hG).trace := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgWienerCapacity_def]
  simp_rw [wienerCapacity_eq_sq_mul_pseudoInverse_diag, ← Finset.mul_sum]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  field_simp [hn]

/-- The Kirchhoff index (effective resistance sum) of a connected simple graph on `Fin n`, defined
as `n` times the sum of reciprocals of the nonzero Laplacian eigenvalues. -/
noncomputable def kirchhoffIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹

/-- Definitional unfolding of `kirchhoffIndex`. -/
theorem kirchhoffIndex_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    kirchhoffIndex G hG =
      (n : ℝ) * ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ :=
  Eq.trans rfl rfl

/-- The Kirchhoff index of a connected graph coincides with its average Wiener capacity. -/
theorem kirchhoffIndex_eq_avgWienerCapacity {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    kirchhoffIndex G hG = avgWienerCapacity G hG := by
  rw [kirchhoffIndex_def, avgWienerCapacity_eq_mul_trace_pseudoInverse,
    trace_laplacianPseudoInverse]

/-- The Kirchhoff index of a connected simple graph equals half the sum over all ordered vertex
pairs of the canonical unit-resistor effective resistance `G.effectiveResistance 1 i j`. -/
theorem kirchhoffIndex_eq_sum_effectiveResistance {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    kirchhoffIndex G hG =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.effectiveResistance 1 i j := by
  have hcond : ∀ i j : Fin n, (G.resistorNetwork 1).conductance i j = adjMatrix G i j := by
    intro i j
    by_cases hadj : G.Adj i j
    · simp [adjMatrix_apply, hadj]
    · simp [adjMatrix_apply, hadj]
  have hL : (G.resistorNetwork 1).laplacianMatrix = laplacianMatrix G := by
    ext i j
    rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, laplacianMatrix_eq_deg_sub_adj,
      Matrix.sub_apply, degMatrix_def]
    rcases eq_or_ne i j with rfl | hij
    · simp [hcond, vertexDegree_eq_sum_adjMatrix]
    · simp [hij, hcond]
  have hMP := isMoorePenroseInverse_laplacianPseudoInverse G hG
  have hP : (laplacianMatrix G).hermitianPseudoInverse = laplacianPseudoInverse G hG :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose (G.isHermitian_lapMatrix ℝ)
      hMP.1 hMP.2.1 hMP.2.2.1 hMP.2.2.2).symm
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have hR : ∀ i j : Fin n,
      G.effectiveResistance 1 i j =
        laplacianPseudoInverse G hG i i + laplacianPseudoInverse G hG j j -
          2 * laplacianPseudoInverse G hG i j := by
    intro i j
    rw [SimpleGraph.effectiveResistance_def,
      ← ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
        hconn,
      ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_eq_entry, hL, hP]
  simp_rw [hR, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiag1 :
      ∑ i : Fin n, ∑ _j : Fin n, laplacianPseudoInverse G hG i i =
        (n : ℝ) * (laplacianPseudoInverse G hG).trace := by
    simp [Matrix.trace, Finset.mul_sum]
  have hdiag2 :
      ∑ _i : Fin n, ∑ j : Fin n, laplacianPseudoInverse G hG j j =
        (n : ℝ) * (laplacianPseudoInverse G hG).trace := by
    simp [Matrix.trace]
  have hoff : ∑ i : Fin n, ∑ j : Fin n, 2 * laplacianPseudoInverse G hG i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_laplacianPseudoInverse_row G hG j, mul_zero]
  rw [hdiag1, hdiag2, hoff, sub_zero, kirchhoffIndex_eq_avgWienerCapacity,
    avgWienerCapacity_eq_mul_trace_pseudoInverse]
  ring

/-- The average Wiener capacity of any connected graph is nonnegative. -/
theorem avgWienerCapacity_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    0 ≤ avgWienerCapacity G hG := by
  rw [← kirchhoffIndex_eq_avgWienerCapacity, kirchhoffIndex_def]
  refine mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun i hi ↦ ?_)
  exact inv_nonneg.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1).le

/-- The average Wiener capacity of a connected graph on `n ≥ 2` vertices is strictly positive. -/
theorem avgWienerCapacity_pos {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (hn : 2 ≤ n) :
    0 < avgWienerCapacity G hG := by
  rw [← kirchhoffIndex_eq_avgWienerCapacity, kirchhoffIndex_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁_ne : i₁ ≠ 0 := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i₁] at hv
  have hsum_pos :
      0 < ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ := by
    refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₁, Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩,
      inv_pos.mpr (laplacianEigenvalues_pos hG hi₁_ne)⟩
    exact inv_nonneg.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1).le
  exact mul_pos hn_pos hsum_pos

/-- On a single-vertex graph (`n = 1`), the average Wiener capacity vanishes. -/
theorem avgWienerCapacity_fin_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (hG : G.Connected) :
    avgWienerCapacity G hG = 0 := by
  rw [← kirchhoffIndex_eq_avgWienerCapacity, kirchhoffIndex_def]
  have hempty : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext i
    simp [Fin.eq_zero i]
  rw [hempty, Finset.sum_empty, mul_zero]

end WienerAndKirchhoff

/-! ### Exact Wiener capacity and Laplacian spectrum of the complete graph `K_n` -/

section CompleteGraph

/-- The complete graph `⊤` on `Fin n` is connected whenever `n ≠ 0`. -/
theorem connected_completeGraph (n : ℕ) [NeZero n] : (⊤ : SimpleGraph (Fin n)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (by simp [huv])

/-- Action of the Laplacian matrix of the complete graph `⊤` on an arbitrary vector `u`. -/
private theorem laplacianMatrix_top_mulVec_apply {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    (laplacianMatrix (⊤ : SimpleGraph (Fin n)) *ᵥ u) k =
      (n : ℝ) * u k - ∑ j : Fin n, u j := by
  rw [laplacianMatrix_mulVec_apply]
  have hterm :
      ∀ j : Fin n, adjMatrix (⊤ : SimpleGraph (Fin n)) k j * (u k - u j) = u k - u j := by
    intro j
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · simp [hkj]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Auxiliary sum of the indicator complement `j ↦ if j = i then 0 else 1` over `Fin n`. -/
private theorem sum_ite_eq_zero_one {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if j = i then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
  have hrewrite :
      (fun j : Fin n ↦ if j = i then (0 : ℝ) else 1) =
        fun j : Fin n ↦ (1 : ℝ) - if j = i then 1 else 0 := by
    ext j
    split_ifs <;> ring
  rw [hrewrite, Finset.sum_sub_distrib]
  simp

/-- Closed-form equilibrium measure on the complete graph `K_n`: `0` at `i` and `1` elsewhere. -/
theorem equilibriumMeasure_completeGraph {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) (i : Fin n) :
    equilibriumMeasure (⊤ : SimpleGraph (Fin n)) hG i =
      fun j ↦ if j = i then 0 else 1 := by
  symm
  refine equilibriumMeasure_eq_of_isEquilibriumMeasure hG ?_
  rw [isEquilibriumMeasure_iff]
  refine ⟨?_, by simp⟩
  ext k
  rw [laplacianMatrix_top_mulVec_apply, sum_ite_eq_zero_one]
  simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp [hki]

/-- Every vertex of the complete graph `K_n` has Wiener capacity `n - 1`. -/
theorem wienerCapacity_completeGraph {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) (i : Fin n) :
    wienerCapacity (⊤ : SimpleGraph (Fin n)) hG i = (n : ℝ) - 1 := by
  rw [wienerCapacity_def, equilibriumMeasure_completeGraph, sum_ite_eq_zero_one]

/-- The average Wiener capacity of the complete graph `K_n` equals `n - 1`. -/
theorem avgWienerCapacity_completeGraph {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) :
    avgWienerCapacity (⊤ : SimpleGraph (Fin n)) hG = (n : ℝ) - 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgWienerCapacity_def]
  simp_rw [wienerCapacity_completeGraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- Normalized average Wiener capacity per vertex of the complete graph `K_n`. -/
theorem avgWienerCapacity_completeGraph_div {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) :
    avgWienerCapacity (⊤ : SimpleGraph (Fin n)) hG / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgWienerCapacity_completeGraph]
  field_simp [hn]

/-- Every nonzero-indexed Laplacian eigenvalue of the complete graph `K_n` equals `n`. -/
theorem laplacianEigenvalues_completeGraph_of_ne_zero {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) {i : Fin n} (hi : i ≠ 0) :
    laplacianEigenvalues (⊤ : SimpleGraph (Fin n)) hG i = (n : ℝ) := by
  let S := laplacianDiagOrth (⊤ : SimpleGraph (Fin n)) hG
  have hdiag :
      (Sᵀ * (laplacianMatrix (⊤ : SimpleGraph (Fin n)) * S)) i i =
        laplacianEigenvalues (⊤ : SimpleGraph (Fin n)) hG i := by
    rw [← Matrix.mul_assoc, laplacianDiagOrth_diag, Matrix.diagonal_apply_eq]
  have hLS :
      ∀ k : Fin n,
        (laplacianMatrix (⊤ : SimpleGraph (Fin n)) * S) k i = (n : ℝ) * S k i := by
    intro k
    have hmul :
        (laplacianMatrix (⊤ : SimpleGraph (Fin n)) * S) k i =
          (laplacianMatrix (⊤ : SimpleGraph (Fin n)) *ᵥ fun j ↦ S j i) k := rfl
    rw [hmul, laplacianMatrix_top_mulVec_apply, sum_laplacianDiagOrth_col_eq_zero hG hi, sub_zero]
  have hquad :
      (Sᵀ * (laplacianMatrix (⊤ : SimpleGraph (Fin n)) * S)) i i = (n : ℝ) := by
    rw [Matrix.mul_apply]
    have hsum :
        ∑ k : Fin n, Sᵀ i k * (laplacianMatrix (⊤ : SimpleGraph (Fin n)) * S) k i =
          (n : ℝ) * ∑ k : Fin n, Sᵀ i k * S k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hLS k]
      ring
    rw [hsum]
    have horth : ∑ k : Fin n, Sᵀ i k * S k i = 1 := by
      rw [← Matrix.mul_apply, laplacianDiagOrth_transpose_mul_self, Matrix.one_apply_eq]
    rw [horth, mul_one]
  exact hdiag.symm.trans hquad

end CompleteGraph

/-! ### Exact Wiener capacity of the path graph `P_n` -/

section PathGraph

/-- The path graph `SimpleGraph.pathGraph n` on `Fin n` is connected whenever `n ≠ 0`. -/
theorem connected_pathGraph (n : ℕ) [NeZero n] : (SimpleGraph.pathGraph n).Connected :=
  SimpleGraph.connected_pathGraph.mpr (NeZero.ne n)

/-- Auxiliary closed-form expression on `ℕ` for the equilibrium measure of `pathGraph n`. -/
private noncomputable def pathEquilibriumAux (n i k : ℕ) : ℝ :=
  (n : ℝ) * (((k - i : ℕ) : ℝ)) +
    (((i : ℝ) * ((i : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / 2)

/-- First-difference identity for `pathEquilibriumAux`. -/
private theorem pathEquilibriumAux_sub_succ (n i k : ℕ) :
    pathEquilibriumAux n i k - pathEquilibriumAux n i (k + 1) =
      ((k : ℝ) + 1) - if i ≤ k then (n : ℝ) else 0 := by
  dsimp only [pathEquilibriumAux]
  split_ifs with hik
  · have hsub : k + 1 - i = (k - i) + 1 := Nat.succ_sub hik
    rw [hsub]
    push_cast
    ring
  · have h1 : k - i = 0 := Nat.sub_eq_zero_of_le (by omega)
    have h2 : k + 1 - i = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h1, h2]
    push_cast
    ring

/-- Closed-form equilibrium measure on the path graph `SimpleGraph.pathGraph n`. -/
theorem equilibriumMeasure_pathGraph {n : ℕ} [NeZero n]
    (hG : (SimpleGraph.pathGraph n).Connected) (i : Fin n) :
    equilibriumMeasure (SimpleGraph.pathGraph n) hG i = fun j : Fin n ↦
      (n : ℝ) * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) +
        ((((i : ℕ) : ℝ) * (((i : ℕ) : ℝ) + 1) -
          ((j : ℕ) : ℝ) * (((j : ℕ) : ℝ) + 1)) / 2) := by
  symm
  refine equilibriumMeasure_eq_of_isEquilibriumMeasure hG ?_
  let v : Fin n → ℝ := fun j ↦ pathEquilibriumAux n i.val j.val
  change IsEquilibriumMeasure (SimpleGraph.pathGraph n) i v
  rw [isEquilibriumMeasure_iff]
  refine ⟨?_, ?_⟩
  · ext k
    rw [laplacianMatrix_mulVec_apply]
    have hfilter :
        ∑ j : Fin n, adjMatrix (SimpleGraph.pathGraph n) k j * (v k - v j) =
          ∑ j ∈ Finset.univ.filter ((SimpleGraph.pathGraph n).Adj k), (v k - v j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [adjMatrix_apply]
    rw [hfilter]
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rcases eq_or_ne n 1 with rfl | hn1
    · have hk0 : k = 0 := Fin.eq_zero k
      have hi0 : i = 0 := Fin.eq_zero i
      subst hk0 hi0
      have hempty :
          Finset.univ.filter ((SimpleGraph.pathGraph 1).Adj 0) = ∅ := by
        ext j
        simp [SimpleGraph.pathGraph_adj]
      rw [hempty]
      simp
    · have hn2 : 2 ≤ n := by omega
      by_cases hk0 : k.val = 0
      · let j₁ : Fin n := ⟨1, by omega⟩
        have hnbhd :
            Finset.univ.filter ((SimpleGraph.pathGraph n).Adj k) = {j₁} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj,
            Finset.mem_singleton, Fin.ext_iff, j₁]
          omega
        rw [hnbhd, Finset.sum_singleton]
        change pathEquilibriumAux n i.val k.val - pathEquilibriumAux n i.val 1 = _
        rw [hk0, pathEquilibriumAux_sub_succ n i.val 0]
        by_cases hki : k = i
        · subst hki
          simp [hk0]
        · have hi_pos : ¬ (i.val ≤ 0) := by
            have hne : k.val ≠ i.val := Fin.val_ne_of_ne hki
            omega
          rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hi_pos]
          simp [hki]
      · by_cases hklast : k.val + 1 = n
        · let j₀ : Fin n := ⟨k.val - 1, by omega⟩
          have hnbhd :
              Finset.univ.filter ((SimpleGraph.pathGraph n).Adj k) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj,
              Finset.mem_singleton, Fin.ext_iff, j₀]
            omega
          rw [hnbhd, Finset.sum_singleton]
          have hk_succ : (k.val - 1) + 1 = k.val := by omega
          have hdiff :
              v k - v j₀ =
                -(pathEquilibriumAux n i.val (k.val - 1) -
                    pathEquilibriumAux n i.val ((k.val - 1) + 1)) := by
            dsimp only [v, j₀]
            rw [hk_succ]
            ring
          rw [hdiff, pathEquilibriumAux_sub_succ]
          have hcast_k : (((k.val - 1 : ℕ) : ℝ) + 1) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
            have hn_eq : (k.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hklast
            linarith
          rw [hcast_k]
          by_cases hki : k = i
          · subst hki
            have hnotle : ¬ (k.val ≤ k.val - 1) := by omega
            rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hnotle]
            simp
          · have hle : i.val ≤ k.val - 1 := by
              have hne : k.val ≠ i.val := Fin.val_ne_of_ne hki
              have hi_lt : i.val < n := i.isLt
              omega
            rw [ite_eq_left_iff.mpr fun hnotle ↦ absurd hle hnotle]
            simp [hki]
        · let j₀ : Fin n := ⟨k.val - 1, by omega⟩
          let j₁ : Fin n := ⟨k.val + 1, by omega⟩
          have hj01 : j₀ ≠ j₁ := by
            intro h
            have hv := congr_arg Fin.val h
            dsimp only [j₀, j₁] at hv
            omega
          have hnbhd :
              Finset.univ.filter ((SimpleGraph.pathGraph n).Adj k) = {j₀, j₁} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₀, j₁]
            omega
          rw [hnbhd, Finset.sum_pair hj01]
          have hk_succ : (k.val - 1) + 1 = k.val := by omega
          have hdiff :
              (v k - v j₀) + (v k - v j₁) =
                (pathEquilibriumAux n i.val k.val - pathEquilibriumAux n i.val (k.val + 1)) -
                  (pathEquilibriumAux n i.val (k.val - 1) -
                    pathEquilibriumAux n i.val ((k.val - 1) + 1)) := by
            dsimp only [v, j₀, j₁]
            rw [hk_succ]
            ring
          rw [hdiff, pathEquilibriumAux_sub_succ, pathEquilibriumAux_sub_succ]
          have hcast_k : (((k.val - 1 : ℕ) : ℝ) + 1) = (k.val : ℝ) := by
            have h1 : (((k.val - 1 : ℕ) + 1 : ℕ) : ℝ) = (k.val : ℝ) :=
              congr_arg Nat.cast hk_succ
            rw [Nat.cast_add, Nat.cast_one] at h1
            exact h1
          rw [hcast_k]
          by_cases hki : k = i
          · subst hki
            have hle1 : k.val ≤ k.val := le_rfl
            have hle2 : ¬ (k.val ≤ k.val - 1) := by omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hle2]
            simp
            ring
          · have hne : k.val ≠ i.val := Fin.val_ne_of_ne hki
            by_cases hik : i.val ≤ k.val
            · have hik' : i.val ≤ k.val - 1 := by omega
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h,
                ite_eq_left_iff.mpr fun h ↦ absurd hik' h]
              simp [hki]
            · have hik' : ¬ (i.val ≤ k.val - 1) := by omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
                ite_eq_right_iff.mpr fun h ↦ absurd h hik']
              simp [hki]
  · dsimp only [v, pathEquilibriumAux]
    simp

/-- Sum of vertex indices `(x : ℝ)` over `Fin n`. -/
private theorem sum_fin_val_real (n : ℕ) :
    ∑ x : Fin n, ((x : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Double sum of truncated differences `((j : ℕ) - (i : ℕ) : ℕ)` over `Fin n × Fin n`. -/
private theorem sum_fin_sub_eq (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast :
        ∑ j : Fin (m + 1), (((j : ℕ) - ((Fin.last m : Fin (m + 1)) : ℕ) : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjle : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
      simp [Fin.val_last, Nat.sub_eq_zero_of_le hjle]
    rw [hlast, add_zero]
    have hstep :
        ∑ i : Fin m, ∑ j : Fin (m + 1), (((j : ℕ) - ((i.castSucc : Fin (m + 1)) : ℕ) : ℕ) : ℝ) =
          (∑ i : Fin m, ∑ j : Fin m, (((j : ℕ) - (i : ℕ) : ℕ) : ℝ)) +
            ∑ i : Fin m, ((m : ℝ) - ((i : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.cast_sub i.isLt.le]
    rw [hstep, ih, Finset.sum_sub_distrib, sum_fin_val_real]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The average Wiener capacity of the path graph `P_n` equals `(n - 1) n (n + 1) / 6`. -/
theorem avgWienerCapacity_pathGraph {n : ℕ} [NeZero n]
    (hG : (SimpleGraph.pathGraph n).Connected) :
    avgWienerCapacity (SimpleGraph.pathGraph n) hG =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgWienerCapacity_def]
  simp_rw [wienerCapacity_def, equilibriumMeasure_pathGraph, Finset.sum_add_distrib]
  let g : Fin n → ℝ := fun x ↦ ((x : ℕ) : ℝ) * (((x : ℕ) : ℝ) + 1)
  have hanti :
      ∑ i : Fin n, ∑ j : Fin n, (g i - g j) / 2 = 0 := by
    have hswap :
        ∑ i : Fin n, ∑ j : Fin n, (g i - g j) / 2 =
          ∑ i : Fin n, ∑ j : Fin n, (g j - g i) / 2 := by
      rw [Finset.sum_comm]
    have hneg :
        ∑ i : Fin n, ∑ j : Fin n, (g j - g i) / 2 =
          -(∑ i : Fin n, ∑ j : Fin n, (g i - g j) / 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  change (n : ℝ)⁻¹ *
      ((∑ i : Fin n, ∑ j : Fin n, (n : ℝ) * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ)) +
        ∑ i : Fin n, ∑ j : Fin n, (g i - g j) / 2) = _
  rw [hanti, add_zero]
  simp_rw [← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hn, sum_fin_sub_eq]

/-- Normalized average Wiener capacity per vertex of the path graph `P_n`. -/
theorem avgWienerCapacity_pathGraph_div {n : ℕ} [NeZero n]
    (hG : (SimpleGraph.pathGraph n).Connected) :
    avgWienerCapacity (SimpleGraph.pathGraph n) hG / (n : ℝ) = ((n : ℝ) ^ 2 - 1) / 6 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgWienerCapacity_pathGraph]
  field_simp [hn]
  ring

end PathGraph

end Papers.arxiv_2407_17919
