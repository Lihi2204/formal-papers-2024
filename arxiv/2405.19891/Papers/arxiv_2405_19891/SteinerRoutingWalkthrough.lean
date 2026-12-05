module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19891.PermRowCol

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Four-Qubit Connectivity-Aware `PermRowCol` Routing Walkthrough

Formalization of the complete 4-qubit connectivity-aware `PermRowCol` synthesis walkthrough on the
linear hardware topology from Section 2.3.2 of Dohun Kim, Minyoung Kim, Sarah Meng Li, and Michele
Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`), under
standard Lean axioms.

## Main declarations

- **Linear 4-qubit hardware topology**: `linearGraph4`, `linearGraph4_connected`,
  `isCutVertex_linearGraph4_one_and_two`, `candidatePivotRows_linearGraph4`.
- **Initial qubit mapping and mapped parity matrix**: `walkthroughQubitMap`,
  `walkthroughQubitMap_isConnectedSubregion`, `walkthroughMappedCircuit`,
  `not_isAllowedCNOTCircuit_walkthroughMappedCircuit`, `walkthroughA0`,
  `parityMatrix_walkthroughMappedCircuit`, `walkthroughA0_eq`, `walkthroughA0_display`.
- **First reduction step**: `minWeightPivotRows_walkthroughA0`,
  `minWeightPivotCols_walkthroughA0_zero`, `walkthroughStep1ColOps`, `walkthroughA0_col`,
  `rowReductionTerminals_walkthroughA0_col`, `walkthroughStep1RowOps`, `walkthroughA0_step1`.
- **Second reduction step**: `walkthroughActive2`, `candidatePivotRows_walkthroughStep2`,
  `minWeightPivotRows_walkthroughStep2`, `pivotSelection_walkthroughStep2`, `walkthroughStep2Ops`,
  `walkthroughA0_step2`, `rowReductionTerminals_walkthroughA0_step2`.
- **Third reduction step and synthesized circuit**: `walkthroughActive3`,
  `pivotSelection_walkthroughStep3`, `walkthroughStep3Ops`, `walkthroughPerm`,
  `applyRowOps_walkthroughStep3`, `walkthroughAllOps`, `walkthroughSynCircuit`,
  `walkthroughSynCircuit_allowed`, `evalCNOTCircuit_walkthroughSynCircuit`,
  `walkthroughSwapCircuit`, `walkthroughSwapCircuit_spec`, `parityMatrix_walkthroughFullCircuit`,
  `evalCNOTCircuit_walkthroughFullCircuit`, `cnotCircuitMatrix_walkthroughFullCircuit`,
  `walkthrough_permRowCol_mapped_correct`.

## Source correspondence

Corresponds to `scripts/2-newprelim.tex` (`arXiv:2405.19891v1`,
lines 609–733 and 830–1136), together with circuit diagrams
`graphics/circuits/4qcircuit.tikz`, `graphics/circuits/4qroutedcircuit.tikz`, and
`graphics/circuits/routedcircuit.tikz`.

## Formalization Notes

None.
-/

open scoped Matrix

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

public section

private lemma rowOpMat_mul_of {c t : Fin 4} (f : Fin 4 → Fin 4 → ZMod 2) :
    rowOpMat 4 c t * Matrix.of f =
      Matrix.of fun i j ↦ if i = t then f t j + f c j else f i j := by
  ext i j; exact rowOpMat_mul_apply (Matrix.of f) i j

private lemma applyRowOps_append {n : ℕ} (ops₁ ops₂ : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyRowOps n (ops₁ ++ ops₂) M = applyRowOps n ops₂ (applyRowOps n ops₁ M) := by
  induction ops₁ generalizing M with
  | nil => simp
  | cons p ops₁ ih => rcases p with ⟨c, t⟩; simp [ih]

private lemma not_connected_of_isolated {V : Type*} {G : SimpleGraph V} (u w : V) (hne : u ≠ w)
    (hiso : ∀ y : V, ¬ G.Adj u y) : ¬ G.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected u w
  cases p with
  | nil => exact hne rfl
  | @cons _ v _ hadj _ => exact hiso v hadj

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> decide

private lemma filter_min_pair (P : Fin 4 → Prop) (w : Fin 4 → ℕ) (a b : Fin 4)
    (hP : ∀ x, P x ↔ x = a ∨ x = b) (hlt : w a < w b) (x : Fin 4) :
    (P x ∧ ∀ x', P x' → w x ≤ w x') ↔ x = a := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩
  · rcases (hP x).mp hx with rfl | rfl
    · rfl
    · exact absurd (hmin a ((hP a).mpr (Or.inl rfl))) (by omega)
  · rintro rfl
    exact ⟨(hP x).mpr (Or.inl rfl),
      fun x' hx' ↦ by rcases (hP x').mp hx' with rfl | rfl <;> omega⟩

private lemma filter_min_singleton (P : Fin 4 → Prop) (w : Fin 4 → ℕ) (a : Fin 4)
    (hP : ∀ x, P x ↔ x = a) (x : Fin 4) :
    (P x ∧ ∀ x', P x' → w x ≤ w x') ↔ x = a := by
  refine ⟨fun ⟨hx, _⟩ ↦ (hP x).mp hx, ?_⟩
  rintro rfl; exact ⟨(hP x).mpr rfl, fun x' hx' ↦ by rw [(hP x').mp hx']⟩

private lemma isUnit_mat4_of_det_one (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h : M.det = 1) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (h ▸ isUnit_one)

private lemma minWeightPivotCols_singleton (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (r c : Fin 4)
    (hc : candidatePivotCols M r = {c}) : minWeightPivotCols M r = {c} := by
  ext x; rw [mem_minWeightPivotCols_iff, Finset.mem_singleton]
  exact filter_min_singleton (fun y ↦ M r y ≠ 0) (colHammingWeight M) c
    (fun y ↦ by rw [← mem_candidatePivotCols_iff, hc, Finset.mem_singleton]) x

/-! ### 1. Four-Qubit Linear Hardware Topology -/

/-- Four-qubit linear hardware connectivity graph on `Fin 4` with undirected edges `{0, 1}`,
`{1, 2}`, and `{2, 3}`. -/
def linearGraph4 : SimpleGraph (Fin 4) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3)] (by decide)

/-- Definitional expansion of `linearGraph4`. -/
lemma linearGraph4_def :
    linearGraph4 = graphOfEdges [(0, 1), (1, 2), (2, 3)] (by decide) := by rfl

/-- Decidable adjacency instance for `linearGraph4`. -/
instance instDecidableRelLinearGraph4Adj : DecidableRel linearGraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdges [(0, 1), (1, 2), (2, 3)] u v = true))

/-- Explicit adjacency characterization of `linearGraph4`. -/
@[simp, grind =] lemma linearGraph4_adj_iff {u v : Fin 4} :
    linearGraph4.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma linearGraph4_adj_01 : linearGraph4.Adj 0 1 := by decide
private lemma linearGraph4_adj_12 : linearGraph4.Adj 1 2 := by decide
private lemma linearGraph4_adj_23 : linearGraph4.Adj 2 3 := by decide

private lemma induce_adj_reachable {G : SimpleGraph (Fin 4)} {s : Set (Fin 4)} {u v : s}
    (h : G.Adj u.1 v.1) : (G.induce s).Reachable u v := Adj.reachable h

private lemma minWeightPivotRows_induce_pair (S : Finset (Fin 4))
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4)
    (hcand : (candidatePivotRows (linearGraph4.induce (S : Set (Fin 4)))).map
      ⟨Subtype.val, Subtype.val_injective⟩ = {a, b})
    (hlt : rowHammingWeight M a < rowHammingWeight M b) :
    (minWeightPivotRows (linearGraph4.induce (S : Set (Fin 4)))
      (M.submatrix Subtype.val id)).map ⟨Subtype.val, Subtype.val_injective⟩ = {a} := by
  have hsub_wt : ∀ x : (S : Set (Fin 4)),
      rowHammingWeight (M.submatrix Subtype.val id) x = rowHammingWeight M x.1 := fun _ ↦ by
    rw [rowHammingWeight_apply, rowHammingWeight_apply]; rfl
  have hnc : ∀ x : Fin 4,
      (∃ u : (S : Set (Fin 4)),
        IsNonCutVertex (linearGraph4.induce (S : Set (Fin 4))) u ∧ u.1 = x) ↔
        x = a ∨ x = b := fun x ↦ by
    have hm := iff_of_eq (congrArg (x ∈ ·) hcand)
    simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_candidatePivotRows_iff,
      Finset.mem_insert, Finset.mem_singleton] using hm
  ext v
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_minWeightPivotRows_iff,
    Finset.mem_singleton, hsub_wt]
  refine Iff.trans ?_ (filter_min_pair _ (rowHammingWeight M) a b hnc hlt v)
  refine ⟨fun ⟨u, ⟨hu, hmin⟩, hueq⟩ ↦ ⟨⟨u, hu, hueq⟩, fun x' ⟨u', hu', hx'⟩ ↦ ?_⟩,
    fun ⟨⟨u, hu, hueq⟩, hmin⟩ ↦ ⟨u, ⟨hu, fun r' hr' ↦ ?_⟩, hueq⟩⟩
  · subst hueq; subst hx'; exact hmin u' hu'
  · subst hueq; exact hmin r'.1 ⟨r', hr', rfl⟩

/-- Connectivity of the 4-qubit linear hardware graph `linearGraph4`. -/
theorem linearGraph4_connected : linearGraph4.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact Reachable.refl 0
  · exact linearGraph4_adj_01.reachable
  · exact linearGraph4_adj_01.reachable.trans linearGraph4_adj_12.reachable
  · exact (linearGraph4_adj_01.reachable.trans linearGraph4_adj_12.reachable).trans
      linearGraph4_adj_23.reachable

/-- Endpoint vertex `0` is a non-cut vertex of `linearGraph4`. -/
lemma isNonCutVertex_linearGraph4_zero : IsNonCutVertex linearGraph4 0 := by
  rw [isNonCutVertex_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨1, by decide⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact absurd rfl hv
  · exact Reachable.refl _
  · exact induce_adj_reachable linearGraph4_adj_12
  · exact (induce_adj_reachable (s := {u | u ≠ 0}) (u := ⟨1, by decide⟩) (v := ⟨2, by decide⟩)
      linearGraph4_adj_12).trans (induce_adj_reachable linearGraph4_adj_23)

/-- Endpoint vertex `3` is a non-cut vertex of `linearGraph4`. -/
lemma isNonCutVertex_linearGraph4_three : IsNonCutVertex linearGraph4 3 := by
  rw [isNonCutVertex_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact Reachable.refl _
  · exact induce_adj_reachable linearGraph4_adj_01
  · exact (induce_adj_reachable (s := {u | u ≠ 3}) (u := ⟨0, by decide⟩) (v := ⟨1, by decide⟩)
      linearGraph4_adj_01).trans (induce_adj_reachable linearGraph4_adj_12)
  · exact absurd rfl hv

/-- Interior vertices `1` and `2` are cut vertices of `linearGraph4`. -/
theorem isCutVertex_linearGraph4_one_and_two :
    IsCutVertex linearGraph4 1 ∧ IsCutVertex linearGraph4 2 := by
  rw [isCutVertex_iff, isCutVertex_iff]
  refine ⟨not_connected_of_isolated ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ?_,
    not_connected_of_isolated ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) ?_⟩ <;>
    · rintro ⟨y, hy⟩ h; change linearGraph4.Adj _ y at h
      rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
        first | exact hy rfl | exact absurd h (by decide)

/-- Candidate pivot row set $R_0$ on `linearGraph4`: non-cut vertices `{0, 3}`. -/
theorem candidatePivotRows_linearGraph4 : candidatePivotRows linearGraph4 = {0, 3} := by
  ext v; rw [mem_candidatePivotRows_iff]
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact iff_of_true isNonCutVertex_linearGraph4_zero (by decide)
  · exact iff_of_false
      (isCutVertex_iff_not_isNonCutVertex.mp isCutVertex_linearGraph4_one_and_two.1) (by decide)
  · exact iff_of_false
      (isCutVertex_iff_not_isNonCutVertex.mp isCutVertex_linearGraph4_one_and_two.2) (by decide)
  · exact iff_of_true isNonCutVertex_linearGraph4_three (by decide)

/-! ### 2. Initial Qubit Mapping and Mapped Parity Matrix -/

/-- Initial qubit map $\Phi : \mathbb{Z}_4 \hookrightarrow \mathbb{Z}_4$ sending
`0 ↦ 3, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2`. -/
def walkthroughQubitMap : QubitMap 4 (Fin 4) where
  toFun := ![3, 0, 1, 2]
  inj' i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- Definitional expansion of `walkthroughQubitMap`. -/
lemma walkthroughQubitMap_def :
    walkthroughQubitMap =
      ⟨![3, 0, 1, 2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩ := by
  rfl

/-- Entrywise evaluation of `walkthroughQubitMap`. -/
@[simp, grind =] lemma walkthroughQubitMap_apply (i : Fin 4) :
    walkthroughQubitMap i = (![3, 0, 1, 2] : Fin 4 → Fin 4) i := by rfl

/-- The image of `walkthroughQubitMap` induces a connected subregion of `linearGraph4`. -/
theorem walkthroughQubitMap_isConnectedSubregion :
    walkthroughQubitMap.IsConnectedSubregion linearGraph4 := by
  rw [QubitMap.isConnectedSubregion_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  have hmem : ∀ v : Fin 4, v ∈ Set.range walkthroughQubitMap := fun v ↦ by
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
  refine ⟨⟨0, hmem 0⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have h01 : (linearGraph4.induce (Set.range walkthroughQubitMap)).Reachable
      ⟨0, hmem 0⟩ ⟨1, hmem 1⟩ := induce_adj_reachable linearGraph4_adj_01
  have h12 : (linearGraph4.induce (Set.range walkthroughQubitMap)).Reachable
      ⟨1, hmem 1⟩ ⟨2, hmem 2⟩ := induce_adj_reachable linearGraph4_adj_12
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact Reachable.refl _
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans (induce_adj_reachable linearGraph4_adj_23)

/-- Physical CNOT circuit obtained by mapping `example4QCircuit` under `walkthroughQubitMap`. -/
def walkthroughMappedCircuit : CNOTCircuit 4 :=
  mapCNOTCircuit walkthroughQubitMap example4QCircuit

/-- Definitional expansion of `walkthroughMappedCircuit`. -/
lemma walkthroughMappedCircuit_def :
    walkthroughMappedCircuit = mapCNOTCircuit walkthroughQubitMap example4QCircuit := by rfl

/-- Explicit 7-gate physical form of `walkthroughMappedCircuit`. -/
theorem walkthroughMappedCircuit_eq :
    walkthroughMappedCircuit =
      [⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 2⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 1⟩, ⟨2, 0⟩] := by
  rw [walkthroughMappedCircuit_def,
    show example4QCircuit =
      [⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩, ⟨1, 3⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨3, 1⟩] from rfl]
  simp only [mapCNOTCircuit_cons, mapCNOTCircuit_nil, mapCNOTGate_mk]; decide

/-- The first gate of `walkthroughMappedCircuit` is `CNOT(3, 0)`. -/
lemma walkthroughMappedCircuit_head :
    walkthroughMappedCircuit.head? = some ⟨3, 0⟩ := by rw [walkthroughMappedCircuit_eq]; rfl

/-- `CNOT(3, 0)` is disallowed on `linearGraph4` because qubits `3` and `0` are non-adjacent. -/
theorem not_isAllowedCNOT_linearGraph4_three_zero : ¬ IsAllowedCNOT linearGraph4 3 0 := by
  rw [isAllowedCNOT_iff]; decide

/-- `walkthroughMappedCircuit` is not directly executable on `linearGraph4`. -/
theorem not_isAllowedCNOTCircuit_walkthroughMappedCircuit :
    ¬ IsAllowedCNOTCircuit linearGraph4 walkthroughMappedCircuit := by
  rw [isAllowedCNOTCircuit_iff, walkthroughMappedCircuit_eq]
  exact fun hall ↦ not_isAllowedCNOT_linearGraph4_three_zero
    (isAllowedCNOT_iff.mpr (hall ⟨3, 0⟩ List.mem_cons_self))

/-- Mapped physical parity matrix $A_0$ obtained from `example4QParityMatrix` via
`walkthroughQubitMap`. -/
def walkthroughA0 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  mappedParityMatrix walkthroughQubitMap example4QParityMatrix

/-- Definitional expansion of `walkthroughA0`. -/
lemma walkthroughA0_def :
    walkthroughA0 = mappedParityMatrix walkthroughQubitMap example4QParityMatrix := by rfl

/-- The parity matrix of `walkthroughMappedCircuit` equals `walkthroughA0`. -/
theorem parityMatrix_walkthroughMappedCircuit :
    parityMatrix 4 walkthroughMappedCircuit = walkthroughA0 := by
  rw [walkthroughMappedCircuit_def, walkthroughA0_def,
    parityMatrix_mapCNOTCircuit walkthroughQubitMap example4QCircuit_isValid,
    parityMatrix_example4QCircuit]

/-- Explicit $4 \times 4$ matrix form of `walkthroughA0` in standard physical index order
`0, 1, 2, 3`. -/
theorem walkthroughA0_eq :
    walkthroughA0 =
      !![0, 1, 1, 0;
         0, 0, 1, 1;
         1, 0, 1, 0;
         1, 1, 0, 1] := by
  rw [walkthroughA0_def, mappedParityMatrix_def]
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Display form of `walkthroughA0` reindexed in physical order `[3, 0, 1, 2]` via
`walkthroughQubitMap`, matching the blockarray in the initial-mapping parity-matrix figure. -/
theorem walkthroughA0_display :
    walkthroughA0.submatrix walkthroughQubitMap walkthroughQubitMap =
      !![1, 1, 1, 0;
         0, 0, 1, 1;
         1, 0, 0, 1;
         0, 1, 0, 1] := by
  rw [walkthroughA0_def]
  ext i j; simp only [Matrix.submatrix_apply, mappedParityMatrix_apply_map]
  fin_cases i <;> fin_cases j <;> decide

/-! ### 3. First Reduction Step: Pivot `r = 0`, `c = 1` -/

/-- Row `0` of `walkthroughA0` has Hamming weight `2`, while row `3` has Hamming weight `3`. -/
theorem rowHammingWeight_walkthroughA0_candidates :
    rowHammingWeight walkthroughA0 0 = 2 ∧ rowHammingWeight walkthroughA0 3 = 3 := by
  rw [rowHammingWeight_apply, rowHammingWeight_apply, walkthroughA0_eq]; decide

/-- Unique minimum-weight candidate pivot row $R_1 = \{0\}$ in Step 1. -/
theorem minWeightPivotRows_walkthroughA0 :
    minWeightPivotRows linearGraph4 walkthroughA0 = {0} := by
  obtain ⟨hw0, hw3⟩ := rowHammingWeight_walkthroughA0_candidates
  ext r; rw [mem_minWeightPivotRows_iff, Finset.mem_singleton]
  exact filter_min_pair (IsNonCutVertex linearGraph4) (rowHammingWeight walkthroughA0) 0 3
    (fun x ↦ by
      rw [← mem_candidatePivotRows_iff, candidatePivotRows_linearGraph4]
      simp only [Finset.mem_insert, Finset.mem_singleton])
    (by omega) r

/-- Candidate pivot columns $C_0 = \{1, 2\}$ at pivot row `r = 0` in Step 1. -/
theorem candidatePivotCols_walkthroughA0_zero :
    candidatePivotCols walkthroughA0 0 = {1, 2} := by
  ext c; rw [mem_candidatePivotCols_iff, walkthroughA0_eq]; fin_cases c <;> decide

/-- Column `1` of `walkthroughA0` has Hamming weight `2`, while column `2` has weight `3`. -/
theorem colHammingWeight_walkthroughA0_candidates :
    colHammingWeight walkthroughA0 1 = 2 ∧ colHammingWeight walkthroughA0 2 = 3 := by
  rw [colHammingWeight_apply, colHammingWeight_apply, walkthroughA0_eq]; decide

/-- Unique minimum-weight candidate pivot column $C_1 = \{1\}$ for pivot row `r = 0` in Step 1. -/
theorem minWeightPivotCols_walkthroughA0_zero :
    minWeightPivotCols walkthroughA0 0 = {1} := by
  obtain ⟨hw1, hw2⟩ := colHammingWeight_walkthroughA0_candidates
  ext c; rw [mem_minWeightPivotCols_iff, Finset.mem_singleton]
  exact filter_min_pair (fun x ↦ walkthroughA0 0 x ≠ 0) (colHammingWeight walkthroughA0) 1 2
    (fun x ↦ by
      rw [← mem_candidatePivotCols_iff, candidatePivotCols_walkthroughA0_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton])
    (by omega) c

/-- Column-reduction row operations $\ell_0 = R(3, 2) R(2, 1) R(2, 3) R(1, 2) R(0, 1)$ in Step 1.
-/
def walkthroughStep1ColOps : List (Fin 4 × Fin 4) := [(3, 2), (2, 1), (2, 3), (1, 2), (0, 1)]

/-- Definitional expansion of `walkthroughStep1ColOps`. -/
lemma walkthroughStep1ColOps_def :
    walkthroughStep1ColOps = [(3, 2), (2, 1), (2, 3), (1, 2), (0, 1)] := by rfl

/-- Every row operation in `walkthroughStep1ColOps` is allowed on `linearGraph4`. -/
theorem walkthroughStep1ColOps_allowed :
    IsAllowedRowOps linearGraph4 walkthroughStep1ColOps := by
  rw [isAllowedRowOps_iff, walkthroughStep1ColOps_def]; decide

/-- Evolved parity matrix $A_0^0$ after Step-1 column reduction. -/
def walkthroughA0_col : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  applyRowOps 4 walkthroughStep1ColOps walkthroughA0

/-- Definitional expansion of `walkthroughA0_col`. -/
lemma walkthroughA0_col_def :
    walkthroughA0_col = applyRowOps 4 walkthroughStep1ColOps walkthroughA0 := by rfl

/-- Explicit matrix form of `walkthroughA0_col` in standard physical index order `0, 1, 2, 3`. -/
theorem walkthroughA0_col_eq :
    walkthroughA0_col =
      !![0, 1, 1, 0;
         0, 0, 1, 0;
         0, 0, 1, 1;
         1, 0, 1, 0] := by
  rw [walkthroughA0_col_def, walkthroughStep1ColOps_def, walkthroughA0_eq]
  iterate 5 rw [applyRowOps_cons, rowOpMat_mul_of]
  rw [applyRowOps_nil]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Display form of `walkthroughA0_col` in `[3, 0, 1, 2]` order, matching the evolved matrix
$A_0^0$ after Step-1 column reduction, with column `1` reduced to $e_0$. -/
theorem walkthroughA0_col_display :
    walkthroughA0_col.submatrix walkthroughQubitMap walkthroughQubitMap =
      !![0, 1, 0, 1;
         0, 0, 1, 1;
         0, 0, 0, 1;
         1, 0, 0, 1] ∧
      ∀ u : Fin 4, walkthroughA0_col u 1 = if u = 0 then 1 else 0 := by
  rw [walkthroughA0_col_eq]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, fun u ↦ by fin_cases u <;> decide⟩

/-- Unique row-reduction terminal set $S_1 = \{0, 1\}$ for `walkthroughA0_col` at pivot `(0, 1)`.
-/
theorem rowReductionTerminals_walkthroughA0_col :
    rowReductionTerminals walkthroughA0_col Finset.univ 1 = {0, 1} := by
  have hunit := isUnit_mat4_of_det_one walkthroughA0_col (by rw [walkthroughA0_col_eq]; decide)
  have huniq := (existsUnique_rowReductionTerminals hunit (active := Finset.univ)
    (activeCols := Finset.univ) (r := 0) (col := 1) (Finset.mem_univ 1)
    walkthroughA0_col_display.2 (by simp) (by simp)).2
  exact (huniq {0, 1} fun j ↦ by rw [walkthroughA0_col_eq]; fin_cases j <;> decide).symm

/-- Row-reduction operation list $\ell_1 = [R(1, 0)]$ in Step 1. -/
def walkthroughStep1RowOps : List (Fin 4 × Fin 4) := [(1, 0)]

/-- Definitional expansion of `walkthroughStep1RowOps`. -/
lemma walkthroughStep1RowOps_def : walkthroughStep1RowOps = [(1, 0)] := by rfl

/-- `walkthroughStep1RowOps` is allowed on `linearGraph4`. -/
theorem walkthroughStep1RowOps_allowed :
    IsAllowedRowOps linearGraph4 walkthroughStep1RowOps := by
  rw [isAllowedRowOps_iff, walkthroughStep1RowOps_def]; decide

/-- Evolved parity matrix $A_0^1$ after Step-1 row reduction. -/
def walkthroughA0_step1 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  applyRowOps 4 walkthroughStep1RowOps walkthroughA0_col

/-- Definitional expansion of `walkthroughA0_step1`. -/
lemma walkthroughA0_step1_def :
    walkthroughA0_step1 = applyRowOps 4 walkthroughStep1RowOps walkthroughA0_col := by rfl

/-- Explicit matrix form of `walkthroughA0_step1` in standard physical index order
`0, 1, 2, 3`. -/
theorem walkthroughA0_step1_eq :
    walkthroughA0_step1 =
      !![0, 1, 0, 0;
         0, 0, 1, 0;
         0, 0, 1, 1;
         1, 0, 1, 0] := by
  rw [walkthroughA0_step1_def, walkthroughStep1RowOps_def, walkthroughA0_col_eq,
    applyRowOps_cons, rowOpMat_mul_of, applyRowOps_nil]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Display form of `walkthroughA0_step1` in `[3, 0, 1, 2]` order and decoupling of row `0`
($e_1^\top$) and column `1` ($e_0$). -/
theorem walkthroughA0_step1_display :
    walkthroughA0_step1.submatrix walkthroughQubitMap walkthroughQubitMap =
      !![0, 1, 0, 1;
         0, 0, 1, 0;
         0, 0, 0, 1;
         1, 0, 0, 1] ∧
      (∀ j : Fin 4, walkthroughA0_step1 0 j = if j = 1 then 1 else 0) ∧
      (∀ u : Fin 4, walkthroughA0_step1 u 1 = if u = 0 then 1 else 0) := by
  rw [walkthroughA0_step1_eq]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> decide, fun u ↦ by fin_cases u <;> decide⟩

/-! ### 4. Second Reduction Step: Active Vertices `{1, 2, 3}`, Pivot `r = 1`, `c = 2` -/

/-- Remaining active physical vertices `{1, 2, 3}` after removing `0` in Step 1. -/
def walkthroughActive2 : Finset (Fin 4) := {1, 2, 3}

/-- Definitional expansion of `walkthroughActive2`. -/
lemma walkthroughActive2_def : walkthroughActive2 = {1, 2, 3} := by rfl

private lemma isNonCut_active2_one :
    IsNonCutVertex (linearGraph4.induce (walkthroughActive2 : Set (Fin 4))) ⟨1, by decide⟩ := by
  rw [isNonCutVertex_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨2, by decide⟩, by decide⟩, fun ⟨⟨v, hv⟩, hne⟩ ↦ ?_⟩
  fin_cases v
  · exact absurd hv (by decide)
  · exact absurd (Subtype.ext rfl) hne
  · exact Reachable.refl _
  · exact Adj.reachable (show linearGraph4.Adj 2 3 by decide)

private lemma isNonCut_active2_three :
    IsNonCutVertex (linearGraph4.induce (walkthroughActive2 : Set (Fin 4))) ⟨3, by decide⟩ := by
  rw [isNonCutVertex_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨1, by decide⟩, by decide⟩, fun ⟨⟨v, hv⟩, hne⟩ ↦ ?_⟩
  fin_cases v
  · exact absurd hv (by decide)
  · exact Reachable.refl _
  · exact Adj.reachable (show linearGraph4.Adj 1 2 by decide)
  · exact absurd (Subtype.ext rfl) hne

private lemma isCut_active2_two :
    IsCutVertex (linearGraph4.induce (walkthroughActive2 : Set (Fin 4))) ⟨2, by decide⟩ := by
  rw [isCutVertex_iff]
  refine not_connected_of_isolated ⟨⟨1, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩
    (by decide) ?_
  rintro ⟨⟨y, hy⟩, hne⟩ h; change linearGraph4.Adj 1 y at h
  fin_cases y
  · exact absurd hy (by decide)
  · exact absurd h (by decide)
  · exact hne (Subtype.ext rfl)
  · exact absurd h (by decide)

/-- Candidate pivot rows on `walkthroughActive2` are the non-cut vertices `{1, 3}` (vertex `2`
is a cut vertex of the induced subgraph). -/
theorem candidatePivotRows_walkthroughStep2 :
    (candidatePivotRows (linearGraph4.induce (walkthroughActive2 : Set (Fin 4)))).map
      ⟨Subtype.val, Subtype.val_injective⟩ = {1, 3} := by
  ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_candidatePivotRows_iff]
  fin_cases v
  · exact iff_of_false (fun ⟨u, _, hu⟩ ↦ absurd (hu ▸ u.2) (by decide)) (by decide)
  · exact iff_of_true ⟨⟨1, by decide⟩, isNonCut_active2_one, rfl⟩ (by decide)
  · refine iff_of_false ?_ (by decide)
    rintro ⟨⟨u, _⟩, hnc, heq⟩; dsimp only at heq; subst heq
    exact isCutVertex_iff_not_isNonCutVertex.mp isCut_active2_two hnc
  · exact iff_of_true ⟨⟨3, by decide⟩, isNonCut_active2_three, rfl⟩ (by decide)

/-- In Step 2, row `1` has Hamming weight `1`, row `3` has Hamming weight `2`, and the unique
minimum-weight pivot row on `walkthroughActive2` is `r = 1`; its unique candidate and
minimum-weight pivot column is `c = 2` (column Hamming weight `3`). -/
theorem pivotSelection_walkthroughStep2 :
    rowHammingWeight walkthroughA0_step1 1 = 1 ∧
      rowHammingWeight walkthroughA0_step1 3 = 2 ∧
      (minWeightPivotRows (linearGraph4.induce (walkthroughActive2 : Set (Fin 4)))
        (walkthroughA0_step1.submatrix Subtype.val id)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = {1} ∧
      candidatePivotCols walkthroughA0_step1 1 = {2} ∧
      colHammingWeight walkthroughA0_step1 2 = 3 ∧
      minWeightPivotCols walkthroughA0_step1 1 = {2} := by
  have hw1 : rowHammingWeight walkthroughA0_step1 1 = 1 := by
    rw [rowHammingWeight_apply, walkthroughA0_step1_eq]; decide
  have hw3 : rowHammingWeight walkthroughA0_step1 3 = 2 := by
    rw [rowHammingWeight_apply, walkthroughA0_step1_eq]; decide
  have hc : candidatePivotCols walkthroughA0_step1 1 = {2} := by
    ext c; rw [mem_candidatePivotCols_iff, walkthroughA0_step1_eq]; fin_cases c <;> decide
  exact ⟨hw1, hw3, minWeightPivotRows_induce_pair walkthroughActive2 walkthroughA0_step1 1 3
    candidatePivotRows_walkthroughStep2 (by omega), hc,
    by rw [colHammingWeight_apply, walkthroughA0_step1_eq]; decide,
    minWeightPivotCols_singleton walkthroughA0_step1 1 2 hc⟩

/-- Unique minimum-weight pivot row `r = 1` on `walkthroughActive2` in Step 2. -/
theorem minWeightPivotRows_walkthroughStep2 :
    (minWeightPivotRows (linearGraph4.induce (walkthroughActive2 : Set (Fin 4)))
      (walkthroughA0_step1.submatrix Subtype.val id)).map
        ⟨Subtype.val, Subtype.val_injective⟩ = {1} :=
  pivotSelection_walkthroughStep2.2.2.1

/-- Step-2 column-reduction row operations $\ell_0 = R(2, 3) R(1, 2)$ (no row-reduction operations
are needed in Step 2). -/
def walkthroughStep2Ops : List (Fin 4 × Fin 4) := [(2, 3), (1, 2)]

/-- Definitional expansion of `walkthroughStep2Ops`. -/
lemma walkthroughStep2Ops_def : walkthroughStep2Ops = [(2, 3), (1, 2)] := by rfl

/-- Every row operation in `walkthroughStep2Ops` is allowed on `linearGraph4`. -/
theorem walkthroughStep2Ops_allowed :
    IsAllowedRowOps linearGraph4 walkthroughStep2Ops := by
  rw [isAllowedRowOps_iff, walkthroughStep2Ops_def]; decide

/-- Evolved parity matrix after Step 2 (`walkthroughA0_step2`). -/
def walkthroughA0_step2 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  applyRowOps 4 walkthroughStep2Ops walkthroughA0_step1

/-- Definitional expansion of `walkthroughA0_step2`. -/
lemma walkthroughA0_step2_def :
    walkthroughA0_step2 = applyRowOps 4 walkthroughStep2Ops walkthroughA0_step1 := by rfl

/-- Explicit matrix form of `walkthroughA0_step2` in standard physical index order
`0, 1, 2, 3`. -/
theorem walkthroughA0_step2_eq :
    walkthroughA0_step2 =
      !![0, 1, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1;
         1, 0, 0, 1] := by
  rw [walkthroughA0_step2_def, walkthroughStep2Ops_def, walkthroughA0_step1_eq]
  iterate 2 rw [applyRowOps_cons, rowOpMat_mul_of]
  rw [applyRowOps_nil]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Verification of Step-2 reduction: active $3 \times 3$ submatrix in `[3, 1, 2] × [3, 0, 2]`
display order, column `2` reduced to $e_1$, row `1` already equal to $e_2^\top$, and trivial
row-reduction terminal set $S_1 = \{1\}$. -/
theorem walkthroughA0_step2_reduced :
    walkthroughA0_step2.submatrix ![3, 1, 2] ![3, 0, 2] =
      !![1, 1, 0;
         0, 0, 1;
         1, 0, 0] ∧
      (∀ u : Fin 4, walkthroughA0_step2 u 2 = if u = 1 then 1 else 0) ∧
      (∀ j : Fin 4, walkthroughA0_step2 1 j = if j = 2 then 1 else 0) ∧
      rowReductionTerminals walkthroughA0_step2 walkthroughActive2 2 = {1} := by
  have hcol : ∀ u : Fin 4, walkthroughA0_step2 u 2 = if u = 1 then 1 else 0 := fun u ↦ by
    rw [walkthroughA0_step2_eq]; fin_cases u <;> decide
  have hrow : ∀ j : Fin 4, walkthroughA0_step2 1 j = if j = 2 then 1 else 0 := fun j ↦ by
    rw [walkthroughA0_step2_eq]; fin_cases j <;> decide
  have hunit :=
    isUnit_mat4_of_det_one walkthroughA0_step2 (by rw [walkthroughA0_step2_eq]; decide)
  have huniq := (existsUnique_rowReductionTerminals hunit
    (active := walkthroughActive2) (activeCols := ({0, 2, 3} : Finset (Fin 4)))
    (r := 1) (col := 2) (by decide) hcol
    (fun u hu j hj ↦ by
      rw [walkthroughA0_step2_eq]
      fin_cases u <;> fin_cases j <;> simp_all [walkthroughActive2])
    (fun u hu j hj ↦ by
      rw [walkthroughA0_step2_eq]
      fin_cases u <;> fin_cases j <;> simp_all [walkthroughActive2])).2
  refine ⟨?_, hcol, hrow, (huniq {1} fun j ↦ by rw [Finset.sum_singleton]; exact hrow j).symm⟩
  rw [walkthroughA0_step2_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- In Step 2, row `1` is already reduced, so `rowReductionTerminals` on `walkthroughActive2` at
column `2` is the singleton `{1}`. -/
theorem rowReductionTerminals_walkthroughA0_step2 :
    rowReductionTerminals walkthroughA0_step2 walkthroughActive2 2 = {1} :=
  walkthroughA0_step2_reduced.2.2.2

/-! ### 5. Third Reduction Step and Final Synthesized Circuit -/

/-- Remaining active physical vertices `{2, 3}` after removing `0` and `1`. -/
def walkthroughActive3 : Finset (Fin 4) := {2, 3}

/-- Definitional expansion of `walkthroughActive3`. -/
lemma walkthroughActive3_def : walkthroughActive3 = {2, 3} := by rfl

private lemma isNonCut_active3_endpoint (a b : Fin 4) (ha : a ∈ walkthroughActive3)
    (hb : b ∈ walkthroughActive3) (hne_ab : b ≠ a)
    (huniq : ∀ w ∈ walkthroughActive3, w ≠ a → w = b) :
    IsNonCutVertex (linearGraph4.induce (walkthroughActive3 : Set (Fin 4))) ⟨a, ha⟩ := by
  rw [isNonCutVertex_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨b, hb⟩, fun h ↦ hne_ab (congrArg Subtype.val h)⟩, fun ⟨⟨w, hw⟩, hne⟩ ↦ ?_⟩
  obtain rfl := huniq w hw fun h ↦ hne (Subtype.ext h)
  exact Reachable.refl _

/-- Pivot selection in Step 3 on `walkthroughActive3 = {2, 3}`: both `2` and `3` are non-cut
vertices, row Hamming weights are `1` at `r = 2` and `2` at `r = 3` (unique pivot row `r = 2`),
and the unique candidate/minimum-weight pivot column at `r = 2` is `c = 3` (weight `2`). -/
theorem pivotSelection_walkthroughStep3 :
    (candidatePivotRows (linearGraph4.induce (walkthroughActive3 : Set (Fin 4)))).map
      ⟨Subtype.val, Subtype.val_injective⟩ = {2, 3} ∧
      rowHammingWeight walkthroughA0_step2 2 = 1 ∧
      rowHammingWeight walkthroughA0_step2 3 = 2 ∧
      (minWeightPivotRows (linearGraph4.induce (walkthroughActive3 : Set (Fin 4)))
        (walkthroughA0_step2.submatrix Subtype.val id)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = {2} ∧
      candidatePivotCols walkthroughA0_step2 2 = {3} ∧
      colHammingWeight walkthroughA0_step2 3 = 2 ∧
      minWeightPivotCols walkthroughA0_step2 2 = {3} := by
  have hcand_r :
      (candidatePivotRows (linearGraph4.induce (walkthroughActive3 : Set (Fin 4)))).map
        ⟨Subtype.val, Subtype.val_injective⟩ = {2, 3} := by
    ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_candidatePivotRows_iff]
    fin_cases v
    · exact iff_of_false (fun ⟨u, _, hu⟩ ↦ absurd (hu ▸ u.2) (by decide)) (by decide)
    · exact iff_of_false (fun ⟨u, _, hu⟩ ↦ absurd (hu ▸ u.2) (by decide)) (by decide)
    · exact iff_of_true ⟨⟨2, by decide⟩, isNonCut_active3_endpoint 2 3 (by decide) (by decide)
        (by decide) (by decide), rfl⟩ (by decide)
    · exact iff_of_true ⟨⟨3, by decide⟩, isNonCut_active3_endpoint 3 2 (by decide) (by decide)
        (by decide) (by decide), rfl⟩ (by decide)
  have hw2 : rowHammingWeight walkthroughA0_step2 2 = 1 := by
    rw [rowHammingWeight_apply, walkthroughA0_step2_eq]; decide
  have hw3 : rowHammingWeight walkthroughA0_step2 3 = 2 := by
    rw [rowHammingWeight_apply, walkthroughA0_step2_eq]; decide
  have hcand_c : candidatePivotCols walkthroughA0_step2 2 = {3} := by
    ext c; rw [mem_candidatePivotCols_iff, walkthroughA0_step2_eq]; fin_cases c <;> decide
  exact ⟨hcand_r, hw2, hw3,
    minWeightPivotRows_induce_pair walkthroughActive3 walkthroughA0_step2 2 3 hcand_r (by omega),
    hcand_c, by rw [colHammingWeight_apply, walkthroughA0_step2_eq]; decide,
    minWeightPivotCols_singleton walkthroughA0_step2 2 3 hcand_c⟩

/-- Step-3 row operation list `[R(2, 3)]`. -/
def walkthroughStep3Ops : List (Fin 4 × Fin 4) := [(2, 3)]

/-- Definitional expansion of `walkthroughStep3Ops`. -/
lemma walkthroughStep3Ops_def : walkthroughStep3Ops = [(2, 3)] := by rfl

/-- `walkthroughStep3Ops` is allowed on `linearGraph4`. -/
theorem walkthroughStep3Ops_allowed :
    IsAllowedRowOps linearGraph4 walkthroughStep3Ops := by
  rw [isAllowedRowOps_iff, walkthroughStep3Ops_def]; decide

/-- Residual physical qubit permutation `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0` produced by `PermRowCol`. -/
def walkthroughPerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional expansion of `walkthroughPerm`. -/
lemma walkthroughPerm_def :
    walkthroughPerm =
      ⟨![1, 2, 3, 0], ![3, 0, 1, 2],
        fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ := by rfl

/-- Entrywise evaluation of `walkthroughPerm`. -/
@[simp, grind =] lemma walkthroughPerm_apply (i : Fin 4) :
    walkthroughPerm i = (![1, 2, 3, 0] : Fin 4 → Fin 4) i := by rfl

/-- Step 3 reduces `walkthroughA0_step2` to `permMatrix 4 walkthroughPerm`, whose `[3, 0, 1, 2]`
display form matches the permutation matrix $P$ in Section 2.3.2. -/
theorem applyRowOps_walkthroughStep3 :
    applyRowOps 4 walkthroughStep3Ops walkthroughA0_step2 = permMatrix 4 walkthroughPerm ∧
      (permMatrix 4 walkthroughPerm).submatrix walkthroughQubitMap walkthroughQubitMap =
        !![0, 1, 0, 0;
           0, 0, 1, 0;
           0, 0, 0, 1;
           1, 0, 0, 0] := by
  rw [walkthroughStep3Ops_def, walkthroughA0_step2_eq,
    applyRowOps_cons, rowOpMat_mul_of, applyRowOps_nil]
  refine ⟨?_, ?_⟩
  · ext i j; rw [permMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; simp only [Matrix.submatrix_apply, permMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide

/-- Combined 9-step row-operation list across all three `PermRowCol` reduction steps. -/
def walkthroughAllOps : List (Fin 4 × Fin 4) :=
  walkthroughStep1ColOps ++ walkthroughStep1RowOps ++ walkthroughStep2Ops ++ walkthroughStep3Ops

/-- Definitional expansion of `walkthroughAllOps`. -/
lemma walkthroughAllOps_def :
    walkthroughAllOps =
      walkthroughStep1ColOps ++ walkthroughStep1RowOps ++
        walkthroughStep2Ops ++ walkthroughStep3Ops := by rfl

/-- Applying `walkthroughAllOps` reduces `walkthroughA0` to `permMatrix 4 walkthroughPerm`. -/
theorem applyRowOps_walkthroughAllOps :
    applyRowOps 4 walkthroughAllOps walkthroughA0 = permMatrix 4 walkthroughPerm := by
  rw [walkthroughAllOps_def, applyRowOps_append, applyRowOps_append, applyRowOps_append,
    ← walkthroughA0_col_def, ← walkthroughA0_step1_def, ← walkthroughA0_step2_def,
    applyRowOps_walkthroughStep3.1]

/-- Synthesized hardware-routed CNOT circuit $C_{\mathrm{syn}}$ from `walkthroughAllOps`. -/
def walkthroughSynCircuit : CNOTCircuit 4 :=
  synthesizeFromRowOps 4 walkthroughAllOps

/-- Definitional expansion of `walkthroughSynCircuit`. -/
lemma walkthroughSynCircuit_def :
    walkthroughSynCircuit = synthesizeFromRowOps 4 walkthroughAllOps := by rfl

/-- Explicit 9-gate sequence of `walkthroughSynCircuit`, matching `routedcircuit.tikz`. -/
theorem walkthroughSynCircuit_eq :
    walkthroughSynCircuit =
      [⟨2, 3⟩, ⟨1, 2⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨3, 2⟩] := by
  rw [walkthroughSynCircuit_def, walkthroughAllOps_def, walkthroughStep1ColOps_def,
    walkthroughStep1RowOps_def, walkthroughStep2Ops_def, walkthroughStep3Ops_def,
    synthesizeFromRowOps_def]
  rfl

/-- `walkthroughSynCircuit` consists of exactly `9` CNOT gates. -/
theorem walkthroughSynCircuit_length : walkthroughSynCircuit.length = 9 := by
  rw [walkthroughSynCircuit_eq]; rfl

/-- Every CNOT gate in `walkthroughSynCircuit` acts on adjacent qubits of `linearGraph4`. -/
theorem walkthroughSynCircuit_allowed :
    IsAllowedCNOTCircuit linearGraph4 walkthroughSynCircuit := by
  rw [walkthroughSynCircuit_def, ← isAllowedRowOps_iff_isAllowedCNOTCircuit,
    walkthroughAllOps_def, isAllowedRowOps_append, isAllowedRowOps_append, isAllowedRowOps_append]
  exact ⟨⟨⟨walkthroughStep1ColOps_allowed, walkthroughStep1RowOps_allowed⟩,
    walkthroughStep2Ops_allowed⟩, walkthroughStep3Ops_allowed⟩

/-- Output wire parities of `walkthroughSynCircuit` on input `x : Fin 4 → ZMod 2`, matching wires
`0', 1', 2', 3'` in `routedcircuit.tikz`. -/
theorem evalCNOTCircuit_walkthroughSynCircuit (x : Fin 4 → ZMod 2) :
    evalCNOTCircuit 4 walkthroughSynCircuit x =
      ![x 0 + x 3, x 0 + x 1 + x 2, x 1 + x 3, x 2 + x 3] := by
  have hsyn_par : parityMatrix 4 walkthroughSynCircuit =
      !![1, 1, 0, 0;
         0, 1, 1, 0;
         0, 1, 0, 1;
         1, 0, 1, 1] := by
    rw [walkthroughSynCircuit_eq]
    iterate 9 rw [parityMatrix_cons]
    rw [parityMatrix_nil,
      show (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) =
        Matrix.of fun i j ↦ if i = j then 1 else 0 by ext i j; simp [Matrix.one_apply]]
    iterate 9 rw [rowOpMat_mul_of]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [evalCNOTCircuit_eq_vecMul_parityMatrix, hsyn_par]
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, add_assoc]

/-- Explicit 3-SWAP circuit $C_{\mathrm{SWAP}} = [\mathrm{SWAP}(2, 3), \mathrm{SWAP}(1, 2),
\mathrm{SWAP}(0, 1)]$ realizing `walkthroughPerm` along adjacent edges of `linearGraph4`. -/
def walkthroughSwapCircuit : SWAPCircuit 4 := [⟨2, 3⟩, ⟨1, 2⟩, ⟨0, 1⟩]

/-- Definitional expansion of `walkthroughSwapCircuit`. -/
lemma walkthroughSwapCircuit_def :
    walkthroughSwapCircuit = [⟨2, 3⟩, ⟨1, 2⟩, ⟨0, 1⟩] := by rfl

/-- `walkthroughSwapCircuit` has length `3` and is valid, hardware-allowed on `linearGraph4`, and
has parity matrix `permMatrix 4 walkthroughPerm`. -/
theorem walkthroughSwapCircuit_spec :
    walkthroughSwapCircuit.length = 3 ∧
      SWAPCircuit.IsValid walkthroughSwapCircuit ∧
      IsAllowedCNOTCircuit linearGraph4 (swapCircuit 4 walkthroughSwapCircuit) ∧
      parityMatrix 4 (swapCircuit 4 walkthroughSwapCircuit) = permMatrix 4 walkthroughPerm := by
  have hval : SWAPCircuit.IsValid walkthroughSwapCircuit := by
    rw [SWAPCircuit.isValid_iff, walkthroughSwapCircuit_def]
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rw [SWAPGate.isValid_iff] <;> decide
  have hall : IsAllowedCNOTCircuit linearGraph4 (swapCircuit 4 walkthroughSwapCircuit) := by
    rw [isAllowedCNOTCircuit_iff, walkthroughSwapCircuit_def, swapCircuit_cons, swapCircuit_cons,
      swapCircuit_cons, swapCircuit_nil, swapGate_def, swapGate_def, swapGate_def]
    decide
  have hpar :
      parityMatrix 4 (swapCircuit 4 walkthroughSwapCircuit) = permMatrix 4 walkthroughPerm := by
    rw [walkthroughSwapCircuit_def, swapCircuit_cons, swapCircuit_cons, swapCircuit_cons,
      swapCircuit_nil, List.append_nil, parityMatrix_append, parityMatrix_append,
      parityMatrix_swapGate (by decide), parityMatrix_swapGate (by decide),
      parityMatrix_swapGate (by decide), permMatrix_def, permMatrix_def, permMatrix_def,
      ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, ← permMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [permMatrix_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> decide
  exact ⟨by rw [walkthroughSwapCircuit_def]; rfl, hval, hall, hpar⟩

private lemma walkthrough_rev_eng :
    parityMatrix 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
      walkthroughA0 ∧
    (evalCNOTCircuit 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
        evalCNOTCircuit 4 walkthroughMappedCircuit ∧
      cnotCircuitMatrix 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
        cnotCircuitMatrix 4 walkthroughMappedCircuit) := by
  obtain ⟨_, hS_val, _, hS_par⟩ := walkthroughSwapCircuit_spec
  rw [walkthroughSynCircuit_def]
  have hrev := reverse_engineering_cnot_synthesis_up_to_perm walkthroughAllOps walkthroughA0
    walkthroughSwapCircuit hS_val (applyRowOps_walkthroughAllOps.trans hS_par.symm)
  exact ⟨hrev.2.1, hrev.2.2 walkthroughMappedCircuit parityMatrix_walkthroughMappedCircuit⟩

/-- Full parity matrix recovery: concatenating `walkthroughSynCircuit` with
`walkthroughSwapCircuit` recovers `walkthroughA0`. -/
theorem parityMatrix_walkthroughFullCircuit :
    parityMatrix 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
      walkthroughA0 := walkthrough_rev_eng.1

/-- Full classical bitstring evaluation equivalence between
`walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit` and `walkthroughMappedCircuit`. -/
theorem evalCNOTCircuit_walkthroughFullCircuit :
    evalCNOTCircuit 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
      evalCNOTCircuit 4 walkthroughMappedCircuit := walkthrough_rev_eng.2.1

/-- Full computational-basis unitary matrix equivalence between
`walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit` and `walkthroughMappedCircuit`. -/
theorem cnotCircuitMatrix_walkthroughFullCircuit :
    cnotCircuitMatrix 4 (walkthroughSynCircuit ++ swapCircuit 4 walkthroughSwapCircuit) =
      cnotCircuitMatrix 4 walkthroughMappedCircuit := walkthrough_rev_eng.2.2

/-- Direct instantiation of the general recursive theorem `permRowCol_mapped_correct` on the
4-qubit walkthrough (`linearGraph4`, `walkthroughQubitMap`, `example4QCircuit`). -/
theorem walkthrough_permRowCol_mapped_correct :
    let A := parityMatrix 4 example4QCircuit
    IsAllowedRowOps linearGraph4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A) ∧
      IsAllowedCNOTCircuit linearGraph4
        (synthesizeFromRowOps 4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A)) ∧
      applyRowOps 4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A) walkthroughA0 =
        permMatrix 4 (permRowColMappedPerm linearGraph4 walkthroughQubitMap A) ∧
      ∃ S : SWAPCircuit 4, SWAPCircuit.IsValid S ∧
        parityMatrix 4 (swapCircuit 4 S) =
          permMatrix 4 (permRowColMappedPerm linearGraph4 walkthroughQubitMap A) ∧
        parityMatrix 4
          (synthesizeFromRowOps 4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A) ++
            swapCircuit 4 S) = walkthroughA0 ∧
        evalCNOTCircuit 4
          (synthesizeFromRowOps 4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A) ++
            swapCircuit 4 S) = evalCNOTCircuit 4 walkthroughMappedCircuit ∧
        cnotCircuitMatrix 4
          (synthesizeFromRowOps 4 (permRowColMappedOps linearGraph4 walkthroughQubitMap A) ++
            swapCircuit 4 S) = cnotCircuitMatrix 4 walkthroughMappedCircuit := by
  have hgen := permRowCol_mapped_correct walkthroughQubitMap_isConnectedSubregion
    (isUnit_parityMatrix example4QCircuit_isValid)
  have hmapA :
      mappedParityMatrix walkthroughQubitMap (parityMatrix 4 example4QCircuit) =
        walkthroughA0 := by
    rw [parityMatrix_example4QCircuit, ← walkthroughA0_def]
  rcases hgen with ⟨hallow, hsyn, hperm, S, hS_val, hS_par, hpar, hsem⟩
  obtain ⟨heval, hmat⟩ := hsem example4QCircuit example4QCircuit_isValid rfl
  rw [hmapA] at hperm hpar
  rw [← walkthroughMappedCircuit_def] at heval hmat
  exact ⟨hallow, hsyn, hperm, S, hS_val, hS_par, hpar, heval, hmat⟩

end

end Papers.arxiv_2405_19891
