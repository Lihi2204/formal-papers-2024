module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.DecisionDiagram.KnapsackMerging
public import PaperLib.Optimization.DecisionDiagram.NetworkFlow
public import Papers.arxiv_2403_19471.SelectiveAdaptability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constrained Network Flow Reformulations and Decision Diagram Encodings

This module formalizes Section 4 and the Figure 1 decision diagram
(`BDD_ex.tex`) of Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for
Robust Binary Optimization with Selective Adaptability*, `arXiv:2403.19471v1`, under standard Lean
axioms:

1. **Constrained network flow reformulation (Proposition 3 / Model (8))**:
   `MonoAdaptFeasible` (with dual nonnegativity `0 ≤ lam`), `monoAdaptObjSet`, `monoAdaptOptVal`,
   network-flow membership equivalence, epigraph equivalence
   `exists_monoSimpFeasible_iff_exists_monoAdaptFeasible`, upward-closure and lower-boundedness,
   and optimal-value equivalences against `monoSimpOptVal`, `mono1OptVal`, and `arboOptVal`.
2. **Knapsack BDD construction and terminal merging (Example 1)**:
   `knapsackSet_eq_binaryConstraintSet`, exactness of
   `(knapsackRecursiveFormulation g h).toExactBDD` and its bottom-up reduction, and solution-set
   invariance under terminal transition `T_n = h`.
3. **Figure 1 reduced BDD and adaptive robust knapsack (Figure 1, Example 2, Model (9))**:
   the 6-layer, 12-node, 20-arc diagram `fig1KnapsackBDD` matching `BDD_ex.tex` verbatim, 1-based
   left-to-right solid-arc index set `{2, 4, 6, 8, 10, 12, 14, 16, 19}`, outgoing-signature
   injectivity, exactness for `ex2KnapsackSet`, polyhedral identity, nonemptiness, and compactness
   of `ex2UncertaintySet`, and `ex2_arboOptVal_eq_monoAdaptOptVal`.
4. **Dual nonnegativity necessity (`MonoAdaptUnrestrictedDualFeasible`)**:
   `unbounded_monoAdapt_without_dual_nonneg`, proving that omitting `0 ≤ lam` makes the objective
   unbounded below for every `δ > 0`, while the `0 ≤ lam` model is finite and equals `arboOptVal`.

## Main declarations

- **Complete constrained network flow model**:
  `Papers.«arxiv-2403.19471».MonoAdaptFeasible`, `Papers.«arxiv-2403.19471».monoAdaptObjSet`,
  `Papers.«arxiv-2403.19471».monoAdaptOptVal`,
  `Papers.«arxiv-2403.19471».monoAdaptFeasible_iff_mem_networkFlowSet`,
  `Papers.«arxiv-2403.19471».exists_monoSimpFeasible_iff_exists_monoAdaptFeasible`,
  `Papers.«arxiv-2403.19471».monoSimpObjSet_eq_ici_monoAdaptObjSet`,
  `Papers.«arxiv-2403.19471».bddBelow_monoAdaptObjSet_of_subset_isBinaryVec`,
  `Papers.«arxiv-2403.19471».monoAdaptObjSet_nonempty`,
  `Papers.«arxiv-2403.19471».monoSimpOptVal_eq_monoAdaptOptVal`,
  `Papers.«arxiv-2403.19471».mono1OptVal_eq_monoAdaptOptVal_of_linked_binary`,
  `Papers.«arxiv-2403.19471».arboOptVal_eq_monoAdaptOptVal`.
- **Knapsack recursive compilation and reduction**:
  `Papers.«arxiv-2403.19471».knapsackSet_eq_binaryConstraintSet`,
  `Papers.«arxiv-2403.19471».isExactFor_toExactBDD_knapsack`,
  `Papers.«arxiv-2403.19471».isExactFor_reduce_toExactBDD_knapsack`,
  `Papers.«arxiv-2403.19471».isExactFor_reduce_toExactBDD_knapsack_binaryConstraintSet`,
  `Papers.«arxiv-2403.19471».knapsackTerminalMergedFormulation`,
  `Papers.«arxiv-2403.19471».solutionSet_knapsackTerminalMergedFormulation`.
- **Figure 1 reduced knapsack BDD and adaptive robust knapsack**:
  `Papers.«arxiv-2403.19471».ex2Weights`, `Papers.«arxiv-2403.19471».ex2Capacity`,
  `Papers.«arxiv-2403.19471».ex2KnapsackSet`, `Papers.«arxiv-2403.19471».fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».card_node_fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».card_arc_fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».fig1ArcGlobalIndex`,
  `Papers.«arxiv-2403.19471».oneArcGlobalIndices_fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».outgoingSig_injective_fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».isExactFor_fig1KnapsackBDD`,
  `Papers.«arxiv-2403.19471».ex2UncertaintySet`, `Papers.«arxiv-2403.19471».ex2UncertaintyMatrix`,
  `Papers.«arxiv-2403.19471».ex2UncertaintyRhs`,
  `Papers.«arxiv-2403.19471».ex2UncertaintySet_eq_matrixPolyhedron`,
  `Papers.«arxiv-2403.19471».ex2UncertaintySet_nonempty`,
  `Papers.«arxiv-2403.19471».isCompact_ex2UncertaintySet`,
  `Papers.«arxiv-2403.19471».ex2_arboOptVal_eq_monoAdaptOptVal`.
- **Unrestricted-dual counterexample**:
  `Papers.«arxiv-2403.19471».MonoAdaptUnrestrictedDualFeasible`,
  `Papers.«arxiv-2403.19471».monoAdaptUnrestrictedDualObjSet`,
  `Papers.«arxiv-2403.19471».not_bddBelow_monoAdaptUnrestrictedDualObjSet_ex2`,
  `Papers.«arxiv-2403.19471».unbounded_monoAdapt_without_dual_nonneg`.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 317–441) and
`BDD_ex.tex` (lines 1–57) of `arXiv:2403.19471v1`:
- Knapsack BDD construction and reduction (Section 4.1.1, Example 1, `main.tex` lines 325–352):
  `knapsackSet_eq_binaryConstraintSet`, `isExactFor_toExactBDD_knapsack`,
  `isExactFor_reduce_toExactBDD_knapsack`, `solutionSet_knapsackTerminalMergedFormulation`.
- Constrained network flow MILP (Section 4.2, Proposition 3 / Model (8),
  `main.tex` lines 355–389): `MonoAdaptFeasible`,
  `exists_monoSimpFeasible_iff_exists_monoAdaptFeasible`, `monoSimpOptVal_eq_monoAdaptOptVal`,
  `mono1OptVal_eq_monoAdaptOptVal_of_linked_binary`, `arboOptVal_eq_monoAdaptOptVal`.
- Figure 1 and adaptive robust knapsack (Figure 1, Example 2, Model (9), `BDD_ex.tex` lines 1–57,
  `main.tex` lines 393–441): `fig1KnapsackBDD`, `card_node_fig1KnapsackBDD`,
  `card_arc_fig1KnapsackBDD`, `oneArcGlobalIndices_fig1KnapsackBDD`,
  `outgoingSig_injective_fig1KnapsackBDD`, `isExactFor_fig1KnapsackBDD`,
  `ex2UncertaintySet_eq_matrixPolyhedron`, `ex2_arboOptVal_eq_monoAdaptOptVal`.

## Formalization notes

In `main.tex` line 383 (Proposition 3 / Model (8)), the displayed
domain restrictions state `x ∈ X, z ≥ 0` and omit the LP dual sign constraint `λ ≥ 0` (written
explicitly in Proposition 2 / Model (5) at line 298). `MonoAdaptFeasible` includes `0 ≤ lam`;
`unbounded_monoAdapt_without_dual_nonneg` shows on Example 2 that omitting `0 ≤ lam`
leaves the minimization objective unbounded below for every `δ > 0`. See
`README.md#formalization-notes` (Item 2).
-/

universe u

public section

open scoped Matrix

namespace Papers.arxiv_2403_19471

open Optimization

/-! ### 1. Complete constrained network flow reformulation (Proposition 3 / Model (8)) -/

section ConstrainedNetworkFlow

/-- Feasibility predicate for the complete constrained network flow MILP
(Proposition 3 / Model (8)), including dual multiplier nonnegativity `0 ≤ lam`. -/
def MonoAdaptFeasible {m s : Type*} {n : ℕ} [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
    (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x

lemma monoAdaptFeasible_def {m s : Type*} {n : ℕ} [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ) :
    MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam =
      (x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
        (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)

@[simp, grind =] lemma monoAdaptFeasible_iff {m s : Type*} {n : ℕ} [Fintype s]
    {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ} {D : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)} {x : m → ℝ} {y : Fin n → ℝ} {z : D.Arc → ℝ} {lam : s → ℝ} :
    MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ↔
      x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
        (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl

/-- Reformulation of `MonoAdaptFeasible` in terms of `(y, z) ∈ D.networkFlowSet` (`main.tex`
line 361). -/
theorem monoAdaptFeasible_iff_mem_networkFlowSet {m s : Type*} {n : ℕ} [Fintype s]
    {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ} {D : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)} {x : m → ℝ} {y : Fin n → ℝ} {z : D.Arc → ℝ} {lam : s → ℝ} :
    MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ↔
      x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ (y, z) ∈ D.networkFlowSet ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x := by
  simp only [monoAdaptFeasible_iff, DecisionDiagram.mem_networkFlowSet_iff, and_assoc]

/-- Objective value set `{c ⬝ᵥ x + d ⬝ᵥ lam | MonoAdaptFeasible ...}` of
Proposition 3 / Model (8). -/
def monoAdaptObjSet {m s : Type*} {n : ℕ} [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ)
    (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n)
    (U₁ U₂ U₃ : Set (Fin n × m)) : Set ℝ :=
  {val | ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
    MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = val}

lemma monoAdaptObjSet_def {m s : Type*} {n : ℕ} [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ)
    (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n)
    (U₁ U₂ U₃ : Set (Fin n × m)) :
    monoAdaptObjSet c d X T D U₁ U₂ U₃ =
      {val | ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = val} := (rfl)

@[simp, grind =] lemma mem_monoAdaptObjSet_iff {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    {c : m → ℝ} {d : s → ℝ} {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)} {val : ℝ} :
    val ∈ monoAdaptObjSet c d X T D U₁ U₂ U₃ ↔
      ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = val := Iff.rfl

/-- Optimal value `sInf (monoAdaptObjSet c d X T D U₁ U₂ U₃)` of Proposition 3 / Model (8). -/
noncomputable def monoAdaptOptVal {m s : Type*} {n : ℕ} [Fintype m] [Fintype s] (c : m → ℝ)
    (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n)
    (U₁ U₂ U₃ : Set (Fin n × m)) : ℝ :=
  sInf (monoAdaptObjSet c d X T D U₁ U₂ U₃)

lemma monoAdaptOptVal_def {m s : Type*} {n : ℕ} [Fintype m] [Fintype s] (c : m → ℝ)
    (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n)
    (U₁ U₂ U₃ : Set (Fin n × m)) :
    monoAdaptOptVal c d X T D U₁ U₂ U₃ = sInf (monoAdaptObjSet c d X T D U₁ U₂ U₃) := (rfl)

@[simp, grind =] lemma monoAdaptOptVal_apply {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ)
    (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m)) :
    monoAdaptOptVal c d X T D U₁ U₂ U₃ = sInf (monoAdaptObjSet c d X T D U₁ U₂ U₃) := (rfl)

private lemma exists_monoSimpFeasible_at_iff {m s : Type*} {n : ℕ} [Fintype s]
    {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ} {d : s → ℝ} {Y : Set (Fin n → ℝ)}
    {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hExact : D.IsExactFor Y)
    (v : ℝ) (x : m → ℝ) :
    (∃ y : Fin n → ℝ, MonoSimpFeasible X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃ v x y) ↔
      ∃ (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ∧ d ⬝ᵥ lam ≤ v := by
  constructor
  · rintro ⟨y, hfeas_s⟩
    rcases monoSimpFeasible_iff.mp hfeas_s with ⟨hx, hrob, hy_conv, hy_link⟩
    rw [← D.flowProjection_eq_convexHull_of_isExactFor hExact,
      DecisionDiagram.mem_flowProjection_iff] at hy_conv
    rcases hy_conv with ⟨z, hz_nn, hz_flow, hy_z⟩
    have hrob_symm : ∀ ξ ∈ Matrix.matrixPolyhedron T d, y ⬝ᵥ ξ ≤ v :=
      fun ξ hξ ↦ dotProduct_comm y ξ ▸ hrob ξ hξ
    rcases (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hΞ_ne y v).mp hrob_symm with
      ⟨lam, hlam_nn, hlam_eq, hlam_le⟩
    exact ⟨y, z, lam,
      monoAdaptFeasible_iff.mpr ⟨hx, hlam_nn, hlam_eq, hz_nn, hz_flow, hy_z, hy_link⟩,
      dotProduct_comm d lam ▸ hlam_le⟩
  · rintro ⟨y, z, lam, hfeas_a, hlam_le⟩
    rcases monoAdaptFeasible_iff.mp hfeas_a with
      ⟨hx, hlam_nn, hlam_eq, hz_nn, hz_flow, hy_z, hy_link⟩
    have hy_conv : y ∈ convexHull ℝ Y := by
      rw [← D.flowProjection_eq_convexHull_of_isExactFor hExact,
        DecisionDiagram.mem_flowProjection_iff]
      exact ⟨z, hz_nn, hz_flow, hy_z⟩
    have hrob_symm : ∀ ξ ∈ Matrix.matrixPolyhedron T d, y ⬝ᵥ ξ ≤ v :=
      Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
        ⟨lam, hlam_nn, hlam_eq, dotProduct_comm lam d ▸ hlam_le⟩
    exact ⟨y, monoSimpFeasible_iff.mpr
      ⟨hx, fun ξ hξ ↦ dotProduct_comm ξ y ▸ hrob_symm ξ hξ, hy_conv, hy_link⟩⟩

/-- Epigraph equivalence between Model (4) and Proposition 3 / Model (8): when
`Matrix.matrixPolyhedron T d` is nonempty and `D.IsExactFor Y`, `MonoSimpFeasible` attains objective
at most `val` if and only if `MonoAdaptFeasible` attains objective at most `val`. -/
theorem exists_monoSimpFeasible_iff_exists_monoAdaptFeasible {m s : Type*} {n : ℕ}
    [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)}
    {T : Matrix s (Fin n) ℝ} {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hExact : D.IsExactFor Y) (val : ℝ) :
    (∃ (v : ℝ) (x : m → ℝ) (y : Fin n → ℝ),
        MonoSimpFeasible X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃ v x y ∧
          c ⬝ᵥ x + v ≤ val) ↔
      ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptFeasible X T D U₁ U₂ U₃ x y z lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam ≤ val := by
  constructor
  · rintro ⟨v, x, y, hfeas_s, hval⟩
    rcases (exists_monoSimpFeasible_at_iff hΞ_ne hExact v x).mp ⟨y, hfeas_s⟩ with
      ⟨y', z, lam, hfeas_a, hlam_le⟩
    exact ⟨x, y', z, lam, hfeas_a, by linarith⟩
  · rintro ⟨x, y, z, lam, hfeas_a, hval⟩
    rcases (exists_monoSimpFeasible_at_iff hΞ_ne hExact (d ⬝ᵥ lam) x).mpr
      ⟨y, z, lam, hfeas_a, le_rfl⟩ with ⟨y', hfeas_s⟩
    exact ⟨d ⬝ᵥ lam, x, y', hfeas_s, hval⟩

/-- Upward-closure relationship between `monoSimpObjSet` and `monoAdaptObjSet` when
`Matrix.matrixPolyhedron T d` is nonempty and `D.IsExactFor Y`. -/
theorem monoSimpObjSet_eq_ici_monoAdaptObjSet {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hExact : D.IsExactFor Y) :
    monoSimpObjSet c X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃ =
      {val | ∃ w ∈ monoAdaptObjSet c d X T D U₁ U₂ U₃, w ≤ val} := by
  ext val; simp only [mem_monoSimpObjSet_iff, Set.mem_ofPred_eq, mem_monoAdaptObjSet_iff]
  constructor
  · rintro ⟨v, x, y, hfeas_s, rfl⟩
    rcases (exists_monoSimpFeasible_at_iff hΞ_ne hExact v x).mp ⟨y, hfeas_s⟩ with
      ⟨y', z, lam, hfeas_a, hlam_le⟩
    exact ⟨c ⬝ᵥ x + d ⬝ᵥ lam, ⟨x, y', z, lam, hfeas_a, rfl⟩, by linarith⟩
  · rintro ⟨w, ⟨x, y, z, lam, hfeas_a, rfl⟩, hw⟩
    let v : ℝ := val - c ⬝ᵥ x
    rcases (exists_monoSimpFeasible_at_iff hΞ_ne hExact v x).mpr
      ⟨y, z, lam, hfeas_a, by dsimp [v]; linarith⟩ with ⟨y', hfeas_s⟩
    exact ⟨v, x, y', hfeas_s, by dsimp [v]; ring⟩

/-- Lower-boundedness of `monoAdaptObjSet` under `0 ≤ lam`: when `X ⊆ {0, 1}^m` and
`Matrix.matrixPolyhedron T d` is nonempty, weak LP duality bounds `d ⬝ᵥ lam` below by `ξ₀ ⬝ᵥ y` for
any fixed `ξ₀ ∈ Matrix.matrixPolyhedron T d`, while `(x, y)` ranges over a compact set. -/
theorem bddBelow_monoAdaptObjSet_of_subset_isBinaryVec {m s : Type*} {n : ℕ}
    [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)}
    {T : Matrix s (Fin n) ℝ} (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (hX : X ⊆ {x | IsBinaryVec x}) (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) :
    BddBelow (monoAdaptObjSet c d X T D U₁ U₂ U₃) := by
  rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
  have hK_comp : IsCompact ({x : m → ℝ | IsBinaryVec x} ×ˢ D.flowProjection) :=
    (finite_setOf_isBinaryVec m).isCompact.prod D.isCompact_flowProjection
  have hcont : Continuous (fun p : (m → ℝ) × (Fin n → ℝ) ↦ c ⬝ᵥ p.1 + p.2 ⬝ᵥ ξ₀) := by
    change Continuous (fun p : (m → ℝ) × (Fin n → ℝ) ↦
      (∑ j : m, c j * p.1 j) + ∑ i : Fin n, p.2 i * ξ₀ i); fun_prop
  rcases (hK_comp.image hcont).bddBelow with ⟨B, hB⟩
  refine ⟨B, fun val ⟨x, y, z, lam, hfeas, hval⟩ ↦ ?_⟩
  rcases monoAdaptFeasible_iff.mp hfeas with ⟨hx, hlam_nn, hlam_eq, hz_nn, hz_flow, hy_z, _⟩
  have hy_proj : y ∈ D.flowProjection :=
    DecisionDiagram.mem_flowProjection_iff.mpr ⟨z, hz_nn, hz_flow, hy_z⟩
  have hB_le : B ≤ c ⬝ᵥ x + y ⬝ᵥ ξ₀ := hB ⟨(x, y), ⟨hX hx, hy_proj⟩, rfl⟩
  have hweak : y ⬝ᵥ ξ₀ ≤ d ⬝ᵥ lam := by
    have hpair : y ⬝ᵥ ξ₀ = lam ⬝ᵥ (T *ᵥ ξ₀) := by
      rw [← hlam_eq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        Matrix.dotProduct_mulVec]
    rw [hpair, dotProduct_comm d lam]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hξ₀ r) (hlam_nn r)
  linarith

/-- Nonemptiness of `monoAdaptObjSet` when `Matrix.matrixPolyhedron T d` is nonempty and compact,
`D.IsExactFor Y`, and some `x ∈ X` admits a feasible recourse vector in
`Y ∩ selectiveLinkingSet U₁ U₂ U₃ x`. -/
theorem monoAdaptObjSet_nonempty {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d)) (hExact : D.IsExactFor Y)
    (hfeas : ∃ x ∈ X, (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty) :
    (monoAdaptObjSet c d X T D U₁ U₂ U₃).Nonempty := by
  rcases hfeas with ⟨x₀, hx₀, y₀, hy₀Y, hy₀S⟩
  have hcont : Continuous (fun ξ : Fin n → ℝ ↦ ξ ⬝ᵥ y₀) := by
    change Continuous (fun ξ : Fin n → ℝ ↦ ∑ i : Fin n, ξ i * y₀ i); fun_prop
  rcases (hΞ_comp.image hcont).bddAbove with ⟨v₀, hv₀⟩
  have hsimp : MonoSimpFeasible X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃ v₀ x₀ y₀ :=
    monoSimpFeasible_iff.mpr
      ⟨hx₀, fun ξ hξ ↦ hv₀ ⟨ξ, hξ, rfl⟩, subset_convexHull ℝ Y hy₀Y, hy₀S⟩
  rcases (exists_monoSimpFeasible_at_iff hΞ_ne hExact v₀ x₀).mp ⟨y₀, hsimp⟩ with
    ⟨y', z, lam, hfeas_a, _⟩
  exact ⟨c ⬝ᵥ x₀ + d ⬝ᵥ lam, x₀, y', z, lam, hfeas_a, rfl⟩

private lemma bddBelow_monoAdaptObjSet_of_bddBelow {m s : Type*} {n : ℕ}
    [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)}
    {T : Matrix s (Fin n) ℝ} (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (hX_bdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' X))
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) :
    BddBelow (monoAdaptObjSet c d X T D U₁ U₂ U₃) := by
  rcases hX_bdd with ⟨Bx, hBx⟩
  rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
  have hcont : Continuous (fun y : Fin n → ℝ ↦ y ⬝ᵥ ξ₀) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * ξ₀ i); fun_prop
  rcases (D.isCompact_flowProjection.image hcont).bddBelow with ⟨By, hBy⟩
  refine ⟨Bx + By, fun val ⟨x, y, z, lam, hfeas, hval⟩ ↦ ?_⟩
  rcases monoAdaptFeasible_iff.mp hfeas with ⟨hx, hlam_nn, hlam_eq, hz_nn, hz_flow, hy_z, _⟩
  have hx_le : Bx ≤ c ⬝ᵥ x := hBx ⟨x, hx, rfl⟩
  have hy_proj : y ∈ D.flowProjection :=
    DecisionDiagram.mem_flowProjection_iff.mpr ⟨z, hz_nn, hz_flow, hy_z⟩
  have hy_le : By ≤ y ⬝ᵥ ξ₀ := hBy ⟨y, hy_proj, rfl⟩
  have hweak : y ⬝ᵥ ξ₀ ≤ d ⬝ᵥ lam := by
    have hpair : y ⬝ᵥ ξ₀ = lam ⬝ᵥ (T *ᵥ ξ₀) := by
      rw [← hlam_eq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        Matrix.dotProduct_mulVec]
    rw [hpair, dotProduct_comm d lam]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hξ₀ r) (hlam_nn r)
  linarith

/-- Optimal-value equivalence between `monoSimpOptVal` (Model (4)) and
`monoAdaptOptVal` (Model (8)) when `c ⬝ᵥ ·` is bounded below on `X`, `Matrix.matrixPolyhedron T d`
is nonempty, and `D.IsExactFor Y`. -/
theorem monoSimpOptVal_eq_monoAdaptOptVal {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hX_bdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' X))
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hExact : D.IsExactFor Y) :
    monoSimpOptVal c X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃ =
      monoAdaptOptVal c d X T D U₁ U₂ U₃ := by
  rw [monoSimpOptVal_def, monoAdaptOptVal_def]
  have hrel := monoSimpObjSet_eq_ici_monoAdaptObjSet (X := X) (U₁ := U₁) (U₂ := U₂) (U₃ := U₃)
    c d hΞ_ne hExact
  set S_simp := monoSimpObjSet c X (Matrix.matrixPolyhedron T d) Y U₁ U₂ U₃
  set S_adapt := monoAdaptObjSet c d X T D U₁ U₂ U₃
  have hsub : S_adapt ⊆ S_simp := fun w hw ↦ by rw [hrel]; exact ⟨w, hw, le_rfl⟩
  have hdom : ∀ val ∈ S_simp, ∃ w ∈ S_adapt, w ≤ val := fun val hval ↦ by rwa [hrel] at hval
  have hbdd_a : BddBelow S_adapt :=
    bddBelow_monoAdaptObjSet_of_bddBelow c d D U₁ U₂ U₃ hX_bdd hΞ_ne
  have hbdd_s : BddBelow S_simp := by
    rcases hbdd_a with ⟨B, hB⟩
    exact ⟨B, fun val hval ↦ let ⟨w, hw, hwval⟩ := hdom val hval; (hB hw).trans hwval⟩
  by_cases hne_a : S_adapt.Nonempty
  · refine le_antisymm (csInf_le_csInf hbdd_s hne_a hsub)
      (le_csInf (hne_a.mono hsub) fun val hval ↦ ?_)
    rcases hdom val hval with ⟨w, hw, hwval⟩
    exact (csInf_le hbdd_a hw).trans hwval
  · have hne_s : ¬ S_simp.Nonempty := fun ⟨val, hval⟩ ↦
      let ⟨w, hw, _⟩ := hdom val hval; hne_a ⟨w, hw⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne_s, Set.not_nonempty_iff_eq_empty.mp hne_a]

/-- Optimal-value equivalence between `mono1OptVal` (Model (3)) and `monoAdaptOptVal`
(Model (8)) for mixed-integer first-stage sets `X` whose coordinates linked by
`U₁ ∪ U₂ ∪ U₃` are binary, `c ⬝ᵥ ·` bounded below on `X`, nonempty `Matrix.matrixPolyhedron T d`,
and `D.IsExactFor Y`. -/
theorem mono1OptVal_eq_monoAdaptOptVal_of_linked_binary {m s : Type*} {n : ℕ}
    [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)}
    {T : Matrix s (Fin n) ℝ} {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)}
    (hX_bdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' X))
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hExact : D.IsExactFor Y)
    (hX_link : ∀ x ∈ X, ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2)) :
    mono1OptVal c X (Matrix.matrixPolyhedron T d) Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoAdaptOptVal c d X T D U₁ U₂ U₃ := by
  have hY : Y ⊆ {y | IsBinaryVec y} :=
    fun _ hy ↦ D.isBinaryVec_of_mem_solutionSet (hExact.symm ▸ hy)
  rw [mono1OptVal_eq_monoSimpOptVal_of_linked_binary c hΞ_ne (Matrix.convex_matrixPolyhedron T d)
    hY hX_link, monoSimpOptVal_eq_monoAdaptOptVal c d hX_bdd hΞ_ne hExact]

/-- Complete constrained network flow reformulation (Proposition 3 / Model (8),
`main.tex` lines 373–387): when `X ⊆ {0, 1}^m`, `Matrix.matrixPolyhedron T d` is nonempty and
compact, `D.IsExactFor Y`, and some `x ∈ X` admits a feasible recourse vector in
`Y ∩ selectiveLinkingSet U₁ U₂ U₃ x`, `arboOptVal` equals `monoAdaptOptVal`. -/
theorem arboOptVal_eq_monoAdaptOptVal {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hX : X ⊆ {x | IsBinaryVec x}) (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d)) (hExact : D.IsExactFor Y)
    (hfeas : ∃ x ∈ X, (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty) :
    arboOptVal c X (Matrix.matrixPolyhedron T d) Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoAdaptOptVal c d X T D U₁ U₂ U₃ := by
  have hY : Y ⊆ {y | IsBinaryVec y} :=
    fun _ hy ↦ D.isBinaryVec_of_mem_solutionSet (hExact.symm ▸ hy)
  have hX_bdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' X) :=
    (((finite_setOf_isBinaryVec m).subset hX).image _).bddBelow
  rw [arboOptVal_eq_mono1OptVal c hX hY hΞ_ne hΞ_comp hfeas,
    mono1OptVal_eq_monoAdaptOptVal_of_linked_binary c d hX_bdd hΞ_ne hExact
      fun x hx p _ ↦ hX hx p.2]

end ConstrainedNetworkFlow

/-! ### 2. Knapsack BDD construction and reduction (Example 1) -/

section KnapsackConstruction

/-- Representation of a 0-1 knapsack constraint set `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`
as `binaryConstraintSet` with single row `-g` and right-hand side `-h`. -/
theorem knapsackSet_eq_binaryConstraintSet {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} =
      binaryConstraintSet (Matrix.of fun (_ : Unit) i ↦ -g i) (fun _ ↦ -h) := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_binaryConstraintSet_iff, Pi.le_def, Unique.forall_iff,
    Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]

/-- Top-down compilation `(knapsackRecursiveFormulation g h).toExactBDD` is exact for the 0-1
knapsack set `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}` whenever `0 ≤ g` and
`1 ≤ n ∨ 0 ≤ h` (Example 1). -/
theorem isExactFor_toExactBDD_knapsack {n : ℕ} {g : Fin n → ℝ} (hg : 0 ≤ g) {h : ℝ}
    (hn : 1 ≤ n ∨ 0 ≤ h) :
    (knapsackRecursiveFormulation g h).toExactBDD.IsExactFor
      {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [DecisionDiagram.isExactFor_iff, RecursiveFormulation.solutionSet_toExactBDD,
    solutionSet_knapsackRecursiveFormulation hg hn]

/-- Bottom-up reduction `(knapsackRecursiveFormulation g h).toExactBDD.reduce` remains exact for the
0-1 knapsack set `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}` whenever `0 ≤ g` and
`1 ≤ n ∨ 0 ≤ h` (Example 1, `main.tex` lines 343–352). -/
theorem isExactFor_reduce_toExactBDD_knapsack {n : ℕ} {g : Fin n → ℝ} (hg : 0 ≤ g) {h : ℝ}
    (hn : 1 ≤ n ∨ 0 ≤ h) :
    (knapsackRecursiveFormulation g h).toExactBDD.reduce.IsExactFor
      {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [DecisionDiagram.isExactFor_iff, RecursiveFormulation.solutionSet_reduce_toExactBDD,
    solutionSet_knapsackRecursiveFormulation hg hn]

/-- Bottom-up reduced exact BDD for `binaryConstraintSet (Matrix.of fun (_ : Unit) i ↦ -g i)
(fun _ ↦ -h)`. -/
theorem isExactFor_reduce_toExactBDD_knapsack_binaryConstraintSet {n : ℕ} {g : Fin n → ℝ}
    (hg : 0 ≤ g) {h : ℝ} (hn : 1 ≤ n ∨ 0 ≤ h) :
    (knapsackRecursiveFormulation g h).toExactBDD.reduce.IsExactFor
      (binaryConstraintSet (Matrix.of fun (_ : Unit) i ↦ -g i) (fun _ ↦ -h)) := by
  rw [← knapsackSet_eq_binaryConstraintSet]; exact isExactFor_reduce_toExactBDD_knapsack hg hn

/-- Knapsack recursive formulation with final-stage transitions merged to constant state `h`
(`T_n(S, y_n) = h`, Example 1, `main.tex` line 344). -/
noncomputable def knapsackTerminalMergedFormulation {n : ℕ} (g : Fin (n + 1) → ℝ) (h : ℝ) :
    RecursiveFormulation (n + 1) ℝ where
  initState := 0
  feasibleActions i s := (knapsackRecursiveFormulation g h).feasibleActions i s
  transition i s b := if i = Fin.last n then h else s + g i * (if b then 1 else 0)

/-- Replacing the final-stage state transition `T_n(S, y_n) = S + g_n y_n` with constant `h`
leaves all feasible actions and the encoded knapsack solution set unchanged
(Example 1, `main.tex` line 344). -/
theorem solutionSet_knapsackTerminalMergedFormulation {n : ℕ} (g : Fin (n + 1) → ℝ) (h : ℝ) :
    (knapsackTerminalMergedFormulation g h).solutionSet =
      (knapsackRecursiveFormulation g h).solutionSet := by
  let R₁ := knapsackTerminalMergedFormulation g h
  let R₀ := knapsackRecursiveFormulation g h
  have hstate : ∀ (b : Fin (n + 1) → Bool) (i : Fin (n + 1)),
      R₁.stateAt b i.castSucc = R₀.stateAt b i.castSucc := by
    intro b i
    induction i using Fin.induction with
    | zero =>
      have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [h0, R₁.stateAt_zero, R₀.stateAt_zero, initState_knapsackRecursiveFormulation]; rfl
    | succ j ih =>
      have hj_ne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt j.castSucc_lt_last
      calc
        R₁.stateAt b j.succ.castSucc = R₁.stateAt b j.castSucc.succ := rfl
        _ = R₁.transition j.castSucc (R₁.stateAt b j.castSucc.castSucc) (b j.castSucc) :=
          R₁.stateAt_succ b j.castSucc
        _ = R₀.transition j.castSucc (R₀.stateAt b j.castSucc.castSucc) (b j.castSucc) := by
          rw [ih]
          simp only [R₁, R₀, knapsackTerminalMergedFormulation,
            transition_knapsackRecursiveFormulation, ite_eq_right hj_ne]
        _ = R₀.stateAt b j.succ.castSucc := (R₀.stateAt_succ b j.castSucc).symm
  ext y
  simp only [RecursiveFormulation.mem_solutionSet_iff,
    RecursiveFormulation.isFeasibleBits_iff_forall]
  refine exists_congr fun b ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [hstate b i]; rfl

end KnapsackConstruction

/-! ### 3. Figure 1 reduced BDD and adaptive robust knapsack (Figure 1) -/

section Figure1AndExample2

/-- Item weight vector `![1, 1, 2, 2, 3]` of Figure 1 (`main.tex` lines 327, 400). -/
def ex2Weights : Fin 5 → ℝ := ![1, 1, 2, 2, 3]
lemma ex2Weights_def : ex2Weights = ![1, 1, 2, 2, 3] := (rfl)

/-- Knapsack capacity `4` in Figure 1 (`main.tex` lines 327, 400). -/
def ex2Capacity : ℝ := 4
lemma ex2Capacity_def : ex2Capacity = 4 := (rfl)

/-- Five-variable binary knapsack set `{y ∈ {0, 1}^5 | y₁ + y₂ + 2y₃ + 2y₄ + 3y₅ ≤ 4}`
(Model (9), `main.tex` lines 327, 400). -/
def ex2KnapsackSet : Set (Fin 5 → ℝ) :=
  {y | IsBinaryVec y ∧ ex2Weights ⬝ᵥ y ≤ ex2Capacity}
lemma ex2KnapsackSet_def :
    ex2KnapsackSet = {y | IsBinaryVec y ∧ ex2Weights ⬝ᵥ y ≤ ex2Capacity} := (rfl)
@[simp, grind =] lemma mem_ex2KnapsackSet_iff {y : Fin 5 → ℝ} :
    y ∈ ex2KnapsackSet ↔ IsBinaryVec y ∧ ex2Weights ⬝ᵥ y ≤ ex2Capacity := Iff.rfl

/-- Layer cardinalities `(1, 2, 3, 3, 2, 1)` of Figure 1 (`BDD_ex.tex` lines 6–17). -/
abbrev fig1LayerSize (k : Fin 6) : ℕ :=
  (match k.1 with | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 0) + 1

/-- Stage arc counts `(2, 4, 6, 5, 3)` of Figure 1 (`BDD_ex.tex` lines 29–51). -/
abbrev fig1StageArcCount (i : Fin 5) : ℕ :=
  (match i.1 with | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 4 | _ => 2) + 1

/-- Explicit 6-layer, 12-node, 20-arc reduced binary decision diagram from Figure 1
(Figure 1, `BDD_ex.tex` lines 6–51), with nodes and outgoing arcs ordered left-to-right
in each layer. -/
@[expose] def fig1KnapsackBDD : DecisionDiagram.{0} 5 where
  Layer k := Fin (fig1LayerSize k)
  fintypeLayer _ := inferInstance
  decidableEqLayer _ := inferInstance
  layerWitness _ := 0
  uniqueRoot := inferInstanceAs (Unique (Fin 1))
  uniqueTerminal := inferInstanceAs (Unique (Fin 1))
  ArcAt i := Fin (fig1StageArcCount i)
  fintypeArcAt _ := inferInstance
  decidableEqArcAt _ := inferInstance
  src {i} e :=
    match i.1, e.1 with
    | 1, 2 => 1 | 1, 3 => 1
    | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 2
    | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 2
    | 4, 2 => 1
    | _, _ => 0
  dst {i} e :=
    match i.1, e.1 with
    | 0, 1 => 1
    | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 2
    | 2, 1 => 1 | 2, 3 => 2 | 2, 4 => 1 | 2, 5 => 2
    | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1
    | _, _ => 0
  arcLabel {i} e :=
    match i.1, e.1 with
    | 0, 1 => true
    | 1, 1 => true | 1, 3 => true
    | 2, 1 => true | 2, 3 => true | 2, 5 => true
    | 3, 1 => true | 3, 3 => true
    | 4, 1 => true
    | _, _ => false

/-- `fig1KnapsackBDD` has `1 + 2 + 3 + 3 + 2 + 1 = 12` total nodes (`BDD_ex.tex` lines 6–17). -/
theorem card_node_fig1KnapsackBDD : Fintype.card fig1KnapsackBDD.Node = 12 := by decide

/-- `fig1KnapsackBDD` has `2 + 4 + 6 + 5 + 3 = 20` total arcs (`BDD_ex.tex` lines 29–51). -/
theorem card_arc_fig1KnapsackBDD : Fintype.card fig1KnapsackBDD.Arc = 20 := by decide

/-- Canonical 1-based global arc index (`1, ..., 20`) of `a : fig1KnapsackBDD.Arc` when labeled
left-to-right across layers `1` through `5` (`main.tex` line 440). -/
def fig1ArcGlobalIndex (a : fig1KnapsackBDD.Arc) : ℕ :=
  (∑ j : Fin 5 with j < a.1, fig1StageArcCount j) + a.2.1 + 1

lemma fig1ArcGlobalIndex_def (a : fig1KnapsackBDD.Arc) :
    fig1ArcGlobalIndex a = (∑ j : Fin 5 with j < a.1, fig1StageArcCount j) + a.2.1 + 1 := (rfl)

/-- `fig1ArcGlobalIndex` maps the 20 arcs of `fig1KnapsackBDD` bijectively onto `1..20`. -/
theorem image_univ_fig1ArcGlobalIndex :
    (Finset.univ : Finset fig1KnapsackBDD.Arc).image fig1ArcGlobalIndex = Finset.Icc 1 20 := by
  decide

/-- Under the 1-based left-to-right global arc numbering, the solid (`arcLabel = true`) arcs of
`fig1KnapsackBDD` have exact global index set `{2, 4, 6, 8, 10, 12, 14, 16, 19}`
(Example 2, `main.tex` lines 431–440). -/
theorem oneArcGlobalIndices_fig1KnapsackBDD :
    (Finset.univ.filter (fun a : fig1KnapsackBDD.Arc ↦ fig1KnapsackBDD.arcLabel a.2 = true)).image
        fig1ArcGlobalIndex = ({2, 4, 6, 8, 10, 12, 14, 16, 19} : Finset ℕ) := by
  decide

/-- Stagewise 1-based global indices of the one-arcs in `fig1KnapsackBDD`, matching `y₁ = z₂`,
`y₂ = z₄ + z₆`, `y₃ = z₈ + z₁₀ + z₁₂`, `y₄ = z₁₄ + z₁₆`, and `y₅ = z₁₉` (`main.tex` lines
432–436). -/
theorem stageOneArcGlobalIndices_fig1KnapsackBDD :
    (fig1KnapsackBDD.oneArcs 0).image (fun e ↦ fig1ArcGlobalIndex ⟨0, e⟩) = {2} ∧
      (fig1KnapsackBDD.oneArcs 1).image (fun e ↦ fig1ArcGlobalIndex ⟨1, e⟩) = {4, 6} ∧
      (fig1KnapsackBDD.oneArcs 2).image (fun e ↦ fig1ArcGlobalIndex ⟨2, e⟩) = {8, 10, 12} ∧
      (fig1KnapsackBDD.oneArcs 3).image (fun e ↦ fig1ArcGlobalIndex ⟨3, e⟩) = {14, 16} ∧
      (fig1KnapsackBDD.oneArcs 4).image (fun e ↦ fig1ArcGlobalIndex ⟨4, e⟩) = {19} := by
  decide

/-- Every stage `i : Fin 5` of `fig1KnapsackBDD` has injective outgoing signatures
`fig1KnapsackBDD.outgoingSig i`, confirming reducedness (`main.tex` line 351). -/
theorem outgoingSig_injective_fig1KnapsackBDD (i : Fin 5) :
    Function.Injective (fig1KnapsackBDD.outgoingSig i) := by
  revert i; decide

private def ex2NatWeight (b : Fin 5 → Bool) : ℕ :=
  (if b 0 then 1 else 0) + (if b 1 then 1 else 0) + 2 * (if b 2 then 1 else 0) +
    2 * (if b 3 then 1 else 0) + 3 * (if b 4 then 1 else 0)

private def fig1StepArc (i : Fin 5) (u : Fin (fig1LayerSize i.castSucc)) (b : Bool) :
    Option (Fin (fig1StageArcCount i)) :=
  match i.1, u.1, b with
  | 0, _, false => some 0 | 0, _, true => some 1
  | 1, 0, false => some 0 | 1, 0, true => some 1
  | 1, _, false => some 2 | 1, _, true => some 3
  | 2, 0, false => some 0 | 2, 0, true => some 1
  | 2, 1, false => some 2 | 2, 1, true => some 3
  | 2, _, false => some 4 | 2, _, true => some 5
  | 3, 0, false => some 0 | 3, 0, true => some 1
  | 3, 1, false => some 2 | 3, 1, true => some 3
  | 3, _, false => some 4 | 3, _, true => none
  | _, 0, false => some 0 | _, 0, true => some 1
  | _, _, false => some 2 | _, _, true => none

private lemma fig1StepArc_eq_some_iff :
    ∀ (i : Fin 5) (u : Fin (fig1LayerSize i.castSucc)) (b : Bool)
      (e : Fin (fig1StageArcCount i)),
      fig1StepArc i u b = some e ↔
        fig1KnapsackBDD.src e = u ∧ fig1KnapsackBDD.arcLabel e = b := by
  intro i u b e
  fin_cases i <;> fin_cases u <;> cases b <;> fin_cases e <;>
    dsimp [fig1StepArc, fig1KnapsackBDD] <;> decide

private def fig1AcceptsBits (b : Fin 5 → Bool) : Bool :=
  match fig1StepArc 0 fig1KnapsackBDD.root (b 0) with
  | none => false
  | some e0 =>
    match fig1StepArc 1 (fig1KnapsackBDD.dst e0) (b 1) with
    | none => false
    | some e1 =>
      match fig1StepArc 2 (fig1KnapsackBDD.dst e1) (b 2) with
      | none => false
      | some e2 =>
        match fig1StepArc 3 (fig1KnapsackBDD.dst e2) (b 3) with
        | none => false
        | some e3 => (fig1StepArc 4 (fig1KnapsackBDD.dst e3) (b 4)).isSome

private lemma fig1AcceptsBits_eq_decide (b : Fin 5 → Bool) :
    fig1AcceptsBits b = decide (ex2NatWeight b ≤ 4) := by
  revert b; decide

private lemma ex2Weights_dotProduct_bitsToRealVec (b : Fin 5 → Bool) :
    ex2Weights ⬝ᵥ bitsToRealVec b = (ex2NatWeight b : ℝ) := by
  simp only [dotProduct, Fin.sum_univ_five, ex2Weights, ex2NatWeight, bitsToRealVec_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> norm_num

/-- `fig1KnapsackBDD` is an exact decision diagram representation of
`ex2KnapsackSet = {y ∈ {0, 1}^5 | y₁ + y₂ + 2y₃ + 2y₄ + 3y₅ ≤ 4}`
(Figure 1, `main.tex` line 327). -/
theorem isExactFor_fig1KnapsackBDD : fig1KnapsackBDD.IsExactFor ex2KnapsackSet := by
  rw [DecisionDiagram.isExactFor_iff]; ext y
  simp only [DecisionDiagram.mem_solutionSet_iff, mem_ex2KnapsackSet_iff]
  constructor
  · rintro ⟨p, rfl⟩
    let b : Fin 5 → Bool := fun i ↦ fig1KnapsackBDD.arcLabel (p.arc i)
    have h0 : fig1StepArc 0 fig1KnapsackBDD.root (b 0) = some (p.arc 0) :=
      (fig1StepArc_eq_some_iff 0 _ _ _).mpr ⟨(p.src_arc 0).trans (fig1KnapsackBDD.eq_root _), rfl⟩
    have h1 : fig1StepArc 1 (fig1KnapsackBDD.dst (p.arc 0)) (b 1) = some (p.arc 1) :=
      (fig1StepArc_eq_some_iff 1 _ _ _).mpr ⟨(p.src_arc 1).trans (p.dst_arc 0).symm, rfl⟩
    have h2 : fig1StepArc 2 (fig1KnapsackBDD.dst (p.arc 1)) (b 2) = some (p.arc 2) :=
      (fig1StepArc_eq_some_iff 2 _ _ _).mpr ⟨(p.src_arc 2).trans (p.dst_arc 1).symm, rfl⟩
    have h3 : fig1StepArc 3 (fig1KnapsackBDD.dst (p.arc 2)) (b 3) = some (p.arc 3) :=
      (fig1StepArc_eq_some_iff 3 _ _ _).mpr ⟨(p.src_arc 3).trans (p.dst_arc 2).symm, rfl⟩
    have h4 : fig1StepArc 4 (fig1KnapsackBDD.dst (p.arc 3)) (b 4) = some (p.arc 4) :=
      (fig1StepArc_eq_some_iff 4 _ _ _).mpr ⟨(p.src_arc 4).trans (p.dst_arc 3).symm, rfl⟩
    have hacc : fig1AcceptsBits b = true := by
      rw [fig1AcceptsBits, h0]; dsimp only
      rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; rfl
    have hle_nat : ex2NatWeight b ≤ 4 :=
      of_decide_eq_true ((fig1AcceptsBits_eq_decide b).symm.trans hacc)
    refine ⟨fig1KnapsackBDD.isBinaryVec_toBinaryVec p, ?_⟩
    change ex2Weights ⬝ᵥ bitsToRealVec b ≤ ex2Capacity
    rw [ex2Weights_dotProduct_bitsToRealVec, ex2Capacity_def]; exact_mod_cast hle_nat
  · rintro ⟨hy_bin, hy_cap⟩
    obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec hy_bin
    rw [ex2Weights_dotProduct_bitsToRealVec, ex2Capacity_def] at hy_cap
    have hle_nat : ex2NatWeight b ≤ 4 := by exact_mod_cast hy_cap
    have hacc : fig1AcceptsBits b = true :=
      (fig1AcceptsBits_eq_decide b).trans (decide_eq_true hle_nat)
    dsimp only [fig1AcceptsBits] at hacc
    cases h0 : fig1StepArc 0 fig1KnapsackBDD.root (b 0) with
    | none => rw [h0] at hacc; cases hacc
    | some e0 =>
      rw [h0] at hacc; dsimp only at hacc
      cases h1 : fig1StepArc 1 (fig1KnapsackBDD.dst e0) (b 1) with
      | none => rw [h1] at hacc; cases hacc
      | some e1 =>
        rw [h1] at hacc; dsimp only at hacc
        cases h2 : fig1StepArc 2 (fig1KnapsackBDD.dst e1) (b 2) with
        | none => rw [h2] at hacc; cases hacc
        | some e2 =>
          rw [h2] at hacc; dsimp only at hacc
          cases h3 : fig1StepArc 3 (fig1KnapsackBDD.dst e2) (b 3) with
          | none => rw [h3] at hacc; cases hacc
          | some e3 =>
            rw [h3] at hacc; dsimp only at hacc
            cases h4 : fig1StepArc 4 (fig1KnapsackBDD.dst e3) (b 4) with
            | none => rw [h4] at hacc; cases hacc
            | some e4 =>
              obtain ⟨hs0, hl0⟩ := (fig1StepArc_eq_some_iff 0 _ _ _).mp h0
              obtain ⟨hs1, hl1⟩ := (fig1StepArc_eq_some_iff 1 _ _ _).mp h1
              obtain ⟨hs2, hl2⟩ := (fig1StepArc_eq_some_iff 2 _ _ _).mp h2
              obtain ⟨hs3, hl3⟩ := (fig1StepArc_eq_some_iff 3 _ _ _).mp h3
              obtain ⟨hs4, hl4⟩ := (fig1StepArc_eq_some_iff 4 _ _ _).mp h4
              let p : fig1KnapsackBDD.Path :=
                { node := fun k ↦ match k with
                    | 0 => fig1KnapsackBDD.root
                    | 1 => fig1KnapsackBDD.dst e0
                    | 2 => fig1KnapsackBDD.dst e1
                    | 3 => fig1KnapsackBDD.dst e2
                    | 4 => fig1KnapsackBDD.dst e3
                    | 5 => fig1KnapsackBDD.terminal
                  arc := fun i ↦ match i with
                    | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4
                  src_arc := fun i ↦ by fin_cases i; exacts [hs0, hs1, hs2, hs3, hs4]
                  dst_arc := fun i ↦ by
                    fin_cases i
                    exacts [rfl, rfl, rfl, rfl, fig1KnapsackBDD.eq_terminal _] }
              refine ⟨p, ?_⟩; ext i
              fin_cases i <;> simp [DecisionDiagram.Path.toBinaryVec_apply, bitsToRealVec_apply,
                p, hl0, hl1, hl2, hl3, hl4]

/-- Lower-bounded `ℓ₁`-deviation uncertainty set
`{ξ : Fin 5 → ℝ | ξ₀ ≤ ξ ∧ ∑ i : Fin 5, |ξ i - ξ₀ i| ≤ δ}` (Example 2,
`main.tex` line 404). -/
def ex2UncertaintySet (ξ₀ : Fin 5 → ℝ) (δ : ℝ) : Set (Fin 5 → ℝ) :=
  {ξ | ξ₀ ≤ ξ ∧ ∑ i : Fin 5, |ξ i - ξ₀ i| ≤ δ}
lemma ex2UncertaintySet_def (ξ₀ : Fin 5 → ℝ) (δ : ℝ) :
    ex2UncertaintySet ξ₀ δ = {ξ | ξ₀ ≤ ξ ∧ ∑ i : Fin 5, |ξ i - ξ₀ i| ≤ δ} := (rfl)
@[simp, grind =] lemma mem_ex2UncertaintySet_iff {ξ₀ : Fin 5 → ℝ} {δ : ℝ} {ξ : Fin 5 → ℝ} :
    ξ ∈ ex2UncertaintySet ξ₀ δ ↔ ξ₀ ≤ ξ ∧ ∑ i : Fin 5, |ξ i - ξ₀ i| ≤ δ := Iff.rfl

/-- Six-by-five polyhedral constraint matrix `T` with top block `-I₅` and bottom row
`(1, 1, 1, 1, 1)` (Example 2, `main.tex` lines 407–414). -/
def ex2UncertaintyMatrix : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of (Fin.lastCases (fun _ : Fin 5 ↦ (1 : ℝ)) (fun i j : Fin 5 ↦ if i = j then -1 else 0))
lemma ex2UncertaintyMatrix_def :
    ex2UncertaintyMatrix =
      Matrix.of (Fin.lastCases (fun _ : Fin 5 ↦ (1 : ℝ))
        (fun i j : Fin 5 ↦ if i = j then -1 else 0)) := (rfl)

@[simp, grind =] lemma ex2UncertaintyMatrix_castSucc (i j : Fin 5) :
    ex2UncertaintyMatrix i.castSucc j = if i = j then -1 else 0 := by
  rw [ex2UncertaintyMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =] lemma ex2UncertaintyMatrix_last (j : Fin 5) :
    ex2UncertaintyMatrix (Fin.last 5) j = 1 := by
  rw [ex2UncertaintyMatrix_def, Matrix.of_apply, Fin.lastCases_last]

/-- Six-entry polyhedral right-hand side `d = (-ξ₀₁, ..., -ξ₀₅, ξ₀ᵀ 1 + δ)`
(Example 2, `main.tex` lines 423–430). -/
def ex2UncertaintyRhs (ξ₀ : Fin 5 → ℝ) (δ : ℝ) : Fin 6 → ℝ :=
  Fin.lastCases (ξ₀ ⬝ᵥ 1 + δ) (fun i : Fin 5 ↦ -ξ₀ i)
lemma ex2UncertaintyRhs_def (ξ₀ : Fin 5 → ℝ) (δ : ℝ) :
    ex2UncertaintyRhs ξ₀ δ = Fin.lastCases (ξ₀ ⬝ᵥ 1 + δ) (fun i : Fin 5 ↦ -ξ₀ i) := (rfl)

@[simp, grind =] lemma ex2UncertaintyRhs_castSucc (ξ₀ : Fin 5 → ℝ) (δ : ℝ) (i : Fin 5) :
    ex2UncertaintyRhs ξ₀ δ i.castSucc = -ξ₀ i := by
  rw [ex2UncertaintyRhs_def]; exact Fin.lastCases_castSucc i

@[simp, grind =] lemma ex2UncertaintyRhs_last (ξ₀ : Fin 5 → ℝ) (δ : ℝ) :
    ex2UncertaintyRhs ξ₀ δ (Fin.last 5) = ξ₀ ⬝ᵥ 1 + δ := by
  rw [ex2UncertaintyRhs_def]; exact Fin.lastCases_last

/-- Polyhedral identity `ex2UncertaintySet ξ₀ δ = Matrix.matrixPolyhedron ex2UncertaintyMatrix
(ex2UncertaintyRhs ξ₀ δ)` (Example 2, `main.tex` lines 404–430). -/
theorem ex2UncertaintySet_eq_matrixPolyhedron (ξ₀ : Fin 5 → ℝ) (δ : ℝ) :
    ex2UncertaintySet ξ₀ δ =
      Matrix.matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs ξ₀ δ) := by
  ext ξ; rw [mem_ex2UncertaintySet_iff, Matrix.mem_matrixPolyhedron_iff]
  change (ξ₀ ≤ ξ ∧ ∑ i : Fin 5, |ξ i - ξ₀ i| ≤ δ) ↔
    ∀ r : Fin 6, (ex2UncertaintyMatrix *ᵥ ξ) r ≤ ex2UncertaintyRhs ξ₀ δ r
  rw [Fin.forall_fin_succ']
  have hcast : (∀ i : Fin 5,
      (ex2UncertaintyMatrix *ᵥ ξ) i.castSucc ≤ ex2UncertaintyRhs ξ₀ δ i.castSucc) ↔ ξ₀ ≤ ξ := by
    rw [Pi.le_def]; refine forall_congr' fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, ex2UncertaintyMatrix_castSucc,
      ex2UncertaintyRhs_castSucc, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, neg_le_neg_iff]
  rw [hcast]; refine and_congr_right fun hge ↦ ?_
  have habs : ∑ i : Fin 5, |ξ i - ξ₀ i| = (∑ i : Fin 5, ξ i) - ∑ i : Fin 5, ξ₀ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hge i))
  simp only [habs, Matrix.mulVec, dotProduct, ex2UncertaintyMatrix_last, ex2UncertaintyRhs_last,
    Pi.one_apply, one_mul, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Whenever `0 ≤ δ`, the nominal realization `ξ₀` belongs to `ex2UncertaintySet ξ₀ δ`. -/
theorem ex2UncertaintySet_nonempty (ξ₀ : Fin 5 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (ex2UncertaintySet ξ₀ δ).Nonempty := ⟨ξ₀, le_rfl, by simp [hδ]⟩

/-- For every `ξ₀ : Fin 5 → ℝ` and `δ : ℝ`, `ex2UncertaintySet ξ₀ δ` is compact. -/
theorem isCompact_ex2UncertaintySet (ξ₀ : Fin 5 → ℝ) (δ : ℝ) :
    IsCompact (ex2UncertaintySet ξ₀ δ) := by
  have hclosed : IsClosed (ex2UncertaintySet ξ₀ δ) := by
    rw [ex2UncertaintySet_eq_matrixPolyhedron]
    exact Matrix.isClosed_matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs ξ₀ δ)
  have hbox_comp : IsCompact (Set.pi Set.univ fun i : Fin 5 ↦
      Set.Icc (ξ₀ i) (ξ₀ i + max δ 0)) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox_comp.of_isClosed_subset hclosed fun ξ hξ i _ ↦ ?_
  rcases mem_ex2UncertaintySet_iff.mp hξ with ⟨hge, hsum⟩
  refine ⟨hge i, ?_⟩
  have hi_le : ξ i - ξ₀ i ≤ ∑ j : Fin 5, |ξ j - ξ₀ j| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ξ j - ξ₀ j)) (Finset.mem_univ i))
  linarith [le_max_left δ 0]

private lemma zero_mem_ex2KnapsackSet : (0 : Fin 5 → ℝ) ∈ ex2KnapsackSet :=
  mem_ex2KnapsackSet_iff.mpr ⟨fun _ ↦ isBinary_zero, by simp [ex2Capacity_def]⟩

private lemma mem_selectiveLinkingSet_diag_iff {n : Type*} {x y : n → ℝ} :
    y ∈ selectiveLinkingSet {(i, i) | i : n} ∅ ∅ x ↔ y ≤ x := by
  simp only [mem_selectiveLinkingSet_iff, Set.mem_ofPred_eq, Prod.forall, Prod.mk.injEq,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, Pi.le_def]
  exact ⟨fun h i ↦ h i i ⟨i, rfl, rfl⟩, by rintro h a b ⟨i, rfl, rfl⟩; exact h i⟩

/-- Exact network flow reformulation for the 5-item adaptive robust knapsack problem
(Example 2, Model (9), `main.tex` lines 393–441): for every `c`, `ξ₀`,
and `0 ≤ δ`, `arboOptVal` over `x ∈ {0, 1}^5`, `ex2UncertaintySet ξ₀ δ`, and `ex2KnapsackSet` with
`y ≤ x` coincides with `monoAdaptOptVal` on `fig1KnapsackBDD`. -/
theorem ex2_arboOptVal_eq_monoAdaptOptVal (c : Fin 5 → ℝ) (ξ₀ : Fin 5 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    arboOptVal c {x : Fin 5 → ℝ | IsBinaryVec x} (ex2UncertaintySet ξ₀ δ) ex2KnapsackSet
        (selectiveLinkingSet {(i, i) | i : Fin 5} ∅ ∅) =
      monoAdaptOptVal c (ex2UncertaintyRhs ξ₀ δ) {x : Fin 5 → ℝ | IsBinaryVec x}
        ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅ := by
  have hΞ_eq := ex2UncertaintySet_eq_matrixPolyhedron ξ₀ δ
  have hΞ_ne : (Matrix.matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs ξ₀ δ)).Nonempty :=
    hΞ_eq ▸ ex2UncertaintySet_nonempty ξ₀ hδ
  have hΞ_comp :
      IsCompact (Matrix.matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs ξ₀ δ)) :=
    hΞ_eq ▸ isCompact_ex2UncertaintySet ξ₀ δ
  have hfeas : ∃ x ∈ {x : Fin 5 → ℝ | IsBinaryVec x},
      (ex2KnapsackSet ∩ selectiveLinkingSet {(i, i) | i : Fin 5} ∅ ∅ x).Nonempty :=
    ⟨0, fun _ ↦ isBinary_zero, 0, zero_mem_ex2KnapsackSet,
      mem_selectiveLinkingSet_diag_iff.mpr le_rfl⟩
  rw [hΞ_eq]
  exact arboOptVal_eq_monoAdaptOptVal c (ex2UncertaintyRhs ξ₀ δ) (fun _ hx ↦ hx) hΞ_ne hΞ_comp
    isExactFor_fig1KnapsackBDD hfeas

end Figure1AndExample2

/-! ### 4. Necessity of dual nonnegativity `0 ≤ lam` (`README.md#formalization-notes` Item 2) -/

section UnrestrictedDualDisproof

/-- Literal constraint predicate of Proposition 3 / Model (8) (`main.tex` lines 378–384) when
the dual sign constraint `0 ≤ lam` is omitted. -/
def MonoAdaptUnrestrictedDualFeasible {m s : Type*} {n : ℕ} [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
    (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x

lemma monoAdaptUnrestrictedDualFeasible_def {m s : Type*} {n : ℕ} [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s (Fin n) ℝ) (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ) :
    MonoAdaptUnrestrictedDualFeasible X T D U₁ U₂ U₃ x y z lam =
      (x ∈ X ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
        (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)

@[simp, grind =] lemma monoAdaptUnrestrictedDualFeasible_iff {m s : Type*} {n : ℕ} [Fintype s]
    {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ} {D : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)} {x : m → ℝ} {y : Fin n → ℝ} {z : D.Arc → ℝ} {lam : s → ℝ} :
    MonoAdaptUnrestrictedDualFeasible X T D U₁ U₂ U₃ x y z lam ↔
      x ∈ X ∧ Tᵀ *ᵥ lam = y ∧ 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
        (∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩) ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl

/-- Objective value set `{c ⬝ᵥ x + d ⬝ᵥ lam | MonoAdaptUnrestrictedDualFeasible ...}` without the
dual nonnegativity restriction `0 ≤ lam`. -/
def monoAdaptUnrestrictedDualObjSet {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ)
    (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m)) : Set ℝ :=
  {val | ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
    MonoAdaptUnrestrictedDualFeasible X T D U₁ U₂ U₃ x y z lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = val}

lemma monoAdaptUnrestrictedDualObjSet_def {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ)
    (D : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m)) :
    monoAdaptUnrestrictedDualObjSet c d X T D U₁ U₂ U₃ =
      {val | ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptUnrestrictedDualFeasible X T D U₁ U₂ U₃ x y z lam ∧
          c ⬝ᵥ x + d ⬝ᵥ lam = val} := (rfl)

@[simp, grind =] lemma mem_monoAdaptUnrestrictedDualObjSet_iff {m s : Type*} {n : ℕ}
    [Fintype m] [Fintype s] {c : m → ℝ} {d : s → ℝ} {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {D : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)} {val : ℝ} :
    val ∈ monoAdaptUnrestrictedDualObjSet c d X T D U₁ U₂ U₃ ↔
      ∃ (x : m → ℝ) (y : Fin n → ℝ) (z : D.Arc → ℝ) (lam : s → ℝ),
        MonoAdaptUnrestrictedDualFeasible X T D U₁ U₂ U₃ x y z lam ∧
          c ⬝ᵥ x + d ⬝ᵥ lam = val := Iff.rfl

/-- For every `c`, `ξ₀`, and `δ > 0` in Example 2, omitting `0 ≤ lam` renders
`monoAdaptUnrestrictedDualObjSet` unbounded below along the nullspace ray `lam = (-t, ..., -t)` of
`ex2UncertaintyMatrixᵀ`. -/
theorem not_bddBelow_monoAdaptUnrestrictedDualObjSet_ex2 (c : Fin 5 → ℝ) (ξ₀ : Fin 5 → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ BddBelow (monoAdaptUnrestrictedDualObjSet c (ex2UncertaintyRhs ξ₀ δ)
      {x : Fin 5 → ℝ | IsBinaryVec x} ex2UncertaintyMatrix fig1KnapsackBDD
      {(i, i) | i : Fin 5} ∅ ∅) := by
  have h0_sol : (0 : Fin 5 → ℝ) ∈ fig1KnapsackBDD.solutionSet :=
    isExactFor_fig1KnapsackBDD.symm ▸ zero_mem_ex2KnapsackSet
  rcases h0_sol with ⟨p₀, hp₀⟩
  have hp₀_nf := DecisionDiagram.toBinaryVec_unitFlow_mem_networkFlowSet p₀
  rw [hp₀, DecisionDiagram.mem_networkFlowSet_iff] at hp₀_nf
  rcases hp₀_nf with ⟨hz_nn, hz_flow, hy_z⟩
  rintro ⟨B, hB⟩
  let t : ℝ := (|B| + 1) / δ
  let lam : Fin 6 → ℝ := fun _ ↦ -t
  have hker : ex2UncertaintyMatrixᵀ *ᵥ lam = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc,
      ex2UncertaintyMatrix_castSucc, ex2UncertaintyMatrix_last, lam, ite_mul, neg_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    ring
  have hobj : c ⬝ᵥ (0 : Fin 5 → ℝ) + ex2UncertaintyRhs ξ₀ δ ⬝ᵥ lam = -(|B| + 1) := by
    have hdot : ex2UncertaintyRhs ξ₀ δ ⬝ᵥ lam = -δ * t := by
      simp only [dotProduct, Fin.sum_univ_castSucc, ex2UncertaintyRhs_castSucc,
        ex2UncertaintyRhs_last, Pi.one_apply, mul_one, lam]
      ring
    rw [dotProduct_zero, zero_add, hdot]; dsimp [t]; field_simp [hδ.ne']
  have hfeas : MonoAdaptUnrestrictedDualFeasible {x : Fin 5 → ℝ | IsBinaryVec x}
      ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅ 0 0 p₀.unitFlow lam :=
    monoAdaptUnrestrictedDualFeasible_iff.mpr
      ⟨fun _ ↦ isBinary_zero, hker, hz_nn, hz_flow, hy_z,
        mem_selectiveLinkingSet_diag_iff.mpr le_rfl⟩
  have hle : B ≤ -(|B| + 1) := hB ⟨0, 0, p₀.unitFlow, lam, hfeas, hobj⟩
  linarith [neg_abs_le B]

/-- Counterexample and repair verification on Example 2 at `ξ₀ = 0` for any `δ > 0`:
without `0 ≤ lam`, `{c ⬝ᵥ x + d ⬝ᵥ lam | ∃ y z, ...}` is not bounded below, whereas with `0 ≤ lam`
(`MonoAdaptFeasible`) the objective set is nonempty and bounded below and `monoAdaptOptVal` equals
`arboOptVal`. -/
theorem unbounded_monoAdapt_without_dual_nonneg (c : Fin 5 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ BddBelow {val : ℝ | ∃ (x : Fin 5 → ℝ) (lam : Fin 6 → ℝ),
        (∃ (y : Fin 5 → ℝ) (z : fig1KnapsackBDD.Arc → ℝ),
          MonoAdaptUnrestrictedDualFeasible {x : Fin 5 → ℝ | IsBinaryVec x}
            ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅ x y z lam) ∧
          c ⬝ᵥ x + ex2UncertaintyRhs 0 δ ⬝ᵥ lam = val} ∧
      (monoAdaptObjSet c (ex2UncertaintyRhs 0 δ) {x : Fin 5 → ℝ | IsBinaryVec x}
        ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅).Nonempty ∧
      BddBelow (monoAdaptObjSet c (ex2UncertaintyRhs 0 δ) {x : Fin 5 → ℝ | IsBinaryVec x}
        ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅) ∧
      arboOptVal c {x : Fin 5 → ℝ | IsBinaryVec x} (ex2UncertaintySet 0 δ) ex2KnapsackSet
          (selectiveLinkingSet {(i, i) | i : Fin 5} ∅ ∅) =
        monoAdaptOptVal c (ex2UncertaintyRhs 0 δ) {x : Fin 5 → ℝ | IsBinaryVec x}
          ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅ := by
  have hset_eq :
      {val : ℝ | ∃ (x : Fin 5 → ℝ) (lam : Fin 6 → ℝ),
        (∃ (y : Fin 5 → ℝ) (z : fig1KnapsackBDD.Arc → ℝ),
          MonoAdaptUnrestrictedDualFeasible {x : Fin 5 → ℝ | IsBinaryVec x}
            ex2UncertaintyMatrix fig1KnapsackBDD {(i, i) | i : Fin 5} ∅ ∅ x y z lam) ∧
          c ⬝ᵥ x + ex2UncertaintyRhs 0 δ ⬝ᵥ lam = val} =
        monoAdaptUnrestrictedDualObjSet c (ex2UncertaintyRhs 0 δ)
          {x : Fin 5 → ℝ | IsBinaryVec x} ex2UncertaintyMatrix fig1KnapsackBDD
          {(i, i) | i : Fin 5} ∅ ∅ := by
    ext val; simp only [Set.mem_ofPred_eq, mem_monoAdaptUnrestrictedDualObjSet_iff]
    exact ⟨fun ⟨x, lam, ⟨y, z, hf⟩, hv⟩ ↦ ⟨x, y, z, lam, hf, hv⟩,
      fun ⟨x, y, z, lam, hf, hv⟩ ↦ ⟨x, lam, ⟨y, z, hf⟩, hv⟩⟩
  have hΞ_eq := ex2UncertaintySet_eq_matrixPolyhedron 0 δ
  have hΞ_ne : (Matrix.matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs 0 δ)).Nonempty :=
    hΞ_eq ▸ ex2UncertaintySet_nonempty 0 hδ.le
  have hΞ_comp :
      IsCompact (Matrix.matrixPolyhedron ex2UncertaintyMatrix (ex2UncertaintyRhs 0 δ)) :=
    hΞ_eq ▸ isCompact_ex2UncertaintySet 0 δ
  have hfeas : ∃ x ∈ {x : Fin 5 → ℝ | IsBinaryVec x},
      (ex2KnapsackSet ∩ selectiveLinkingSet {(i, i) | i : Fin 5} ∅ ∅ x).Nonempty :=
    ⟨0, fun _ ↦ isBinary_zero, 0, zero_mem_ex2KnapsackSet,
      mem_selectiveLinkingSet_diag_iff.mpr le_rfl⟩
  refine ⟨hset_eq ▸ not_bddBelow_monoAdaptUnrestrictedDualObjSet_ex2 c 0 hδ,
    monoAdaptObjSet_nonempty c (ex2UncertaintyRhs 0 δ) hΞ_ne hΞ_comp isExactFor_fig1KnapsackBDD
      hfeas,
    bddBelow_monoAdaptObjSet_of_subset_isBinaryVec c (ex2UncertaintyRhs 0 δ) fig1KnapsackBDD
      {(i, i) | i : Fin 5} ∅ ∅ (fun _ hx ↦ hx) hΞ_ne,
    ex2_arboOptVal_eq_monoAdaptOptVal c 0 hδ.le⟩

end UnrestrictedDualDisproof

end Papers.arxiv_2403_19471
