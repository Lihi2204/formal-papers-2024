module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17938.BoundaryPolytope
public import Papers.arxiv_2410_17938.CopGsm

/-!
# The Polytope Division Method, Shape Decomposition, and Linear Sample Scaling

This module formalizes the Polytope Division Method (PDM), proving its structural invariants
(proper polytope divisions, interior-disjointness of past configurations, fresh barycenters, exact
configuration cardinalities, and injectivity of active cell barycenters), the main decomposition
theorem into simplices and $P$-boundary polytopes, the low- vs high-dimensional shape dichotomy
($d \le 2$ vs $d = 3$), the uniform $2d$ facet bound, linear sample-count scaling in dimension $d$,
and a concrete `[Nontrivial]` `IsGsmObjective` witness demonstrating step-error non-monotonicity
(oscillation) under adaptive PDM refinement.

## Main declarations

- **PDM cell selection, division refinement, trajectories, and termination runs**:
  `Optimization.IsPdmCellChoice`, `Optimization.isPdmCellChoice_{def,iff}`,
  `Optimization.exists_isPdmCellChoice`, `Optimization.pdmChooseCell`,
  `Optimization.pdmChooseCell_{spec,mem}`, `Optimization.pdmRefineDivision`,
  `Optimization.pdmRefineDivision_def`, `Optimization.mem_pdmRefineDivision_iff`,
  `Optimization.IsPdmDivisionSeq`, `Optimization.isPdmDivisionSeq_{def,iff}`,
  `Optimization.pdmConfigSeq`, `Optimization.pdmConfigSeq_one`,
  `Optimization.mem_pdmConfigSeq_succ_iff`, `Optimization.pdmConfigSeq_succ_eq_insert`,
  `Optimization.pdmConfigSeq_mono`, `Optimization.IsPdmRun`, `Optimization.isPdmRun_{def,iff}`,
  `Optimization.pdmTrajectory`, `Optimization.pdmDivisionSeq`, `Optimization.pdmSelectedCell`,
  `Optimization.pdmStep`, `Optimization.pdmIter`, `Optimization.isPdmDivisionSeq_pdmDivisionSeq`,
  `Optimization.isPdmCellChoice_pdmDivisionSeq`, `Optimization.exists_eq_pdmDivisionSeq_of_pdmIter`,
  `Optimization.isPdmRun_of_pdmIter_terminates`.
- **Fundamental PDM structural invariants**:
  `Optimization.IsPdmDivisionSeq.{isProperPolytopeDivision,nonempty_division}`,
  `Optimization.IsPdmDivisionSeq.notMem_interior_of_mem_config`,
  `Optimization.IsPdmDivisionSeq.vertexBarycenter_notMem_config`,
  `Optimization.IsPdmDivisionSeq.pdmConfigSeq_succ_eq_cons`,
  `Optimization.IsPdmDivisionSeq.{pdmConfigSeq_mem_configSpaceN,card_pdmConfigSeq}`,
  `Optimization.IsPdmDivisionSeq.{injOn_vertexBarycenter,ncard_image_vertexBarycenter}`,
  `Optimization.IsPdmDivisionSeq.ncard_succ_add_one`,
  `Optimization.IsPdmRun.{exists_isPdmDivisionSeq_eq,isProperPolytopeDivision,mem_configSpaceN}`.
- **Decomposition theorem, dimension dichotomy, $2d$ facet bound, and linear scaling**:
  `Optimization.IsPdmDivisionSeq.isSimplex_or_mem_boundaryPolytopes`,
  `Optimization.IsPdmDivisionSeq.exists_simplices_union_boundaryPolytopes`,
  `Optimization.main_theorem_polytope_division`,
  `Optimization.IsPdmDivisionSeq.isSimplex_of_finrank_le_two`,
  `Optimization.isSimplex_of_mem_pdmDivision_euclideanBox_of_le_two`,
  `Optimization.pdmDivision_shapes_fin_three`, `Optimization.ncard_facets_le_two_mul_dim`,
  `Optimization.ncard_pdmDivision_one_euclideanBox`,
  `Optimization.ncard_pdmDivision_succ_le_euclideanBox`,
  `Optimization.ncard_pdmDivision_le_linear_euclideanBox`,
  `Optimization.sum_ncard_pdmDivision_le_euclideanBox`,
  `Optimization.IsPdmRun.hyperrectangle_division_and_scaling`,
  `Optimization.pdmIter_hyperrectangle_division_and_scaling`.
- **Step-error oscillation and non-vacuity witnesses**:
  `Optimization.vertexBarycenter_pyramid_singleton`, `Optimization.pdmOscObjective`,
  `Optimization.isGsmObjective_pdmOscObjective`,
  `Optimization.pdmOscObjective_step_error_strictly_increases`,
  `Optimization.exists_pdm_oscillation_and_run_witnesses`.

## Source correspondence

Read against `PolytopeDivisionMethod.tex`,
`Introduction.tex`, and
`Numerical_examples.tex`:

- `PolytopeDivisionMethod.tex` (`\label{eq: D selection}`, division update equation at line 172,
  and `\label{pdm}`): `Optimization.IsPdmCellChoice`, `Optimization.pdmChooseCell`,
  `Optimization.pdmRefineDivision`, `Optimization.IsPdmDivisionSeq`, `Optimization.pdmConfigSeq`,
  `Optimization.IsPdmRun`, `Optimization.pdmStep`, `Optimization.pdmIter`,
  `Optimization.IsPdmDivisionSeq.isProperPolytopeDivision`,
  `Optimization.IsPdmDivisionSeq.vertexBarycenter_notMem_config`,
  `Optimization.IsPdmDivisionSeq.pdmConfigSeq_mem_configSpaceN`,
  `Optimization.IsPdmDivisionSeq.injOn_vertexBarycenter`.
- `PolytopeDivisionMethod.tex`:
  `Optimization.IsPdmDivisionSeq.exists_simplices_union_boundaryPolytopes`,
  `Optimization.main_theorem_polytope_division`,
  `Optimization.IsPdmRun.hyperrectangle_division_and_scaling`,
  `Optimization.pdmIter_hyperrectangle_division_and_scaling`.
- `PolytopeDivisionMethod.tex` (`\label{issue: shapes}`, lines 195–200 and 313):
  `Optimization.IsPdmDivisionSeq.isSimplex_of_finrank_le_two`,
  `Optimization.isSimplex_of_mem_pdmDivision_euclideanBox_of_le_two`,
  `Optimization.pdmDivision_shapes_fin_three`.
- `PolytopeDivisionMethod.tex` (unlabelled Corollary at lines 294–296, line 292) and
  `Introduction.tex` (line 24): `Optimization.ncard_facets_le_two_mul_dim`,
  `Optimization.IsPdmDivisionSeq.ncard_succ_add_one`,
  `Optimization.ncard_pdmDivision_one_euclideanBox`,
  `Optimization.ncard_pdmDivision_succ_le_euclideanBox`,
  `Optimization.ncard_pdmDivision_le_linear_euclideanBox`,
  `Optimization.sum_ncard_pdmDivision_le_euclideanBox`.
- `Numerical_examples.tex` (lines 46, 114 on PDM barycenter error oscillation):
  `Optimization.pdmOscObjective`, `Optimization.isGsmObjective_pdmOscObjective`,
  `Optimization.pdmOscObjective_step_error_strictly_increases`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace Optimization

/-! ### 1. PDM cell selection, division refinement, sequences, and Algorithm 2 -/

section CellChoice
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Greedy PDM cell selection: `D ∈ 𝒟` maximizes `C ↦ J (Convex.vertexBarycenter C) γ` on `𝒟`. -/
def IsPdmCellChoice (𝒟 : Set (Set E)) (J : E → Finset E → ℝ) (γ : Finset E) (D : Set E) : Prop :=
  D ∈ 𝒟 ∧ ∀ C ∈ 𝒟, J (Convex.vertexBarycenter C) γ ≤ J (Convex.vertexBarycenter D) γ
theorem isPdmCellChoice_def (𝒟 : Set (Set E)) (J : E → Finset E → ℝ) (γ : Finset E) (D : Set E) :
    IsPdmCellChoice 𝒟 J γ D =
      (D ∈ 𝒟 ∧ ∀ C ∈ 𝒟, J (Convex.vertexBarycenter C) γ ≤ J (Convex.vertexBarycenter D) γ) := rfl
@[simp, grind =] theorem isPdmCellChoice_iff {𝒟 : Set (Set E)} {J : E → Finset E → ℝ}
    {γ : Finset E} {D : Set E} :
    IsPdmCellChoice 𝒟 J γ D ↔
      D ∈ 𝒟 ∧ ∀ C ∈ 𝒟, J (Convex.vertexBarycenter C) γ ≤ J (Convex.vertexBarycenter D) γ :=
  Iff.rfl
/-- Every selected PDM cell belongs to `𝒟`. -/
theorem IsPdmCellChoice.mem {𝒟 : Set (Set E)} {J : E → Finset E → ℝ} {γ : Finset E} {D : Set E}
    (h : IsPdmCellChoice 𝒟 J γ D) : D ∈ 𝒟 := h.1
/-- Maximality of `J (Convex.vertexBarycenter D) γ` over `C ∈ 𝒟`. -/
theorem IsPdmCellChoice.le_of_mem {𝒟 : Set (Set E)} {J : E → Finset E → ℝ} {γ : Finset E}
    {D C : Set E} (h : IsPdmCellChoice 𝒟 J γ D) (hC : C ∈ 𝒟) :
    J (Convex.vertexBarycenter C) γ ≤ J (Convex.vertexBarycenter D) γ := h.2 C hC

/-- Existence of a maximizing cell in `𝒟` whenever `𝒟` is finite and nonempty. -/
theorem exists_isPdmCellChoice {𝒟 : Set (Set E)} {J : E → Finset E → ℝ} {γ : Finset E}
    (hfin : 𝒟.Finite) (hne : 𝒟.Nonempty) : ∃ D, IsPdmCellChoice 𝒟 J γ D := by
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun C ↦ J (Convex.vertexBarycenter C) γ) ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  exact ⟨D, hfin.mem_toFinset.mp hDmem, fun C hC ↦ hDmax C (hfin.mem_toFinset.mpr hC)⟩

/-- Canonical chosen maximizing cell in `𝒟` when `𝒟` is finite and nonempty. -/
noncomputable def pdmChooseCell (𝒟 : Set (Set E)) (J : E → Finset E → ℝ) (γ : Finset E)
    (hfin : 𝒟.Finite) (hne : 𝒟.Nonempty) : Set E :=
  (exists_isPdmCellChoice (J := J) (γ := γ) hfin hne).choose
/-- `pdmChooseCell` satisfies `IsPdmCellChoice`. -/
theorem pdmChooseCell_spec {𝒟 : Set (Set E)} {J : E → Finset E → ℝ} {γ : Finset E}
    (hfin : 𝒟.Finite) (hne : 𝒟.Nonempty) :
    IsPdmCellChoice 𝒟 J γ (pdmChooseCell 𝒟 J γ hfin hne) :=
  (exists_isPdmCellChoice (J := J) (γ := γ) hfin hne).choose_spec
/-- `pdmChooseCell` belongs to `𝒟`. -/
theorem pdmChooseCell_mem {𝒟 : Set (Set E)} {J : E → Finset E → ℝ} {γ : Finset E}
    (hfin : 𝒟.Finite) (hne : 𝒟.Nonempty) : pdmChooseCell 𝒟 J γ hfin hne ∈ 𝒟 :=
  (pdmChooseCell_spec hfin hne).mem

/-- Canonical `1`-indexed PDM configuration sequence `γ : ℕ → Finset E` associated to an initial
point `p₀` and selected cell sequence `D_sel`, defined without `[DecidableEq E]`. -/
noncomputable def pdmConfigSeq (p₀ : E) (D_sel : ℕ → Set E) : ℕ → Finset E
  | 0 => ∅
  | 1 => {p₀}
  | n + 2 => ((pdmConfigSeq p₀ D_sel (n + 1)).finite_toSet.insert
      (Convex.vertexBarycenter (D_sel (n + 1)))).toFinset
@[simp] theorem pdmConfigSeq_zero (p₀ : E) (D_sel : ℕ → Set E) : pdmConfigSeq p₀ D_sel 0 = ∅ := rfl
@[simp] theorem pdmConfigSeq_one (p₀ : E) (D_sel : ℕ → Set E) :
    pdmConfigSeq p₀ D_sel 1 = {p₀} := rfl
/-- Set-level recurrence for `pdmConfigSeq` at step `n + 1` (`1 ≤ n`). -/
theorem coe_pdmConfigSeq_succ (p₀ : E) (D_sel : ℕ → Set E) {n : ℕ} (hn : 1 ≤ n) :
    (pdmConfigSeq p₀ D_sel (n + 1) : Set E) =
      insert (Convex.vertexBarycenter (D_sel n)) (pdmConfigSeq p₀ D_sel n : Set E) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Set.Finite.coe_toFinset _
/-- Membership recurrence for `pdmConfigSeq` at step `n + 1` (`1 ≤ n`). -/
theorem mem_pdmConfigSeq_succ_iff {p₀ : E} {D_sel : ℕ → Set E} {n : ℕ} (hn : 1 ≤ n) {x : E} :
    x ∈ pdmConfigSeq p₀ D_sel (n + 1) ↔
      x = Convex.vertexBarycenter (D_sel n) ∨ x ∈ pdmConfigSeq p₀ D_sel n := by
  rw [← Finset.mem_coe, coe_pdmConfigSeq_succ p₀ D_sel hn, mem_insert_iff, Finset.mem_coe]
/-- Under `[DecidableEq E]`, `pdmConfigSeq p₀ D_sel (n + 1)` is `insert` of
`Convex.vertexBarycenter (D_sel n)` into `pdmConfigSeq p₀ D_sel n` (`1 ≤ n`). -/
theorem pdmConfigSeq_succ_eq_insert [DecidableEq E] (p₀ : E) (D_sel : ℕ → Set E) {n : ℕ}
    (hn : 1 ≤ n) : pdmConfigSeq p₀ D_sel (n + 1) =
      insert (Convex.vertexBarycenter (D_sel n)) (pdmConfigSeq p₀ D_sel n) := by
  rw [← Finset.coe_inj, coe_pdmConfigSeq_succ p₀ D_sel hn, Finset.coe_insert]
/-- Monotonicity `pdmConfigSeq p₀ D_sel i ⊆ pdmConfigSeq p₀ D_sel j` for `1 ≤ i ≤ j`. -/
theorem pdmConfigSeq_mono (p₀ : E) (D_sel : ℕ → Set E) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    pdmConfigSeq p₀ D_sel i ⊆ pdmConfigSeq p₀ D_sel j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    intro x hx; rw [Nat.add_succ, mem_pdmConfigSeq_succ_iff (by omega)]
    exact Or.inr (ih (Nat.le_add_right i k) hx)
end CellChoice

section RefinementAndRuns
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Single PDM division refinement step: replace a cell `D ∈ 𝒟` by
`Convex.facetLinking (Convex.vertexBarycenter D) D`. -/
noncomputable def pdmRefineDivision (𝒟 : Set (Set E)) (D : Set E) : Set (Set E) :=
  (𝒟 \ {D}) ∪ Convex.facetLinking (Convex.vertexBarycenter D) D
theorem pdmRefineDivision_def (𝒟 : Set (Set E)) (D : Set E) :
    pdmRefineDivision 𝒟 D = (𝒟 \ {D}) ∪ Convex.facetLinking (Convex.vertexBarycenter D) D := rfl
@[simp, grind =] theorem mem_pdmRefineDivision_iff {𝒟 : Set (Set E)} {D C : Set E} :
    C ∈ pdmRefineDivision 𝒟 D ↔
      (C ∈ 𝒟 ∧ C ≠ D) ∨ C ∈ Convex.facetLinking (Convex.vertexBarycenter D) D := by
  simp [pdmRefineDivision]

/-- General `1`-indexed **PDM division sequence** on `P` starting from `p₀ ∈ interior P`:
`𝒟 1 = Convex.facetLinking p₀ P`, and at each step `n ≥ 1` a cell `D_sel n ∈ 𝒟 n` is refined via
`𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n)`. -/
def IsPdmDivisionSeq (P : Set E) (p₀ : E) (𝒟 : ℕ → Set (Set E)) (D_sel : ℕ → Set E) : Prop :=
  p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧
    ∀ n ≥ 1, D_sel n ∈ 𝒟 n ∧ 𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n)
theorem isPdmDivisionSeq_def (P : Set E) (p₀ : E) (𝒟 : ℕ → Set (Set E)) (D_sel : ℕ → Set E) :
    IsPdmDivisionSeq P p₀ 𝒟 D_sel =
      (p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧
        ∀ n ≥ 1, D_sel n ∈ 𝒟 n ∧ 𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n)) := rfl
@[simp, grind =] theorem isPdmDivisionSeq_iff {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)}
    {D_sel : ℕ → Set E} : IsPdmDivisionSeq P p₀ 𝒟 D_sel ↔
      p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧
        ∀ n ≥ 1, D_sel n ∈ 𝒟 n ∧ 𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n) := Iff.rfl
/-- Initial point interior membership of an `IsPdmDivisionSeq`. -/
theorem IsPdmDivisionSeq.mem_interior {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)}
    {D_sel : ℕ → Set E} (h : IsPdmDivisionSeq P p₀ 𝒟 D_sel) : p₀ ∈ interior P := h.1
/-- Initial division `𝒟 1 = Convex.facetLinking p₀ P` of an `IsPdmDivisionSeq`. -/
theorem IsPdmDivisionSeq.one_eq {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)} {D_sel : ℕ → Set E}
    (h : IsPdmDivisionSeq P p₀ 𝒟 D_sel) : 𝒟 1 = Convex.facetLinking p₀ P := h.2.1
/-- Cell membership `D_sel n ∈ 𝒟 n` (`1 ≤ n`) along an `IsPdmDivisionSeq`. -/
theorem IsPdmDivisionSeq.mem_of_ge_one {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)}
    {D_sel : ℕ → Set E} (h : IsPdmDivisionSeq P p₀ 𝒟 D_sel) {n : ℕ} (hn : 1 ≤ n) :
    D_sel n ∈ 𝒟 n := (h.2.2 n hn).1
/-- Refinement equation `𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n)` (`1 ≤ n`). -/
theorem IsPdmDivisionSeq.succ_eq {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)} {D_sel : ℕ → Set E}
    (h : IsPdmDivisionSeq P p₀ 𝒟 D_sel) {n : ℕ} (hn : 1 ≤ n) :
    𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n) := (h.2.2 n hn).2

/-- Objective-driven `K`-step **PDM run** with stopping tolerance `tol`. -/
def IsPdmRun (P : Set E) (J : E → Finset E → ℝ) (tol : ℝ) (p₀ : E) (K : ℕ)
    (𝒟 : ℕ → Set (Set E)) (γ : ℕ → Finset E) (D_sel : ℕ → Set E) : Prop :=
  1 ≤ K ∧ p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧ γ 1 = {p₀} ∧
    (∀ n, 1 ≤ n → n ≤ K →
      IsPdmCellChoice (𝒟 n) J (γ n) (D_sel n) ∧
        𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n) ∧
        (γ (n + 1) : Set E) = insert (Convex.vertexBarycenter (D_sel n)) (γ n : Set E)) ∧
    (∀ n, 1 ≤ n → n < K → tol < J (Convex.vertexBarycenter (D_sel n)) (γ n)) ∧
    J (Convex.vertexBarycenter (D_sel K)) (γ K) ≤ tol
theorem isPdmRun_def (P : Set E) (J : E → Finset E → ℝ) (tol : ℝ) (p₀ : E) (K : ℕ)
    (𝒟 : ℕ → Set (Set E)) (γ : ℕ → Finset E) (D_sel : ℕ → Set E) :
    IsPdmRun P J tol p₀ K 𝒟 γ D_sel =
      (1 ≤ K ∧ p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧ γ 1 = {p₀} ∧
        (∀ n, 1 ≤ n → n ≤ K →
          IsPdmCellChoice (𝒟 n) J (γ n) (D_sel n) ∧
            𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n) ∧
            (γ (n + 1) : Set E) = insert (Convex.vertexBarycenter (D_sel n)) (γ n : Set E)) ∧
        (∀ n, 1 ≤ n → n < K → tol < J (Convex.vertexBarycenter (D_sel n)) (γ n)) ∧
        J (Convex.vertexBarycenter (D_sel K)) (γ K) ≤ tol) := rfl
@[simp, grind =] theorem isPdmRun_iff {P : Set E} {J : E → Finset E → ℝ} {tol : ℝ} {p₀ : E}
    {K : ℕ} {𝒟 : ℕ → Set (Set E)} {γ : ℕ → Finset E} {D_sel : ℕ → Set E} :
    IsPdmRun P J tol p₀ K 𝒟 γ D_sel ↔
      1 ≤ K ∧ p₀ ∈ interior P ∧ 𝒟 1 = Convex.facetLinking p₀ P ∧ γ 1 = {p₀} ∧
        (∀ n, 1 ≤ n → n ≤ K →
          IsPdmCellChoice (𝒟 n) J (γ n) (D_sel n) ∧
            𝒟 (n + 1) = pdmRefineDivision (𝒟 n) (D_sel n) ∧
            (γ (n + 1) : Set E) = insert (Convex.vertexBarycenter (D_sel n)) (γ n : Set E)) ∧
        (∀ n, 1 ≤ n → n < K → tol < J (Convex.vertexBarycenter (D_sel n)) (γ n)) ∧
        J (Convex.vertexBarycenter (D_sel K)) (γ K) ≤ tol := Iff.rfl

/-- Along any `IsPdmRun`, `γ n = pdmConfigSeq p₀ D_sel n` for all `1 ≤ n ≤ K + 1`. -/
theorem IsPdmRun.eq_pdmConfigSeq {P : Set E} {J : E → Finset E → ℝ} {tol : ℝ} {p₀ : E} {K : ℕ}
    {𝒟 : ℕ → Set (Set E)} {γ : ℕ → Finset E} {D_sel : ℕ → Set E}
    (h : IsPdmRun P J tol p₀ K 𝒟 γ D_sel) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K + 1) :
    γ n = pdmConfigSeq p₀ D_sel n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  induction m with
  | zero => rw [h.2.2.2.1, pdmConfigSeq_one]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [← Finset.coe_inj, (h.2.2.2.2.1 (m + 1) hm1 (by omega)).2.2,
      coe_pdmConfigSeq_succ p₀ D_sel hm1, ih hm1 (by omega)]

/-- Deterministic `1`-indexed unconstrained greedy `(𝒟, γ)` trajectory. -/
noncomputable def pdmTrajectory (J : E → Finset E → ℝ) (p₀ : E) (P : Set E) :
    ℕ → Set (Set E) × Finset E
  | 0 => (Convex.facetLinking p₀ P, {p₀})
  | 1 => (Convex.facetLinking p₀ P, {p₀})
  | n + 2 =>
      let st := pdmTrajectory J p₀ P (n + 1)
      let D := Classical.epsilon (IsPdmCellChoice st.1 J st.2)
      (pdmRefineDivision st.1 D,
        (st.2.finite_toSet.insert (Convex.vertexBarycenter D)).toFinset)
/-- Deterministic `1`-indexed greedy PDM division sequence `(pdmTrajectory J p₀ P n).1`. -/
noncomputable def pdmDivisionSeq (J : E → Finset E → ℝ) (p₀ : E) (P : Set E) (n : ℕ) :
    Set (Set E) := (pdmTrajectory J p₀ P n).1
/-- Deterministic `1`-indexed greedy PDM selected cell sequence. -/
noncomputable def pdmSelectedCell (J : E → Finset E → ℝ) (p₀ : E) (P : Set E) (n : ℕ) : Set E :=
  Classical.epsilon (IsPdmCellChoice (pdmTrajectory J p₀ P n).1 J (pdmTrajectory J p₀ P n).2)
@[simp] theorem pdmDivisionSeq_one (J : E → Finset E → ℝ) (p₀ : E) (P : Set E) :
    pdmDivisionSeq J p₀ P 1 = Convex.facetLinking p₀ P := rfl

/-- Single iteration operator of PDM on `(𝒟, γ, err)` with stopping tolerance `tol`. -/
noncomputable def pdmStep (J : E → Finset E → ℝ) (tol : ℝ)
    (state : Set (Set E) × Finset E × ℝ) : Set (Set E) × Finset E × ℝ :=
  @dite _ (tol < state.2.2) (Classical.propDecidable _)
    (fun _ ↦
      let D := Classical.epsilon (IsPdmCellChoice state.1 J state.2.1)
      let b := Convex.vertexBarycenter D
      (pdmRefineDivision state.1 D, (state.2.1.finite_toSet.insert b).toFinset, J b state.2.1))
    (fun _ ↦ state)
theorem pdmStep_def (J : E → Finset E → ℝ) (tol : ℝ) (state : Set (Set E) × Finset E × ℝ) :
    pdmStep J tol state =
      @dite _ (tol < state.2.2) (Classical.propDecidable _)
        (fun _ ↦
          let D := Classical.epsilon (IsPdmCellChoice state.1 J state.2.1)
          let b := Convex.vertexBarycenter D
          (pdmRefineDivision state.1 D,
            (state.2.1.finite_toSet.insert b).toFinset, J b state.2.1))
        (fun _ ↦ state) := rfl
/-- Evaluation of `pdmStep` in an active iteration (`tol < err`). -/
theorem pdmStep_of_active {J : E → Finset E → ℝ} {tol : ℝ} {𝒟 : Set (Set E)} {γ : Finset E}
    {err : ℝ} (htol : tol < err) : pdmStep J tol (𝒟, γ, err) =
      let D := Classical.epsilon (IsPdmCellChoice 𝒟 J γ)
      let b := Convex.vertexBarycenter D
      (pdmRefineDivision 𝒟 D, (γ.finite_toSet.insert b).toFinset, J b γ) := by simp [pdmStep, htol]
/-- Evaluation of `pdmStep` when `err ≤ tol`. -/
theorem pdmStep_of_not_active {J : E → Finset E → ℝ} {tol : ℝ}
    {state : Set (Set E) × Finset E × ℝ} (hstop : ¬ tol < state.2.2) :
    pdmStep J tol state = state := by simp [pdmStep, hstop]

/-- `1`-indexed iterated PDM state trajectory starting at
`(Convex.facetLinking p₀ P, {p₀}, tol + 1)`. -/
noncomputable def pdmIter (J : E → Finset E → ℝ) (tol : ℝ) (p₀ : E) (P : Set E) :
    ℕ → Set (Set E) × Finset E × ℝ
  | 0 => (Convex.facetLinking p₀ P, {p₀}, tol + 1)
  | 1 => (Convex.facetLinking p₀ P, {p₀}, tol + 1)
  | n + 2 => pdmStep J tol (pdmIter J tol p₀ P (n + 1))
@[simp] theorem pdmIter_one (J : E → Finset E → ℝ) (tol : ℝ) (p₀ : E) (P : Set E) :
    pdmIter J tol p₀ P 1 = (Convex.facetLinking p₀ P, {p₀}, tol + 1) := rfl
/-- Step equation `pdmIter J tol p₀ P (n + 1) = pdmStep J tol (pdmIter J tol p₀ P n)` (`1 ≤ n`). -/
theorem pdmIter_succ (J : E → Finset E → ℝ) (tol : ℝ) (p₀ : E) (P : Set E) {n : ℕ} (hn : 1 ≤ n) :
    pdmIter J tol p₀ P (n + 1) = pdmStep J tol (pdmIter J tol p₀ P n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma nonempty_of_isProperPolytopeDivision {P : Set E} {𝒟 : Set (Set E)}
    (hdiv : Convex.IsProperPolytopeDivision P 𝒟) (hPne : P.Nonempty) : 𝒟.Nonempty := by
  obtain ⟨x, hx⟩ := hPne; rw [← hdiv.biUnion_eq] at hx
  obtain ⟨D, hD, -⟩ := mem_iUnion₂.mp hx; exact ⟨D, hD⟩

private lemma pdmTrajectory_succ {J : E → Finset E → ℝ} {p₀ : E} {P : Set E} {n : ℕ} (hn : 1 ≤ n) :
    pdmTrajectory J p₀ P (n + 1) =
      (pdmRefineDivision (pdmDivisionSeq J p₀ P n) (pdmSelectedCell J p₀ P n),
        ((pdmTrajectory J p₀ P n).2.finite_toSet.insert
          (Convex.vertexBarycenter (pdmSelectedCell J p₀ P n))).toFinset) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma pdmTrajectory_snd_eq {P : Set E} {p₀ : E} (J : E → Finset E → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (pdmTrajectory J p₀ P n).2 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ← Finset.coe_inj,
      congrArg (fun p : Set (Set E) × Finset E ↦ (p.2 : Set E)) (pdmTrajectory_succ hm1),
      Set.Finite.coe_toFinset, coe_pdmConfigSeq_succ _ _ hm1, ih hm1]

private lemma pdmIter_active_step {P : Set E} {p₀ : E} (J : E → Finset E → ℝ) (tol : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hD_eq : (pdmIter J tol p₀ P n).1 = pdmDivisionSeq J p₀ P n)
    (hγ_eq : (pdmIter J tol p₀ P n).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) n)
    (ht : tol < (pdmIter J tol p₀ P n).2.2) :
    (pdmIter J tol p₀ P (n + 1)).1 = pdmDivisionSeq J p₀ P (n + 1) ∧
      (pdmIter J tol p₀ P (n + 1)).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) (n + 1) ∧
      (pdmIter J tol p₀ P (n + 1)).2.2 =
        J (Convex.vertexBarycenter (pdmSelectedCell J p₀ P n)) (pdmIter J tol p₀ P n).2.1 := by
  rcases hcur : pdmIter J tol p₀ P n with ⟨𝒟_cur, γ_cur, err_cur⟩
  rw [hcur] at hD_eq hγ_eq ht; dsimp only at hD_eq hγ_eq ht
  have hstep := pdmIter_succ J tol p₀ P hn1
  rw [hcur, pdmStep_of_active ht] at hstep
  have hsel : Classical.epsilon (IsPdmCellChoice 𝒟_cur J γ_cur) = pdmSelectedCell J p₀ P n := by
    rw [hD_eq, hγ_eq, ← pdmTrajectory_snd_eq J hn1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep]; dsimp only; rw [hsel, hD_eq]
    exact (congrArg Prod.fst (pdmTrajectory_succ hn1)).symm
  · rw [hstep, ← Finset.coe_inj]; dsimp only
    rw [Set.Finite.coe_toFinset, coe_pdmConfigSeq_succ _ _ hn1, hsel, hγ_eq]
  · rw [hstep]; dsimp only; rw [hsel]

/-- Every state of `pdmIter J tol p₀ P N` (`N ≥ 1`) coincides in its division and configuration
components with step `M` (`1 ≤ M ≤ N`) of `pdmDivisionSeq J p₀ P`. -/
theorem exists_eq_pdmDivisionSeq_of_pdmIter {P : Set E} {p₀ : E} (J : E → Finset E → ℝ) (tol : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ M, 1 ≤ M ∧ M ≤ N ∧ (pdmIter J tol p₀ P N).1 = pdmDivisionSeq J p₀ P M ∧
      (pdmIter J tol p₀ P N).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) M := by
  have haux : ∀ k ≥ 1,
      ((pdmIter J tol p₀ P k).1 = pdmDivisionSeq J p₀ P k ∧
        (pdmIter J tol p₀ P k).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) k) ∨
      ∃ M, 1 ≤ M ∧ M < k ∧ ¬ tol < (pdmIter J tol p₀ P M).2.2 ∧
        pdmIter J tol p₀ P k = pdmIter J tol p₀ P M ∧
        (pdmIter J tol p₀ P M).1 = pdmDivisionSeq J p₀ P M ∧
        (pdmIter J tol p₀ P M).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) M := by
    intro k hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction n with
    | zero => left; exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hn1 : 1 ≤ n + 1 := by omega
      rcases ih hn1 with ⟨hD_eq, hγ_eq⟩ | ⟨M, hM1, hMlt, hMnot, hIt_eq, hMD, hMγ⟩
      · by_cases hact : tol < (pdmIter J tol p₀ P (n + 1)).2.2
        · obtain ⟨hD', hγ', -⟩ := pdmIter_active_step J tol hn1 hD_eq hγ_eq hact
          left; exact ⟨hD', hγ'⟩
        · right; refine ⟨n + 1, hn1, by omega, hact, ?_, hD_eq, hγ_eq⟩
          rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pdmIter_succ J tol p₀ P hn1,
            pdmStep_of_not_active hact]
      · right; refine ⟨M, hM1, by omega, hMnot, ?_, hMD, hMγ⟩
        rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pdmIter_succ J tol p₀ P hn1, hIt_eq,
          pdmStep_of_not_active hMnot]
  rcases haux N hN with ⟨hD, hγ⟩ | ⟨M, hM1, hMlt, _, hIt, hMD, hMγ⟩
  · exact ⟨N, hN, le_rfl, hD, hγ⟩
  · exact ⟨M, hM1, hMlt.le, hIt ▸ hMD, hIt ▸ hMγ⟩
end RefinementAndRuns

/-! ### 2. Fundamental PDM structural invariants -/

section Invariants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma notMem_interior_pyramid_apex {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {q : E} (hq : q ∉ affineSpan ℝ Q) : q ∉ interior (Convex.pyramid Q q) := by
  obtain ⟨l, hl⟩ :=
    (Convex.isFace_iff.mp (Convex.isFace_apex_pyramid hQ hQne hq)) (singleton_nonempty q)
  have hl_ne : l ≠ 0 := by
    rintro rfl; obtain ⟨x₀, hx₀⟩ := hQne
    have hx₀q : x₀ ∈ ({q} : Set E) := by
      rw [hl]; exact ⟨Convex.subset_pyramid Q q hx₀, fun _ _ ↦ by simp⟩
    exact hq (mem_singleton_iff.mp hx₀q ▸ subset_affineSpan ℝ Q hx₀)
  have hq_max : q ∈ Convex.pyramid Q q ∧ ∀ y ∈ Convex.pyramid Q q, l y ≤ l q := by
    have := mem_singleton q; rwa [hl] at this
  intro hq_int
  have hsub : q ∈ interior (l.supportingHalfspace (l q)) :=
    interior_mono (fun y hy ↦ hq_max.2 y hy) hq_int
  rw [ContinuousLinearMap.interior_supportingHalfspace hl_ne (l q)] at hsub
  change l q < l q at hsub; linarith

private lemma notMem_interior_of_mem_facetLinking {D C : Set E} {q : E}
    (hD : Convex.IsPolytope D) (hq : q ∈ interior D) (hC : C ∈ Convex.facetLinking q D) :
    q ∉ interior C := by
  obtain ⟨F, hF_mem, rfl⟩ := Convex.mem_facetLinking_iff.mp hC
  have hF : Convex.IsFacet D F := Convex.mem_facets_iff.mp hF_mem
  exact notMem_interior_pyramid_apex ((Convex.isFacet_iff.mp hF).1.convex hD.convex)
    (Convex.isFacet_iff.mp hF).2.1 (hF.notMem_affineSpan_of_mem_interior hq)

variable [Nontrivial E]

section DivisionSeqProps
variable {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)} {D_sel : ℕ → Set E}

/-- **Proper polytope division invariant**: along any `IsPdmDivisionSeq` on a convex polytope `P`
in a nontrivial finite-dimensional real normed space, `𝒟 N` is a proper polytope division of `P` at
every step `N ≥ 1`. -/
theorem IsPdmDivisionSeq.isProperPolytopeDivision (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) : Convex.IsProperPolytopeDivision P (𝒟 N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero => rw [hseq.one_eq]; exact hP.isProperPolytopeDivision_facetLinking hseq.mem_interior
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hseq.succ_eq hm1, pdmRefineDivision_def]
    exact (ih hm1).refine_vertexBarycenter (hseq.mem_of_ge_one hm1)

/-- At every step `N ≥ 1` of an `IsPdmDivisionSeq` on a convex polytope `P`, `(𝒟 N).Nonempty`. -/
theorem IsPdmDivisionSeq.nonempty_division (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) : (𝒟 N).Nonempty :=
  nonempty_of_isProperPolytopeDivision (hseq.isProperPolytopeDivision hP hN)
    ⟨p₀, interior_subset hseq.mem_interior⟩

/-- **Strict interior-disjointness invariant**: at every step `N ≥ 1`, no configuration point
`x ∈ pdmConfigSeq p₀ D_sel N` lies in the interior of any active cell `C ∈ 𝒟 N`. -/
theorem IsPdmDivisionSeq.notMem_interior_of_mem_config (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) {x : E}
    (hx : x ∈ pdmConfigSeq p₀ D_sel N) {C : Set E} (hC : C ∈ 𝒟 N) : x ∉ interior C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m generalizing x C with
  | zero =>
    rw [pdmConfigSeq_one, Finset.mem_singleton] at hx; subst hx; rw [hseq.one_eq] at hC
    exact notMem_interior_of_mem_facetLinking hP hseq.mem_interior hC
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hdiv := hseq.isProperPolytopeDivision hP hm1
    have hDsel := hseq.mem_of_ge_one hm1
    have hD_poly := hdiv.isPolytope_of_mem hDsel
    have hb_int := hD_poly.vertexBarycenter_mem_interior (hdiv.nonempty_interior_of_mem hDsel)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl] at hx hC
    rw [hseq.succ_eq hm1, mem_pdmRefineDivision_iff] at hC
    rcases (mem_pdmConfigSeq_succ_iff hm1).mp hx with rfl | hx_old
    · rcases hC with ⟨hC_old, hC_ne⟩ | hC_fl
      · exact fun hmem ↦ Set.disjoint_left.mp
          (hdiv.pairwiseDisjoint_interior hC_old hDsel hC_ne) hmem hb_int
      · exact notMem_interior_of_mem_facetLinking hD_poly hb_int hC_fl
    · rcases hC with ⟨hC_old, -⟩ | hC_fl
      · exact ih hm1 hx_old hC_old
      · have hFL_div := hD_poly.isProperPolytopeDivision_facetLinking hb_int
        exact fun hmem ↦ ih hm1 hx_old hDsel (interior_mono (hFL_div.subset_of_mem hC_fl) hmem)

/-- **Freshness of active barycenters**: at every step `N ≥ 1`, the vertex barycenter of every cell
`C ∈ 𝒟 N` satisfies `Convex.vertexBarycenter C ∉ pdmConfigSeq p₀ D_sel N`. -/
theorem IsPdmDivisionSeq.vertexBarycenter_notMem_config (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) {C : Set E} (hC : C ∈ 𝒟 N) :
    Convex.vertexBarycenter C ∉ pdmConfigSeq p₀ D_sel N := fun hmem ↦ by
  have hdiv := hseq.isProperPolytopeDivision hP hN
  exact hseq.notMem_interior_of_mem_config hP hN hmem hC
    ((hdiv.isPolytope_of_mem hC).vertexBarycenter_mem_interior (hdiv.nonempty_interior_of_mem hC))

/-- Disjoint-insertion (`Finset.cons`) recurrence for `pdmConfigSeq` along an `IsPdmDivisionSeq`. -/
theorem IsPdmDivisionSeq.pdmConfigSeq_succ_eq_cons (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) :
    pdmConfigSeq p₀ D_sel (N + 1) =
      (pdmConfigSeq p₀ D_sel N).cons (Convex.vertexBarycenter (D_sel N))
        (hseq.vertexBarycenter_notMem_config hP hN (hseq.mem_of_ge_one hN)) := by
  rw [← Finset.coe_inj, coe_pdmConfigSeq_succ p₀ D_sel hN, Finset.coe_cons]

/-- **Exact configuration cardinality and domain containment**:
`pdmConfigSeq p₀ D_sel N ∈ configSpaceN P N` for every `N ≥ 1`. -/
theorem IsPdmDivisionSeq.pdmConfigSeq_mem_configSpaceN (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) :
    pdmConfigSeq p₀ D_sel N ∈ configSpaceN P N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    rw [pdmConfigSeq_one]
    exact singleton_mem_configSpaceN_one_iff.mpr (interior_subset hseq.mem_interior)
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hdiv := hseq.isProperPolytopeDivision hP hm1
    have hDsel := hseq.mem_of_ge_one hm1
    have hbP := hdiv.subset_of_mem hDsel ((hdiv.isPolytope_of_mem hDsel).vertexBarycenter_mem
      ((hdiv.nonempty_interior_of_mem hDsel).mono interior_subset))
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hseq.pdmConfigSeq_succ_eq_cons hP hm1]
    exact cons_mem_configSpaceN (ih hm1) hbP (hseq.vertexBarycenter_notMem_config hP hm1 hDsel)

/-- At every step `N ≥ 1`, `(pdmConfigSeq p₀ D_sel N).card = N`. -/
theorem IsPdmDivisionSeq.card_pdmConfigSeq (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) : (pdmConfigSeq p₀ D_sel N).card = N :=
  (mem_configSpaceN_iff.mp (hseq.pdmConfigSeq_mem_configSpaceN hP hN)).2

/-- **Distinctness of active barycenters**: `Set.InjOn Convex.vertexBarycenter (𝒟 N)` (`N ≥ 1`). -/
theorem IsPdmDivisionSeq.injOn_vertexBarycenter (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) : Set.InjOn Convex.vertexBarycenter (𝒟 N) := by
  have hdiv := hseq.isProperPolytopeDivision hP hN
  intro C₁ hC₁ C₂ hC₂ heq; by_contra hne
  exact Set.disjoint_left.mp (hdiv.pairwiseDisjoint_interior hC₁ hC₂ hne)
    ((hdiv.isPolytope_of_mem hC₁).vertexBarycenter_mem_interior (hdiv.nonempty_interior_of_mem hC₁))
    (heq.symm ▸ (hdiv.isPolytope_of_mem hC₂).vertexBarycenter_mem_interior
      (hdiv.nonempty_interior_of_mem hC₂))

/-- `(Convex.vertexBarycenter '' 𝒟 N).ncard = (𝒟 N).ncard` for every `N ≥ 1`. -/
theorem IsPdmDivisionSeq.ncard_image_vertexBarycenter (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) :
    (Convex.vertexBarycenter '' 𝒟 N).ncard = (𝒟 N).ncard :=
  (hseq.injOn_vertexBarycenter hP hN).ncard_image

/-- **Exact cell-count step recurrence**:
`(𝒟 (N + 1)).ncard + 1 = (𝒟 N).ncard + (Convex.facets (D_sel N)).ncard` for `N ≥ 1`. -/
theorem IsPdmDivisionSeq.ncard_succ_add_one (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel)
    (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) :
    (𝒟 (N + 1)).ncard + 1 = (𝒟 N).ncard + (Convex.facets (D_sel N)).ncard := by
  have hdiv := hseq.isProperPolytopeDivision hP hN
  have hDsel := hseq.mem_of_ge_one hN
  have hD_poly := hdiv.isPolytope_of_mem hDsel
  let b : E := Convex.vertexBarycenter (D_sel N)
  have hb_int := hD_poly.vertexBarycenter_mem_interior (hdiv.nonempty_interior_of_mem hDsel)
  have hFL_div := hD_poly.isProperPolytopeDivision_facetLinking hb_int
  have hdisj : Disjoint (𝒟 N \ {D_sel N}) (Convex.facetLinking b (D_sel N)) := by
    rw [Set.disjoint_left]; intro C ⟨hC_mem, hC_ne⟩ hC_fl
    obtain ⟨z, hz⟩ := hdiv.nonempty_interior_of_mem hC_mem
    exact Set.disjoint_left.mp (hdiv.pairwiseDisjoint_interior hC_mem hDsel hC_ne) hz
      (interior_mono (hFL_div.subset_of_mem hC_fl) hz)
  rw [hseq.succ_eq hN, pdmRefineDivision_def,
    Set.ncard_union_eq hdisj hdiv.finite.sdiff (hD_poly.finite_facetLinking b),
    hD_poly.ncard_facetLinking_eq hb_int]
  have hsdiff := Set.ncard_sdiff_singleton_add_one hDsel hdiv.finite; omega
end DivisionSeqProps

/-- Deterministic `pdmDivisionSeq` and `pdmSelectedCell` form a valid `IsPdmDivisionSeq`. -/
theorem isPdmDivisionSeq_pdmDivisionSeq {P : Set E} {p₀ : E} (J : E → Finset E → ℝ)
    (hP : Convex.IsPolytope P) (hp₀ : p₀ ∈ interior P) :
    IsPdmDivisionSeq P p₀ (pdmDivisionSeq J p₀ P) (pdmSelectedCell J p₀ P) := by
  have hdiv_step : ∀ n ≥ 1, Convex.IsProperPolytopeDivision P (pdmDivisionSeq J p₀ P n) := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => exact hP.isProperPolytopeDivision_facetLinking hp₀
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hdiv := ih hm1
      have hne := nonempty_of_isProperPolytopeDivision hdiv ⟨p₀, interior_subset hp₀⟩
      have hspec : IsPdmCellChoice (pdmDivisionSeq J p₀ P (m + 1)) J
          (pdmTrajectory J p₀ P (m + 1)).2 (pdmSelectedCell J p₀ P (m + 1)) :=
        Classical.epsilon_spec (exists_isPdmCellChoice hdiv.finite hne)
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pdmDivisionSeq, pdmTrajectory_succ hm1,
        pdmRefineDivision_def]
      exact hdiv.refine_vertexBarycenter hspec.mem
  refine ⟨hp₀, rfl, fun n hn ↦ ?_⟩
  have hdiv := hdiv_step n hn
  have hne := nonempty_of_isProperPolytopeDivision hdiv ⟨p₀, interior_subset hp₀⟩
  exact ⟨(Classical.epsilon_spec (exists_isPdmCellChoice (J := J)
    (γ := (pdmTrajectory J p₀ P n).2) hdiv.finite hne)).mem,
    congrArg Prod.fst (pdmTrajectory_succ hn)⟩

/-- At every step `n ≥ 1`, `pdmSelectedCell J p₀ P n` satisfies `IsPdmCellChoice`. -/
theorem isPdmCellChoice_pdmDivisionSeq {P : Set E} {p₀ : E} (J : E → Finset E → ℝ)
    (hP : Convex.IsPolytope P) (hp₀ : p₀ ∈ interior P) {n : ℕ} (hn : 1 ≤ n) :
    IsPdmCellChoice (pdmDivisionSeq J p₀ P n) J
      (pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) n) (pdmSelectedCell J p₀ P n) := by
  have hseq := isPdmDivisionSeq_pdmDivisionSeq J hP hp₀
  rw [← pdmTrajectory_snd_eq J hn]
  exact Classical.epsilon_spec (exists_isPdmCellChoice
    (hseq.isProperPolytopeDivision hP hn).finite (hseq.nonempty_division hP hn))

/-- If `pdmIter J tol p₀ P` remains active through step `K` (`1 ≤ K`) and satisfies
`(pdmIter J tol p₀ P (K + 1)).2.2 ≤ tol`, then its trajectory forms a valid `K`-step `IsPdmRun`. -/
theorem isPdmRun_of_pdmIter_terminates {P : Set E} {p₀ : E} (J : E → Finset E → ℝ) (tol : ℝ)
    (hP : Convex.IsPolytope P) (hp₀ : p₀ ∈ interior P) {K : ℕ} (hK : 1 ≤ K)
    (hact : ∀ n, 1 ≤ n → n < K → tol < (pdmIter J tol p₀ P (n + 1)).2.2)
    (hstop : (pdmIter J tol p₀ P (K + 1)).2.2 ≤ tol) :
    IsPdmRun P J tol p₀ K (fun n ↦ (pdmIter J tol p₀ P n).1)
      (fun n ↦ (pdmIter J tol p₀ P n).2.1) (pdmSelectedCell J p₀ P) := by
  have hseq := isPdmDivisionSeq_pdmDivisionSeq J hP hp₀
  have htol_le : ∀ m, 1 ≤ m → m ≤ K → tol < (pdmIter J tol p₀ P m).2.2 := fun m hm1 hmK ↦ by
    rcases eq_or_lt_of_le hm1 with rfl | hgt
    · simp
    · have h := hact (m - 1) (by omega) (by omega); rwa [show m - 1 + 1 = m by omega] at h
  have hsync : ∀ m, 1 ≤ m → m ≤ K + 1 →
      (pdmIter J tol p₀ P m).1 = pdmDivisionSeq J p₀ P m ∧
      (pdmIter J tol p₀ P m).2.1 = pdmConfigSeq p₀ (pdmSelectedCell J p₀ P) m := by
    intro m hm1 hmK; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    induction r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih =>
      have hr1 : 1 ≤ r + 1 := by omega
      obtain ⟨hD_eq, hγ_eq⟩ := ih hr1 (by omega)
      obtain ⟨hD', hγ', -⟩ := pdmIter_active_step J tol hr1 hD_eq hγ_eq
        (htol_le (r + 1) hr1 (by omega))
      exact ⟨hD', hγ'⟩
  have herr_eq : ∀ n, 1 ≤ n → n ≤ K →
      (pdmIter J tol p₀ P (n + 1)).2.2 =
        J (Convex.vertexBarycenter (pdmSelectedCell J p₀ P n)) (pdmIter J tol p₀ P n).2.1 :=
    fun n hn1 hnK ↦ (pdmIter_active_step J tol hn1 (hsync n hn1 (by omega)).1
      (hsync n hn1 (by omega)).2 (htol_le n hn1 hnK)).2.2
  refine ⟨hK, hp₀, rfl, rfl, fun n hn1 hnK ↦ ?_,
    fun n hn1 hlt ↦ herr_eq n hn1 hlt.le ▸ hact n hn1 hlt, herr_eq K hK le_rfl ▸ hstop⟩
  obtain ⟨hDn, hγn⟩ := hsync n hn1 (by omega)
  obtain ⟨hDn1, hγn1⟩ := hsync (n + 1) (by omega) (by omega)
  dsimp only
  exact ⟨by rw [hDn, hγn]; exact isPdmCellChoice_pdmDivisionSeq J hP hp₀ hn1,
    by rw [hDn1, hDn]; exact hseq.succ_eq hn1,
    by rw [hγn1, hγn]; exact coe_pdmConfigSeq_succ _ _ hn1⟩

private noncomputable def pdmTail (𝒬₀ : Set (Set E)) : ℕ → Set (Set E)
  | 0 => 𝒬₀
  | m + 1 => pdmRefineDivision (pdmTail 𝒬₀ m) (Classical.epsilon (· ∈ pdmTail 𝒬₀ m))

/-- Every finite `K`-step `IsPdmRun` on a convex polytope `P` extends to an infinite
`IsPdmDivisionSeq` agreeing with `(𝒟, D_sel)` across all steps `1 ≤ n ≤ K + 1`. -/
theorem IsPdmRun.exists_isPdmDivisionSeq_eq {P : Set E} {J : E → Finset E → ℝ} {tol : ℝ} {p₀ : E}
    {K : ℕ} {𝒟 : ℕ → Set (Set E)} {γ : ℕ → Finset E} {D_sel : ℕ → Set E}
    (hrun : IsPdmRun P J tol p₀ K 𝒟 γ D_sel) (hP : Convex.IsPolytope P) :
    ∃ (𝒟' : ℕ → Set (Set E)) (D_sel' : ℕ → Set E),
      IsPdmDivisionSeq P p₀ 𝒟' D_sel' ∧
        (∀ n, 1 ≤ n → n ≤ K + 1 → 𝒟' n = 𝒟 n) ∧
        (∀ n, 1 ≤ n → n ≤ K → D_sel' n = D_sel n) ∧
        (∀ n, 1 ≤ n → n ≤ K + 1 → γ n = pdmConfigSeq p₀ D_sel' n) := by
  have hdiv_init : ∀ n, 1 ≤ n → n ≤ K + 1 → Convex.IsProperPolytopeDivision P (𝒟 n) := by
    intro n hn1 hnK; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    induction m with
    | zero => rw [hrun.2.2.1]; exact hP.isProperPolytopeDivision_facetLinking hrun.2.1
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      obtain ⟨hc, hnext, -⟩ := hrun.2.2.2.2.1 (m + 1) hm1 (by omega)
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hnext, pdmRefineDivision_def]
      exact (ih hm1 (by omega)).refine_vertexBarycenter hc.mem
  have htail_div : ∀ m : ℕ, Convex.IsProperPolytopeDivision P (pdmTail (𝒟 (K + 1)) m) := by
    intro m; induction m with
    | zero => exact hdiv_init (K + 1) (by omega) le_rfl
    | succ m ih =>
      exact ih.refine_vertexBarycenter (Classical.epsilon_spec
        (nonempty_of_isProperPolytopeDivision ih ⟨p₀, interior_subset hrun.2.1⟩))
  let 𝒟' : ℕ → Set (Set E) := fun n ↦ if n ≤ K + 1 then 𝒟 n else pdmTail (𝒟 (K + 1)) (n - (K + 1))
  let D_sel' : ℕ → Set E := fun n ↦ if n ≤ K then D_sel n else Classical.epsilon (· ∈ 𝒟' n)
  have hK1 : 1 ≤ K := hrun.1
  have h1K1 : 1 ≤ K + 1 := by omega
  refine ⟨𝒟', D_sel', ⟨hrun.2.1, by simpa [𝒟', h1K1] using hrun.2.2.1, fun n hn1 ↦ ?_⟩,
    fun n _ hnK ↦ by simp [𝒟', hnK], fun n _ hnK ↦ by simp [D_sel', hnK], ?_⟩
  · by_cases hnK : n ≤ K
    · obtain ⟨hc, hnext, -⟩ := hrun.2.2.2.2.1 n hn1 hnK
      have hnK1 : n ≤ K + 1 := by omega
      have hn1K1 : n + 1 ≤ K + 1 := by omega
      simpa [𝒟', D_sel', hnK, hnK1, hn1K1] using And.intro hc.mem hnext
    · have hDn_eq : 𝒟' n = pdmTail (𝒟 (K + 1)) (n - (K + 1)) := by
        dsimp [𝒟']; split_ifs with hle
        · obtain rfl : n = K + 1 := by omega
          simp [pdmTail]
        · rfl
      have hne : (𝒟' n).Nonempty := hDn_eq ▸ nonempty_of_isProperPolytopeDivision
        (htail_div (n - (K + 1))) ⟨p₀, interior_subset hrun.2.1⟩
      have hDsel_eq : D_sel' n = Classical.epsilon (· ∈ 𝒟' n) := by simp [D_sel', hnK]
      have hn1_not : ¬ n + 1 ≤ K + 1 := by omega
      have hDn1_eq : 𝒟' (n + 1) = pdmTail (𝒟 (K + 1)) (n - (K + 1) + 1) := by
        simp [𝒟', hn1_not, show n + 1 - (K + 1) = n - (K + 1) + 1 by omega]
      exact ⟨hDsel_eq ▸ Classical.epsilon_spec hne, by rw [hDn1_eq, hDsel_eq, hDn_eq]; rfl⟩
  · intro n hn1 hnK; rw [hrun.eq_pdmConfigSeq hn1 hnK]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hmK : m + 1 ≤ K := by omega
      have hsel_m : D_sel' (m + 1) = D_sel (m + 1) := by simp [D_sel', hmK]
      rw [← Finset.coe_inj, coe_pdmConfigSeq_succ _ _ hm1, coe_pdmConfigSeq_succ _ _ hm1,
        ih hm1 (by omega), hsel_m]

/-- Along any `K`-step `IsPdmRun` on a convex polytope `P`, `𝒟 n` is a proper polytope division of
`P` for every `1 ≤ n ≤ K + 1`. -/
theorem IsPdmRun.isProperPolytopeDivision {P : Set E} {J : E → Finset E → ℝ} {tol : ℝ} {p₀ : E}
    {K : ℕ} {𝒟 : ℕ → Set (Set E)} {γ : ℕ → Finset E} {D_sel : ℕ → Set E}
    (hrun : IsPdmRun P J tol p₀ K 𝒟 γ D_sel) (hP : Convex.IsPolytope P) {n : ℕ}
    (hn1 : 1 ≤ n) (hnK : n ≤ K + 1) : Convex.IsProperPolytopeDivision P (𝒟 n) := by
  obtain ⟨𝒟', _, hseq, hD_eq, -, -⟩ := hrun.exists_isPdmDivisionSeq_eq hP
  rw [← hD_eq n hn1 hnK]; exact hseq.isProperPolytopeDivision hP hn1

/-- Along any `K`-step `IsPdmRun` on a convex polytope `P`, `γ n ∈ configSpaceN P n` for every
`1 ≤ n ≤ K + 1`. -/
theorem IsPdmRun.mem_configSpaceN {P : Set E} {J : E → Finset E → ℝ} {tol : ℝ} {p₀ : E}
    {K : ℕ} {𝒟 : ℕ → Set (Set E)} {γ : ℕ → Finset E} {D_sel : ℕ → Set E}
    (hrun : IsPdmRun P J tol p₀ K 𝒟 γ D_sel) (hP : Convex.IsPolytope P) {n : ℕ}
    (hn1 : 1 ≤ n) (hnK : n ≤ K + 1) : γ n ∈ configSpaceN P n := by
  obtain ⟨_, _, hseq, -, -, hγ_eq⟩ := hrun.exists_isPdmDivisionSeq_eq hP
  rw [hγ_eq n hn1 hnK]; exact hseq.pdmConfigSeq_mem_configSpaceN hP hn1
end Invariants

/-! ### 3. Main decomposition theorem, dimension dichotomy, $2d$ facet bound, and linear scaling -/

section MainTheoremAndScaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isPolytope_of_isSimplex {σ : Set E} (hσ : Convex.IsSimplex σ) :
    Convex.IsPolytope σ := by
  classical
  obtain ⟨_, s, rfl⟩ := PaperLib.Convex.isSimplex_iff.mp hσ
  refine Convex.isPolytope_iff.mpr ⟨Finset.univ.image s.points, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]

variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {P : Set E} {p₀ : E} {𝒟 : ℕ → Set (Set E)} {D_sel : ℕ → Set E}

/-- **General polytope PDM cell classification**: at every step `N ≥ 1` of an `IsPdmDivisionSeq`
on a convex polytope `P`, every cell `D ∈ 𝒟 N` is either a simplex or a $P$-boundary polytope. -/
theorem IsPdmDivisionSeq.isSimplex_or_mem_boundaryPolytopes
    (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel) (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N)
    {D : Set E} (hD : D ∈ 𝒟 N) : Convex.IsSimplex D ∨ D ∈ Convex.boundaryPolytopes P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m generalizing D with
  | zero =>
    rw [hseq.one_eq] at hD
    rcases eq_or_lt_of_le (Nat.one_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))) with hd1 | hd2
    · exact Or.inl (Convex.isSimplex_of_mem_facetLinking_of_finrank_eq_one hd1.symm hP
        hseq.mem_interior hD)
    · exact Or.inr (Convex.facetLinking_subset_boundaryPolytopes hd2 hP hseq.mem_interior hD)
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hseq.succ_eq hm1, mem_pdmRefineDivision_iff] at hD
    rcases hD with ⟨hD_old, -⟩ | hD_fl
    · exact ih hm1 hD_old
    · have hsel_cls := ih hm1 (hseq.mem_of_ge_one hm1)
      rw [Convex.mem_boundaryPolytopes_iff] at hsel_cls ⊢
      exact Convex.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_vertexBarycenter hP
        ⟨p₀, hseq.mem_interior⟩ hsel_cls hD_fl

/-- **General polytope PDM decomposition theorem**: at every step `N ≥ 1`, `𝒟 N = 𝒮 ∪ ℬ` for a
family `𝒮` of simplices and `ℬ ⊆ Convex.boundaryPolytopes P`. -/
theorem IsPdmDivisionSeq.exists_simplices_union_boundaryPolytopes
    (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel) (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N) :
    ∃ 𝒮 ℬ : Set (Set E), 𝒟 N = 𝒮 ∪ ℬ ∧
      (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧ ℬ ⊆ Convex.boundaryPolytopes P :=
  ⟨{D ∈ 𝒟 N | Convex.IsSimplex D}, {D ∈ 𝒟 N | D ∈ Convex.boundaryPolytopes P},
    Subset.antisymm (fun _ hD ↦ (hseq.isSimplex_or_mem_boundaryPolytopes hP hN hD).elim
      (fun hS ↦ Or.inl ⟨hD, hS⟩) fun hB ↦ Or.inr ⟨hD, hB⟩)
      (union_subset (fun _ h ↦ h.1) fun _ h ↦ h.1),
    fun _ h ↦ h.2, fun _ h ↦ h.2⟩

/-- **Low-dimensional simplex invariance (`1 ≤ Module.finrank ℝ E ≤ 2`)**: when
`Module.finrank ℝ E ≤ 2`, every cell in `𝒟 N` (`N ≥ 1`) is a simplex. -/
theorem IsPdmDivisionSeq.isSimplex_of_finrank_le_two (hd2 : Module.finrank ℝ E ≤ 2)
    (hseq : IsPdmDivisionSeq P p₀ 𝒟 D_sel) (hP : Convex.IsPolytope P) {N : ℕ} (hN : 1 ≤ N)
    {D : Set E} (hD : D ∈ 𝒟 N) : Convex.IsSimplex D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m generalizing D with
  | zero =>
    rw [hseq.one_eq] at hD
    exact Convex.isSimplex_of_mem_facetLinking_of_finrank_le_two
      (Nat.one_le_of_lt Module.finrank_pos) hd2 hP hseq.mem_interior hD
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hseq.succ_eq hm1, mem_pdmRefineDivision_iff] at hD
    rcases hD with ⟨hD_old, -⟩ | hD_fl
    · exact ih hm1 hD_old
    · have hσ := ih hm1 (hseq.mem_of_ge_one hm1)
      exact Convex.IsSimplex.isSimplex_of_mem_facetLinking hσ
        ((isPolytope_of_isSimplex hσ).vertexBarycenter_mem_interior hσ.nonempty_interior) hD_fl
end MainTheoremAndScaling

section HyperrectangleDivision

section BoxSeqProps
variable {d : ℕ} {l u : Fin d → ℝ} {p₀ : EuclideanSpace ℝ (Fin d)}
variable {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
variable {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- **Main polytope division theorem on Euclidean hyperrectangles**: for `1 ≤ d` and `N ≥ 1`,
`𝒟 N = 𝒮 ∪ ℬ` where `𝒮` is a family of simplices and
`ℬ ⊆ Convex.boundaryPolytopes (Convex.euclideanBox l u)`. -/
theorem main_theorem_polytope_division (hd : 1 ≤ d)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) {N : ℕ} (hN : 1 ≤ N) :
    ∃ 𝒮 ℬ : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒟 N = 𝒮 ∪ ℬ ∧ (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧
        ℬ ⊆ Convex.boundaryPolytopes (Convex.euclideanBox l u) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact hseq.exists_simplices_union_boundaryPolytopes (Convex.isPolytope_euclideanBox l u) hN

/-- For `1 ≤ d ≤ 2`, at every step `N ≥ 1` on `Convex.euclideanBox l u`, every cell in `𝒟 N` is a
simplex. -/
theorem isSimplex_of_mem_pdmDivision_euclideanBox_of_le_two (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) {N : ℕ} (hN : 1 ≤ N)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D ∈ 𝒟 N) : Convex.IsSimplex D := by
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  exact hseq.isSimplex_of_finrank_le_two (by simpa using hd2)
    (Convex.isPolytope_euclideanBox l u) hN hD

/-- **Uniform `2 * d` facet bound for hyperrectangle PDM divisions**: for `1 ≤ d`, `N ≥ 1`, and
`D ∈ 𝒟 N`, `(Convex.facets D).ncard ≤ 2 * d`. -/
theorem ncard_facets_le_two_mul_dim (hd : 1 ≤ d)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) {N : ℕ} (hN : 1 ≤ N)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D ∈ 𝒟 N) :
    (Convex.facets D).ncard ≤ 2 * d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hl := Convex.nonempty_interior_euclideanBox_iff.mp ⟨p₀, hseq.mem_interior⟩
  exact Convex.ncard_facets_le_two_mul_of_isSimplex_or_mem_boundaryPolytopes hd hl
    (hseq.isSimplex_or_mem_boundaryPolytopes (Convex.isPolytope_euclideanBox l u) hN hD)

/-- At step `1` on `Convex.euclideanBox l u`, `(𝒟 1).ncard = 2 * d`. -/
theorem ncard_pdmDivision_one_euclideanBox
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) : (𝒟 1).ncard = 2 * d := by
  have hl := Convex.nonempty_interior_euclideanBox_iff.mp ⟨p₀, hseq.mem_interior⟩
  rw [hseq.one_eq, (Convex.isPolytope_euclideanBox l u).ncard_facetLinking_eq hseq.mem_interior,
    Convex.ncard_facets_euclideanBox hl]

/-- One-step cell-count growth bound `(𝒟 (N + 1)).ncard ≤ (𝒟 N).ncard + (2 * d - 1)` (`1 ≤ d`,
`1 ≤ N`). -/
theorem ncard_pdmDivision_succ_le_euclideanBox (hd : 1 ≤ d)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) {N : ℕ} (hN : 1 ≤ N) :
    (𝒟 (N + 1)).ncard ≤ (𝒟 N).ncard + (2 * d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrec := hseq.ncard_succ_add_one (Convex.isPolytope_euclideanBox l u) hN
  have hfac := ncard_facets_le_two_mul_dim hd hseq hN (hseq.mem_of_ge_one hN)
  omega

/-- **Linear-in-dimension sample-count scaling at step `N ≥ 1`** (`1 ≤ d`):
`(𝒟 N).ncard ≤ 2 * d + (N - 1) * (2 * d - 1)` and `(𝒟 N).ncard ≤ 2 * d * N`. -/
theorem ncard_pdmDivision_le_linear_euclideanBox (hd : 1 ≤ d)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) {N : ℕ} (hN : 1 ≤ N) :
    (𝒟 N).ncard ≤ 2 * d + (N - 1) * (2 * d - 1) ∧ (𝒟 N).ncard ≤ 2 * d * N := by
  have hsharp : (𝒟 N).ncard ≤ 2 * d + (N - 1) * (2 * d - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    induction m with
    | zero => simp [ncard_pdmDivision_one_euclideanBox hseq]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep := ncard_pdmDivision_succ_le_euclideanBox hd hseq hm1
      have hprev := ih hm1
      simp only [Nat.add_sub_cancel_right] at hprev ⊢
      calc (𝒟 (m + 1 + 1)).ncard ≤ (𝒟 (m + 1)).ncard + (2 * d - 1) := hstep
        _ ≤ 2 * d + m * (2 * d - 1) + (2 * d - 1) := Nat.add_le_add_right hprev _
        _ = 2 * d + (m + 1) * (2 * d - 1) := by ring
  refine ⟨hsharp, hsharp.trans ?_⟩
  calc 2 * d + (N - 1) * (2 * d - 1)
      ≤ 2 * d + (N - 1) * (2 * d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = 2 * d * N := by cases N with | zero => omega | succ m => simp; ring

/-- **Cumulative linear-in-dimension barycenter evaluation bound across steps `1 .. N`**:
`∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard ≤ d * N * (N + 1)`. -/
theorem sum_ncard_pdmDivision_le_euclideanBox (hd : 1 ≤ d)
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard ≤ d * N * (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hstep := (ncard_pdmDivision_le_linear_euclideanBox hd hseq (by omega : 1 ≤ m + 1)).2
    rw [hIcc, Finset.sum_insert hnot]
    calc (𝒟 (m + 1)).ncard + ∑ k ∈ Finset.Icc 1 m, (𝒟 k).ncard
        ≤ 2 * d * (m + 1) + d * m * (m + 1) := Nat.add_le_add hstep ih
      _ = d * (m + 1) * (m + 2) := by ring
end BoxSeqProps

/-- Decomposition, `2 * d` facet bound, and `2 * d * n` sample-count bound along any `K`-step
`IsPdmRun` on `Convex.euclideanBox l u` (`1 ≤ d`, `1 ≤ n ≤ K + 1`). -/
theorem IsPdmRun.hyperrectangle_division_and_scaling {d : ℕ} (hd : 1 ≤ d) {l u : Fin d → ℝ}
    {J : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) → ℝ} {tol : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ} {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {γ : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hrun : IsPdmRun (Convex.euclideanBox l u) J tol p₀ K 𝒟 γ D_sel) {n : ℕ}
    (hn1 : 1 ≤ n) (hnK : n ≤ K + 1) :
    (∃ 𝒮 ℬ : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒟 n = 𝒮 ∪ ℬ ∧ (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧
        ℬ ⊆ Convex.boundaryPolytopes (Convex.euclideanBox l u)) ∧
      (∀ D ∈ 𝒟 n, (Convex.facets D).ncard ≤ 2 * d) ∧ (𝒟 n).ncard ≤ 2 * d * n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨𝒟', _, hseq, hD_eq, -, -⟩ :=
    hrun.exists_isPdmDivisionSeq_eq (Convex.isPolytope_euclideanBox l u)
  rw [← hD_eq n hn1 hnK]
  exact ⟨main_theorem_polytope_division hd hseq hn1,
    fun D hD ↦ ncard_facets_le_two_mul_dim hd hseq hn1 hD,
    (ncard_pdmDivision_le_linear_euclideanBox hd hseq hn1).2⟩

/-- Decomposition, `2 * d` facet bound, and `2 * d * N` sample-count bound at every step `N ≥ 1` of
the executable `pdmIter` trajectory on `Convex.euclideanBox l u` (`1 ≤ d`). -/
theorem pdmIter_hyperrectangle_division_and_scaling {d : ℕ} (hd : 1 ≤ d) {l u : Fin d → ℝ}
    (J : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) → ℝ) (tol : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ interior (Convex.euclideanBox l u))
    {N : ℕ} (hN : 1 ≤ N) :
    let 𝒬 := (pdmIter J tol p₀ (Convex.euclideanBox l u) N).1
    (∃ 𝒮 ℬ : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒬 = 𝒮 ∪ ℬ ∧ (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧
        ℬ ⊆ Convex.boundaryPolytopes (Convex.euclideanBox l u)) ∧
      (∀ D ∈ 𝒬, (Convex.facets D).ncard ≤ 2 * d) ∧ 𝒬.ncard ≤ 2 * d * N := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hseq := isPdmDivisionSeq_pdmDivisionSeq J (Convex.isPolytope_euclideanBox l u) hp₀
  obtain ⟨M, hM1, hMN, hD_eq, -⟩ := exists_eq_pdmDivisionSeq_of_pdmIter J tol hN
  dsimp only; rw [hD_eq]
  exact ⟨main_theorem_polytope_division hd hseq hM1,
    fun D hD ↦ ncard_facets_le_two_mul_dim hd hseq hM1 hD,
    ((ncard_pdmDivision_le_linear_euclideanBox hd hseq hM1).2).trans
      (Nat.mul_le_mul_left (2 * d) hMN)⟩

/-- **`3`-dimensional hyperrectangle PDM shape theorem**: on `EuclideanSpace ℝ (Fin 3)`, for any
`IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel`, `(𝒟 1).ncard = 6` with all `6` cells
`5`-vertex non-simplex boundary polytopes, while `(𝒟 2).ncard = 10` and `𝒟 2` contains **both** a
`5`-vertex non-simplex boundary polytope (square pyramid) **and** a `4`-vertex `3`-simplex. -/
theorem pdmDivision_shapes_fin_three {l u : Fin 3 → ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 3)))} {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel) :
    let P := Convex.euclideanBox l u
    (𝒟 1).ncard = 6 ∧
      (∀ D ∈ 𝒟 1, (D.extremePoints ℝ).ncard = 5 ∧
        D ∈ Convex.boundaryPolytopes P ∧ ¬ Convex.IsSimplex D) ∧
      (𝒟 2).ncard = 10 ∧
      (∃ Q ∈ 𝒟 2, (Q.extremePoints ℝ).ncard = 5 ∧
        Q ∈ Convex.boundaryPolytopes P ∧ ¬ Convex.IsSimplex Q) ∧
      (∃ T ∈ 𝒟 2, (T.extremePoints ℝ).ncard = 4 ∧ Convex.IsSimplex T) := by
  intro P
  have hl := Convex.nonempty_interior_euclideanBox_iff.mp ⟨p₀, hseq.mem_interior⟩
  have hP := Convex.isPolytope_euclideanBox l u
  obtain ⟨hcard6, hall1⟩ :=
    Convex.isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_fin_three hl hseq.mem_interior
  have hD1_eq : 𝒟 1 = Convex.facetLinking p₀ (Convex.euclideanBox l u) := hseq.one_eq
  obtain ⟨F, hF_mem, hDsel1_eq⟩ :=
    Convex.mem_facetLinking_iff.mp (hD1_eq ▸ hseq.mem_of_ge_one le_rfl)
  have hF_fac := Convex.mem_facets_iff.mp hF_mem
  have hF_iter1 : F ∈ Convex.iteratedSubfacets 1 (Convex.euclideanBox l u) := by
    rwa [Convex.iteratedSubfacets_one]
  have hF_ncard4 : (Convex.facets F).ncard = 4 := by
    simpa using Convex.ncard_facets_of_mem_iteratedSubfacets_euclideanBox hl (by decide) hF_iter1
  have hfac_Dsel1 : Convex.facets (D_sel 1) =
      insert F ((fun G ↦ convexHull ℝ (insert p₀ G)) '' Convex.facets F) := by
    rw [← hDsel1_eq, Convex.pyramid_def]
    exact Convex.facets_conv_point_facet_of_two_le (by simp) hP hF_mem hseq.mem_interior
  have hF_not_img : F ∉ (fun G ↦ convexHull ℝ (insert p₀ G)) '' Convex.facets F := by
    rintro ⟨G, _, hGF⟩
    exact hF_fac.notMem_affineSpan_of_mem_interior hseq.mem_interior
      (subset_affineSpan ℝ F (hGF ▸ subset_convexHull ℝ _ (mem_insert p₀ G)))
  have hinj_img : Set.InjOn (fun G : Set (EuclideanSpace ℝ (Fin 3)) ↦ convexHull ℝ (insert p₀ G))
      (Convex.facets F) := fun G₁ hG₁ G₂ hG₂ heq ↦ by
    have hF_poly := hP.of_isFace (Convex.isFacet_iff.mp hF_fac).1
    have hFne := (Convex.isFacet_iff.mp hF_fac).2.1
    have hp₀_not := hF_fac.notMem_affineSpan_of_mem_interior hseq.mem_interior
    have h1 := Convex.pyramid_inter_base_eq hFne hp₀_not
      (Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₁)).1.subset
      ((Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₁)).1.convex hF_poly.convex)
    have h2 := Convex.pyramid_inter_base_eq hFne hp₀_not
      (Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₂)).1.subset
      ((Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₂)).1.convex hF_poly.convex)
    rw [Convex.pyramid_def] at h1 h2
    exact h1.symm.trans ((congrArg (· ∩ F) heq).trans h2)
  have hDsel1_facets5 : (Convex.facets (D_sel 1)).ncard = 5 := by
    have hF_poly := hP.of_isFace (Convex.isFacet_iff.mp hF_fac).1
    rw [hfac_Dsel1, Set.ncard_insert_of_notMem hF_not_img (hF_poly.facets_finite.image _),
      hinj_img.ncard_image, hF_ncard4]
  have hD1_6 : (𝒟 1).ncard = 6 := hD1_eq.symm ▸ hcard6
  have hcard10 : (𝒟 2).ncard = 10 := by
    have hrec : (𝒟 2).ncard + 1 = (𝒟 1).ncard + (Convex.facets (D_sel 1)).ncard :=
      hseq.ncard_succ_add_one hP le_rfl
    rw [hD1_6, hDsel1_facets5] at hrec; omega
  let b₁ := Convex.vertexBarycenter (D_sel 1)
  have hdiv1 := hseq.isProperPolytopeDivision hP le_rfl
  have hb₁_int :=
    (hdiv1.isPolytope_of_mem (hseq.mem_of_ge_one le_rfl)).vertexBarycenter_mem_interior
      (hdiv1.nonempty_interior_of_mem (hseq.mem_of_ge_one le_rfl))
  obtain ⟨Q, hQ_sdiff⟩ : (𝒟 1 \ {D_sel 1}).Nonempty := Set.nonempty_of_ncard_ne_zero <| by
    have hs := Set.ncard_sdiff_singleton_add_one (hseq.mem_of_ge_one le_rfl) hdiv1.finite
    rw [hD1_6] at hs; omega
  have hQ_mem2 : Q ∈ 𝒟 2 := by
    rw [hseq.succ_eq le_rfl, mem_pdmRefineDivision_iff]
    exact Or.inl ⟨hQ_sdiff.1, mem_singleton_iff.not.mp hQ_sdiff.2⟩
  have hQ_props := hall1 Q (hD1_eq ▸ hQ_sdiff.1)
  obtain ⟨G, hG_mem⟩ : (Convex.facets F).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let H := Convex.pyramid G p₀
  have hH_fac : H ∈ Convex.facets (D_sel 1) := by
    rw [hfac_Dsel1]; exact Or.inr ⟨G, hG_mem, (Convex.pyramid_def G p₀).symm⟩
  let T := Convex.pyramid H b₁
  have hT_mem2 : T ∈ 𝒟 2 := by
    rw [hseq.succ_eq le_rfl, mem_pdmRefineDivision_iff]
    exact Or.inr (Convex.mem_facetLinking_iff.mpr ⟨H, hH_fac, rfl⟩)
  have hG_iter2 : G ∈ Convex.iteratedSubfacets 2 (Convex.euclideanBox l u) :=
    Convex.mem_iteratedSubfacets_succ_iff.mpr ⟨F, hF_iter1, Convex.mem_facets_iff.mp hG_mem⟩
  have hG_facets2 : (Convex.facets G).ncard = 2 := by
    simpa using Convex.ncard_facets_of_mem_iteratedSubfacets_euclideanBox hl (by decide) hG_iter2
  have hG_kface1 : Convex.IsKFace (Convex.euclideanBox l u) 1 G := by
    have hPne := Convex.nonempty_euclideanBox_iff.mpr fun i ↦ (hl i).le
    have hPdim := (Convex.affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl
    have hk := (hP.mem_iteratedSubfacets_iff_isKFace hPne (by rw [hPdim]; decide)).mp hG_iter2
    rwa [hPdim, Fintype.card_fin] at hk
  obtain ⟨hPG, hGne, hGdim⟩ := Convex.isKFace_iff.mp hG_kface1
  have hG_poly := hP.of_isFace hPG
  have hG_fc0 : Convex.faceCount G 0 = 2 := by
    rw [Convex.faceCount_def, ← hG_facets2, Convex.facets_def, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)
    rw [Set.mem_ofPred_eq, Convex.isFacet_iff_isKFace_sub_one (by rw [hGdim]), hGdim]
  have hp₀G : p₀ ∉ affineSpan ℝ G := fun hmem ↦
    hF_fac.notMem_affineSpan_of_mem_interior hseq.mem_interior
      (affineSpan_mono ℝ (Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG_mem)).1.subset hmem)
  have hb₁H := (Convex.mem_facets_iff.mp hH_fac).notMem_affineSpan_of_mem_interior hb₁_int
  have hH_poly := Convex.isPolytope_pyramid hG_poly p₀
  have hT_poly := Convex.isPolytope_pyramid hH_poly b₁
  have hT_fc0 : Convex.faceCount T 0 = 4 := by
    rw [Convex.faceCount_pyramid_zero hH_poly ⟨p₀, Convex.apex_mem_pyramid G p₀⟩ hb₁H,
      Convex.faceCount_pyramid_zero hG_poly hGne hp₀G, hG_fc0]
  have hT_ext4 : (T.extremePoints ℝ).ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← Convex.faceCount_zero_eq_card_extremePoints hT_poly, hT_fc0]
  have hT_simp : Convex.IsSimplex T :=
    (hT_poly.isSimplex_iff_ncard_extremePoints_eq_finrank_add_one
      ⟨b₁, Convex.apex_mem_pyramid H b₁⟩
      ((Convex.mem_facets_iff.mp hH_fac).affineDim_pyramid_of_mem_interior hb₁_int)).mpr
      (by rw [finrank_euclideanSpace_fin, hT_ext4])
  refine ⟨hD1_6, fun D hD ↦ ?_, hcard10,
    ⟨Q, hQ_mem2, hQ_props.1, Convex.mem_boundaryPolytopes_iff.mpr hQ_props.2.1, hQ_props.2.2⟩,
    ⟨T, hT_mem2, hT_ext4, hT_simp⟩⟩
  obtain ⟨hc5, hb, hns⟩ := hall1 D (hD1_eq ▸ hD)
  exact ⟨hc5, Convex.mem_boundaryPolytopes_iff.mpr hb, hns⟩
end HyperrectangleDivision

/-! ### 4. Step-error oscillation witness and `[Nontrivial]` non-vacuity witnesses -/

section OscillationAndWitnesses

/-- The vertex barycenter of any nondegenerate segment `Convex.pyramid {u} v` (`v ≠ u`) in a
finite-dimensional real normed space is the midpoint `(2 : ℝ)⁻¹ • (u + v)`. -/
theorem vertexBarycenter_pyramid_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u v : E} (hvu : v ≠ u) :
    Convex.vertexBarycenter (Convex.pyramid {u} v) = (2 : ℝ)⁻¹ • (u + v) := by
  classical
  let S := Convex.pyramid {u} v
  have hS := Convex.isPolytope_pyramid (Convex.isPolytope_singleton u) v
  have hv_not : v ∉ affineSpan ℝ ({u} : Set E) := fun hmem ↦ by
    have hsub := AffineSubspace.vsub_mem_direction hmem
      (subset_affineSpan ℝ ({u} : Set E) (mem_singleton u))
    rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub
    exact hvu hsub
  have hdim1 : Convex.affineDim S = 1 := by
    rw [Convex.affineDim_pyramid (singleton_nonempty u) hv_not, Convex.affineDim_singleton]
  have hext : (({u, v} : Finset E) : Set E) = S.extremePoints ℝ := by
    ext w
    have hk : w ∈ S.extremePoints ℝ ↔ Convex.IsKFace S 0 {w} :=
      ⟨fun hw ↦ hS.isKFace_zero_iff.mpr ⟨w, hw, rfl⟩,
       fun h0 ↦ by
         obtain ⟨z, hz, hzw⟩ := hS.isKFace_zero_iff.mp h0
         exact (singleton_eq_singleton_iff.mp hzw) ▸ hz⟩
    rw [hk, ← (show Convex.affineDim S - 1 = 0 by omega),
      ← Convex.isFacet_iff_isKFace_sub_one (by omega), ← Convex.mem_facets_iff]
    dsimp [S]; rw [Convex.facets_pyramid_singleton hvu]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      singleton_eq_singleton_iff]
  rw [Convex.vertexBarycenter_eq_smul_sum hext ⟨u, by simp⟩, Finset.card_pair hvu.symm,
    Finset.sum_pair hvu.symm]
  norm_num

private noncomputable abbrev pt1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ t

private lemma dist_euclidean_fin_one (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x.ofLp 0 - y.ofLp 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Concrete `2`-Lipschitz GSM objective on `[0, 1] ⊂ EuclideanSpace ℝ (Fin 1)` exhibiting strict
step-error increase under adaptive PDM refinement. -/
noncomputable def pdmOscObjective (p : EuclideanSpace ℝ (Fin 1))
    (γ : Finset (EuclideanSpace ℝ (Fin 1))) : ℝ :=
  min (max 0 (2 * p.ofLp 0 - 23 / 16)) (cappedConfigDist 2 p γ)
theorem pdmOscObjective_def (p : EuclideanSpace ℝ (Fin 1))
    (γ : Finset (EuclideanSpace ℝ (Fin 1))) :
    pdmOscObjective p γ = min (max 0 (2 * p.ofLp 0 - 23 / 16)) (cappedConfigDist 2 p γ) := rfl

/-- `pdmOscObjective` satisfies all four `IsGsmObjective` axioms with Lipschitz constant `2` on
`Convex.euclideanBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)`. -/
theorem isGsmObjective_pdmOscObjective :
    IsGsmObjective (Convex.euclideanBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1))
      pdmOscObjective 2 := by
  let P := Convex.euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  have hdiam : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 2 := fun x hx y hy ↦ by
    have hx0 : 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 := (Convex.mem_euclideanBox_iff.mp hx) 0
    have hy0 : 0 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 1 := (Convex.mem_euclideanBox_iff.mp hy) 0
    have h1 : |x.ofLp 0 - y.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [dist_euclidean_fin_one]; linarith
  have hcap : IsGsmObjective P (cappedConfigDist 2) 1 :=
    isGsmObjective_cappedConfigDist (by norm_num) hdiam
  refine ⟨fun p hp γ hγ ↦ le_min (le_max_left _ _) (hcap.nonneg p hp γ hγ),
    fun γ hγ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_,
    fun γ hγ p hp ↦ by rw [pdmOscObjective, hcap.vanish_mem γ hγ p hp,
      min_eq_right (le_max_left _ _)],
    fun p hp γ₁ γ₂ hγ₂ hsub ↦ min_le_min_left _ (hcap.antitone_config p hp hγ₂ hsub)⟩
  simp only [NNReal.coe_ofNat, Real.dist_eq, pdmOscObjective]
  let wx := max (0 : ℝ) (2 * x.ofLp 0 - 23 / 16)
  let wy := max (0 : ℝ) (2 * y.ofLp 0 - 23 / 16)
  have hosc : |wx - wy| ≤ 2 * dist x y := by
    rw [dist_euclidean_fin_one]; dsimp [wx, wy]; refine abs_le.mpr ⟨?_, ?_⟩
    · cases le_total 0 (2 * y.ofLp 0 - 23 / 16) with
      | inl hy0 =>
        rw [max_eq_right hy0]
        linarith [le_max_right 0 (2 * x.ofLp 0 - 23 / 16), neg_abs_le (x.ofLp 0 - y.ofLp 0)]
      | inr hy0 =>
        rw [max_eq_left hy0]
        linarith [le_max_left 0 (2 * x.ofLp 0 - 23 / 16), abs_nonneg (x.ofLp 0 - y.ofLp 0)]
    · cases le_total 0 (2 * x.ofLp 0 - 23 / 16) with
      | inl hx0 =>
        rw [max_eq_right hx0]
        linarith [le_max_right 0 (2 * y.ofLp 0 - 23 / 16), le_abs_self (x.ofLp 0 - y.ofLp 0)]
      | inr hx0 =>
        rw [max_eq_left hx0]
        linarith [le_max_left 0 (2 * y.ofLp 0 - 23 / 16), abs_nonneg (x.ofLp 0 - y.ofLp 0)]
  have hcd : |cappedConfigDist 2 x γ - cappedConfigDist 2 y γ| ≤ 2 * dist x y := by
    have h1 := abs_sub_gsmObjective_le (J := cappedConfigDist 2) (L_J := 1) hγ hx hy
    simp only [NNReal.coe_one, one_mul] at h1; linarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨hosc_l, hosc_u⟩ := abs_le.mp hosc; obtain ⟨hcd_l, hcd_u⟩ := abs_le.mp hcd
  change |min wx _ - min wy _| ≤ _; refine abs_le.mpr ⟨?_, ?_⟩
  · have hle : min wy (cappedConfigDist 2 y γ) - 2 * dist x y ≤ min wx (cappedConfigDist 2 x γ) :=
      le_min (by linarith [min_le_left wy (cappedConfigDist 2 y γ)])
        (by linarith [min_le_right wy (cappedConfigDist 2 y γ)])
    linarith
  · have hle : min wx (cappedConfigDist 2 x γ) - 2 * dist x y ≤ min wy (cappedConfigDist 2 y γ) :=
      le_min (by linarith [min_le_left wx (cappedConfigDist 2 x γ)])
        (by linarith [min_le_right wx (cappedConfigDist 2 x γ)])
    linarith

private lemma pt1_ne {a b : ℝ} (h : a ≠ b) : pt1 a ≠ pt1 b := fun heq ↦
  h (congrFun (congrArg WithLp.ofLp heq) 0)

private lemma barycenter_pt1 {a b : ℝ} (hab : b ≠ a) :
    Convex.vertexBarycenter (Convex.pyramid {pt1 a} (pt1 b)) = pt1 ((a + b) / 2) := by
  rw [vertexBarycenter_pyramid_singleton (pt1_ne hab)]; ext i; fin_cases i; simp; ring

private lemma lowerSlice_fin_one :
    Convex.euclideanBoxLowerSlice (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 1) 0 = {pt1 0} := by
  ext x; simp only [Convex.mem_euclideanBoxLowerSlice_iff, Convex.mem_euclideanBox_iff,
    mem_singleton_iff, Unique.forall_iff, Fin.default_eq_zero]
  exact ⟨fun ⟨_, hx0⟩ ↦ by ext i; fin_cases i; exact hx0, fun h ↦ by subst h; simp⟩

private lemma upperSlice_fin_one :
    Convex.euclideanBoxUpperSlice (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 1) 0 = {pt1 1} := by
  ext x; simp only [Convex.mem_euclideanBoxUpperSlice_iff, Convex.mem_euclideanBox_iff,
    mem_singleton_iff, Unique.forall_iff, Fin.default_eq_zero]
  exact ⟨fun ⟨_, hx1⟩ ↦ by ext i; fin_cases i; exact hx1, fun h ↦ by subst h; simp⟩

private lemma pdmOscObjective_eq_zero_of_le {t : ℝ} (ht : t ≤ 5 / 8)
    {γ : Finset (EuclideanSpace ℝ (Fin 1))} (hne : γ.Nonempty) : pdmOscObjective (pt1 t) γ = 0 := by
  have hw0 : max (0 : ℝ) (2 * (pt1 t).ofLp 0 - 23 / 16) = 0 := max_eq_left (by simp; linarith)
  have hnn : 0 ≤ cappedConfigDist 2 (pt1 t) γ := by
    rw [cappedConfigDist_of_nonempty 2 _ hne]; exact Finset.le_inf' hne _ fun _ _ ↦ dist_nonneg
  rw [pdmOscObjective, hw0, min_eq_left hnn]

/-- **Step-error non-monotonicity (oscillation) of PDM**: on
`P = Convex.euclideanBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)` in `EuclideanSpace ℝ (Fin 1)`
starting from `p₀ = 1 / 2 ∈ interior P`, `pdmOscObjective` has step-`1` maximum barycenter error
`1 / 16` and step-`2` maximum barycenter error `1 / 8`, so the selected step error **strictly
increases** (`1 / 16 < 1 / 8`). -/
theorem pdmOscObjective_step_error_strictly_increases
    {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin 1))}
    (hseq : IsPdmDivisionSeq (Convex.euclideanBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 𝒟 D_sel)
    (hc1 : IsPdmCellChoice (𝒟 1) pdmOscObjective
      (pdmConfigSeq (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) D_sel 1) (D_sel 1))
    (hc2 : IsPdmCellChoice (𝒟 2) pdmOscObjective
      (pdmConfigSeq (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) D_sel 2) (D_sel 2)) :
    let p₀ := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
    let γ := pdmConfigSeq p₀ D_sel
    pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) = 1 / 16 ∧
      pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2) = 1 / 8 ∧
      pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) <
        pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2) := by
  intro p₀ γ
  have hl : ∀ i : Fin 1, (fun _ : Fin 1 ↦ (0 : ℝ)) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i :=
    fun _ ↦ zero_lt_one
  have hfacP :
      Convex.facets (Convex.euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 1)) =
        {{pt1 0}, {pt1 1}} := by
    rw [Convex.facets_euclideanBox_eq hl]
    ext S; simp [Fin.exists_fin_one, lowerSlice_fin_one, upperSlice_fin_one]
  let C_L := Convex.pyramid {pt1 0} p₀; let C_R := Convex.pyramid {pt1 1} p₀
  have hD1 : 𝒟 1 = {C_L, C_R} := by rw [hseq.one_eq, Convex.facetLinking_def, hfacP, image_pair]
  have hb_L : Convex.vertexBarycenter C_L = pt1 (1 / 4) := by
    simpa [C_L, p₀] using (barycenter_pt1 (a := 0) (b := 1 / 2) (by norm_num)).trans
      (congrArg pt1 (by norm_num))
  have hb_R : Convex.vertexBarycenter C_R = pt1 (3 / 4) := by
    simpa [C_R, p₀] using (barycenter_pt1 (a := 1) (b := 1 / 2) (by norm_num)).trans
      (congrArg pt1 (by norm_num))
  have hγ1 : γ 1 = {p₀} := pdmConfigSeq_one p₀ D_sel
  have hval_L1 := pdmOscObjective_eq_zero_of_le (t := 1 / 4) (by norm_num)
    (Finset.singleton_nonempty p₀)
  have hval_R1 : pdmOscObjective (pt1 (3 / 4)) {p₀} = 1 / 16 := by
    have hcap : cappedConfigDist 2 (pt1 (3 / 4)) {p₀} = 1 / 4 := by
      rw [cappedConfigDist_of_nonempty 2 _ (Finset.singleton_nonempty p₀), Finset.inf'_singleton,
        dist_euclidean_fin_one]; simp [p₀]; norm_num
    rw [pdmOscObjective, hcap]; simp; norm_num
  have hCR_mem1 : C_R ∈ 𝒟 1 := by rw [hD1]; exact Or.inr (mem_singleton C_R)
  have hDsel1_eq : D_sel 1 = C_R := by
    have hmem := hc1.mem; rw [hD1] at hmem
    rcases hmem with hL | hR
    · have hle := hc1.le_of_mem hCR_mem1
      change pdmOscObjective (Convex.vertexBarycenter C_R) (γ 1) ≤
        pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) at hle
      rw [hL, hb_R, hb_L, hγ1, hval_R1, hval_L1] at hle; norm_num at hle
    · exact mem_singleton_iff.mp hR
  have herr1 : pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) = 1 / 16 := by
    rw [hDsel1_eq, hb_R, hγ1, hval_R1]
  have hfac_CR : Convex.facets C_R = {{pt1 1}, {p₀}} :=
    Convex.facets_pyramid_singleton (pt1_ne (by norm_num : (1 / 2 : ℝ) ≠ 1))
  let C_M := Convex.pyramid {p₀} (pt1 (3 / 4)); let C_F := Convex.pyramid {pt1 1} (pt1 (3 / 4))
  have hFL_CR : Convex.facetLinking (pt1 (3 / 4)) C_R = {C_F, C_M} := by
    rw [Convex.facetLinking_def, hfac_CR, image_pair]
  have hCF_mem2 : C_F ∈ 𝒟 2 := by
    rw [hseq.succ_eq le_rfl, mem_pdmRefineDivision_iff, hDsel1_eq, hb_R, hFL_CR]
    exact Or.inr (Or.inl rfl)
  have hb_M : Convex.vertexBarycenter C_M = pt1 (5 / 8) := by
    simpa [C_M, p₀] using (barycenter_pt1 (a := 1 / 2) (b := 3 / 4) (by norm_num)).trans
      (congrArg pt1 (by norm_num))
  have hb_F : Convex.vertexBarycenter C_F = pt1 (7 / 8) := by
    simpa [C_F] using (barycenter_pt1 (a := 1) (b := 3 / 4) (by norm_num)).trans
      (congrArg pt1 (by norm_num))
  have hγ2_mem (q : EuclideanSpace ℝ (Fin 1)) : q ∈ γ 2 ↔ q = pt1 (3 / 4) ∨ q = p₀ := by
    change q ∈ pdmConfigSeq p₀ D_sel (1 + 1) ↔ _
    rw [mem_pdmConfigSeq_succ_iff le_rfl, hDsel1_eq, hb_R, pdmConfigSeq_one, Finset.mem_singleton]
  have hne2 : (γ 2).Nonempty := ⟨pt1 (3 / 4), (hγ2_mem _).mpr (Or.inl rfl)⟩
  have hval_F2 : pdmOscObjective (pt1 (7 / 8)) (γ 2) = 1 / 8 := by
    have hmem34 : pt1 (3 / 4) ∈ γ 2 := (hγ2_mem _).mpr (Or.inl rfl)
    have hcap : cappedConfigDist 2 (pt1 (7 / 8)) (γ 2) = 1 / 8 := by
      rw [cappedConfigDist_of_nonempty 2 _ hne2]
      refine le_antisymm ?_ (Finset.le_inf' hne2 _ fun q hq ↦ ?_)
      · refine (Finset.inf'_le (fun q ↦ dist (pt1 (7 / 8)) q) hmem34).trans_eq ?_
        rw [dist_euclidean_fin_one]; simp; norm_num
      · rcases (hγ2_mem q).mp hq with rfl | rfl <;>
          (rw [dist_euclidean_fin_one]; simp [p₀]; norm_num)
    rw [pdmOscObjective, hcap]; simp; norm_num
  have herr2_ge : 1 / 8 ≤ pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2) := by
    have hle := hc2.le_of_mem hCF_mem2
    change pdmOscObjective (Convex.vertexBarycenter C_F) (γ 2) ≤ _ at hle
    rwa [hb_F, hval_F2] at hle
  have herr2_le : pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2) ≤ 1 / 8 := by
    have hmem := hc2.mem
    rw [hseq.succ_eq le_rfl, mem_pdmRefineDivision_iff, hDsel1_eq, hb_R, hFL_CR, hD1] at hmem
    rcases hmem with ⟨hL | hCR, hne⟩ | (hCF | hCM)
    · rw [hL, hb_L, pdmOscObjective_eq_zero_of_le (by norm_num) hne2]; norm_num
    · exact False.elim (hne (mem_singleton_iff.mp hCR))
    · rw [hCF, hb_F, hval_F2]
    · rw [mem_singleton_iff.mp hCM, hb_M, pdmOscObjective_eq_zero_of_le le_rfl hne2]; norm_num
  exact ⟨herr1, le_antisymm herr2_le herr2_ge, by linarith⟩

/-- Bundled `[Nontrivial]` non-vacuity, non-tautology, and oscillation witnesses on
`[0, 1] ⊂ EuclideanSpace ℝ (Fin 1)` for `IsPdmCellChoice`, `IsPdmDivisionSeq`, `IsPdmRun`, and
`pdmOscObjective`. -/
theorem exists_pdm_oscillation_and_run_witnesses :
    let P : Set (EuclideanSpace ℝ (Fin 1)) :=
      Convex.euclideanBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
    let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
    let 𝒟 := pdmDivisionSeq pdmOscObjective p₀ P
    let D_sel := pdmSelectedCell pdmOscObjective p₀ P
    let γ := pdmConfigSeq p₀ D_sel
    IsGsmObjective P pdmOscObjective 2 ∧
      IsPdmDivisionSeq P p₀ 𝒟 D_sel ∧
      ¬ IsPdmDivisionSeq P p₀ (fun _ ↦ ∅) (fun _ ↦ ∅) ∧
      (∃ C_good C_bad : Set (EuclideanSpace ℝ (Fin 1)),
        C_good ∈ 𝒟 1 ∧ C_bad ∈ 𝒟 1 ∧ IsPdmCellChoice (𝒟 1) pdmOscObjective (γ 1) C_good ∧
          ¬ IsPdmCellChoice (𝒟 1) pdmOscObjective (γ 1) C_bad) ∧
      pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) <
        pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2) ∧
      IsPdmRun P pdmOscObjective (1 / 8) p₀ 1
        (fun n ↦ (pdmIter pdmOscObjective (1 / 8) p₀ P n).1)
        (fun n ↦ (pdmIter pdmOscObjective (1 / 8) p₀ P n).2.1) D_sel ∧
      ¬ IsPdmRun P pdmOscObjective 0 p₀ 1 𝒟 γ D_sel := by
  intro P p₀ 𝒟 D_sel γ
  have hP : Convex.IsPolytope P := Convex.isPolytope_euclideanBox _ _
  have hp₀ : p₀ ∈ interior P := by
    rw [Convex.interior_euclideanBox]; intro _; simp [p₀]; norm_num
  have hseq := isPdmDivisionSeq_pdmDivisionSeq pdmOscObjective hP hp₀
  have hc1 := isPdmCellChoice_pdmDivisionSeq pdmOscObjective hP hp₀ le_rfl
  have hc2 := isPdmCellChoice_pdmDivisionSeq pdmOscObjective hP hp₀ (by decide : 1 ≤ 2)
  obtain ⟨herr1, _, hlt⟩ := pdmOscObjective_step_error_strictly_increases hseq hc1 hc2
  have hnot_seq : ¬ IsPdmDivisionSeq P p₀ (fun _ ↦ ∅) (fun _ ↦ ∅) := fun hbad ↦
    (hbad.mem_of_ge_one le_rfl).elim
  let C_bad : Set (EuclideanSpace ℝ (Fin 1)) := Convex.pyramid {pt1 0} p₀
  have hCbad_mem : C_bad ∈ 𝒟 1 := by
    have hl : ∀ i : Fin 1, (fun _ : Fin 1 ↦ (0 : ℝ)) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i :=
      fun _ ↦ zero_lt_one
    dsimp only [𝒟]; rw [hseq.one_eq]
    exact Convex.mem_facetLinking_iff.mpr ⟨{pt1 0}, lowerSlice_fin_one ▸ Convex.mem_facets_iff.mpr
      ((Convex.isFacet_euclideanBox_iff hl).mpr ⟨0, Or.inl rfl⟩), rfl⟩
  have hCbad_not : ¬ IsPdmCellChoice (𝒟 1) pdmOscObjective (γ 1) C_bad := fun hcb ↦ by
    have hb_L : Convex.vertexBarycenter C_bad = pt1 (1 / 4) := by
      simpa [C_bad, p₀] using (barycenter_pt1 (a := 0) (b := 1 / 2) (by norm_num)).trans
        (congrArg pt1 (by norm_num))
    have h0 : pdmOscObjective (Convex.vertexBarycenter C_bad) (γ 1) = 0 := by
      dsimp only [γ]; rw [hb_L, pdmConfigSeq_one]
      exact pdmOscObjective_eq_zero_of_le (by norm_num) (Finset.singleton_nonempty p₀)
    have hle := hcb.le_of_mem hc1.mem
    change pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) ≤ _ at hle
    dsimp only [γ] at herr1 hle h0; linarith
  have hstop_iter : (pdmIter pdmOscObjective (1 / 8) p₀ P (1 + 1)).2.2 ≤ 1 / 8 := by
    have hstep := pdmIter_active_step pdmOscObjective (1 / 8) (P := P) (p₀ := p₀) le_rfl rfl rfl
      (by simp)
    rw [hstep.2.2, pdmIter_one]
    change pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) ≤ 1 / 8; linarith
  have hrun_pos : IsPdmRun P pdmOscObjective (1 / 8) p₀ 1
      (fun n ↦ (pdmIter pdmOscObjective (1 / 8) p₀ P n).1)
      (fun n ↦ (pdmIter pdmOscObjective (1 / 8) p₀ P n).2.1) D_sel :=
    isPdmRun_of_pdmIter_terminates pdmOscObjective (1 / 8) hP hp₀ le_rfl
      (fun _ h1 hlt' ↦ by omega) hstop_iter
  have hrun_neg : ¬ IsPdmRun P pdmOscObjective 0 p₀ 1 𝒟 γ D_sel := fun hr ↦ by
    have hle := hr.2.2.2.2.2.2
    change pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) ≤ 0 at hle; linarith
  exact ⟨isGsmObjective_pdmOscObjective, hseq, hnot_seq,
    ⟨D_sel 1, C_bad, hc1.mem, hCbad_mem, hc1, hCbad_not⟩, hlt, hrun_pos, hrun_neg⟩
end OscillationAndWitnesses

end Optimization
