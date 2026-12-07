module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22147.DecompositionBranching

/-!
# $\Delta$-Decomposition Branching Tree, Bounds, and Pruning (`arXiv:2410.22147v1`, §4.3)

This module formalizes Assumption 4.4, the branch-and-bound node
state `DeltaDBNode`, and Steps 1–3 of the proof of Theorem 4.5
in Halbig, Oertel, and Weninger (`arXiv:2410.22147v1`, `section_decbranching.tex:386-440`):

- **Assumption 4.4(iii)**: `IsBoundedLPRelaxation`, yielding
  uniform `1/Δ`-scaled integer lower and upper bounds on block objectives and linking-row linear
  forms (`exists_scaled_bounds_of_isBounded_lpRelaxation`).
- **Node state & feasible sets**: `DeltaDBNode`, `DeltaDBNode.root`, `nodeLPSet`, `nodeMIPSet`,
  `DeltaDBNode.withObjCut`, and `DeltaDBNode.withRowCut`.
- **Step 1 (Lattice-aligned optimal solution preservation)**:
  `DeltaDBNode.branchChildren_preserves_scaledIntPoints` and
  `DeltaDBNode.infeasibleSubproblemChildren_preserves_scaledIntPoints`.
- **Step 2 (Finite termination potential)**: `objCutSlack`, `rowCutSlack`, `DeltaDBNode.rank`,
  `DeltaDBNode.rank_objChild_lt`, and `DeltaDBNode.rank_rowChild_lt`.
- **Step 3 (Pruning soundness)**: `prune_by_bound_sound`, `prune_by_lpInfeasible_sound`,
  `prune_by_lpOptimal_intPoints_sound`, and `prune_by_subproblems_match_sound`.

## Main declarations

- `Papers.arxiv_2410_22147.IsBoundedLPRelaxation`,
  `Papers.arxiv_2410_22147.exists_scaled_bounds_of_isBounded_lpRelaxation`: boundedness of the LP
  relaxation polytope and uniform `1/Δ`-grid bounds.
- `Papers.arxiv_2410_22147.DeltaDBNode`, `Papers.arxiv_2410_22147.nodeLPSet`,
  `Papers.arxiv_2410_22147.nodeMIPSet`: node state and cut-restricted relaxations.
- `Papers.arxiv_2410_22147.DeltaDBNode.branchChildren_preserves_scaledIntPoints`,
  `Papers.arxiv_2410_22147.DeltaDBNode.infeasibleSubproblemChildren_preserves_scaledIntPoints`:
  Step 1 preservation of `(x^{Δ*}, y^{Δ*}) ∈ 1/Δ ℤ^{n+ℓ}`.
- `Papers.arxiv_2410_22147.DeltaDBNode.rank`,
  `Papers.arxiv_2410_22147.DeltaDBNode.rank_objChild_lt`,
  `Papers.arxiv_2410_22147.DeltaDBNode.rank_rowChild_lt`: Step 2 strict potential decrease.
- `Papers.arxiv_2410_22147.prune_by_bound_sound`,
  `Papers.arxiv_2410_22147.prune_by_lpInfeasible_sound`,
  `Papers.arxiv_2410_22147.prune_by_lpOptimal_intPoints_sound`,
  `Papers.arxiv_2410_22147.prune_by_subproblems_match_sound`: Step 3 pruning soundness.

## Source correspondence

Formalizes `section_decbranching.tex`, lines 386–440
(`arXiv:2410.22147v1`):

- Assumption 4.4 and Assumption 4.4(iii)
  (`section_decbranching.tex:393-400`): `IsBoundedLPRelaxation`,
  `exists_scaled_bounds_of_isBounded_lpRelaxation`.
- Theorem 4.5 Steps 1–3 (`section_decbranching.tex:412-440`):
  `DeltaDBNode`, `nodeLPSet`, `nodeMIPSet`, `DeltaDBNode.branchChildren_preserves_scaledIntPoints`,
  `DeltaDBNode.infeasibleSubproblemChildren_preserves_scaledIntPoints`, `DeltaDBNode.rank`,
  `DeltaDBNode.rank_objChild_lt`, `DeltaDBNode.rank_rowChild_lt`, `prune_by_bound_sound`,
  `prune_by_lpInfeasible_sound`, `prune_by_lpOptimal_intPoints_sound`,
  `prune_by_subproblems_match_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Assumption 4.4: Bounded LP relaxation polytope & scaled bounds -/

/-- **Assumption 4.4(iii) (`section_decbranching.tex:398`)**:
the feasible set `D.lpRelaxation` of the LP relaxation is bounded (hence a polytope). -/
def IsBoundedLPRelaxation {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] (D : DecomposedMIP k n ℓ m mRow) : Prop :=
  Bornology.IsBounded D.lpRelaxation

lemma isBoundedLPRelaxation_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] (D : DecomposedMIP k n ℓ m mRow) :
    IsBoundedLPRelaxation D = Bornology.IsBounded D.lpRelaxation := by rfl

/-- Under `IsBoundedLPRelaxation D` and `0 < Δ`, every block objective `D.blockObjective q` and
every linking-row linear form `D.blockRowVal q · · j` admits uniform `1/Δ`-scaled integer lower
and upper bounds over `D.lpRelaxation`. -/
theorem exists_scaled_bounds_of_isBounded_lpRelaxation {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Finite mRow]
    (D : DecomposedMIP k n ℓ m mRow) (hbdd : IsBoundedLPRelaxation D)
    {Δ : ℕ} (hΔ : 0 < Δ) :
    ∃ L_obj U_obj L_row U_row : ℤ,
      (∀ xy ∈ D.lpRelaxation, ∀ q : Fin k,
        (L_obj : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xy.1 q, xy.2 q) ∧
        D.blockObjective q (xy.1 q, xy.2 q) ≤ (U_obj : ℝ) / (Δ : ℝ)) ∧
      (∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow),
        (L_row : ℝ) / (Δ : ℝ) ≤ D.blockRowVal q (xy.1 q) (xy.2 q) j ∧
        D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (U_row : ℝ) / (Δ : ℝ)) := by
  let _ := Fintype.ofFinite mRow
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
  let M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  have hcoord : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k,
      (∀ i : n q, |xy.1 q i| ≤ M) ∧ (∀ i : ℓ q, |xy.2 q i| ≤ M) := by
    intro xy hxy q
    have hdist : dist xy 0 ≤ R := Metric.mem_closedBall.mp (hR hxy)
    rw [dist_zero_right, Prod.norm_def] at hdist
    have hx_norm : ‖xy.1‖ ≤ M := (le_max_left _ _).trans (hdist.trans (le_max_left R 0))
    have hy_norm : ‖xy.2‖ ≤ M := (le_max_right _ _).trans (hdist.trans (le_max_left R 0))
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 : ‖xy.1 q i‖ ≤ ‖xy.1 q‖ := norm_le_pi_norm (xy.1 q) i
      have h2 : ‖xy.1 q‖ ≤ ‖xy.1‖ := norm_le_pi_norm xy.1 q
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (h2.trans hx_norm)
    · have h1 : ‖xy.2 q i‖ ≤ ‖xy.2 q‖ := norm_le_pi_norm (xy.2 q) i
      have h2 : ‖xy.2 q‖ ≤ ‖xy.2‖ := norm_le_pi_norm xy.2 q
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (h2.trans hy_norm)
  let fObj : Fin k → ℝ := fun q ↦
    ((∑ i : n q, |(D.c q i : ℝ)|) + (∑ i : ℓ q, |(D.d q i : ℝ)|)) * M
  let fRow : Fin k → mRow → ℝ := fun q j ↦
    ((∑ i : n q, |(D.ARow q j i : ℝ)|) + (∑ i : ℓ q, |(D.BRow q j i : ℝ)|)) * M
  let B_obj : ℝ := ∑ q : Fin k, fObj q
  let B_row : ℝ := ∑ q : Fin k, ∑ j : mRow, fRow q j
  have hfObj_nonneg : ∀ q : Fin k, 0 ≤ fObj q := fun q ↦
    mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hM
  have hfRow_nonneg : ∀ q : Fin k, ∀ j : mRow, 0 ≤ fRow q j := fun q j ↦
    mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hM
  have hB_obj_nonneg : 0 ≤ B_obj := Finset.sum_nonneg fun q _ ↦ hfObj_nonneg q
  have hB_row_nonneg : 0 ≤ B_row :=
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun j _ ↦ hfRow_nonneg q j
  let U_obj : ℤ := ⌈(Δ : ℝ) * B_obj⌉
  let U_row : ℤ := ⌈(Δ : ℝ) * B_row⌉
  refine ⟨-U_obj, U_obj, -U_row, U_row, ?_, ?_⟩
  · intro xy hxy q
    obtain ⟨hx_bd, hy_bd⟩ := hcoord xy hxy q
    have habs_le : |D.blockObjective q (xy.1 q, xy.2 q)| ≤ B_obj := by
      have hterm : |D.blockObjective q (xy.1 q, xy.2 q)| ≤ fObj q := by
        rw [DecomposedMIP.blockObjective_mk, dotProduct, dotProduct]
        calc
          |(∑ i : n q, (D.c q i : ℝ) * xy.1 q i) + (∑ i : ℓ q, (D.d q i : ℝ) * xy.2 q i)|
              ≤ |∑ i : n q, (D.c q i : ℝ) * xy.1 q i| +
                |∑ i : ℓ q, (D.d q i : ℝ) * xy.2 q i| := abs_add_le _ _
          _ ≤ (∑ i : n q, |(D.c q i : ℝ) * xy.1 q i|) +
                (∑ i : ℓ q, |(D.d q i : ℝ) * xy.2 q i|) :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ i : n q, |(D.c q i : ℝ)| * M) + (∑ i : ℓ q, |(D.d q i : ℝ)| * M) := by
              refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hx_bd i) (abs_nonneg _)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hy_bd i) (abs_nonneg _)
          _ = fObj q := by
              simp only [fObj, Finset.sum_mul, add_mul]
      exact hterm.trans (Finset.single_le_sum (fun r _ ↦ hfObj_nonneg r) (Finset.mem_univ q))
    have hU : B_obj ≤ (U_obj : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ hΔ_pos, mul_comm]
      exact Int.le_ceil _
    rcases abs_le.mp habs_le with ⟨hlow, hhigh⟩
    refine ⟨?_, hhigh.trans hU⟩
    rw [Int.cast_neg, neg_div]
    linarith
  · intro xy hxy q j
    obtain ⟨hx_bd, hy_bd⟩ := hcoord xy hxy q
    have habs_le : |D.blockRowVal q (xy.1 q) (xy.2 q) j| ≤ B_row := by
      have hterm : |D.blockRowVal q (xy.1 q) (xy.2 q) j| ≤ fRow q j := by
        rw [DecomposedMIP.blockRowVal_apply, mulVec, mulVec, dotProduct, dotProduct]
        calc
          |(∑ i : n q, (D.ARow q j i : ℝ) * xy.1 q i) +
              (∑ i : ℓ q, (D.BRow q j i : ℝ) * xy.2 q i)|
              ≤ |∑ i : n q, (D.ARow q j i : ℝ) * xy.1 q i| +
                |∑ i : ℓ q, (D.BRow q j i : ℝ) * xy.2 q i| := abs_add_le _ _
          _ ≤ (∑ i : n q, |(D.ARow q j i : ℝ) * xy.1 q i|) +
                (∑ i : ℓ q, |(D.BRow q j i : ℝ) * xy.2 q i|) :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ i : n q, |(D.ARow q j i : ℝ)| * M) +
                (∑ i : ℓ q, |(D.BRow q j i : ℝ)| * M) := by
              refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hx_bd i) (abs_nonneg _)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hy_bd i) (abs_nonneg _)
          _ = fRow q j := by
              simp only [fRow, Finset.sum_mul, add_mul]
      have hinner : fRow q j ≤ ∑ j' : mRow, fRow q j' :=
        Finset.single_le_sum (fun j' _ ↦ hfRow_nonneg q j') (Finset.mem_univ j)
      have houter : (∑ j' : mRow, fRow q j') ≤ B_row :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j' _ ↦ hfRow_nonneg r j')
          (Finset.mem_univ q)
      exact hterm.trans (hinner.trans houter)
    have hU : B_row ≤ (U_row : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ hΔ_pos, mul_comm]
      exact Int.le_ceil _
    rcases abs_le.mp habs_le with ⟨hlow, hhigh⟩
    refine ⟨?_, hhigh.trans hU⟩
    rw [Int.cast_neg, neg_div]
    linarith

/-! ### $\Delta$-Decomposition Branching Node State & Cut Monotonicity -/

/-- A node in the $\Delta$-Decomposition Branching tree for a `k`-block problem with `mRow`
linking rows, storing the tightest accumulated `1/Δ ℤ` lower objective cut `objLower q`
(`eq:branchingrule:DB:obj`) per block `q` and upper linking-row cut `rowUpper q j`
(`eq:branchingrule:DB`) per pair `(q, j)`. -/
structure DeltaDBNode (k : ℕ) (mRow : Type*) where
  /-- Accumulated rounded lower bound `v` (`c_qᵀ x_q + d_qᵀ y_q ≥ v / Δ`) on block `q`. -/
  objLower : Fin k → Option ℤ
  /-- Accumulated rounded upper bound `w` (`A_q^{row,j} x_q + B_q^{row,j} y_q ≤ w / Δ`). -/
  rowUpper : Fin k → mRow → Option ℤ

/-- Root node with no accumulated branching inequalities. -/
def DeltaDBNode.root (k : ℕ) (mRow : Type*) : DeltaDBNode k mRow where
  objLower := fun _ ↦ none
  rowUpper := fun _ _ ↦ none

@[simp]
lemma DeltaDBNode.root_objLower {k : ℕ} {mRow : Type*} (q : Fin k) :
    (DeltaDBNode.root k mRow).objLower q = none := by
  rfl

@[simp]
lemma DeltaDBNode.root_rowUpper {k : ℕ} {mRow : Type*} (q : Fin k) (j : mRow) :
    (DeltaDBNode.root k mRow).rowUpper q j = none := by
  rfl

/-- Node LP relaxation feasible set `nodeLPSet D Δ node`: points in `D.lpRelaxation` satisfying
all accumulated rounded cuts of `node`. -/
def nodeLPSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow) :
    Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy ∈ D.lpRelaxation |
    (∀ (q : Fin k) (v : ℤ), node.objLower q = some v →
      (v : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xy.1 q, xy.2 q)) ∧
    (∀ (q : Fin k) (j : mRow) (w : ℤ), node.rowUpper q j = some w →
      D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (w : ℝ) / (Δ : ℝ))}

lemma nodeLPSet_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow) :
    nodeLPSet D Δ node =
      {xy ∈ D.lpRelaxation |
        (∀ (q : Fin k) (v : ℤ), node.objLower q = some v →
          (v : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xy.1 q, xy.2 q)) ∧
        (∀ (q : Fin k) (j : mRow) (w : ℤ), node.rowUpper q j = some w →
          D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (w : ℝ) / (Δ : ℝ))} := by rfl

lemma mem_nodeLPSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {node : DeltaDBNode k mRow}
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ nodeLPSet D Δ node ↔
      xy ∈ D.lpRelaxation ∧
      (∀ (q : Fin k) (v : ℤ), node.objLower q = some v →
        (v : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xy.1 q, xy.2 q)) ∧
      (∀ (q : Fin k) (j : mRow) (w : ℤ), node.rowUpper q j = some w →
        D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (w : ℝ) / (Δ : ℝ)) :=
  Iff.rfl

@[simp]
theorem nodeLPSet_root {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) :
    nodeLPSet D Δ (DeltaDBNode.root k mRow) = D.lpRelaxation := by
  ext xy
  constructor
  · exact fun h ↦ (mem_nodeLPSet_iff.mp h).1
  · intro (h : xy ∈ D.lpRelaxation)
    refine mem_nodeLPSet_iff.mpr ⟨h, ?_, ?_⟩
    · intro _ _ hc
      cases hc
    · intro _ _ _ hc
      cases hc

/-- Node mixed-integer feasible set `nodeMIPSet D Δ node = nodeLPSet D Δ node ∩ D.feasibleSet`. -/
def nodeMIPSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow) :
    Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy ∈ nodeLPSet D Δ node | ∀ q, xy.2 q ∈ intPoints (ℓ q)}

lemma mem_nodeMIPSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {node : DeltaDBNode k mRow}
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ nodeMIPSet D Δ node ↔ xy ∈ nodeLPSet D Δ node ∧ ∀ q, xy.2 q ∈ intPoints (ℓ q) :=
  Iff.rfl

/-- Every point in `nodeMIPSet D Δ node` belongs to `D.feasibleSet`. -/
theorem nodeMIPSet_subset_feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow) :
    nodeMIPSet D Δ node ⊆ D.feasibleSet := by
  intro xy hxy
  rw [mem_nodeMIPSet_iff, mem_nodeLPSet_iff] at hxy
  exact DecomposedMIP.mem_feasibleSet_iff.mpr ⟨hxy.1.1, hxy.2⟩

@[simp]
theorem nodeMIPSet_root {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) :
    nodeMIPSet D Δ (DeltaDBNode.root k mRow) = D.feasibleSet := by
  ext xy
  rw [mem_nodeMIPSet_iff, nodeLPSet_root, D.mem_feasibleSet_iff]

/-- Objective-branch child node adding rounded inequality `(eq:branchingrule:DB:obj)`
`c_qᵀ x_q + d_qᵀ y_q ≥ ⌈Δ z*_q⌉ / Δ` on block `q`. -/
def DeltaDBNode.withObjCut {k : ℕ} {mRow : Type*} [DecidableEq (Fin k)]
    (node : DeltaDBNode k mRow) (q : Fin k) (v : ℤ) : DeltaDBNode k mRow where
  objLower := Function.update node.objLower q (some v)
  rowUpper := node.rowUpper

@[simp]
lemma DeltaDBNode.withObjCut_objLower {k : ℕ} {mRow : Type*} [DecidableEq (Fin k)]
    (node : DeltaDBNode k mRow) (q r : Fin k) (v : ℤ) :
    (node.withObjCut q v).objLower r = if r = q then some v else node.objLower r := by
  simpa [DeltaDBNode.withObjCut] using Function.update_apply (f := node.objLower) q (some v) r

@[simp]
lemma DeltaDBNode.withObjCut_rowUpper {k : ℕ} {mRow : Type*} [DecidableEq (Fin k)]
    (node : DeltaDBNode k mRow) (q r : Fin k) (j : mRow) (v : ℤ) :
    (node.withObjCut q v).rowUpper r j = node.rowUpper r j := by rfl

/-- Linking-row child node adding rounded inequality `(eq:branchingrule:DB)`
`A_q^{row,j} x_q + B_q^{row,j} y_q ≤ (⌈Δ rhs⌉ - 1) / Δ` on block `q`, row `j`. -/
def DeltaDBNode.withRowCut {k : ℕ} {mRow : Type*} [DecidableEq (Fin k)] [DecidableEq mRow]
    (node : DeltaDBNode k mRow) (q : Fin k) (j : mRow) (w : ℤ) : DeltaDBNode k mRow where
  objLower := node.objLower
  rowUpper := Function.update node.rowUpper q (Function.update (node.rowUpper q) j (some w))

@[simp]
lemma DeltaDBNode.withRowCut_objLower {k : ℕ} {mRow : Type*}
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (node : DeltaDBNode k mRow) (q r : Fin k) (j : mRow) (w : ℤ) :
    (node.withRowCut q j w).objLower r = node.objLower r := by rfl

@[simp]
lemma DeltaDBNode.withRowCut_rowUpper {k : ℕ} {mRow : Type*}
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (node : DeltaDBNode k mRow) (q r : Fin k) (j j' : mRow) (w : ℤ) :
    (node.withRowCut q j w).rowUpper r j' =
      if r = q ∧ j' = j then some w else node.rowUpper r j' := by
  by_cases hrq : r = q
  · subst hrq
    simpa [DeltaDBNode.withRowCut] using Function.update_apply (f := node.rowUpper r) j (some w) j'
  · simp [DeltaDBNode.withRowCut, hrq]

/-! ### Step 1: Lattice-Aligned Solution Preservation (`section_decbranching.tex:412-416`) -/

/-- **Step 1 (`section_decbranching.tex:412-416`, feasible-subproblem branch)**:
when branching at `node` on block `q` with LP solution `(xLP, yLP) ∈ nodeLPSet D Δ node` and
feasible subproblem lower bound `zStarq > D.blockObjective q (xLP q, yLP q)`, every
`xy ∈ nodeMIPSet D Δ node` whose `q`-th block lies in `1/Δ ℤ^{n_q + ℓ_q}` belongs to
`nodeMIPSet D Δ child` for either `child = node.withObjCut q ⌈Δ zStarq⌉` or
`child = node.withRowCut q j (⌈Δ (A_q^{row,j} xLP_q + B_q^{row,j} yLP_q)⌉ - 1)` for some `j`. -/
theorem DeltaDBNode.branchChildren_preserves_scaledIntPoints {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (node : DeltaDBNode k mRow)
    (q : Fin k) {xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (_hLP : xyLP ∈ nodeLPSet D Δ node)
    (zStarq : ℝ) (_hz_lt : D.blockObjective q (xyLP.1 q, xyLP.2 q) < zStarq)
    (hz_lb : ∀ uv ∈ D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q),
      zStarq ≤ D.blockObjective q uv)
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hxy : xy ∈ nodeMIPSet D Δ node)
    (hxgrid : xy.1 q ∈ Pi.scaledIntPoints Δ (n q))
    (hygrid : xy.2 q ∈ Pi.scaledIntPoints Δ (ℓ q)) :
    xy ∈ nodeMIPSet D Δ (node.withObjCut q ⌈(Δ : ℝ) * zStarq⌉) ∨
      ∃ j : mRow, xy ∈ nodeMIPSet D Δ
        (node.withRowCut q j (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)) := by
  have hfeas : xy ∈ D.feasibleSet := nodeMIPSet_subset_feasibleSet D Δ node hxy
  rcases DecomposedMIP.roundedDBBranchDisj_iff.mp
      (D.roundedDBBranchDisj_of_mem_scaledIntPoints hΔ q (xyLP.1 q) (xyLP.2 q)
        zStarq hz_lb hfeas hxgrid hygrid) with hobj | ⟨j, hj⟩
  · refine Or.inl ⟨⟨hxy.1.1, fun q' v hq' ↦ ?_, hxy.1.2.2⟩, hxy.2⟩
    by_cases hqq' : q' = q
    · subst hqq'
      simp only [DeltaDBNode.withObjCut, Function.update_self, Option.some.injEq] at hq'
      subst hq'
      exact hobj
    · simp only [DeltaDBNode.withObjCut, Function.update_of_ne hqq'] at hq'
      exact hxy.1.2.1 q' v hq'
  · refine Or.inr ⟨j, ⟨hxy.1.1, hxy.1.2.1, fun q' j' w hq'j' ↦ ?_⟩, hxy.2⟩
    by_cases hqq' : q' = q
    · subst hqq'
      simp only [DeltaDBNode.withRowCut, Function.update_self] at hq'j'
      by_cases hjj' : j' = j
      · subst hjj'
        simp only [Function.update_self, Option.some.injEq] at hq'j'
        subst hq'j'
        exact hj
      · simp only [Function.update_of_ne hjj'] at hq'j'
        exact hxy.1.2.2 q' j' w hq'j'
    · simp only [DeltaDBNode.withRowCut, Function.update_of_ne hqq'] at hq'j'
      exact hxy.1.2.2 q' j' w hq'j'

/-- **Step 1 (`section_decbranching.tex:412-416, 434-435`, infeasible-subproblem branch)**:
when block `q`'s branching subproblem is infeasible (`subproblemFeasibleSet = ∅`), the objective
child is omitted and every `xy ∈ nodeMIPSet D Δ node` with `(xy.1 q, xy.2 q) ∈ 1/Δ ℤ^{n_q + ℓ_q}`
belongs to at least one linking-row child. -/
theorem DeltaDBNode.infeasibleSubproblemChildren_preserves_scaledIntPoints {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (node : DeltaDBNode k mRow)
    (q : Fin k) (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (hempty : D.subproblemFeasibleSet q xLPq yLPq = ∅)
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hxy : xy ∈ nodeMIPSet D Δ node)
    (hxgrid : xy.1 q ∈ Pi.scaledIntPoints Δ (n q))
    (hygrid : xy.2 q ∈ Pi.scaledIntPoints Δ (ℓ q)) :
    ∃ j : mRow, xy ∈ nodeMIPSet D Δ
      (node.withRowCut q j (⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1)) := by
  have hfeas : xy ∈ D.feasibleSet := nodeMIPSet_subset_feasibleSet D Δ node hxy
  obtain ⟨j, hj⟩ := DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_iff.mp
    (D.roundedInfeasibleSubproblemBranchDisj_of_mem_scaledIntPoints
      hΔ q xLPq yLPq hempty hfeas hxgrid hygrid)
  refine ⟨j, ⟨hxy.1.1, hxy.1.2.1, fun q' j' w hq'j' ↦ ?_⟩, hxy.2⟩
  by_cases hqq' : q' = q
  · subst hqq'
    simp only [DeltaDBNode.withRowCut, Function.update_self] at hq'j'
    by_cases hjj' : j' = j
    · subst hjj'
      simp only [Function.update_self, Option.some.injEq] at hq'j'
      subst hq'j'
      exact hj
    · simp only [Function.update_of_ne hjj'] at hq'j'
      exact hxy.1.2.2 q' j' w hq'j'
  · simp only [DeltaDBNode.withRowCut, Function.update_of_ne hqq'] at hq'j'
    exact hxy.1.2.2 q' j' w hq'j'

/-! ### Step 2: Strict Monotonicity & Termination Potential (`section_decbranching.tex:418-426`) -/

/-- Remaining `1/Δ ℤ` objective slack on block `q` relative to `[L_obj, U_obj]`. -/
def objCutSlack (L_obj U_obj : ℤ) : Option ℤ → ℕ
  | none => (U_obj - L_obj + 2).toNat
  | some v => (U_obj - v + 1).toNat

/-- Remaining `1/Δ ℤ` linking-row slack on `(q, j)` relative to `[L_row, U_row]`. -/
def rowCutSlack (L_row U_row : ℤ) : Option ℤ → ℕ
  | none => (U_row - L_row + 2).toNat
  | some w => (w - L_row + 1).toNat

/-- Bounded integer potential `DeltaDBNode.rank` measuring the total remaining `1/Δ ℤ` cut
values available across all blocks `q : Fin k` and linking rows `j : mRow`
(`section_decbranching.tex:418-426`). -/
def DeltaDBNode.rank {k : ℕ} {mRow : Type*} [Fintype mRow]
    (L_obj U_obj L_row U_row : ℤ) (node : DeltaDBNode k mRow) : ℕ :=
  (∑ q : Fin k, objCutSlack L_obj U_obj (node.objLower q)) +
    ∑ q : Fin k, ∑ j : mRow, rowCutSlack L_row U_row (node.rowUpper q j)

lemma DeltaDBNode.rank_def {k : ℕ} {mRow : Type*} [Fintype mRow]
    (L_obj U_obj L_row U_row : ℤ) (node : DeltaDBNode k mRow) :
    node.rank L_obj U_obj L_row U_row =
      (∑ q : Fin k, objCutSlack L_obj U_obj (node.objLower q)) +
        ∑ q : Fin k, ∑ j : mRow, rowCutSlack L_row U_row (node.rowUpper q j) := by rfl

/-- **Step 2 (`section_decbranching.tex:423-426`, objective child)**:
whenever `xyLP ∈ nodeLPSet D Δ node` and `zStarq > D.blockObjective q (xyLP.1 q, xyLP.2 q)`,
the new integer objective RHS `v_new = ⌈Δ zStarq⌉` is strictly greater than any previous
`node.objLower q`, and whenever `nodeLPSet D Δ (node.withObjCut q v_new)` is nonempty,
`(node.withObjCut q v_new).rank < node.rank`. -/
theorem DeltaDBNode.rank_objChild_lt {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Fintype mRow]
    [DecidableEq (Fin k)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ)
    {L_obj U_obj L_row U_row : ℤ}
    (hL_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, (L_obj : ℝ) / (Δ : ℝ) ≤
      D.blockObjective q (xy.1 q, xy.2 q))
    (hU_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, D.blockObjective q (xy.1 q, xy.2 q) ≤
      (U_obj : ℝ) / (Δ : ℝ))
    (node : DeltaDBNode k mRow) (q : Fin k)
    {xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hLP : xyLP ∈ nodeLPSet D Δ node)
    {zStarq : ℝ} (hz_lt : D.blockObjective q (xyLP.1 q, xyLP.2 q) < zStarq)
    (hne : (nodeLPSet D Δ (node.withObjCut q ⌈(Δ : ℝ) * zStarq⌉)).Nonempty) :
    (node.withObjCut q ⌈(Δ : ℝ) * zStarq⌉).rank L_obj U_obj L_row U_row <
      node.rank L_obj U_obj L_row U_row := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  let vNew : ℤ := ⌈(Δ : ℝ) * zStarq⌉
  obtain ⟨xy', hxy'⟩ := hne
  have hvNew_le_U : vNew ≤ U_obj := by
    have h1 := hxy'.2.1 q vNew (by simp [vNew])
    have h2 := hU_obj xy' hxy'.1 q
    have h3 : (vNew : ℝ) / (Δ : ℝ) ≤ (U_obj : ℝ) / (Δ : ℝ) := h1.trans h2
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hΔ_pos).mp h3)
  have hslack_lt :
      objCutSlack L_obj U_obj (some vNew) < objCutSlack L_obj U_obj (node.objLower q) := by
    rcases hcur : node.objLower q with _ | vOld
    · have hL_le : L_obj ≤ vNew := by
        have h1 : (L_obj : ℝ) / (Δ : ℝ) ≤ (vNew : ℝ) / (Δ : ℝ) := by
          have hL0 := hL_obj xyLP hLP.1 q
          have hceil : zStarq ≤ (vNew : ℝ) / (Δ : ℝ) := by
            rw [le_div_iff₀ hΔ_pos, mul_comm]
            exact Int.le_ceil _
          exact hL0.trans (hz_lt.le.trans hceil)
        exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hΔ_pos).mp h1)
      simp only [objCutSlack]
      omega
    · have hvOld_lt : vOld < vNew := by
        have h1 := hLP.2.1 q vOld hcur
        have h2 : (vOld : ℝ) / (Δ : ℝ) < zStarq := h1.trans_lt hz_lt
        have h3 : (vOld : ℝ) < (Δ : ℝ) * zStarq := by
          rw [mul_comm]
          exact (div_lt_iff₀ hΔ_pos).mp h2
        exact Int.lt_ceil.mpr h3
      simp only [objCutSlack]
      omega
  rw [DeltaDBNode.rank_def]
  have hsum_lt :
      (∑ r : Fin k, objCutSlack L_obj U_obj ((node.withObjCut q vNew).objLower r)) <
      ∑ r : Fin k, objCutSlack L_obj U_obj (node.objLower r) := by
    refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · by_cases hrq : r = q
      · subst hrq
        simp only [DeltaDBNode.withObjCut, Function.update_self]
        exact hslack_lt.le
      · simp only [DeltaDBNode.withObjCut, Function.update_of_ne hrq, le_refl]
    · simp only [DeltaDBNode.withObjCut, Function.update_self]
      exact hslack_lt
  have hrow_eq :
      (∑ r : Fin k, ∑ j : mRow, rowCutSlack L_row U_row ((node.withObjCut q vNew).rowUpper r j)) =
      ∑ r : Fin k, ∑ j : mRow, rowCutSlack L_row U_row (node.rowUpper r j) := rfl
  rw [hrow_eq]
  exact Nat.add_lt_add_right hsum_lt _

/-- **Step 2 (`section_decbranching.tex:423-425`, linking-row child)**:
whenever `xyLP ∈ nodeLPSet D Δ node`, the new integer linking-row RHS
`w_new = ⌈Δ (A_q^{row,j} xLP_q + B_q^{row,j} yLP_q)⌉ - 1` is strictly less than any previous
`node.rowUpper q j`, and whenever `nodeLPSet D Δ (node.withRowCut q j w_new)` is nonempty,
`(node.withRowCut q j w_new).rank < node.rank`. -/
theorem DeltaDBNode.rank_rowChild_lt {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ)
    {L_obj U_obj L_row U_row : ℤ}
    (hL_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow), (L_row : ℝ) / (Δ : ℝ) ≤
      D.blockRowVal q (xy.1 q) (xy.2 q) j)
    (hU_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow),
      D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (U_row : ℝ) / (Δ : ℝ))
    (node : DeltaDBNode k mRow) (q : Fin k) (j : mRow)
    {xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hLP : xyLP ∈ nodeLPSet D Δ node)
    (hne : (nodeLPSet D Δ
      (node.withRowCut q j (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1))).Nonempty) :
    (node.withRowCut q j (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)).rank
      L_obj U_obj L_row U_row < node.rank L_obj U_obj L_row U_row := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  let wNew : ℤ := ⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1
  obtain ⟨xy', hxy'⟩ := hne
  have hL_le_wNew : L_row ≤ wNew := by
    have h1 := hL_row xy' hxy'.1 q j
    have h2 := hxy'.2.2 q j wNew (by simp [wNew])
    have h3 : (L_row : ℝ) / (Δ : ℝ) ≤ (wNew : ℝ) / (Δ : ℝ) := h1.trans h2
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hΔ_pos).mp h3)
  have hslack_lt :
      rowCutSlack L_row U_row (some wNew) < rowCutSlack L_row U_row (node.rowUpper q j) := by
    rcases hcur : node.rowUpper q j with _ | wOld
    · have hwNew_le_U : wNew ≤ U_row := by
        have hU0 := hU_row xyLP hLP.1 q j
        have hmul : (Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j ≤ (U_row : ℝ) := by
          rw [mul_comm]
          exact (le_div_iff₀ hΔ_pos).mp hU0
        have hceil : ⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ ≤ U_row :=
          Int.ceil_le.mpr hmul
        omega
      simp only [rowCutSlack]
      omega
    · have hwNew_lt : wNew < wOld := by
        have h1 := hLP.2.2 q j wOld hcur
        have hmul : (Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j ≤ (wOld : ℝ) := by
          rw [mul_comm]
          exact (le_div_iff₀ hΔ_pos).mp h1
        have hceil : ⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ ≤ wOld :=
          Int.ceil_le.mpr hmul
        omega
      simp only [rowCutSlack]
      omega
  rw [DeltaDBNode.rank_def]
  have hobj_eq :
      (∑ r : Fin k, objCutSlack L_obj U_obj ((node.withRowCut q j wNew).objLower r)) =
      ∑ r : Fin k, objCutSlack L_obj U_obj (node.objLower r) := rfl
  have hinner_lt :
      (∑ j' : mRow, rowCutSlack L_row U_row ((node.withRowCut q j wNew).rowUpper q j')) <
      ∑ j' : mRow, rowCutSlack L_row U_row (node.rowUpper q j') := by
    refine Finset.sum_lt_sum (fun j' _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hjj' : j' = j
      · subst hjj'
        simp only [DeltaDBNode.withRowCut, Function.update_self]
        exact hslack_lt.le
      · simp only [DeltaDBNode.withRowCut, Function.update_self, Function.update_of_ne hjj',
          le_refl]
    · simp only [DeltaDBNode.withRowCut, Function.update_self]
      exact hslack_lt
  have hrow_lt :
      (∑ r : Fin k, ∑ j' : mRow,
        rowCutSlack L_row U_row ((node.withRowCut q j wNew).rowUpper r j')) <
      ∑ r : Fin k, ∑ j' : mRow, rowCutSlack L_row U_row (node.rowUpper r j') := by
    refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨q, Finset.mem_univ q, hinner_lt⟩
    by_cases hrq : r = q
    · subst hrq
      exact hinner_lt.le
    · simp only [DeltaDBNode.withRowCut, Function.update_of_ne hrq, le_refl]
  rw [hobj_eq]
  exact Nat.add_lt_add_left hrow_lt _

/-! ### Step 3: Soundness of Pruning Rules (`section_decbranching.tex:428-440`) -/

/-- **Step 3(i) (`section_decbranching.tex:430-431`, pruning by bound)**:
if `incumbent ∈ D.feasibleSet` has objective at most the node LP lower bound `zLP`, then no
mixed-integer solution in `nodeMIPSet D Δ node` improves upon `incumbent`. -/
theorem prune_by_bound_sound {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow)
    {incumbent : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)}
    {zLP : ℝ} (hlb : ∀ xy ∈ nodeLPSet D Δ node, zLP ≤ D.objective xy.1 xy.2)
    (hbound : D.objective incumbent.1 incumbent.2 ≤ zLP) :
    ∀ xy ∈ nodeMIPSet D Δ node, D.objective incumbent.1 incumbent.2 ≤ D.objective xy.1 xy.2 :=
  fun xy hxy ↦ hbound.trans (hlb xy (hxy.1 : xy ∈ nodeLPSet D Δ node))

/-- **Step 3(ii) (`section_decbranching.tex:433`, pruning by LP infeasibility)**:
if `nodeLPSet D Δ node = ∅`, then `nodeMIPSet D Δ node = ∅`. -/
theorem prune_by_lpInfeasible_sound {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow)
    (hempty : nodeLPSet D Δ node = ∅) :
    nodeMIPSet D Δ node = ∅ := by
  ext xy
  constructor
  · intro h
    have hlp : xy ∈ nodeLPSet D Δ node := (mem_nodeMIPSet_iff.mp h).1
    rw [hempty] at hlp
    exact False.elim hlp
  · exact False.elim

/-- **Step 3(iii) (`section_decbranching.tex:436`, pruning by optimality — integer LP solution)**:
if `xyLP ∈ nodeLPSet D Δ node` is LP-optimal on `nodeLPSet D Δ node` and `xyLP.2` is integral,
then `xyLP` is an exact optimal solution for `nodeMIPSet D Δ node`. -/
theorem prune_by_lpOptimal_intPoints_sound {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow)
    {xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)}
    (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
    (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
    (hint : ∀ q, xyLP.2 q ∈ intPoints (ℓ q)) :
    xyLP ∈ D.feasibleSet ∧
      ∀ xy ∈ nodeMIPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2 :=
  ⟨nodeMIPSet_subset_feasibleSet D Δ node ⟨hLP_mem, hint⟩, fun xy hxy ↦ hLP_opt xy hxy.1⟩

/-- **Step 3(iii) (`section_decbranching.tex:84-88, 436-439`, pruning by optimality — matching
subproblem objectives)**:
if `xyLP ∈ nodeLPSet D Δ node` is LP-optimal on `nodeLPSet D Δ node` and every block `q` admits
a subproblem solution `(xStar q, yStar q) ∈ D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q)` with
`D.blockObjective q (xStar q, yStar q) ≤ D.blockObjective q (xyLP.1 q, xyLP.2 q)`, then
`(xStar, yStar)` is globally MIP-feasible (`D.feasibleSet`) and dominates every point in
`nodeMIPSet D Δ node`. -/
theorem prune_by_subproblems_match_sound {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow)
    {xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)}
    (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
    (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
    (xStar : ∀ q, n q → ℝ) (yStar : ∀ q, ℓ q → ℝ)
    (hsub_feas : ∀ q, (xStar q, yStar q) ∈ D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q))
    (hsub_obj : ∀ q, D.blockObjective q (xStar q, yStar q) ≤
      D.blockObjective q (xyLP.1 q, xyLP.2 q)) :
    (xStar, yStar) ∈ D.feasibleSet ∧
      ∀ xy ∈ nodeMIPSet D Δ node, D.objective xStar yStar ≤ D.objective xy.1 xy.2 := by
  have hobj_le : D.objective xStar yStar ≤ D.objective xyLP.1 xyLP.2 := by
    rw [DecomposedMIP.objective_def, DecomposedMIP.objective_def]
    exact Finset.sum_le_sum fun q _ ↦ hsub_obj q
  have hsub' := fun q ↦ D.mem_subproblemFeasibleSet_iff.mp (hsub_feas q)
  have hLP' := D.mem_lpRelaxation_iff.mp hLP_mem.1
  refine ⟨D.mem_feasibleSet_iff.mpr ⟨D.mem_lpRelaxation_iff.mpr
      ⟨fun q ↦ (hsub' q).1, fun j ↦ ?_, fun q ↦ (hsub' q).2.2.1,
        fun q ↦ (hsub' q).2.2.2.1⟩, fun q ↦ (hsub' q).2.2.2.2⟩,
    fun xy hxy ↦ hobj_le.trans (hLP_opt xy hxy.1)⟩
  have hlink : (D.gRow j : ℝ) ≤ ∑ q : Fin k, D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j := by
    simpa only [DecomposedMIP.blockRowVal_apply] using hLP'.2.1 j
  have hsum : ∑ q : Fin k, D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j ≤
      ∑ q : Fin k, D.blockRowVal q (xStar q) (yStar q) j :=
    Finset.sum_le_sum fun q _ ↦ (hsub' q).2.1 j
  simpa only [DecomposedMIP.blockRowVal_apply] using hlink.trans hsum

end Papers.arxiv_2410_22147
