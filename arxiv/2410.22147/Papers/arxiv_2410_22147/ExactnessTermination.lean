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

public import Papers.arxiv_2410_22147.BranchingTree

/-!
# Exactness and Finite Termination of $\Delta$-Decomposition Branching (`arXiv:2410.22147v1`, §4.3)

This module formalizes Step 4 of Theorem 4.5 and the
infeasible-MIP equivalence of Section 4.3 (`section_decbranching.tex:386-451`) in Halbig, Oertel,
and Weninger (`arXiv:2410.22147v1`):

- **Exact node evaluator (`DeltaDBNodeAction`) and incumbent combination**:
  `pickBetterSolution` and `foldBetterSolutions`.
- **Well-founded recursive $\Delta$-Decomposition Branching (`runDeltaDBNode`, `runDeltaDB`)**:
  recursing on `DeltaDBNode.rank` and verified against `runDeltaDBNode_spec` (`fun_induction`).
- **Theorem 4.5 (`deltaDB_terminates_exact`)**: under Assumption 4.4 and `Δ`-regularity,
  `runDeltaDB` terminates in finitely many iterations and returns an exact optimal solution
  `xy*` (`D.IsOptimal xy*`) whenever `D.feasibleSet.Nonempty`.
- **Infeasible-MIP equivalence (`deltaDB_eq_none_iff_infeasible`)**: `runDeltaDB ... = none` if
  and only if `D.feasibleSet = ∅`.

## Main declarations

- `Papers.arxiv_2410_22147.DeltaDBNodeAction`: exact node action under Assumption 4.4(i)–(ii).
- `Papers.arxiv_2410_22147.pickBetterSolution`,
  `Papers.arxiv_2410_22147.foldBetterSolutions`: incumbent objective comparators.
- `Papers.arxiv_2410_22147.runDeltaDBNode`, `Papers.arxiv_2410_22147.runDeltaDBNode_spec`,
  `Papers.arxiv_2410_22147.runDeltaDB`: well-founded $\Delta$-Decomposition Branching procedure.
- `Papers.arxiv_2410_22147.deltaDB_terminates_exact`: Theorem 4.5.
- `Papers.arxiv_2410_22147.deltaDB_eq_none_iff_infeasible`: infeasible-MIP equivalence
  (`section_decbranching.tex:448-451`).

## Source correspondence

Formalizes `section_decbranching.tex`, lines 386–451
(`arXiv:2410.22147v1`):

- `\label{assumption:DBproof}`,
  `\label{assumption:DBproof:exact}` (`section_decbranching.tex:393-400`):
  `DeltaDBNodeAction`, `runDeltaDBNode_spec`.
- `\label{Theorem:DBterminatesexact}` (`section_decbranching.tex:407-445`): `runDeltaDB`,
  `deltaDB_terminates_exact`.
- Infeasible-MIP remark (`section_decbranching.tex:447-451`): `deltaDB_eq_none_iff_infeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Step 4 & Theorem 4.5: Exactness & Termination (`section_decbranching.tex:407-451`) -/

/-- Exact action taken at a node of $\Delta$-Decomposition Branching under
Assumption 4.4(i)–(ii). -/
inductive DeltaDBNodeAction {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (node : DeltaDBNode k mRow) where
  /-- Node LP relaxation is infeasible (prune by infeasibility). -/
  | lpInfeasible (hempty : nodeLPSet D Δ node = ∅)
  /-- Node LP optimum `xyLP` is already integer-feasible (prune by optimality). -/
  | lpOptimalInt
      (xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
      (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
      (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
      (hint : ∀ q, xyLP.2 q ∈ intPoints (ℓ q))
  /-- All branching subproblems achieve the LP block objective (prune by optimality). -/
  | subproblemsMatch
      (xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
      (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
      (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
      (xStar : ∀ q, n q → ℝ) (yStar : ∀ q, ℓ q → ℝ)
      (hsub_feas : ∀ q, (xStar q, yStar q) ∈ D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q))
      (hsub_obj : ∀ q, D.blockObjective q (xStar q, yStar q) ≤
        D.blockObjective q (xyLP.1 q, xyLP.2 q))
  /-- Branch on block `q` with feasible subproblem optimal value `zStarq > c_qᵀ xLP_q + d_qᵀ yLP_q`
  using rounded cuts `(eq:branchingrule:DB:obj)` and `(eq:branchingrule:DB)`. -/
  | branchFeasibleSubproblem
      (xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
      (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
      (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
      (q : Fin k) (zStarq : ℝ)
      (hz_lt : D.blockObjective q (xyLP.1 q, xyLP.2 q) < zStarq)
      (hz_lb : ∀ uv ∈ D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q),
        zStarq ≤ D.blockObjective q uv)
  /-- Branch on block `q` whose branching subproblem is infeasible, pruning the objective child
  and branching only on the rounded linking-row inequalities `(eq:branchingrule:DB)`. -/
  | branchInfeasibleSubproblem
      (xyLP : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
      (hLP_mem : xyLP ∈ nodeLPSet D Δ node)
      (hLP_opt : ∀ xy ∈ nodeLPSet D Δ node, D.objective xyLP.1 xyLP.2 ≤ D.objective xy.1 xy.2)
      (q : Fin k)
      (hempty : D.subproblemFeasibleSet q (xyLP.1 q) (xyLP.2 q) = ∅)

/-- Better-objective combiner for incumbent solutions in branch-and-bound. -/
noncomputable def pickBetterSolution {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) →
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) →
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
  | none, b => b
  | a, none => a
  | some a, some b =>
    @ite _ (D.objective a.1 a.2 ≤ D.objective b.1 b.2) (Classical.propDecidable _)
      (some a) (some b)

private lemma pickBetterSolution_mem_feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    {a b : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))}
    (ha : ∀ sol, a = some sol → sol ∈ D.feasibleSet)
    (hb : ∀ sol, b = some sol → sol ∈ D.feasibleSet) :
    ∀ sol, pickBetterSolution D a b = some sol → sol ∈ D.feasibleSet := by
  classical
  cases a with
  | none => exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      intro sol hsol
      simp only [pickBetterSolution] at hsol
      split_ifs at hsol
      · cases hsol
        exact ha a rfl
      · cases hsol
        exact hb b rfl

private lemma pickBetterSolution_le_left {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    (a b : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)))
    {sa : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (ha : a = some sa) :
    ∃ s, pickBetterSolution D a b = some s ∧ D.objective s.1 s.2 ≤ D.objective sa.1 sa.2 := by
  classical
  subst ha
  cases b with
  | none => exact ⟨sa, rfl, le_refl _⟩
  | some sb =>
    simp only [pickBetterSolution]
    split_ifs with hle
    · exact ⟨sa, rfl, le_refl _⟩
    · exact ⟨sb, rfl, le_of_not_ge hle⟩

private lemma pickBetterSolution_le_right {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    (a b : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)))
    {sb : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hb : b = some sb) :
    ∃ s, pickBetterSolution D a b = some s ∧ D.objective s.1 s.2 ≤ D.objective sb.1 sb.2 := by
  classical
  subst hb
  cases a with
  | none => exact ⟨sb, rfl, le_refl _⟩
  | some sa =>
    simp only [pickBetterSolution]
    split_ifs with hle
    · exact ⟨sa, rfl, hle⟩
    · exact ⟨sb, rfl, le_refl _⟩

/-- Fold `pickBetterSolution D` over a list of candidate incumbents. -/
noncomputable def foldBetterSolutions {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    List (Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))) →
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))
  | [] => none
  | x :: xs => pickBetterSolution D x (foldBetterSolutions D xs)

private lemma foldBetterSolutions_mem_feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    (l : List (Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))))
    (hl : ∀ x ∈ l, ∀ sol, x = some sol → sol ∈ D.feasibleSet) :
    ∀ sol, foldBetterSolutions D l = some sol → sol ∈ D.feasibleSet := by
  induction l with
  | nil =>
    intro sol h
    simp [foldBetterSolutions] at h
  | cons x xs ih =>
    simp only [foldBetterSolutions]
    exact pickBetterSolution_mem_feasibleSet D
      (hl x (List.mem_cons_self ..))
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

private lemma foldBetterSolutions_le_of_mem {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    {l : List (Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)))}
    {x : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))} (hx : x ∈ l)
    {sx : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hsx : x = some sx) :
    ∃ s, foldBetterSolutions D l = some s ∧ D.objective s.1 s.2 ≤ D.objective sx.1 sx.2 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [foldBetterSolutions]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact pickBetterSolution_le_left D x (foldBetterSolutions D ys) hsx
    · obtain ⟨s', hs', hle'⟩ := ih hmem
      obtain ⟨s, hs, hle⟩ := pickBetterSolution_le_right D y (foldBetterSolutions D ys) hs'
      exact ⟨s, hs, hle.trans hle'⟩

/-- Recursive $\Delta$-Decomposition Branching search on a subtree rooted at `node`, terminating
by well-founded recursion on `node.rank L_obj U_obj L_row U_row` (incorporating pruning by
incumbent bound when `incumbent = some inc` satisfies `D.objective inc.1 inc.2 ≤
D.objective xyLP.1 xyLP.2`). -/
noncomputable def runDeltaDBNode {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ)
    {L_obj U_obj L_row U_row : ℤ}
    (hL_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, (L_obj : ℝ) / (Δ : ℝ) ≤
      D.blockObjective q (xy.1 q, xy.2 q))
    (hU_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, D.blockObjective q (xy.1 q, xy.2 q) ≤
      (U_obj : ℝ) / (Δ : ℝ))
    (hL_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow), (L_row : ℝ) / (Δ : ℝ) ≤
      D.blockRowVal q (xy.1 q) (xy.2 q) j)
    (hU_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow),
      D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (U_row : ℝ) / (Δ : ℝ))
    (step : ∀ nd : DeltaDBNode k mRow, DeltaDBNodeAction D Δ nd)
    (node : DeltaDBNode k mRow)
    (incumbent : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ))) :
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  match step node with
  | .lpInfeasible _ => incumbent
  | .lpOptimalInt xyLP _ _ _ => pickBetterSolution D incumbent (some xyLP)
  | .subproblemsMatch _ _ _ xStar yStar _ _ => pickBetterSolution D incumbent (some (xStar, yStar))
  | .branchFeasibleSubproblem xyLP hLP_mem _hLP_opt q zStarq hz_lt _ =>
    let _ : Decidable
        (∃ inc, incumbent = some inc ∧ D.objective inc.1 inc.2 ≤ D.objective xyLP.1 xyLP.2) :=
      Classical.propDecidable _
    if _hbound : ∃ inc, incumbent = some inc ∧ D.objective inc.1 inc.2 ≤ D.objective xyLP.1 xyLP.2
    then incumbent
    else
      let objChild := node.withObjCut q ⌈(Δ : ℝ) * zStarq⌉
      let _ : Decidable (nodeLPSet D Δ objChild).Nonempty := Classical.propDecidable _
      let inc₁ :=
        if _hne_obj : (nodeLPSet D Δ objChild).Nonempty then
          runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step objChild incumbent
        else incumbent
      let rowChildren := (Finset.univ : Finset mRow).toList.map fun j ↦
        let rChild := node.withRowCut q j
          (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)
        let _ : Decidable (nodeLPSet D Δ rChild).Nonempty := Classical.propDecidable _
        if _hne_row : (nodeLPSet D Δ rChild).Nonempty then
          runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step rChild none
        else none
      pickBetterSolution D inc₁ (foldBetterSolutions D rowChildren)
  | .branchInfeasibleSubproblem xyLP hLP_mem _hLP_opt q _ =>
    let _ : Decidable
        (∃ inc, incumbent = some inc ∧ D.objective inc.1 inc.2 ≤ D.objective xyLP.1 xyLP.2) :=
      Classical.propDecidable _
    if _hbound : ∃ inc, incumbent = some inc ∧ D.objective inc.1 inc.2 ≤ D.objective xyLP.1 xyLP.2
    then incumbent
    else
      let rowChildren := (Finset.univ : Finset mRow).toList.map fun j ↦
        let rChild := node.withRowCut q j
          (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)
        let _ : Decidable (nodeLPSet D Δ rChild).Nonempty := Classical.propDecidable _
        if _hne_row : (nodeLPSet D Δ rChild).Nonempty then
          runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step rChild none
        else none
      pickBetterSolution D incumbent (foldBetterSolutions D rowChildren)
termination_by node.rank L_obj U_obj L_row U_row
decreasing_by
  · exact node.rank_objChild_lt D hΔ hL_obj hU_obj q hLP_mem hz_lt ‹_›
  · exact node.rank_rowChild_lt D hΔ hL_row hU_row q _ hLP_mem ‹_›
  · exact node.rank_rowChild_lt D hΔ hL_row hU_row q _ hLP_mem ‹_›

/-- Soundness invariant of `runDeltaDBNode`:
1. Every returned solution belongs to `D.feasibleSet` (assuming the initial `incumbent` does).
2. Any initial `incumbent` is never worsened.
3. For every `xy ∈ nodeMIPSet D Δ node` whose blocks lie in `1/Δ ℤ`, `runDeltaDBNode` returns
   some solution `s` with `D.objective s.1 s.2 ≤ D.objective xy.1 xy.2`. -/
theorem runDeltaDBNode_spec {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ)
    {L_obj U_obj L_row U_row : ℤ}
    (hL_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, (L_obj : ℝ) / (Δ : ℝ) ≤
      D.blockObjective q (xy.1 q, xy.2 q))
    (hU_obj : ∀ xy ∈ D.lpRelaxation, ∀ q : Fin k, D.blockObjective q (xy.1 q, xy.2 q) ≤
      (U_obj : ℝ) / (Δ : ℝ))
    (hL_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow), (L_row : ℝ) / (Δ : ℝ) ≤
      D.blockRowVal q (xy.1 q) (xy.2 q) j)
    (hU_row : ∀ xy ∈ D.lpRelaxation, ∀ (q : Fin k) (j : mRow),
      D.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (U_row : ℝ) / (Δ : ℝ))
    (step : ∀ nd : DeltaDBNode k mRow, DeltaDBNodeAction D Δ nd)
    (node : DeltaDBNode k mRow)
    (incumbent : Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)))
    (hinc : ∀ sol, incumbent = some sol → sol ∈ D.feasibleSet) :
    (∀ sol, runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step node incumbent = some sol →
      sol ∈ D.feasibleSet) ∧
    (∀ inc, incumbent = some inc →
      ∃ s, runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step node incumbent = some s ∧
        D.objective s.1 s.2 ≤ D.objective inc.1 inc.2) ∧
    (∀ xy ∈ nodeMIPSet D Δ node,
      (∀ q, xy.1 q ∈ Pi.scaledIntPoints Δ (n q)) →
      (∀ q, xy.2 q ∈ Pi.scaledIntPoints Δ (ℓ q)) →
      ∃ s, runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step node incumbent = some s ∧
        D.objective s.1 s.2 ≤ D.objective xy.1 xy.2) := by
  fun_induction runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step node incumbent with
  | case1 node incumbent hempty =>
    refine ⟨hinc, fun inc h ↦ ⟨inc, h, le_refl _⟩, fun xy hxy _ _ ↦ ?_⟩
    exfalso
    have hmem := (mem_nodeMIPSet_iff.mp hxy).1
    rw [hempty] at hmem
    exact hmem
  | case2 node incumbent xyLP hLP_mem hLP_opt hint =>
    have hsound := prune_by_lpOptimal_intPoints_sound D Δ node hLP_mem hLP_opt hint
    refine ⟨pickBetterSolution_mem_feasibleSet D hinc fun sol hs ↦ by cases hs; exact hsound.1,
      fun inc h ↦ pickBetterSolution_le_left D incumbent (some xyLP) h,
      fun xy hxy _ _ ↦ ?_⟩
    obtain ⟨s, hs, hle⟩ := pickBetterSolution_le_right D incumbent (some xyLP) rfl
    exact ⟨s, hs, hle.trans (hsound.2 xy hxy)⟩
  | case3 node incumbent xyLP hLP_mem hLP_opt xStar yStar hsub_feas hsub_obj =>
    have hsound := prune_by_subproblems_match_sound D Δ node hLP_mem hLP_opt xStar yStar
      hsub_feas hsub_obj
    refine ⟨pickBetterSolution_mem_feasibleSet D hinc fun sol hs ↦ by cases hs; exact hsound.1,
      fun inc h ↦ pickBetterSolution_le_left D incumbent (some (xStar, yStar)) h,
      fun xy hxy _ _ ↦ ?_⟩
    obtain ⟨s, hs, hle⟩ := pickBetterSolution_le_right D incumbent (some (xStar, yStar)) rfl
    exact ⟨s, hs, hle.trans (hsound.2 xy hxy)⟩
  | case4 node incumbent xyLP hLP_mem hLP_opt q zStarq hz_lt hz_lb _hstep hbound =>
    obtain ⟨inc, hinc_eq, hinc_le⟩ := hbound
    refine ⟨hinc, fun inc' h ↦ ⟨inc', h, le_refl _⟩, fun xy hxy _ _ ↦ ?_⟩
    exact ⟨inc, hinc_eq, prune_by_bound_sound D Δ node hLP_opt hinc_le xy hxy⟩
  | case5 node incumbent xyLP hLP_mem hLP_opt q zStarq hz_lt hz_lb _hstep _hbound objChild
      _instObj inc₁ rowChildren ihObj ihRows =>
    have hinc₁_feas : ∀ sol, inc₁ = some sol → sol ∈ D.feasibleSet := by
      dsimp only [inc₁]
      split_ifs with hne_obj
      · exact (ihObj hne_obj hinc).1
      · exact hinc
    have hinc₁_preserve : ∀ inc, incumbent = some inc →
        ∃ s, inc₁ = some s ∧ D.objective s.1 s.2 ≤ D.objective inc.1 inc.2 := by
      intro inc h
      dsimp only [inc₁]
      split_ifs with hne_obj
      · exact (ihObj hne_obj hinc).2.1 inc h
      · exact ⟨inc, h, le_refl _⟩
    have hrows_feas : ∀ x ∈ rowChildren, ∀ sol, x = some sol → sol ∈ D.feasibleSet := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      dsimp only
      split_ifs with hne_row
      · exact (ihRows j hne_row (fun _ h ↦ by cases h)).1
      · intro sol h
        cases h
    refine ⟨pickBetterSolution_mem_feasibleSet D hinc₁_feas
        (foldBetterSolutions_mem_feasibleSet D rowChildren hrows_feas),
      fun inc h ↦ ?_,
      fun xy hxy hxgrid hygrid ↦ ?_⟩
    · obtain ⟨s₁, hs₁, hle₁⟩ := hinc₁_preserve inc h
      obtain ⟨s, hs, hle₂⟩ :=
        pickBetterSolution_le_left D inc₁ (foldBetterSolutions D rowChildren) hs₁
      exact ⟨s, hs, hle₂.trans hle₁⟩
    · rcases node.branchChildren_preserves_scaledIntPoints D hΔ q hLP_mem zStarq hz_lt hz_lb
          hxy (hxgrid q) (hygrid q) with hobj | ⟨j, hrow⟩
      · have hne_obj : (nodeLPSet D Δ objChild).Nonempty := ⟨xy, (mem_nodeMIPSet_iff.mp hobj).1⟩
        have hinc₁_eq : inc₁ = runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step objChild
            incumbent := dite_eq_left hne_obj
        obtain ⟨s₁, hs₁, hle₁⟩ := (ihObj hne_obj hinc).2.2 xy hobj hxgrid hygrid
        rw [← hinc₁_eq] at hs₁
        obtain ⟨s, hs, hle₂⟩ :=
          pickBetterSolution_le_left D inc₁ (foldBetterSolutions D rowChildren) hs₁
        exact ⟨s, hs, hle₂.trans hle₁⟩
      · let rChild := node.withRowCut q j
          (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)
        have hne_row : (nodeLPSet D Δ rChild).Nonempty := ⟨xy, (mem_nodeMIPSet_iff.mp hrow).1⟩
        obtain ⟨sr, hsr, hler⟩ :=
          (ihRows j hne_row (fun _ h ↦ by cases h)).2.2 xy hrow hxgrid hygrid
        have hmem_list :
            runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step rChild none ∈ rowChildren := by
          refine List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), ?_⟩
          exact dite_eq_left hne_row
        obtain ⟨sf, hsf, hlef⟩ := foldBetterSolutions_le_of_mem D hmem_list hsr
        obtain ⟨s, hs, hle⟩ :=
          pickBetterSolution_le_right D inc₁ (foldBetterSolutions D rowChildren) hsf
        exact ⟨s, hs, hle.trans (hlef.trans hler)⟩
  | case6 node incumbent xyLP hLP_mem hLP_opt q hempty _hstep hbound =>
    obtain ⟨inc, hinc_eq, hinc_le⟩ := hbound
    refine ⟨hinc, fun inc' h ↦ ⟨inc', h, le_refl _⟩, fun xy hxy _ _ ↦ ?_⟩
    exact ⟨inc, hinc_eq, prune_by_bound_sound D Δ node hLP_opt hinc_le xy hxy⟩
  | case7 node incumbent xyLP hLP_mem hLP_opt q hempty _hstep _hbound rowChildren ihRows =>
    have hrows_feas : ∀ x ∈ rowChildren, ∀ sol, x = some sol → sol ∈ D.feasibleSet := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      dsimp only
      split_ifs with hne_row
      · exact (ihRows j hne_row (fun _ h ↦ by cases h)).1
      · intro sol h
        cases h
    refine ⟨pickBetterSolution_mem_feasibleSet D hinc
        (foldBetterSolutions_mem_feasibleSet D rowChildren hrows_feas),
      fun inc h ↦ pickBetterSolution_le_left D incumbent (foldBetterSolutions D rowChildren) h,
      fun xy hxy hxgrid hygrid ↦ ?_⟩
    obtain ⟨j, hrow⟩ := node.infeasibleSubproblemChildren_preserves_scaledIntPoints
      D hΔ q (xyLP.1 q) (xyLP.2 q) hempty hxy (hxgrid q) (hygrid q)
    let rChild := node.withRowCut q j
      (⌈(Δ : ℝ) * D.blockRowVal q (xyLP.1 q) (xyLP.2 q) j⌉ - 1)
    have hne_row : (nodeLPSet D Δ rChild).Nonempty := ⟨xy, (mem_nodeMIPSet_iff.mp hrow).1⟩
    obtain ⟨sr, hsr, hler⟩ :=
      (ihRows j hne_row (fun _ h ↦ by cases h)).2.2 xy hrow hxgrid hygrid
    have hmem_list :
        runDeltaDBNode D hΔ hL_obj hU_obj hL_row hU_row step rChild none ∈ rowChildren := by
      refine List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), ?_⟩
      exact dite_eq_left hne_row
    obtain ⟨sf, hsf, hlef⟩ := foldBetterSolutions_le_of_mem D hmem_list hsr
    obtain ⟨s, hs, hle⟩ :=
      pickBetterSolution_le_right D incumbent (foldBetterSolutions D rowChildren) hsf
    exact ⟨s, hs, hle.trans (hlef.trans hler)⟩

/-- Top-level $\Delta$-Decomposition Branching algorithm starting at `DeltaDBNode.root k mRow` with
`incumbent = none` (`section_decbranching.tex:407-445`). -/
noncomputable def runDeltaDB {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ)
    (hbdd : IsBoundedLPRelaxation D)
    (step : ∀ nd : DeltaDBNode k mRow, DeltaDBNodeAction D Δ nd) :
    Option ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  let bds := exists_scaled_bounds_of_isBounded_lpRelaxation D hbdd hΔ
  runDeltaDBNode D hΔ
    (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).1)
    (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).2)
    (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).1)
    (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).2)
    step (DeltaDBNode.root k mRow) none

/-- **Theorem 4.5 (`\label{Theorem:DBterminatesexact}`, `section_decbranching.tex:407-445`)**:
under Assumption 4.4 (`IsBoundedLPRelaxation D` and exact arithmetic / subproblem solving `step`),
for any `k`-block MIP `D` whose continuous constraint matrix `D.toMixedIntegerProblem.A` is
`Δ`-regular (`0 < Δ`), $\Delta$-Decomposition Branching (`runDeltaDB`) terminates in finitely
many iterations and returns an exact optimal solution `xy*` (`D.IsOptimal xy*`) whenever
`D.feasibleSet.Nonempty`. -/
theorem deltaDB_terminates_exact {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [∀ q, Finite (m q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ}
    (hA : (D.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : IsBoundedLPRelaxation D)
    (step : ∀ nd : DeltaDBNode k mRow, DeltaDBNodeAction D Δ nd)
    (hne : D.feasibleSet.Nonempty) :
    ∃ xyStar, runDeltaDB D hA.pos hbdd step = some xyStar ∧ D.IsOptimal xyStar := by
  let P := D.toMixedIntegerProblem
  have hP_bdd : Bornology.IsBounded P.lpRelaxation := by
    have heq : P.lpRelaxation =
        (fun xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) ↦ (sigmaPack xy.1, sigmaPack xy.2)) ''
          D.lpRelaxation := by
      ext uv
      constructor
      · intro huv
        refine ⟨(sigmaUnpack uv.1, sigmaUnpack uv.2), ?_,
          Prod.ext (sigmaPack_sigmaUnpack _) (sigmaPack_sigmaUnpack _)⟩
        rw [← D.mem_toMixedIntegerProblem_lpRelaxation_iff,
          sigmaPack_sigmaUnpack, sigmaPack_sigmaUnpack]
        exact huv
      · rintro ⟨xy, hxy, rfl⟩
        exact (D.mem_toMixedIntegerProblem_lpRelaxation_iff xy.1 xy.2).mpr hxy
    rw [heq]
    have hlip : LipschitzWith 1
        (fun xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) ↦ (sigmaPack xy.1, sigmaPack xy.2)) := by
      refine LipschitzWith.of_dist_le_mul fun xy₁ xy₂ ↦ ?_
      simp only [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
      constructor
      · refine (dist_pi_le_iff (le_trans dist_nonneg (le_max_left _ _))).mpr fun ⟨q, i⟩ ↦ ?_
        rw [sigmaPack_apply, sigmaPack_apply]
        have h1 : dist (xy₁.1 q i) (xy₂.1 q i) ≤ dist (xy₁.1 q) (xy₂.1 q) :=
          dist_le_pi_dist (xy₁.1 q) (xy₂.1 q) i
        have h2 : dist (xy₁.1 q) (xy₂.1 q) ≤ dist xy₁.1 xy₂.1 :=
          dist_le_pi_dist xy₁.1 xy₂.1 q
        exact (h1.trans h2).trans (le_max_left _ _)
      · refine (dist_pi_le_iff (le_trans dist_nonneg (le_max_right _ _))).mpr fun ⟨q, i⟩ ↦ ?_
        rw [sigmaPack_apply, sigmaPack_apply]
        have h1 : dist (xy₁.2 q i) (xy₂.2 q i) ≤ dist (xy₁.2 q) (xy₂.2 q) :=
          dist_le_pi_dist (xy₁.2 q) (xy₂.2 q) i
        have h2 : dist (xy₁.2 q) (xy₂.2 q) ≤ dist xy₁.2 xy₂.2 :=
          dist_le_pi_dist xy₁.2 xy₂.2 q
        exact (h1.trans h2).trans (le_max_right _ _)
    exact hlip.isBounded_image (isBoundedLPRelaxation_def D ▸ hbdd)
  have hP_ne : P.feasibleSet.Nonempty := by
    obtain ⟨xy, hxy⟩ := hne
    exact ⟨(sigmaPack xy.1, sigmaPack xy.2),
      (D.mem_toMixedIntegerProblem_feasibleSet_iff xy.1 xy.2).mpr hxy⟩
  obtain ⟨uvDelta, huv_opt, huv_xgrid, huv_ygrid⟩ :=
    P.exists_isOptimal_mem_scaledIntPoints hA hP_bdd hP_ne
  let xyDelta : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) := (sigmaUnpack uvDelta.1, sigmaUnpack uvDelta.2)
  have hxyDelta_opt : D.IsOptimal xyDelta := by
    rw [← D.toMixedIntegerProblem_isOptimal_iff]
    simpa only [xyDelta, sigmaPack_sigmaUnpack] using huv_opt
  have hxgrid : ∀ q, xyDelta.1 q ∈ Pi.scaledIntPoints Δ (n q) := by
    intro q
    rw [Pi.mem_scaledIntPoints_iff] at huv_xgrid ⊢
    intro i
    dsimp only [xyDelta]
    rw [sigmaUnpack_apply]
    exact huv_xgrid ⟨q, i⟩
  have hygrid : ∀ q, xyDelta.2 q ∈ Pi.scaledIntPoints Δ (ℓ q) := by
    intro q
    rw [Pi.mem_scaledIntPoints_iff] at huv_ygrid ⊢
    intro i
    dsimp only [xyDelta]
    rw [sigmaUnpack_apply]
    exact huv_ygrid ⟨q, i⟩
  let bds := exists_scaled_bounds_of_isBounded_lpRelaxation D hbdd hA.pos
  have hspec := runDeltaDBNode_spec D hA.pos
    (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).1)
    (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).2)
    (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).1)
    (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).2)
    step (DeltaDBNode.root k mRow) none (fun _ h ↦ by cases h)
  have hmem_root : xyDelta ∈ nodeMIPSet D Δ (DeltaDBNode.root k mRow) := by
    rw [nodeMIPSet_root]
    exact (D.isOptimal_iff.mp hxyDelta_opt).1
  obtain ⟨xyStar, hrun, hle⟩ := hspec.2.2 xyDelta hmem_root hxgrid hygrid
  refine ⟨xyStar, hrun, D.isOptimal_iff.mpr ⟨hspec.1 xyStar hrun, fun uv huv ↦ ?_⟩⟩
  exact hle.trans ((D.isOptimal_iff.mp hxyDelta_opt).2 uv huv)

/-- **Infeasible-MIP equivalence (`section_decbranching.tex:448-451`)**:
under Assumption 4.4, the mixed-integer problem `D` is infeasible (`D.feasibleSet = ∅`) if and
only if $\Delta$-Decomposition Branching (`runDeltaDB`) terminates without returning any
feasible solution (`runDeltaDB ... = none`). -/
theorem deltaDB_eq_none_iff_infeasible {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)] [∀ q, Finite (m q)] [Fintype mRow]
    [DecidableEq (Fin k)] [DecidableEq mRow]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ}
    (hA : (D.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : IsBoundedLPRelaxation D)
    (step : ∀ nd : DeltaDBNode k mRow, DeltaDBNodeAction D Δ nd) :
    runDeltaDB D hA.pos hbdd step = none ↔ D.feasibleSet = ∅ := by
  constructor
  · intro hnone
    by_contra hne_empty
    have hne : D.feasibleSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_empty
    obtain ⟨xyStar, hsome, _⟩ := deltaDB_terminates_exact D hA hbdd step hne
    rw [hnone] at hsome
    cases hsome
  · intro hempty
    rcases hres : runDeltaDB D hA.pos hbdd step with _ | xyStar
    · rfl
    · exfalso
      let bds := exists_scaled_bounds_of_isBounded_lpRelaxation D hbdd hA.pos
      have hspec := runDeltaDBNode_spec D hA.pos
        (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).1)
        (fun xy h q ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.1 xy h q).2)
        (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).1)
        (fun xy h q j ↦ (bds.choose_spec.choose_spec.choose_spec.choose_spec.2 xy h q j).2)
        step (DeltaDBNode.root k mRow) none (fun _ h ↦ by cases h)
      have hmem : xyStar ∈ D.feasibleSet := hspec.1 xyStar hres
      rw [hempty] at hmem
      exact hmem

end Papers.arxiv_2410_22147
