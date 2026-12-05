module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Scavuzzo, Karen Aardal, Neil
   Yorke-Smith, "Learning optimal objective values for MILP", arXiv:2411.18321,
   https://arxiv.org/abs/2411.18321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18321.Defs

/-!
# Branch-and-Bound, Solving Phases, and Berthold--Hendel--Philipp Classifiers

Formalization under standard Lean axioms of Sections 2 and 3 of *Learning Optimal Objective
Values for MILP* (`arXiv:2411.18321`):

1. **LP relaxation lower bounds and rational polyhedrality**: `z^{LP} ≤ c^T x` for MILP-feasible
   `x`, `z^{LP} ≤ z^*`, incumbent upper bounds `z^* ≤ c^T x`, MILP optimality from integral LP
   optima, strong LP duality attainment for bounded feasible relaxations, and bridges between
   `MilpInstance.lpFeasibleSet` / `MilpInstance.nodeLpFeasibleSet` and
   `TauCeti.IsRationalPolyhedron`.
2. **B&B tree partitions and depths**: exact three-way partition `T_t = I_t ⊔ L_t ⊔ O_t`,
   cardinality identity `|T_t| = |I_t| + |L_t| + |O_t|`, full binary tree leaf-count identity
   `|L_t| + |O_t| = |I_t| + 1`, root depth `0`, and child membership at `v ++ [false]` and
   `v ++ [true]`.
3. **Pruning soundness, global dual bound, and the open-node lower bound discrepancy**: pruning
   domination and optimality preservation, global tree-cover decomposition under
   `IsSoundBbSnapshot`, unconditional validity of `BbTree.dualBound` across all solving phases,
   repaired validity of `BbTree.openLowerBound` in Phases 1--2 (and whenever `L_t = ∅`), and a
   concrete `2 × 2` MILP Phase 3 counterexample where `z^* < z̲(t)`.
4. **Solving phases and termination certificates**: exhaustiveness, mutual exclusivity, monotone
   phase progression under improving incumbents, and termination certificates for optimality and
   infeasibility.
5. **Berthold--Hendel--Philipp classifiers**: binary range `{0, 1}`, irreversibility/persistence
   over time, `R^1(t) ⊆ O_t` characterization, and a concrete B&B trajectory witnessing premature
   positive predictions by both `C^{\mathrm{est}}` and `C^{\mathrm{rank-1}}` while still in
   Phase 2 (improvement).

## Main declarations

- `MilpInstance.rootLpVal_le_objective_of_isMilpFeasible`, `MilpInstance.rootLpVal_le_optVal`,
  `MilpInstance.optVal_le_objective_of_isMilpFeasible`,
  `MilpInstance.isMilpOptimal_of_isLpOptimal_int`,
  `MilpInstance.lpFeasibleSet_isRationalPolyhedron`,
  `MilpInstance.nodeLpFeasibleSet_isRationalPolyhedron`,
  `MilpInstance.milpFeasibleSet_eq_inter`.
- `BbTree.disjoint_innerNodes_leafNodes`, `BbTree.disjoint_innerNodes_openNodes`,
  `BbTree.disjoint_leafNodes_openNodes`, `BbTree.disjoint_processedNodes_openNodes`,
  `BbTree.innerNodes_union_leafNodes_union_openNodes`, `BbTree.card_nodes_eq_add`,
  `BbTree.card_leafNodes_add_openNodes`.
- `MilpInstance.nodeMilpFeasibleSet_ge_of_canPruneByBound`,
  `MilpInstance.isMilpOptimal_of_node_optimal_and_canPruneByBound`,
  `IsSoundBbSnapshot.mem_openNodes_or_incumbent_le`,
  `IsSoundBbSnapshot.dualBound_le_optVal`,
  `IsSoundBbSnapshot.openLowerBound_le_optVal_of_not_proving`,
  `IsSoundBbSnapshot.openLowerBound_le_optVal_of_leafNodes_empty`,
  `exists_proving_phase_openLowerBound_gt_optVal`.
- `classifyPhase_eq_feasibility_iff`, `classifyPhase_eq_improvement_iff`,
  `classifyPhase_eq_proving_iff`, `classifyPhase_proving_of_le`,
  `classifyDetailedPhase_improvementFromFivePct_of_le`,
  `IsSoundBbSnapshot.isMilpOptimal_of_openNodes_empty`,
  `IsSoundBbSnapshot.milpFeasibleSet_eq_empty_of_openNodes_empty_none`.
- `bestEstimateClassifier_binary`, `rankOneClassifier_binary`, `bestEstimateClassifier_mono`,
  `rankOneClassifier_mono`, `BbTree.rankOneOpenNodes_subset_openNodes`,
  `BbTree.mem_rankOneOpenNodes_of_no_processed_at_depth`,
  `exists_premature_berthold_classifiers_in_improvement`.

## Source correspondence

From `arXiv:2411.18321`:

- `background.tex`, `\label{eq:MILP}`: LP relaxation lower bounds, integrality optimality,
  strong LP duality attainment, and rational polyhedrality of `lpFeasibleSet` and
  `nodeLpFeasibleSet`.
- `background.tex`, lines 17--26: B&B three-way partition `T_t = I_t ⊔ L_t ⊔ O_t`, binary tree
  cardinality identity, pruning soundness, `dualBound_le_optVal`,
  `openLowerBound_le_optVal_of_not_proving`, and `exists_proving_phase_openLowerBound_gt_optVal`.
- `background.tex`, lines 30--38 and `results.tex`, line 40: solving phase characterizations,
  monotone phase progression, and termination optimality/infeasibility certificates.
- `related.tex`, `\label{eq:estimate_classifier}`, `\label{eq:rank1_classifier}`, line 30:
  binary range and temporal monotonicity of `bestEstimateClassifier` and `rankOneClassifier`,
  `BbTree.rankOneOpenNodes` containment, and `exists_premature_berthold_classifiers_in_improvement`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18321

open scoped Matrix

/-! ### 1. LP Relaxation Lower Bounds, Strong Duality, and Rational Polyhedrality -/

section LpRelaxationAndPolyhedrality
variable {m n : Type*} [Fintype n]

/-- If the root LP objective image is bounded below, then `P.rootLpVal ≤ P.objective x` for every
LP-feasible point `x`. -/
theorem MilpInstance.rootLpVal_le_objective_of_isLpFeasible (P : MilpInstance m n)
    (hbdd : BddBelow (P.objective '' P.lpFeasibleSet)) {x : n → ℝ} (hx : P.IsLpFeasible x) :
    P.rootLpVal ≤ P.objective x := by
  rw [MilpInstance.rootLpVal_def]
  exact csInf_le hbdd ⟨x, (P.mem_lpFeasibleSet_iff x).mpr hx, rfl⟩

/-- If the root LP objective image is bounded below, then `P.rootLpVal ≤ P.objective x` for every
MILP-feasible point `x`. -/
theorem MilpInstance.rootLpVal_le_objective_of_isMilpFeasible (P : MilpInstance m n)
    (hbdd : BddBelow (P.objective '' P.lpFeasibleSet)) {x : n → ℝ} (hx : P.IsMilpFeasible x) :
    P.rootLpVal ≤ P.objective x :=
  P.rootLpVal_le_objective_of_isLpFeasible hbdd hx.to_isLpFeasible

/-- If the root LP objective image is bounded below, then so is the MILP objective image. -/
lemma MilpInstance.bddBelow_milp_of_lp (P : MilpInstance m n)
    (hbdd : BddBelow (P.objective '' P.lpFeasibleSet)) :
    BddBelow (P.objective '' P.milpFeasibleSet) :=
  hbdd.mono (Set.image_mono P.milpFeasibleSet_subset_lpFeasibleSet)

/-- For any feasible MILP whose root LP relaxation is bounded below, `P.rootLpVal ≤ P.optVal`. -/
theorem MilpInstance.rootLpVal_le_optVal (P : MilpInstance m n)
    (hne : P.milpFeasibleSet.Nonempty) (hbdd : BddBelow (P.objective '' P.lpFeasibleSet)) :
    P.rootLpVal ≤ P.optVal := by
  rw [MilpInstance.rootLpVal_def, MilpInstance.optVal_def]
  exact csInf_le_csInf hbdd (hne.image P.objective)
    (Set.image_mono P.milpFeasibleSet_subset_lpFeasibleSet)

/-- Any MILP-feasible vector yields an upper bound `P.optVal ≤ P.objective x` whenever the MILP
objective image is bounded below. -/
theorem MilpInstance.optVal_le_objective_of_isMilpFeasible (P : MilpInstance m n)
    (hbdd : BddBelow (P.objective '' P.milpFeasibleSet)) {x : n → ℝ} (hx : P.IsMilpFeasible x) :
    P.optVal ≤ P.objective x := by
  rw [MilpInstance.optVal_def]
  exact csInf_le hbdd ⟨x, (P.mem_milpFeasibleSet_iff x).mpr hx, rfl⟩

/-- If a root LP-optimal solution satisfies integrality on `P.intVars`, then it is MILP-optimal
and `P.optVal = P.rootLpVal`. -/
theorem MilpInstance.isMilpOptimal_of_isLpOptimal_int (P : MilpInstance m n) {x : n → ℝ}
    (hlp : P.IsLpOptimal x) (hint : ∀ j ∈ P.intVars, ∃ z : ℤ, (z : ℝ) = x j) :
    P.IsMilpOptimal x ∧ P.optVal = P.rootLpVal := by
  obtain ⟨hxLp, hmin⟩ := (P.isLpOptimal_iff x).mp hlp
  have hxMilp : P.IsMilpFeasible x := (P.isMilpFeasible_iff x).mpr ⟨hxLp, hint⟩
  have hxOpt : P.IsMilpOptimal x :=
    (P.isMilpOptimal_iff x).mpr ⟨hxMilp, fun x' hx' ↦ hmin x' hx'.to_isLpFeasible⟩
  exact ⟨hxOpt, hxOpt.objective_eq_optVal.symm.trans hlp.objective_eq_rootLpVal⟩

/-- Variant of `MilpInstance.isMilpOptimal_of_isLpOptimal_int` taking `x ∈ mixedIntPoints`. -/
theorem MilpInstance.isMilpOptimal_of_isLpOptimal_mem_mixedIntPoints (P : MilpInstance m n)
    {x : n → ℝ} (hlp : P.IsLpOptimal x) (hint : x ∈ mixedIntPoints (↑P.intVars : Set n)) :
    P.IsMilpOptimal x ∧ P.optVal = P.rootLpVal :=
  P.isMilpOptimal_of_isLpOptimal_int hlp ((mem_mixedIntPoints_iff).mp hint)

/-- Exact intersection identity for the MILP feasible set in terms of the LP relaxation polyhedron
and mixed-integer lattice constraints. -/
theorem MilpInstance.milpFeasibleSet_eq_inter (P : MilpInstance m n) :
    P.milpFeasibleSet = P.lpFeasibleSet ∩ mixedIntPoints (↑P.intVars : Set n) := by
  ext x
  rw [Set.mem_inter_iff, P.mem_milpFeasibleSet_iff, P.mem_lpFeasibleSet_iff, P.isMilpFeasible_def]

/-- When a root LP relaxation with finitely many constraints is feasible and bounded below, strong
LP duality guarantees existence of a primal LP-optimal vector attaining `P.rootLpVal` and a
corresponding dual optimal multiplier vector. -/
theorem MilpInstance.exists_isLpOptimal_and_dual_of_bddBelow [Fintype m] (P : MilpInstance m n)
    (hne : P.lpFeasibleSet.Nonempty) (hbdd : BddBelow (P.objective '' P.lpFeasibleSet)) :
    ∃ (x : n → ℝ) (y : m → ℝ), P.IsLpOptimal x ∧
      LinearProgramming.IsIneqDualOptimal P.realMatrix P.realRhs P.realCost y ∧
      P.objective x = P.rootLpVal ∧ P.realRhs ⬝ᵥ y = P.rootLpVal := by
  obtain ⟨x0, hx0⟩ := hne
  have hfeas : ∃ x, LinearProgramming.IsIneqPrimalFeasible P.realMatrix P.realRhs x :=
    ⟨x0, by rwa [← P.isLpFeasible_def, ← P.mem_lpFeasibleSet_iff]⟩
  have hbdd' :
      BddBelow ((P.realCost ⬝ᵥ ·) ''
        {x | LinearProgramming.IsIneqPrimalFeasible P.realMatrix P.realRhs x}) := by
    obtain ⟨δ, hδ⟩ := hbdd
    refine ⟨δ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← P.objective_def]
    exact hδ ⟨x, (P.mem_lpFeasibleSet_iff x).mpr ((P.isLpFeasible_def x).symm ▸ hx), rfl⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd'
  have hxLp : P.IsLpOptimal x := by rwa [P.isLpOptimal_def]
  refine ⟨x, y, hxLp, hy, hxLp.objective_eq_rootLpVal, ?_⟩
  rw [← hEq]
  exact hxLp.objective_eq_rootLpVal

/-- The root LP feasible set of an MILP with finitely many constraints is a rational polyhedron
with respect to the standard integral lattice `Pi.isIntegralLatticeInt n`. -/
theorem MilpInstance.lpFeasibleSet_isRationalPolyhedron [Finite m] (P : MilpInstance m n) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) P.lpFeasibleSet := by
  classical
  let A' : Matrix (m ⊕ n) n ℚ := Matrix.of fun r j ↦
    match r with
    | .inl i => -P.constraintMatrix i j
    | .inr j' => if j' = j then -1 else 0
  let b' : m ⊕ n → ℚ := Sum.elim (-P.rhs) 0
  have heq : P.lpFeasibleSet =
      (A'.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun r ↦ (b' r : ℝ)) := by
    ext x
    rw [P.mem_lpFeasibleSet_iff, P.isLpFeasible_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Sum.forall]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j' ↦ ?_)
    · have hrow :
          ((A'.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (.inl i) = -((P.realMatrix *ᵥ x) i) := by
        simp only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Rat.cast_neg,
          neg_mul, Finset.sum_neg_distrib, P.realMatrix_apply]
      rw [hrow]
      change P.realRhs i ≤ (P.realMatrix *ᵥ x) i ↔
        -((P.realMatrix *ᵥ x) i) ≤ ((b' (.inl i) : ℚ) : ℝ)
      simp only [b', Sum.elim_inl, Pi.neg_apply, Rat.cast_neg, P.realRhs_apply]
      exact neg_le_neg_iff.symm
    · have hrow : ((A'.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (.inr j') = -x j' := by
        simp only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, apply_ite,
          Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hrow]
      simp only [b', Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, neg_nonpos]
  rw [heq]
  exact isRationalPolyhedron_rat_halfspacePolyhedron A' b'

end LpRelaxationAndPolyhedrality

/-- A rational coordinate box `{x | InBox lb ub x}` in `n → ℝ` is a rational polyhedron. -/
theorem inBox_isRationalPolyhedron {n : Type*} [Finite n] (lb ub : n → Option ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) {x : n → ℝ | InBox lb ub x} := by
  classical
  let _ := Fintype.ofFinite n
  let A' : Matrix (n ⊕ n) n ℚ := Matrix.of fun r j ↦
    match r with
    | .inl j' => match lb j' with | none => 0 | some _ => if j' = j then -1 else 0
    | .inr j' => match ub j' with | none => 0 | some _ => if j' = j then 1 else 0
  let b' : n ⊕ n → ℚ := Sum.elim (fun j ↦ match lb j with | none => 0 | some q => -q)
    (fun j ↦ match ub j with | none => 0 | some q => q)
  have heq : {x : n → ℝ | InBox lb ub x} =
      (A'.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun r ↦ (b' r : ℝ)) := by
    ext x
    rw [Set.mem_ofPred_eq, inBox_def, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall]
    refine and_congr (forall_congr' fun j' ↦ ?_) (forall_congr' fun j' ↦ ?_)
    · cases hlb : lb j' with
      | none =>
        simp [A', b', hlb, Matrix.mulVec, dotProduct]
      | some q =>
        have hrow : ((A'.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (.inl j') = -x j' := by
          simp only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, hlb,
            apply_ite, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp only [b', Sum.elim_inl, hlb, Rat.cast_neg]
        rw [hrow, neg_le_neg_iff]
    · cases hub : ub j' with
      | none =>
        simp [A', b', hub, Matrix.mulVec, dotProduct]
      | some q =>
        have hrow : ((A'.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (.inr j') = x j' := by
          simp only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, hub,
            apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp only [b', Sum.elim_inr, hub]
        rw [hrow]
  rw [heq]
  exact isRationalPolyhedron_rat_halfspacePolyhedron A' b'

/-- Every B&B subproblem LP relaxation `P.nodeLpFeasibleSet lb ub` of an MILP with finitely many
constraints is a rational polyhedron. -/
theorem MilpInstance.nodeLpFeasibleSet_isRationalPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (P : MilpInstance m n) (lb ub : n → Option ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) (P.nodeLpFeasibleSet lb ub) := by
  have heq : P.nodeLpFeasibleSet lb ub = P.lpFeasibleSet ∩ {x : n → ℝ | InBox lb ub x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, P.mem_nodeLpFeasibleSet_iff,
      P.mem_lpFeasibleSet_iff]
  rw [heq]
  exact P.lpFeasibleSet_isRationalPolyhedron.inter (inBox_isRationalPolyhedron lb ub)

/-! ### 2. Branch-and-Bound Tree Node Partitions, Counts, and Depths -/

section TreePartitions

private lemma disjoint_map_consEmb_false_true (s t : Finset (List Bool)) :
    Disjoint (s.map (BbTree.consEmb false)) (t.map (BbTree.consEmb true)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_map, BbTree.consEmb_apply] at hv1 hv2
  rcases hv1 with ⟨_, _, rfl⟩
  rcases hv2 with ⟨_, _, h⟩
  cases h

private lemma disjoint_map_consEmb {s t : Finset (List Bool)} (b : Bool) (h : Disjoint s t) :
    Disjoint (s.map (BbTree.consEmb b)) (t.map (BbTree.consEmb b)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨u, hu1, rfl⟩ := Finset.mem_map.mp hv1
  obtain ⟨w, hw2, hw⟩ := Finset.mem_map.mp hv2
  rw [BbTree.consEmb_apply, BbTree.consEmb_apply, List.cons.injEq] at hw
  exact Finset.disjoint_left.mp h hu1 (hw.2 ▸ hw2)

private lemma disjoint_union_map_consEmb {s₁ s₂ t₁ t₂ : Finset (List Bool)}
    (h1 : Disjoint s₁ t₁) (h2 : Disjoint s₂ t₂) :
    Disjoint (s₁.map (BbTree.consEmb false) ∪ s₂.map (BbTree.consEmb true))
      (t₁.map (BbTree.consEmb false) ∪ t₂.map (BbTree.consEmb true)) := by
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨disjoint_map_consEmb false h1, disjoint_map_consEmb_false_true _ _⟩,
    ⟨(disjoint_map_consEmb_false_true _ _).symm, disjoint_map_consEmb true h2⟩⟩

namespace BbTree

/-- Processed inner nodes and processed leaf nodes of a B&B tree are disjoint. -/
theorem disjoint_innerNodes_leafNodes (T : BbTree) : Disjoint T.innerNodes T.leafNodes := by
  induction T with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    rw [innerNodes_branchNode, leafNodes_branchNode, Finset.disjoint_insert_left]
    exact ⟨by simp, disjoint_union_map_consEmb ihL ihR⟩

/-- Processed inner nodes and open nodes of a B&B tree are disjoint. -/
theorem disjoint_innerNodes_openNodes (T : BbTree) : Disjoint T.innerNodes T.openNodes := by
  induction T with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    rw [innerNodes_branchNode, openNodes_branchNode, Finset.disjoint_insert_left]
    exact ⟨by simp, disjoint_union_map_consEmb ihL ihR⟩

/-- Processed leaf nodes and open nodes of a B&B tree are disjoint. -/
theorem disjoint_leafNodes_openNodes (T : BbTree) : Disjoint T.leafNodes T.openNodes := by
  induction T with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    rw [leafNodes_branchNode, openNodes_branchNode]
    exact disjoint_union_map_consEmb ihL ihR

/-- All processed nodes (`I_t ∪ L_t`) are disjoint from the open nodes (`O_t`). -/
theorem disjoint_processedNodes_openNodes (T : BbTree) :
    Disjoint T.processedNodes T.openNodes := by
  rw [processedNodes_def, Finset.disjoint_union_left]
  exact ⟨T.disjoint_innerNodes_openNodes, T.disjoint_leafNodes_openNodes⟩

/-- Exact three-way partition of all tree nodes `T_t = I_t ∪ L_t ∪ O_t`. -/
theorem innerNodes_union_leafNodes_union_openNodes (T : BbTree) :
    T.innerNodes ∪ T.leafNodes ∪ T.openNodes = T.nodes := by
  induction T with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    rw [innerNodes_branchNode, leafNodes_branchNode, openNodes_branchNode, nodes_branchNode,
      Finset.insert_union, Finset.insert_union, ← ihL, ← ihR,
      Finset.map_union, Finset.map_union, Finset.map_union, Finset.map_union]
    congr 1
    ac_rfl

/-- Exact decomposition `T.processedNodes ∪ T.openNodes = T.nodes`. -/
theorem processedNodes_union_openNodes (T : BbTree) :
    T.processedNodes ∪ T.openNodes = T.nodes := by
  rw [processedNodes_def]
  exact T.innerNodes_union_leafNodes_union_openNodes

/-- Every inner node belongs to `T.nodes`. -/
lemma innerNodes_subset_nodes (T : BbTree) : T.innerNodes ⊆ T.nodes := by
  rw [← T.innerNodes_union_leafNodes_union_openNodes]
  exact Finset.subset_union_left.trans Finset.subset_union_left

/-- Every leaf node belongs to `T.nodes`. -/
lemma leafNodes_subset_nodes (T : BbTree) : T.leafNodes ⊆ T.nodes := by
  rw [← T.innerNodes_union_leafNodes_union_openNodes]
  exact Finset.subset_union_right.trans Finset.subset_union_left

/-- Every open node belongs to `T.nodes`. -/
lemma openNodes_subset_nodes (T : BbTree) : T.openNodes ⊆ T.nodes := by
  rw [← T.innerNodes_union_leafNodes_union_openNodes]
  exact Finset.subset_union_right

/-- Every processed node belongs to `T.nodes`. -/
lemma processedNodes_subset_nodes (T : BbTree) : T.processedNodes ⊆ T.nodes := by
  rw [← T.processedNodes_union_openNodes]
  exact Finset.subset_union_left

/-- Exact cardinality partition `|T_t| = |I_t| + |L_t| + |O_t|`. -/
theorem card_nodes_eq_add (T : BbTree) :
    T.nodes.card = T.innerNodes.card + T.leafNodes.card + T.openNodes.card := by
  rw [← T.innerNodes_union_leafNodes_union_openNodes]
  have h12 : Disjoint T.innerNodes T.leafNodes := T.disjoint_innerNodes_leafNodes
  have h123 : Disjoint (T.innerNodes ∪ T.leafNodes) T.openNodes := by
    rw [Finset.disjoint_union_left]
    exact ⟨T.disjoint_innerNodes_openNodes, T.disjoint_leafNodes_openNodes⟩
  rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-- Full binary tree leaf-count identity: `|L_t| + |O_t| = |I_t| + 1`. -/
theorem card_leafNodes_add_openNodes (T : BbTree) :
    T.leafNodes.card + T.openNodes.card = T.innerNodes.card + 1 := by
  induction T with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    rw [leafNodes_branchNode, openNodes_branchNode, innerNodes_branchNode]
    have hLnot : [] ∉ left.innerNodes.map (consEmb false) ∪
        right.innerNodes.map (consEmb true) := by
      simp
    rw [Finset.card_insert_of_notMem hLnot,
      Finset.card_union_of_disjoint (disjoint_map_consEmb_false_true _ _),
      Finset.card_union_of_disjoint (disjoint_map_consEmb_false_true _ _),
      Finset.card_union_of_disjoint (disjoint_map_consEmb_false_true _ _),
      Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_map,
      Finset.card_map, Finset.card_map]
    omega

/-- A child path `v ++ [b]` belongs to `T.nodes` if and only if `v` is an inner node of `T`. -/
theorem append_singleton_mem_nodes_iff (T : BbTree) (v : List Bool) (b : Bool) :
    v ++ [b] ∈ T.nodes ↔ v ∈ T.innerNodes := by
  induction T generalizing v with
  | openNode _ _ => simp
  | leafNode _ _ => simp
  | branchNode _ _ left right ihL ihR =>
    cases v with
    | nil =>
      cases b <;> simp
    | cons c u =>
      cases c with
      | false =>
        simpa using ihL u
      | true =>
        simpa using ihR u

/-- Every inner node `v ∈ T.innerNodes` has left child `v ++ [false]` in `T.nodes`. -/
theorem append_false_mem_nodes_of_mem_innerNodes {T : BbTree} {v : List Bool}
    (hv : v ∈ T.innerNodes) : v ++ [false] ∈ T.nodes :=
  (T.append_singleton_mem_nodes_iff v false).mpr hv

/-- Every inner node `v ∈ T.innerNodes` has right child `v ++ [true]` in `T.nodes`. -/
theorem append_true_mem_nodes_of_mem_innerNodes {T : BbTree} {v : List Bool}
    (hv : v ∈ T.innerNodes) : v ++ [true] ∈ T.nodes :=
  (T.append_singleton_mem_nodes_iff v true).mpr hv

end BbTree

/-- The root node has depth `0`. -/
theorem nodeDepth_nil : nodeDepth [] = 0 := rfl

/-- Appending a child bit increments `nodeDepth` by `1`. -/
theorem nodeDepth_append_singleton (v : List Bool) (b : Bool) :
    nodeDepth (v ++ [b]) = nodeDepth v + 1 := by
  simp

/-- Prepending a branch bit increments `nodeDepth` by `1`. -/
theorem nodeDepth_cons (b : Bool) (v : List Bool) :
    nodeDepth (b :: v) = nodeDepth v + 1 := by
  simp

end TreePartitions

/-! ### 3. Pruning Soundness, Global Dual Bounds, and the Open-Node Discrepancy -/

section PruningAndDualBounds
variable {m n : Type*} [Fintype n]

/-- If a node's LP relaxation is infeasible, then its MILP subproblem is infeasible. -/
theorem MilpInstance.nodeMilpFeasibleSet_eq_empty_of_nodeLpFeasibleSet_eq_empty
    (P : MilpInstance m n) {lb ub : n → Option ℚ}
    (h : P.nodeLpFeasibleSet lb ub = ∅) :
    P.nodeMilpFeasibleSet lb ub = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, P.mem_nodeMilpFeasibleSet_iff]
  rintro ⟨hxMilp, hxBox⟩
  have hxLp : x ∈ P.nodeLpFeasibleSet lb ub :=
    (P.mem_nodeLpFeasibleSet_iff lb ub x).mpr ⟨hxMilp.to_isLpFeasible, hxBox⟩
  rw [h] at hxLp
  exact hxLp

/-- **Pruning soundness by bound (incumbent domination)**: if `lpBound` is a valid lower bound on
the node LP relaxation and `CanPruneByBound lpBound (P.objective xBar)` holds, then every
MILP-feasible solution in the node subproblem has objective at least `P.objective xBar`. -/
theorem MilpInstance.nodeMilpFeasibleSet_ge_of_canPruneByBound (P : MilpInstance m n)
    {lb ub : n → Option ℚ} {lpBound : ℝ} {xBar : n → ℝ}
    (hlp : ∀ x ∈ P.nodeLpFeasibleSet lb ub, lpBound ≤ P.objective x)
    (hprune : CanPruneByBound lpBound (P.objective xBar)) :
    ∀ x ∈ P.nodeMilpFeasibleSet lb ub, P.objective xBar ≤ P.objective x := by
  intro x hx
  rw [P.mem_nodeMilpFeasibleSet_iff] at hx
  have hxLp : x ∈ P.nodeLpFeasibleSet lb ub :=
    (P.mem_nodeLpFeasibleSet_iff lb ub x).mpr ⟨hx.1.to_isLpFeasible, hx.2⟩
  exact ((canPruneByBound_iff lpBound (P.objective xBar)).mp hprune).trans (hlp x hxLp)

/-- Pruning by bound rules out any strictly improving MILP-feasible solution in the pruned node.
-/
theorem MilpInstance.no_improving_in_node_of_canPruneByBound (P : MilpInstance m n)
    {lb ub : n → Option ℚ} {lpBound : ℝ} {xBar : n → ℝ}
    (hlp : ∀ x ∈ P.nodeLpFeasibleSet lb ub, lpBound ≤ P.objective x)
    (hprune : CanPruneByBound lpBound (P.objective xBar)) :
    ¬ ∃ x ∈ P.nodeMilpFeasibleSet lb ub, P.objective x < P.objective xBar := by
  rintro ⟨x, hx, hlt⟩
  exact not_le_of_gt hlt (P.nodeMilpFeasibleSet_ge_of_canPruneByBound hlp hprune x hx)

/-- If a prunable node contains an MILP-optimal solution and `xBar` is MILP-feasible, then `xBar`
is already MILP-optimal. -/
theorem MilpInstance.isMilpOptimal_of_node_optimal_and_canPruneByBound (P : MilpInstance m n)
    {lb ub : n → Option ℚ} {lpBound : ℝ} {xBar : n → ℝ}
    (hxBar : P.IsMilpFeasible xBar)
    (hlp : ∀ x ∈ P.nodeLpFeasibleSet lb ub, lpBound ≤ P.objective x)
    (hprune : CanPruneByBound lpBound (P.objective xBar))
    (hexOpt : ∃ x ∈ P.nodeMilpFeasibleSet lb ub, P.IsMilpOptimal x) :
    P.IsMilpOptimal xBar := by
  obtain ⟨xOpt, hxOptNode, hxOpt⟩ := hexOpt
  have hle : P.objective xBar ≤ P.objective xOpt :=
    P.nodeMilpFeasibleSet_ge_of_canPruneByBound hlp hprune xOpt hxOptNode
  exact (P.isMilpOptimal_iff xBar).mpr ⟨hxBar, fun x' hx' ↦ hle.trans (hxOpt.le_objective hx')⟩

/-- Strict bound pruning (`P.objective xBar < lpBound`) with a feasible incumbent guarantees the
pruned node contains no MILP-optimal solution. -/
theorem MilpInstance.no_optimal_in_node_of_objective_lt_lpBound (P : MilpInstance m n)
    {lb ub : n → Option ℚ} {lpBound : ℝ} {xBar : n → ℝ}
    (hxBar : P.IsMilpFeasible xBar)
    (hlp : ∀ x ∈ P.nodeLpFeasibleSet lb ub, lpBound ≤ P.objective x)
    (hlt : P.objective xBar < lpBound) :
    ∀ x ∈ P.nodeMilpFeasibleSet lb ub, ¬ P.IsMilpOptimal x := by
  intro x hx hxOpt
  rw [P.mem_nodeMilpFeasibleSet_iff] at hx
  have hxLp : x ∈ P.nodeLpFeasibleSet lb ub :=
    (P.mem_nodeLpFeasibleSet_iff lb ub x).mpr ⟨hx.1.to_isLpFeasible, hx.2⟩
  have hle : P.objective x ≤ P.objective xBar := hxOpt.le_objective hxBar
  linarith [hlp x hxLp]

private lemma tree_cover_aux (P : MilpInstance m n) (T : BbTree) :
    ∀ (lb ub : List Bool → n → Option ℚ) (incumbent : Option (n → ℝ)),
      (∀ v ∈ T.innerNodes,
        P.nodeMilpFeasibleSet (lb v) (ub v) ⊆
          P.nodeMilpFeasibleSet (lb (v ++ [false])) (ub (v ++ [false])) ∪
          P.nodeMilpFeasibleSet (lb (v ++ [true])) (ub (v ++ [true]))) →
      (∀ v ∈ T.leafNodes, ∀ x ∈ P.nodeMilpFeasibleSet (lb v) (ub v),
        ∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective x) →
      ∀ x ∈ P.nodeMilpFeasibleSet (lb []) (ub []),
        (∃ v ∈ T.openNodes, x ∈ P.nodeMilpFeasibleSet (lb v) (ub v)) ∨
          (∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective x) := by
  induction T with
  | openNode _ _ =>
    intro lb ub _ _ _ x hx
    exact Or.inl ⟨[], by simp, hx⟩
  | leafNode _ _ =>
    intro lb ub _ _ hleaf x hx
    exact Or.inr (hleaf [] (by simp) x hx)
  | branchNode _ _ left right ihL ihR =>
    intro lb ub incumbent hcover hleaf x hx
    have hsplit : x ∈ P.nodeMilpFeasibleSet (lb [false]) (ub [false]) ∪
        P.nodeMilpFeasibleSet (lb [true]) (ub [true]) :=
      hcover [] (by simp) hx
    rcases hsplit with hxL | hxR
    · have hcoverL : ∀ v ∈ left.innerNodes,
          P.nodeMilpFeasibleSet (lb (false :: v)) (ub (false :: v)) ⊆
            P.nodeMilpFeasibleSet (lb (false :: (v ++ [false]))) (ub (false :: (v ++ [false]))) ∪
            P.nodeMilpFeasibleSet (lb (false :: (v ++ [true]))) (ub (false :: (v ++ [true]))) := by
        intro v hv
        exact hcover (false :: v) (by simp [hv])
      have hleafL : ∀ v ∈ left.leafNodes,
          ∀ y ∈ P.nodeMilpFeasibleSet (lb (false :: v)) (ub (false :: v)),
          ∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective y := by
        intro v hv
        exact hleaf (false :: v) (by simp [hv])
      rcases ihL (fun u ↦ lb (false :: u)) (fun u ↦ ub (false :: u)) incumbent
          hcoverL hleafL x hxL with ⟨v, hv, hxv⟩ | hinc
      · exact Or.inl ⟨false :: v, by simp [hv], hxv⟩
      · exact Or.inr hinc
    · have hcoverR : ∀ v ∈ right.innerNodes,
          P.nodeMilpFeasibleSet (lb (true :: v)) (ub (true :: v)) ⊆
            P.nodeMilpFeasibleSet (lb (true :: (v ++ [false]))) (ub (true :: (v ++ [false]))) ∪
            P.nodeMilpFeasibleSet (lb (true :: (v ++ [true]))) (ub (true :: (v ++ [true]))) := by
        intro v hv
        exact hcover (true :: v) (by simp [hv])
      have hleafR : ∀ v ∈ right.leafNodes,
          ∀ y ∈ P.nodeMilpFeasibleSet (lb (true :: v)) (ub (true :: v)),
          ∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective y := by
        intro v hv
        exact hleaf (true :: v) (by simp [hv])
      rcases ihR (fun u ↦ lb (true :: u)) (fun u ↦ ub (true :: u)) incumbent
          hcoverR hleafR x hxR with ⟨v, hv, hxv⟩ | hinc
      · exact Or.inl ⟨true :: v, by simp [hv], hxv⟩
      · exact Or.inr hinc

/-- **B&B tree-cover theorem**: under `IsSoundBbSnapshot`, every MILP-feasible vector either
belongs to an open node's subproblem or has objective at least the current incumbent's value. -/
theorem IsSoundBbSnapshot.mem_openNodes_or_incumbent_le {P : MilpInstance m n} {T : BbTree}
    {lowerBox upperBox : List Bool → n → Option ℚ} {incumbent : Option (n → ℝ)}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox incumbent)
    {x : n → ℝ} (hx : P.IsMilpFeasible x) :
    (∃ v ∈ T.openNodes, x ∈ P.nodeMilpFeasibleSet (lowerBox v) (upperBox v)) ∨
      (∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective x) := by
  rw [isSoundBbSnapshot_def] at hsound
  rcases hsound with ⟨hroot, _, hcover, _, hleaf⟩
  have hbox0 : InBox (lowerBox []) (upperBox []) x := by
    rw [inBox_def]
    exact ⟨fun j ↦ by simp [(hroot j).1], fun j ↦ by simp [(hroot j).2]⟩
  have hx0 : x ∈ P.nodeMilpFeasibleSet (lowerBox []) (upperBox []) :=
    (P.mem_nodeMilpFeasibleSet_iff _ _ x).mpr ⟨hx, hbox0⟩
  exact tree_cover_aux P T lowerBox upperBox incumbent hcover hleaf x hx0

/-- Under `IsSoundBbSnapshot`, `T.dualBound (incumbent.map P.objective)` is a lower bound on the
objective of every MILP-feasible solution `x`. -/
theorem IsSoundBbSnapshot.dualBound_le_objective {P : MilpInstance m n} {T : BbTree}
    {lowerBox upperBox : List Bool → n → Option ℚ} {incumbent : Option (n → ℝ)}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox incumbent)
    {x : n → ℝ} (hx : P.IsMilpFeasible x) :
    T.dualBound (incumbent.map P.objective) ≤ P.objective x := by
  have hlp := ((isSoundBbSnapshot_def P T lowerBox upperBox incumbent).mp hsound).2.2.2.1
  have hmem := hsound.mem_openNodes_or_incumbent_le hx
  cases hinc : incumbent with
  | none =>
    rw [Option.map_none, BbTree.dualBound_none]
    rcases hmem with ⟨v, hv, hxv⟩ | ⟨xBar, hEq, _⟩
    · have hxLp : x ∈ P.nodeLpFeasibleSet (lowerBox v) (upperBox v) := by
        rw [P.mem_nodeMilpFeasibleSet_iff] at hxv
        exact (P.mem_nodeLpFeasibleSet_iff _ _ x).mpr ⟨hxv.1.to_isLpFeasible, hxv.2⟩
      exact (BbTree.openLowerBound_le hv).trans (hlp v (T.openNodes_subset_nodes hv) x hxLp)
    · rw [hinc] at hEq; cases hEq
  | some xBar =>
    rw [Option.map_some]
    by_cases hne : T.openNodes.Nonempty
    · rw [BbTree.dualBound_some_of_nonempty hne]
      rcases hmem with ⟨v, hv, hxv⟩ | ⟨xBar', hEq, hle⟩
      · have hxLp : x ∈ P.nodeLpFeasibleSet (lowerBox v) (upperBox v) := by
          rw [P.mem_nodeMilpFeasibleSet_iff] at hxv
          exact (P.mem_nodeLpFeasibleSet_iff _ _ x).mpr ⟨hxv.1.to_isLpFeasible, hxv.2⟩
        exact (min_le_right _ _).trans
          ((BbTree.openLowerBound_le hv).trans (hlp v (T.openNodes_subset_nodes hv) x hxLp))
      · rw [hinc, Option.some.injEq] at hEq
        subst hEq
        exact (min_le_left _ _).trans hle
    · have hempty : T.openNodes = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [BbTree.dualBound_some_of_empty hempty]
      rcases hmem with ⟨v, hv, _⟩ | ⟨xBar', hEq, hle⟩
      · rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)
      · rw [hinc, Option.some.injEq] at hEq
        subst hEq
        exact hle

/-- **Valid global dual bound across all solving phases**: under `IsSoundBbSnapshot`, for any
feasible MILP, `T.dualBound (incumbent.map P.objective) ≤ P.optVal`. -/
theorem IsSoundBbSnapshot.dualBound_le_optVal {P : MilpInstance m n} {T : BbTree}
    {lowerBox upperBox : List Bool → n → Option ℚ} {incumbent : Option (n → ℝ)}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox incumbent)
    (hne : P.milpFeasibleSet.Nonempty) :
    T.dualBound (incumbent.map P.objective) ≤ P.optVal := by
  rw [MilpInstance.optVal_def]
  refine le_csInf (hne.image P.objective) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hsound.dualBound_le_objective ((P.mem_milpFeasibleSet_iff x).mp hx)

/-- **Repaired open-node lower bound in Phases 1 and 2**: under `IsSoundBbSnapshot`, whenever
the solver is not in Phase 3 (`classifyPhase P.optVal (incumbent.map P.objective) ≠ .proving`),
`T.openNodes` is nonempty and `T.openLowerBound ≤ P.optVal`. -/
theorem IsSoundBbSnapshot.openLowerBound_le_optVal_of_not_proving {P : MilpInstance m n}
    {T : BbTree} {lowerBox upperBox : List Bool → n → Option ℚ} {incumbent : Option (n → ℝ)}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox incumbent)
    (hne : P.milpFeasibleSet.Nonempty)
    (hphase : classifyPhase P.optVal (incumbent.map P.objective) ≠ .proving) :
    T.openNodes.Nonempty ∧ T.openLowerBound ≤ P.optVal := by
  have hdual : T.dualBound (incumbent.map P.objective) ≤ P.optVal := hsound.dualBound_le_optVal hne
  have hbdd : BddBelow (P.objective '' P.milpFeasibleSet) :=
    ⟨T.dualBound (incumbent.map P.objective), by
      rintro _ ⟨x, hx, rfl⟩
      exact hsound.dualBound_le_objective ((P.mem_milpFeasibleSet_iff x).mp hx)⟩
  cases hinc : incumbent with
  | none =>
    rw [hinc, Option.map_none, BbTree.dualBound_none] at hdual
    obtain ⟨x, hx⟩ := hne
    rcases hsound.mem_openNodes_or_incumbent_le ((P.mem_milpFeasibleSet_iff x).mp hx) with
      ⟨v, hv, _⟩ | ⟨xBar, hEq, _⟩
    · exact ⟨⟨v, hv⟩, hdual⟩
    · rw [hinc] at hEq; cases hEq
  | some xBar =>
    rw [hinc, Option.map_some] at hphase hdual
    have hlt : P.optVal < P.objective xBar := by
      by_contra hle
      exact hphase ((classifyPhase_some_eq_proving_iff P.optVal (P.objective xBar)).mpr
        (not_lt.mp hle))
    have hex : ∃ y ∈ P.objective '' P.milpFeasibleSet, y < P.objective xBar := by
      have hne_img : (P.objective '' P.milpFeasibleSet).Nonempty := hne.image P.objective
      have hnot : ¬ ∀ y ∈ P.objective '' P.milpFeasibleSet, P.objective xBar ≤ y := fun h ↦
        not_lt_of_ge (le_csInf hne_img h) (by rwa [← MilpInstance.optVal_def])
      push Not at hnot
      exact hnot
    obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := hex
    have hopen : T.openNodes.Nonempty := by
      rcases hsound.mem_openNodes_or_incumbent_le ((P.mem_milpFeasibleSet_iff x).mp hx) with
        ⟨v, hv, _⟩ | ⟨xBar', hEq, hle⟩
      · exact ⟨v, hv⟩
      · rw [hinc, Option.some.injEq] at hEq
        subst hEq
        exact absurd hle (not_le_of_gt hxlt)
    rw [BbTree.dualBound_some_of_nonempty hopen] at hdual
    rcases min_le_iff.mp hdual with hbar | hlow
    · exact absurd hlt (not_lt_of_ge hbar)
    · exact ⟨hopen, hlow⟩

/-- Whenever no leaves have been processed yet (`T.leafNodes = ∅`), every MILP-feasible point
lies in some open node, so `T.openNodes` is nonempty and `T.openLowerBound ≤ P.optVal`. -/
theorem IsSoundBbSnapshot.openLowerBound_le_optVal_of_leafNodes_empty {P : MilpInstance m n}
    {T : BbTree} {lowerBox upperBox : List Bool → n → Option ℚ} {incumbent : Option (n → ℝ)}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox incumbent)
    (hne : P.milpFeasibleSet.Nonempty) (hleaf : T.leafNodes = ∅) :
    T.openNodes.Nonempty ∧ T.openLowerBound ≤ P.optVal := by
  have hsoundNone : IsSoundBbSnapshot P T lowerBox upperBox none := by
    rw [isSoundBbSnapshot_def] at hsound ⊢
    rcases hsound with ⟨hroot, _, hcover, hlp, _⟩
    refine ⟨hroot, fun xBar h ↦ absurd h.symm (Option.some_ne_none xBar), hcover, hlp,
      fun v hv ↦ ?_⟩
    rw [hleaf] at hv
    exact absurd hv (Finset.notMem_empty v)
  have hopen : T.openNodes.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rcases hsoundNone.mem_openNodes_or_incumbent_le ((P.mem_milpFeasibleSet_iff x).mp hx) with
      ⟨v, hv, _⟩ | ⟨_, hEq, _⟩
    · exact ⟨v, hv⟩
    · cases hEq
  have hdual := hsoundNone.dualBound_le_optVal hne
  rw [Option.map_none, BbTree.dualBound_none] at hdual
  exact ⟨hopen, hdual⟩

end PruningAndDualBounds

/-! ### 4. Solving Phases, Monotonicity, and Termination Certificates -/

section SolvingPhases

/-- `classifyPhase` returns `.feasibility` if and only if no incumbent has been found (`none`). -/
@[simp] theorem classifyPhase_eq_feasibility_iff (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyPhase optVal incumbentVal = .feasibility ↔ incumbentVal = none := by
  cases incumbentVal with
  | none => simp
  | some zBar =>
    rw [classifyPhase_def]; dsimp only
    split_ifs with h <;> simp

/-- `classifyPhase` returns `.improvement` if and only if an incumbent `zBar > optVal` exists. -/
theorem classifyPhase_eq_improvement_iff (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyPhase optVal incumbentVal = .improvement ↔
      ∃ zBar, incumbentVal = some zBar ∧ optVal < zBar := by
  cases incumbentVal with
  | none => simp
  | some zBar =>
    simp [classifyPhase_some_eq_improvement_iff]

/-- `classifyPhase` returns `.proving` if and only if an incumbent `zBar ≤ optVal` exists. -/
theorem classifyPhase_eq_proving_iff (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyPhase optVal incumbentVal = .proving ↔
      ∃ zBar, incumbentVal = some zBar ∧ zBar ≤ optVal := by
  cases incumbentVal with
  | none => simp
  | some zBar =>
    simp [classifyPhase_some_eq_proving_iff]

/-- Exhaustive three-way trichotomy of `classifyPhase`. -/
theorem classifyPhase_trichotomy (optVal : ℝ) (incumbentVal : Option ℝ) :
    (incumbentVal = none ∧ classifyPhase optVal incumbentVal = .feasibility) ∨
      (∃ zBar, incumbentVal = some zBar ∧ optVal < zBar ∧
        classifyPhase optVal incumbentVal = .improvement) ∨
      (∃ zBar, incumbentVal = some zBar ∧ zBar ≤ optVal ∧
        classifyPhase optVal incumbentVal = .proving) := by
  cases incumbentVal with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some zBar =>
    rcases lt_or_ge optVal zBar with hlt | hle
    · exact Or.inr (Or.inl ⟨zBar, rfl, hlt, (classifyPhase_some_eq_improvement_iff _ _).mpr hlt⟩)
    · exact Or.inr (Or.inr ⟨zBar, rfl, hle, (classifyPhase_some_eq_proving_iff _ _).mpr hle⟩)

/-- `classifyDetailedPhase` returns `.feasibility` iff `incumbentVal = none`. -/
@[simp] theorem classifyDetailedPhase_eq_feasibility_iff (optVal : ℝ)
    (incumbentVal : Option ℝ) :
    classifyDetailedPhase optVal incumbentVal = .feasibility ↔ incumbentVal = none := by
  cases incumbentVal with
  | none => simp [classifyDetailedPhase_def]
  | some zBar =>
    rw [classifyDetailedPhase_def]; dsimp only
    split_ifs <;> simp

/-- `classifyDetailedPhase` returns `.proving` iff an incumbent `zBar ≤ optVal` exists. -/
theorem classifyDetailedPhase_eq_proving_iff (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyDetailedPhase optVal incumbentVal = .proving ↔
      ∃ zBar, incumbentVal = some zBar ∧ zBar ≤ optVal := by
  cases incumbentVal with
  | none => simp [classifyDetailedPhase_def]
  | some zBar =>
    rw [classifyDetailedPhase_def]; dsimp only
    split_ifs with h1 h2 <;> simp [h1]

/-- `classifyDetailedPhase` returns `.improvementFromFivePct` iff `optVal < zBar` and
`|zBar - optVal| ≤ (5 / 100) * |optVal|`. -/
theorem classifyDetailedPhase_eq_improvementFromFivePct_iff (optVal : ℝ)
    (incumbentVal : Option ℝ) :
    classifyDetailedPhase optVal incumbentVal = .improvementFromFivePct ↔
      ∃ zBar, incumbentVal = some zBar ∧
        optVal < zBar ∧ |zBar - optVal| ≤ (5 / 100 : ℝ) * |optVal| := by
  cases incumbentVal with
  | none => simp [classifyDetailedPhase_def]
  | some zBar =>
    rw [classifyDetailedPhase_def]; dsimp only
    split_ifs with h1 h2
    · simp [not_lt.mpr h1]
    · simp [not_le.mp h1, h2]
    · simp [h2]

/-- `classifyDetailedPhase` returns `.improvementToFivePct` iff `optVal < zBar` and
`(5 / 100) * |optVal| < |zBar - optVal|`. -/
theorem classifyDetailedPhase_eq_improvementToFivePct_iff (optVal : ℝ)
    (incumbentVal : Option ℝ) :
    classifyDetailedPhase optVal incumbentVal = .improvementToFivePct ↔
      ∃ zBar, incumbentVal = some zBar ∧
        optVal < zBar ∧ (5 / 100 : ℝ) * |optVal| < |zBar - optVal| := by
  cases incumbentVal with
  | none => simp [classifyDetailedPhase_def]
  | some zBar =>
    rw [classifyDetailedPhase_def]; dsimp only
    split_ifs with h1 h2
    · simp [not_lt.mpr h1]
    · simp [not_lt_of_ge h2]
    · simp [not_le.mp h1, not_le.mp h2]

/-- When `0 ≤ optVal < zBar`, the `5%` threshold reduces to `zBar ≤ (21 / 20) * optVal`. -/
theorem abs_sub_le_five_pct_iff_of_nonneg {optVal zBar : ℝ}
    (hopt : 0 ≤ optVal) (hlt : optVal < zBar) :
    |zBar - optVal| ≤ (5 / 100 : ℝ) * |optVal| ↔ zBar ≤ (21 / 20 : ℝ) * optVal := by
  rw [abs_of_pos (sub_pos.mpr hlt), abs_of_nonneg hopt]
  constructor <;> intro h <;> linarith

/-- Under a non-worsening incumbent sequence, once the solver leaves `.feasibility`, it never
returns to `.feasibility`. -/
theorem classifyPhase_ne_feasibility_of_le (zOpt : ℝ) (inc : ℕ → Option ℝ)
    (hmono : ∀ {s t : ℕ}, s ≤ t → ∀ z_s, inc s = some z_s →
      ∃ z_t, inc t = some z_t ∧ z_t ≤ z_s)
    {s t : ℕ} (hst : s ≤ t) (hs : classifyPhase zOpt (inc s) ≠ .feasibility) :
    classifyPhase zOpt (inc t) ≠ .feasibility := by
  have hnot : inc s ≠ none := fun h ↦ hs ((classifyPhase_eq_feasibility_iff zOpt (inc s)).mpr h)
  obtain ⟨z_s, hzs⟩ := Option.ne_none_iff_exists'.mp hnot
  obtain ⟨z_t, hzt, _⟩ := hmono hst z_s hzs
  rw [ne_eq, classifyPhase_eq_feasibility_iff, hzt]
  exact Option.some_ne_none z_t

/-- Under a non-worsening incumbent sequence, once the solver enters `.proving`, it remains in
`.proving` at all subsequent steps. -/
theorem classifyPhase_proving_of_le (zOpt : ℝ) (inc : ℕ → Option ℝ)
    (hmono : ∀ {s t : ℕ}, s ≤ t → ∀ z_s, inc s = some z_s →
      ∃ z_t, inc t = some z_t ∧ z_t ≤ z_s)
    {s t : ℕ} (hst : s ≤ t) (hs : classifyPhase zOpt (inc s) = .proving) :
    classifyPhase zOpt (inc t) = .proving := by
  obtain ⟨z_s, hzs, hle⟩ := (classifyPhase_eq_proving_iff zOpt (inc s)).mp hs
  obtain ⟨z_t, hzt, hts⟩ := hmono hst z_s hzs
  exact (classifyPhase_eq_proving_iff zOpt (inc t)).mpr ⟨z_t, hzt, hts.trans hle⟩

/-- Under a non-worsening incumbent sequence, once the solver reaches Phase 2b
(`.improvementFromFivePct`), at all subsequent steps it either remains in `.improvementFromFivePct`
or transitions to `.proving`. -/
theorem classifyDetailedPhase_improvementFromFivePct_of_le (zOpt : ℝ) (inc : ℕ → Option ℝ)
    (hmono : ∀ {s t : ℕ}, s ≤ t → ∀ z_s, inc s = some z_s →
      ∃ z_t, inc t = some z_t ∧ z_t ≤ z_s)
    {s t : ℕ} (hst : s ≤ t)
    (hs : classifyDetailedPhase zOpt (inc s) = .improvementFromFivePct) :
    classifyDetailedPhase zOpt (inc t) = .improvementFromFivePct ∨
      classifyDetailedPhase zOpt (inc t) = .proving := by
  obtain ⟨z_s, hzs, hlt_s, hgap_s⟩ :=
    (classifyDetailedPhase_eq_improvementFromFivePct_iff zOpt (inc s)).mp hs
  obtain ⟨z_t, hzt, hts⟩ := hmono hst z_s hzs
  rcases le_or_gt z_t zOpt with hle | hlt
  · right
    exact (classifyDetailedPhase_eq_proving_iff zOpt (inc t)).mpr ⟨z_t, hzt, hle⟩
  · left
    refine (classifyDetailedPhase_eq_improvementFromFivePct_iff zOpt (inc t)).mpr
      ⟨z_t, hzt, hlt, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hlt)]
    rw [abs_of_pos (sub_pos.mpr hlt_s)] at hgap_s
    linarith

/-- Under a non-worsening incumbent sequence, once the refined phase leaves `.feasibility`, it
never returns to `.feasibility`. -/
theorem classifyDetailedPhase_ne_feasibility_of_le (zOpt : ℝ) (inc : ℕ → Option ℝ)
    (hmono : ∀ {s t : ℕ}, s ≤ t → ∀ z_s, inc s = some z_s →
      ∃ z_t, inc t = some z_t ∧ z_t ≤ z_s)
    {s t : ℕ} (hst : s ≤ t) (hs : classifyDetailedPhase zOpt (inc s) ≠ .feasibility) :
    classifyDetailedPhase zOpt (inc t) ≠ .feasibility := by
  have hnot : inc s ≠ none :=
    fun h ↦ hs ((classifyDetailedPhase_eq_feasibility_iff zOpt (inc s)).mpr h)
  obtain ⟨z_s, hzs⟩ := Option.ne_none_iff_exists'.mp hnot
  obtain ⟨z_t, hzt, _⟩ := hmono hst z_s hzs
  rw [ne_eq, classifyDetailedPhase_eq_feasibility_iff, hzt]
  exact Option.some_ne_none z_t

/-- Under a non-worsening incumbent sequence, once the refined phase enters `.proving`, it stays
in `.proving` at all subsequent steps. -/
theorem classifyDetailedPhase_proving_of_le (zOpt : ℝ) (inc : ℕ → Option ℝ)
    (hmono : ∀ {s t : ℕ}, s ≤ t → ∀ z_s, inc s = some z_s →
      ∃ z_t, inc t = some z_t ∧ z_t ≤ z_s)
    {s t : ℕ} (hst : s ≤ t) (hs : classifyDetailedPhase zOpt (inc s) = .proving) :
    classifyDetailedPhase zOpt (inc t) = .proving := by
  obtain ⟨z_s, hzs, hle⟩ := (classifyDetailedPhase_eq_proving_iff zOpt (inc s)).mp hs
  obtain ⟨z_t, hzt, hts⟩ := hmono hst z_s hzs
  exact (classifyDetailedPhase_eq_proving_iff zOpt (inc t)).mpr ⟨z_t, hzt, hts.trans hle⟩

/-- **Termination optimality certificate**: if a sound B&B snapshot has no remaining open nodes
(`T.openNodes = ∅`) and holds an incumbent `some xBar`, then `xBar` is MILP-optimal,
`P.objective xBar = P.optVal`, and the solver is in `.proving`. -/
theorem IsSoundBbSnapshot.isMilpOptimal_of_openNodes_empty {m n : Type*} [Fintype n]
    {P : MilpInstance m n} {T : BbTree} {lowerBox upperBox : List Bool → n → Option ℚ}
    {xBar : n → ℝ} (hsound : IsSoundBbSnapshot P T lowerBox upperBox (some xBar))
    (hempty : T.openNodes = ∅) :
    P.IsMilpOptimal xBar ∧ P.objective xBar = P.optVal ∧
      classifyPhase P.optVal (some (P.objective xBar)) = .proving := by
  have hxBar : P.IsMilpFeasible xBar :=
    ((isSoundBbSnapshot_def P T lowerBox upperBox (some xBar)).mp hsound).2.1 xBar rfl
  have hxOpt : P.IsMilpOptimal xBar := by
    refine (P.isMilpOptimal_iff xBar).mpr ⟨hxBar, fun x' hx' ↦ ?_⟩
    rcases hsound.mem_openNodes_or_incumbent_le hx' with ⟨v, hv, _⟩ | ⟨xBar', hEq, hle⟩
    · rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)
    · rw [Option.some.injEq] at hEq
      subst hEq
      exact hle
  have hobj : P.objective xBar = P.optVal := hxOpt.objective_eq_optVal
  refine ⟨hxOpt, hobj, (classifyPhase_some_eq_proving_iff P.optVal (P.objective xBar)).mpr hobj.le⟩

/-- **Termination infeasibility certificate**: if a sound B&B snapshot has no remaining open nodes
(`T.openNodes = ∅`) and no incumbent (`none`), then the MILP is infeasible
(`P.milpFeasibleSet = ∅`). -/
theorem IsSoundBbSnapshot.milpFeasibleSet_eq_empty_of_openNodes_empty_none {m n : Type*} [Fintype n]
    {P : MilpInstance m n} {T : BbTree} {lowerBox upperBox : List Bool → n → Option ℚ}
    (hsound : IsSoundBbSnapshot P T lowerBox upperBox none) (hempty : T.openNodes = ∅) :
    P.milpFeasibleSet = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, P.mem_milpFeasibleSet_iff]
  intro hx
  rcases hsound.mem_openNodes_or_incumbent_le hx with ⟨v, hv, _⟩ | ⟨_, hEq, _⟩
  · rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)
  · cases hEq

end SolvingPhases

/-! ### 5. Berthold--Hendel--Philipp Classifiers and Premature Positive Witnesses -/

section BertholdClassifiers

/-- `bestEstimateClassifier` takes values strictly in `{0, 1}`. -/
theorem bestEstimateClassifier_binary (t : ℕ) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) :
    bestEstimateClassifier t trees incumbentVal = 0 ∨
      bestEstimateClassifier t trees incumbentVal = 1 := by
  rw [bestEstimateClassifier_def]; dsimp only; split_ifs <;> simp

/-- `bestEstimateClassifier` belongs to `{0, 1} : Set ℕ`. -/
theorem bestEstimateClassifier_mem (t : ℕ) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) :
    bestEstimateClassifier t trees incumbentVal ∈ ({0, 1} : Set ℕ) := by
  rcases bestEstimateClassifier_binary t trees incumbentVal with h | h <;> simp [h]

/-- `rankOneClassifier` takes values strictly in `{0, 1}`. -/
theorem rankOneClassifier_binary (t : ℕ) (trees : Fin (t + 1) → BbTree) :
    rankOneClassifier t trees = 0 ∨ rankOneClassifier t trees = 1 := by
  rw [rankOneClassifier_def]; split_ifs <;> simp

/-- `rankOneClassifier` belongs to `{0, 1} : Set ℕ`. -/
theorem rankOneClassifier_mem (t : ℕ) (trees : Fin (t + 1) → BbTree) :
    rankOneClassifier t trees ∈ ({0, 1} : Set ℕ) := by
  rcases rankOneClassifier_binary t trees with h | h <;> simp [h]

/-- Temporal persistence of `bestEstimateClassifier`: once the best-estimate criterion fires at
step `s ≤ t`, it outputs `1` at all later steps `t`. -/
theorem bestEstimateClassifier_mono {s t : ℕ} (hst : s ≤ t) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ)
    (hs : bestEstimateClassifier s (trees ∘ Fin.castLE (Nat.succ_le_succ hst))
      (incumbentVal ∘ Fin.castLE (Nat.succ_le_succ hst)) = 1) :
    bestEstimateClassifier t trees incumbentVal = 1 := by
  rw [bestEstimateClassifier_eq_one_iff] at hs ⊢
  obtain ⟨k, zBar, hinc, hopen, hdiff⟩ := hs
  exact ⟨Fin.castLE (Nat.succ_le_succ hst) k, zBar, hinc, hopen, hdiff⟩

/-- Monotonicity of `bestEstimateClassifier` as a `≤` inequality on `{0, 1}`. -/
theorem bestEstimateClassifier_le_of_le {s t : ℕ} (hst : s ≤ t) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) :
    bestEstimateClassifier s (trees ∘ Fin.castLE (Nat.succ_le_succ hst))
      (incumbentVal ∘ Fin.castLE (Nat.succ_le_succ hst)) ≤
      bestEstimateClassifier t trees incumbentVal := by
  rcases bestEstimateClassifier_binary s (trees ∘ Fin.castLE (Nat.succ_le_succ hst))
      (incumbentVal ∘ Fin.castLE (Nat.succ_le_succ hst)) with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · rw [h1, bestEstimateClassifier_mono hst trees incumbentVal h1]

/-- Temporal persistence of `rankOneClassifier`: once `R^1(s)` becomes empty at step `s ≤ t`,
`rankOneClassifier` outputs `1` at all later steps `t`. -/
theorem rankOneClassifier_mono {s t : ℕ} (hst : s ≤ t) (trees : Fin (t + 1) → BbTree)
    (hs : rankOneClassifier s (trees ∘ Fin.castLE (Nat.succ_le_succ hst)) = 1) :
    rankOneClassifier t trees = 1 := by
  rw [rankOneClassifier_eq_one_iff] at hs ⊢
  obtain ⟨k, hk⟩ := hs
  exact ⟨Fin.castLE (Nat.succ_le_succ hst) k, hk⟩

/-- Monotonicity of `rankOneClassifier` as a `≤` inequality on `{0, 1}`. -/
theorem rankOneClassifier_le_of_le {s t : ℕ} (hst : s ≤ t) (trees : Fin (t + 1) → BbTree) :
    rankOneClassifier s (trees ∘ Fin.castLE (Nat.succ_le_succ hst)) ≤
      rankOneClassifier t trees := by
  rcases rankOneClassifier_binary s (trees ∘ Fin.castLE (Nat.succ_le_succ hst)) with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · rw [h1, rankOneClassifier_mono hst trees h1]

/-- Every rank-1 open node belongs to `T.openNodes`. -/
theorem BbTree.rankOneOpenNodes_subset_openNodes (T : BbTree) :
    T.rankOneOpenNodes ⊆ T.openNodes := fun i hi ↦
  ((T.mem_rankOneOpenNodes_iff i).mp hi).1

/-- Any open node at a depth containing no processed nodes automatically belongs to
`T.rankOneOpenNodes`. -/
theorem BbTree.mem_rankOneOpenNodes_of_no_processed_at_depth (T : BbTree) {i : List Bool}
    (hi : i ∈ T.openNodes) (hnone : ∀ j ∈ T.processedNodes, nodeDepth j ≠ nodeDepth i) :
    i ∈ T.rankOneOpenNodes :=
  (T.mem_rankOneOpenNodes_iff i).mpr ⟨hi, fun j hj hd ↦ absurd hd (hnone j hj)⟩

end BertholdClassifiers

/-! ### 6. Concrete `2 × 2` MILP Counterexamples for Section 2 and Section 3 -/

section ConcreteCounterexamples

private def witnessMatrix : Matrix (Fin 2) (Fin 2) ℚ := ![![2, 1], ![-2, 1]]
private def witnessRhs : Fin 2 → ℚ := ![1, -1]
private def witnessCost : Fin 2 → ℚ := ![1, 2]

/-- Genuine `2 × 2` MILP: minimize `x₀ + 2 x₁` subject to `2 x₀ + x₁ ≥ 1`, `-2 x₀ + x₁ ≥ -1`,
with `x₀ ∈ ℤ_{≥ 0}` and `x₁ ∈ ℝ_{≥ 0}`. -/
private def witnessMilp : MilpInstance (Fin 2) (Fin 2) :=
  ⟨witnessMatrix, witnessRhs, witnessCost, {0}⟩

private def witnessLowerBox : List Bool → Fin 2 → Option ℚ
  | [true] => ![some 1, none]
  | _ => fun _ ↦ none

private def witnessUpperBox : List Bool → Fin 2 → Option ℚ
  | [false] => ![some 0, none]
  | _ => fun _ ↦ none

private lemma witnessMilp_objective (x : Fin 2 → ℝ) :
    witnessMilp.objective x = x 0 + 2 * x 1 := by
  rw [MilpInstance.objective_apply, Fin.sum_univ_two]
  simp [witnessMilp, witnessCost]

private lemma witnessMilp_isLpFeasible_iff (x : Fin 2 → ℝ) :
    witnessMilp.IsLpFeasible x ↔
      1 ≤ 2 * x 0 + x 1 ∧ -1 ≤ -2 * x 0 + x 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [witnessMilp.isLpFeasible_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [MilpInstance.realRhs_apply, MilpInstance.realMatrix_apply, witnessMilp,
    witnessMatrix, witnessRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨hx0, hx1⟩⟩
    exact ⟨by linarith, by linarith, hx0, hx1⟩
  · rintro ⟨h0, h1, hx0, hx1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨hx0, hx1⟩⟩

private lemma witnessMilp_root_lp_isLeast :
    IsLeast (witnessMilp.objective ''
        witnessMilp.nodeLpFeasibleSet (witnessLowerBox []) (witnessUpperBox []))
      (1 / 2 : ℝ) := by
  refine ⟨⟨![1 / 2, 0], ?_, ?_⟩, ?_⟩
  · rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, le_rfl⟩, ?_⟩
    simp [witnessLowerBox, witnessUpperBox]
  · rw [witnessMilp_objective]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff] at hx
    rw [witnessMilp_objective]
    linarith [hx.1.1, hx.1.2.2.2]

private lemma witnessMilp_left_lp_isLeast :
    IsLeast (witnessMilp.objective ''
        witnessMilp.nodeLpFeasibleSet (witnessLowerBox [false]) (witnessUpperBox [false]))
      (2 : ℝ) := by
  refine ⟨⟨![0, 1], ?_, ?_⟩, ?_⟩
  · rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff, inBox_def]
    refine ⟨⟨by norm_num, by norm_num, le_rfl, zero_le_one⟩,
      fun _ ↦ by simp [witnessLowerBox], fun j ↦ ?_⟩
    fin_cases j <;> simp [witnessUpperBox]
  · rw [witnessMilp_objective]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff, inBox_def] at hx
    have hx0le : x 0 ≤ 0 := by simpa [witnessUpperBox] using hx.2.2 0
    rw [witnessMilp_objective]
    linarith [hx.1.1, hx.1.2.2.1, hx0le]

private lemma witnessMilp_right_lp_isLeast :
    IsLeast (witnessMilp.objective ''
        witnessMilp.nodeLpFeasibleSet (witnessLowerBox [true]) (witnessUpperBox [true]))
      (3 : ℝ) := by
  refine ⟨⟨![1, 1], ?_, ?_⟩, ?_⟩
  · rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff, inBox_def]
    refine ⟨⟨by norm_num, by norm_num, zero_le_one, zero_le_one⟩, fun j ↦ ?_,
      fun _ ↦ by simp [witnessUpperBox]⟩
    fin_cases j <;> simp [witnessLowerBox]
  · rw [witnessMilp_objective]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    rw [witnessMilp.mem_nodeLpFeasibleSet_iff, witnessMilp_isLpFeasible_iff, inBox_def] at hx
    have hx0ge : 1 ≤ x 0 := by simpa [witnessLowerBox] using hx.2.1 0
    rw [witnessMilp_objective]
    linarith [hx.1.2.1, hx0ge]

private lemma witnessMilp_isMilpFeasible_01 : witnessMilp.IsMilpFeasible ![0, 1] := by
  rw [witnessMilp.isMilpFeasible_iff, witnessMilp_isLpFeasible_iff]
  refine ⟨⟨by norm_num, by norm_num, le_rfl, zero_le_one⟩, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := by simpa [witnessMilp] using hj
  subst hj0
  exact ⟨0, by simp⟩

private lemma witnessMilp_isMilpFeasible_11 : witnessMilp.IsMilpFeasible ![1, 1] := by
  rw [witnessMilp.isMilpFeasible_iff, witnessMilp_isLpFeasible_iff]
  refine ⟨⟨by norm_num, by norm_num, zero_le_one, zero_le_one⟩, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := by simpa [witnessMilp] using hj
  subst hj0
  exact ⟨1, by simp⟩

private lemma witnessMilp_isMilpOptimal_01 : witnessMilp.IsMilpOptimal ![0, 1] := by
  rw [witnessMilp.isMilpOptimal_iff]
  refine ⟨witnessMilp_isMilpFeasible_01, fun x' hx' ↦ ?_⟩
  rw [witnessMilp.isMilpFeasible_iff, witnessMilp_isLpFeasible_iff] at hx'
  obtain ⟨z, hz⟩ := hx'.2 0 (by simp [witnessMilp])
  have hz0 : 0 ≤ z := by exact_mod_cast hz.symm ▸ hx'.1.2.2.1
  rw [witnessMilp_objective, witnessMilp_objective]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases le_or_gt z 0 with hzle | hzgt
  · have hx0 : x' 0 ≤ 0 := by rw [← hz]; exact_mod_cast hzle
    linarith [hx'.1.1, hx'.1.2.2.1, hx0]
  · have hx0 : 1 ≤ x' 0 := by rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)
    linarith [hx'.1.2.1, hx0]

private lemma witnessMilp_isVarSplit :
    IsVarSplit (0 : Fin 2) 0 (witnessLowerBox []) (witnessUpperBox [])
      (witnessLowerBox [false]) (witnessUpperBox [false])
      (witnessLowerBox [true]) (witnessUpperBox [true]) := by
  rw [isVarSplit_def]
  refine ⟨rfl, fun j' hj' ↦ ?_, fun x ↦ ?_, rfl, fun j' hj' ↦ ?_, fun x ↦ ?_⟩
  · have hj1 : j' = 1 := by fin_cases j' <;> simp_all
    subst hj1; rfl
  · simp [witnessUpperBox]
  · have hj1 : j' = 1 := by fin_cases j' <;> simp_all
    subst hj1; rfl
  · simp [witnessLowerBox]

private lemma witnessMilp_root_split_cover :
    witnessMilp.nodeMilpFeasibleSet (witnessLowerBox []) (witnessUpperBox []) ⊆
      witnessMilp.nodeMilpFeasibleSet (witnessLowerBox [false]) (witnessUpperBox [false]) ∪
      witnessMilp.nodeMilpFeasibleSet (witnessLowerBox [true]) (witnessUpperBox [true]) := by
  intro x hx
  rw [witnessMilp.mem_nodeMilpFeasibleSet_iff] at hx
  have hxz : ∃ z : ℤ, (z : ℝ) = x 0 :=
    ((witnessMilp.isMilpFeasible_iff x).mp hx.1).2 0 (by simp [witnessMilp])
  rcases inBox_or_of_isVarSplit witnessMilp_isVarSplit hx.2 hxz with hL | hR
  · exact Or.inl ((witnessMilp.mem_nodeMilpFeasibleSet_iff _ _ x).mpr ⟨hx.1, hL⟩)
  · exact Or.inr ((witnessMilp.mem_nodeMilpFeasibleSet_iff _ _ x).mpr ⟨hx.1, hR⟩)

private lemma witnessMilp_lpBound_valid_of_bounds {T : BbTree}
    (hnil : T.lpBoundAt [] = 1 / 2)
    (hfalse : T.lpBoundAt [false] = 2)
    (htrue : T.lpBoundAt [true] = 3)
    (hnodes : T.nodes = {[], [false], [true]}) :
    ∀ v ∈ T.nodes, ∀ x ∈ witnessMilp.nodeLpFeasibleSet (witnessLowerBox v) (witnessUpperBox v),
      T.lpBoundAt v ≤ witnessMilp.objective x := by
  intro v hv x hx
  rw [hnodes] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rw [hnil]
    exact witnessMilp_root_lp_isLeast.2 ⟨x, hx, rfl⟩
  · rw [hfalse]
    exact witnessMilp_left_lp_isLeast.2 ⟨x, hx, rfl⟩
  · rw [htrue]
    exact witnessMilp_right_lp_isLeast.2 ⟨x, hx, rfl⟩

/-- **Concrete Phase 3 counterexample to the open-node lower bound claim**: there exists a
feasible `2 × 2` mixed-integer linear program `P` (with both integer and continuous variables),
an optimal solution `xOpt`, and a sound branch-and-bound snapshot obtained by genuine integer
branching at the root LP optimum where every node stores its exact LP relaxation optimum,
`T.openNodes` is nonempty, the solver is in Phase 3 (`.proving`), and `P.optVal < T.openLowerBound`
(strictly violating `z̲(t) ≤ z^*`). -/
theorem exists_proving_phase_openLowerBound_gt_optVal :
    ∃ (P : MilpInstance (Fin 2) (Fin 2)) (T : BbTree)
      (lowerBox upperBox : List Bool → Fin 2 → Option ℚ) (xOpt : Fin 2 → ℝ),
      P.intVars.Nonempty ∧ P.contVars.Nonempty ∧
      P.IsMilpOptimal xOpt ∧
      IsVarSplit (0 : Fin 2) 0 (lowerBox []) (upperBox [])
        (lowerBox [false]) (upperBox [false])
        (lowerBox [true]) (upperBox [true]) ∧
      IsSoundBbSnapshot P T lowerBox upperBox (some xOpt) ∧
      (∀ v ∈ T.nodes, IsLeast (P.objective '' P.nodeLpFeasibleSet (lowerBox v) (upperBox v))
        (T.lpBoundAt v)) ∧
      T.openNodes.Nonempty ∧
      classifyPhase P.optVal (some (P.objective xOpt)) = .proving ∧
      P.optVal < T.openLowerBound := by
  let T : BbTree := BbTree.branchNode (1 / 2) (1 / 2) (BbTree.leafNode 2 2) (BbTree.openNode 3 3)
  have hTnodes : T.nodes = {[], [false], [true]} := by
    ext v
    cases v with
    | nil => simp [T]
    | cons b u =>
      cases b <;> cases u <;> simp [T]
  have hTinner : T.innerNodes = {[]} := by
    ext v
    cases v with
    | nil => simp [T]
    | cons b u =>
      cases b <;> simp [T]
  have hTleaf : T.leafNodes = {[false]} := by
    ext v
    cases v with
    | nil => simp [T]
    | cons b u =>
      cases b <;> cases u <;> simp [T]
  have hTopen : T.openNodes = {[true]} := by
    ext v
    cases v with
    | nil => simp [T]
    | cons b u =>
      cases b <;> cases u <;> simp [T]
  have hsound : IsSoundBbSnapshot witnessMilp T witnessLowerBox witnessUpperBox (some ![0, 1]) := by
    rw [isSoundBbSnapshot_def]
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun xBar hxBar ↦ ?_, fun v hv ↦ ?_, ?_, fun v hv x hx ↦ ?_⟩
    · rw [Option.some.injEq] at hxBar
      subst hxBar
      exact witnessMilp_isMilpFeasible_01
    · rw [hTinner, Finset.mem_singleton] at hv
      subst hv
      exact witnessMilp_root_split_cover
    · exact witnessMilp_lpBound_valid_of_bounds rfl rfl rfl hTnodes
    · rw [hTleaf, Finset.mem_singleton] at hv
      subst hv
      refine ⟨![0, 1], rfl, ?_⟩
      have hxLp : x ∈ witnessMilp.nodeLpFeasibleSet (witnessLowerBox [false])
          (witnessUpperBox [false]) := by
        rw [witnessMilp.mem_nodeMilpFeasibleSet_iff] at hx
        exact (witnessMilp.mem_nodeLpFeasibleSet_iff _ _ x).mpr ⟨hx.1.to_isLpFeasible, hx.2⟩
      have h2 : 2 ≤ witnessMilp.objective x := witnessMilp_left_lp_isLeast.2 ⟨x, hxLp, rfl⟩
      have hobj01 : witnessMilp.objective ![0, 1] = 2 := by rw [witnessMilp_objective]; norm_num
      linarith [h2, hobj01]
  have hoptVal : witnessMilp.optVal = 2 := by
    rw [← witnessMilp_isMilpOptimal_01.objective_eq_optVal, witnessMilp_objective]
    norm_num
  have hopenLow : T.openLowerBound = 3 := by
    refine le_antisymm ?_ ?_
    · exact (BbTree.openLowerBound_le (v := [true]) (by simp [hTopen])).trans_eq rfl
    · rw [BbTree.openLowerBound_eq_inf' (by rw [hTopen]; exact Finset.singleton_nonempty _)]
      refine Finset.le_inf' _ _ fun v hv ↦ ?_
      rw [hTopen, Finset.mem_singleton] at hv
      subst hv
      rfl
  refine ⟨witnessMilp, T, witnessLowerBox, witnessUpperBox, ![0, 1], ?_, ?_,
    witnessMilp_isMilpOptimal_01, witnessMilp_isVarSplit, hsound, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [witnessMilp]⟩
  · exact ⟨1, by simp [witnessMilp]⟩
  · intro v hv
    rw [hTnodes] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact witnessMilp_root_lp_isLeast
    · exact witnessMilp_left_lp_isLeast
    · exact witnessMilp_right_lp_isLeast
  · rw [hTopen]; exact Finset.singleton_nonempty [true]
  · rw [hoptVal, witnessMilp_objective]
    norm_num [classifyPhase_some_eq_proving_iff]
  · rw [hoptVal, hopenLow]
    norm_num

/-- **Concrete premature positive witness for Berthold--Hendel--Philipp classifiers**: along a
genuine two-step B&B trajectory on `witnessMilp` satisfying `IsSoundBbSnapshot` and exact node LP
bounds at every step, with an improving incumbent sequence moving from `.feasibility` (`s = 0`) to
`.improvement` (`s = 1`, strictly suboptimal incumbent `3 > 2 = z^*`), both `bestEstimateClassifier`
and `rankOneClassifier` output `1` while still in Phase 2 (`.improvement`). -/
theorem exists_premature_berthold_classifiers_in_improvement :
    ∃ (P : MilpInstance (Fin 2) (Fin 2)) (trees : Fin 2 → BbTree)
      (lowerBox upperBox : List Bool → Fin 2 → Option ℚ)
      (inc : Fin 2 → Option (Fin 2 → ℝ)) (xOpt : Fin 2 → ℝ),
      P.intVars.Nonempty ∧ P.contVars.Nonempty ∧
      P.IsMilpOptimal xOpt ∧
      (∀ s : Fin 2, IsSoundBbSnapshot P (trees s) lowerBox upperBox (inc s)) ∧
      (∀ s : Fin 2, ∀ v ∈ (trees s).nodes,
        IsLeast (P.objective '' P.nodeLpFeasibleSet (lowerBox v) (upperBox v))
          ((trees s).lpBoundAt v)) ∧
      (∀ {s t : Fin 2}, s ≤ t → ∀ x_s, inc s = some x_s →
        ∃ x_t, inc t = some x_t ∧ P.objective x_t ≤ P.objective x_s) ∧
      classifyPhase P.optVal ((inc 0).map P.objective) = .feasibility ∧
      classifyPhase P.optVal ((inc 1).map P.objective) = .improvement ∧
      bestEstimateClassifier 0 (trees ∘ Fin.castLE (by omega))
        (fun s ↦ ((inc (Fin.castLE (by omega) s)).map P.objective)) = 0 ∧
      rankOneClassifier 0 (trees ∘ Fin.castLE (by omega)) = 0 ∧
      bestEstimateClassifier 1 trees (fun s ↦ (inc s).map P.objective) = 1 ∧
      rankOneClassifier 1 trees = 1 := by
  let T0 : BbTree := BbTree.branchNode (1 / 2) (1 / 2) (BbTree.openNode 2 4) (BbTree.openNode 3 3)
  let T1 : BbTree := BbTree.branchNode (1 / 2) (1 / 2) (BbTree.openNode 2 4) (BbTree.leafNode 3 3)
  let trees : Fin 2 → BbTree := ![T0, T1]
  let inc : Fin 2 → Option (Fin 2 → ℝ) := ![none, some ![1, 1]]
  have hT0nodes : T0.nodes = {[], [false], [true]} := by
    ext v; cases v with
    | nil => simp [T0]
    | cons b u => cases b <;> cases u <;> simp [T0]
  have hT1nodes : T1.nodes = {[], [false], [true]} := by
    ext v; cases v with
    | nil => simp [T1]
    | cons b u => cases b <;> cases u <;> simp [T1]
  have hT0inner : T0.innerNodes = {[]} := by
    ext v; cases v with | nil => simp [T0] | cons b u => cases b <;> simp [T0]
  have hT1inner : T1.innerNodes = {[]} := by
    ext v; cases v with | nil => simp [T1] | cons b u => cases b <;> simp [T1]
  have hT0leaf : T0.leafNodes = ∅ := by
    ext v; cases v with | nil => simp [T0] | cons b u => cases b <;> simp [T0]
  have hT1leaf : T1.leafNodes = {[true]} := by
    ext v; cases v with
    | nil => simp [T1]
    | cons b u => cases b <;> cases u <;> simp [T1]
  have hT0open : T0.openNodes = {[false], [true]} := by
    ext v; cases v with
    | nil => simp [T0]
    | cons b u => cases b <;> cases u <;> simp [T0]
  have hT1open : T1.openNodes = {[false]} := by
    ext v; cases v with
    | nil => simp [T1]
    | cons b u => cases b <;> cases u <;> simp [T1]
  have hsound0 : IsSoundBbSnapshot witnessMilp T0 witnessLowerBox witnessUpperBox none := by
    rw [isSoundBbSnapshot_def]
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun xBar h ↦ absurd h.symm (Option.some_ne_none xBar),
      fun v hv ↦ ?_, ?_, fun v hv ↦ ?_⟩
    · rw [hT0inner, Finset.mem_singleton] at hv; subst hv; exact witnessMilp_root_split_cover
    · exact witnessMilp_lpBound_valid_of_bounds rfl rfl rfl hT0nodes
    · rw [hT0leaf] at hv; exact absurd hv (Finset.notMem_empty v)
  have hsound1 :
      IsSoundBbSnapshot witnessMilp T1 witnessLowerBox witnessUpperBox (some ![1, 1]) := by
    rw [isSoundBbSnapshot_def]
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun xBar hxBar ↦ ?_, fun v hv ↦ ?_, ?_, fun v hv x hx ↦ ?_⟩
    · rw [Option.some.injEq] at hxBar; subst hxBar; exact witnessMilp_isMilpFeasible_11
    · rw [hT1inner, Finset.mem_singleton] at hv; subst hv; exact witnessMilp_root_split_cover
    · exact witnessMilp_lpBound_valid_of_bounds rfl rfl rfl hT1nodes
    · rw [hT1leaf, Finset.mem_singleton] at hv; subst hv
      refine ⟨![1, 1], rfl, ?_⟩
      have hxLp : x ∈ witnessMilp.nodeLpFeasibleSet (witnessLowerBox [true])
          (witnessUpperBox [true]) := by
        rw [witnessMilp.mem_nodeMilpFeasibleSet_iff] at hx
        exact (witnessMilp.mem_nodeLpFeasibleSet_iff _ _ x).mpr ⟨hx.1.to_isLpFeasible, hx.2⟩
      have h3 : 3 ≤ witnessMilp.objective x := witnessMilp_right_lp_isLeast.2 ⟨x, hxLp, rfl⟩
      have hobj11 : witnessMilp.objective ![1, 1] = 3 := by rw [witnessMilp_objective]; norm_num
      linarith [h3, hobj11]
  have hoptVal : witnessMilp.optVal = 2 := by
    rw [← witnessMilp_isMilpOptimal_01.objective_eq_optVal, witnessMilp_objective]
    norm_num
  have hT1minEst : T1.minOpenEstimate = 4 := by
    refine le_antisymm ?_ ?_
    · exact (BbTree.minOpenEstimate_le (v := [false]) (by simp [hT1open])).trans_eq rfl
    · rw [BbTree.minOpenEstimate_eq_inf' (by rw [hT1open]; exact Finset.singleton_nonempty _)]
      refine Finset.le_inf' _ _ fun v hv ↦ ?_
      rw [hT1open, Finset.mem_singleton] at hv
      subst hv
      rfl
  have hT0rank1 : T0.rankOneOpenNodes ≠ ∅ := by
    have hmem : [false] ∈ T0.rankOneOpenNodes := by
      rw [BbTree.mem_rankOneOpenNodes_iff]
      refine ⟨by simp [hT0open], fun j hj hd ↦ ?_⟩
      have hproc : j ∈ T0.innerNodes := by
        rcases (T0.mem_processedNodes_iff j).mp hj with hIn | hLf
        · exact hIn
        · rw [hT0leaf] at hLf; exact absurd hLf (Finset.notMem_empty j)
      rw [hT0inner, Finset.mem_singleton] at hproc
      subst hproc
      simp at hd
    exact Finset.nonempty_iff_ne_empty.mp ⟨[false], hmem⟩
  have hT1rank1 : T1.rankOneOpenNodes = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    rw [BbTree.mem_rankOneOpenNodes_iff] at hi
    rw [hT1open, Finset.mem_singleton] at hi
    rcases hi with ⟨rfl, hle⟩
    have hproc : [true] ∈ T1.processedNodes := by
      rw [T1.mem_processedNodes_iff]; right; rw [hT1leaf]; exact Finset.mem_singleton_self _
    have hcmp := hle [true] hproc rfl
    have hestF : T1.estimateAt [false] = 4 := rfl
    have hestT : T1.estimateAt [true] = 3 := rfl
    linarith
  refine ⟨witnessMilp, trees, witnessLowerBox, witnessUpperBox, inc, ![0, 1], ?_, ?_,
    witnessMilp_isMilpOptimal_01, fun s ↦ ?_, fun s v hv ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [witnessMilp]⟩
  · exact ⟨1, by simp [witnessMilp]⟩
  · fin_cases s
    · exact hsound0
    · exact hsound1
  · fin_cases s
    · change v ∈ T0.nodes at hv
      change IsLeast _ (T0.lpBoundAt v)
      rw [hT0nodes] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact witnessMilp_root_lp_isLeast
      · exact witnessMilp_left_lp_isLeast
      · exact witnessMilp_right_lp_isLeast
    · change v ∈ T1.nodes at hv
      change IsLeast _ (T1.lpBoundAt v)
      rw [hT1nodes] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact witnessMilp_root_lp_isLeast
      · exact witnessMilp_left_lp_isLeast
      · exact witnessMilp_right_lp_isLeast
  · intro s t hst x_s hxs
    fin_cases s <;> fin_cases t <;> simp_all [inc]
  · simp [inc]
  · simp only [inc, Matrix.cons_val_one, Matrix.cons_val_fin_one, Option.map_some, hoptVal,
      classifyPhase_some_eq_improvement_iff]
    rw [witnessMilp_objective]
    norm_num
  · by_contra hne
    have h1 : bestEstimateClassifier 0 (trees ∘ Fin.castLE (by omega))
        (fun s ↦ ((inc (Fin.castLE (by omega) s)).map witnessMilp.objective)) = 1 := by
      rcases bestEstimateClassifier_binary 0 (trees ∘ Fin.castLE (by omega))
          (fun s ↦ ((inc (Fin.castLE (by omega) s)).map witnessMilp.objective)) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    rw [bestEstimateClassifier_eq_one_iff] at h1
    obtain ⟨s, zBar, hs, _⟩ := h1
    fin_cases s
    simp [inc] at hs
  · by_contra hne
    have h1 : rankOneClassifier 0 (trees ∘ Fin.castLE (by omega)) = 1 := by
      rcases rankOneClassifier_binary 0 (trees ∘ Fin.castLE (by omega)) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    rw [rankOneClassifier_eq_one_iff] at h1
    obtain ⟨s, hs⟩ := h1
    fin_cases s
    exact hT0rank1 hs
  · rw [bestEstimateClassifier_eq_one_iff]
    refine ⟨1, witnessMilp.objective ![1, 1], ?_, ?_, ?_⟩
    · simp [inc]
    · simp only [trees, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hT1open]; exact Finset.singleton_nonempty _
    · simp only [trees, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hT1minEst, witnessMilp_objective]
      norm_num
  · rw [rankOneClassifier_eq_one_iff]
    exact ⟨1, hT1rank1⟩

end ConcreteCounterexamples

end Papers.arxiv_2411_18321
