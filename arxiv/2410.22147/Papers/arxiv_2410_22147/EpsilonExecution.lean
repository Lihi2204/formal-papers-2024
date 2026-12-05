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

public import Papers.arxiv_2410_22147.EpsilonCounterexample
public import Papers.arxiv_2410_22147.ExactnessTermination

/-!
# Concrete Execution of $\Delta$-Decomposition Branching (`arXiv:2410.22147v1`, §§4.2–4.3)

This module instantiates `runDeltaDB` on the two-block mixed-integer linear problem
`(eq:example:epsilon)` (`epsExampleMIP`) with minimal regularity `Δ = 3`:

- **Bounded LP relaxation (`isBoundedLPRelaxation_epsExampleMIP`)**: verifies Assumption 4.4(iii)
  on `epsExampleMIP.lpRelaxation`.
- **Exact node action evaluator (`epsExampleStep`)**: branches on Block 0 at root LP optimum
  `(3/5, 2/5, 1/5, 0)`, prunes at child `x₁ ≤ 1/3` with integer-feasible LP optimum
  `((1/3, 2/3), (1, 0))`, and falls back to compactness-based `fallbackDeltaDBAction` elsewhere.
- **Exact one-branch execution (`runDeltaDB_epsExampleMIP`)**: proves that `runDeltaDB` on
  `epsExampleMIP` returns `some (epsExamplePoint (1 / 3) (2 / 3) 1 0)`.

## Main declarations

- `Papers.arxiv_2410_22147.isBoundedLPRelaxation_epsExampleMIP`: Assumption 4.4(iii) on
  `epsExampleMIP`.
- `Papers.arxiv_2410_22147.epsExampleStep`: concrete 1-step exact `DeltaDBNodeAction` evaluator
  for `epsExampleMIP` at `Δ = 3`.
- `Papers.arxiv_2410_22147.runDeltaDB_epsExampleMIP`: non-vacuous execution of `runDeltaDB`
  returning the unique exact MIP optimum `((1/3, 2/3), (1, 0))`.

## Source correspondence

Formalizes the execution of the Theorem 4.5 algorithm on the two-block example of Sections 4.1–4.2
(`section_decbranching.tex:373-383` and `407-445`, `arXiv:2410.22147v1`):
`isBoundedLPRelaxation_epsExampleMIP`, `epsExampleStep`, `runDeltaDB_epsExampleMIP`.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Non-Vacuous Execution on `(eq:example:epsilon)` with `Δ = 3` -/

/-- Boundedness of the LP relaxation polytope of `epsExampleMIP` (Assumption 4.4(iii)). -/
theorem isBoundedLPRelaxation_epsExampleMIP : IsBoundedLPRelaxation epsExampleMIP := by
  rw [isBoundedLPRelaxation_def, Metric.isBounded_iff_subset_closedBall (0 : _)]
  refine ⟨2, fun xy hxy ↦ ?_⟩
  have hxy_eq : xy = epsExamplePoint (xy.1 0 0) (xy.1 1 0) (xy.2 0 0) (xy.2 1 0) := by
    ext q i <;> fin_cases q <;> fin_cases i <;> simp
  rw [hxy_eq, mem_epsExampleMIP_lpRelaxation_iff] at hxy
  rcases hxy with ⟨h3x1, hx1y1, hx1_3y1, h3x2y2, hy2_le1, hx1x2, hx1_0, hx2_0, hy1_0, hy2_0⟩
  have hx1_le : xy.1 0 0 ≤ 1 := by linarith
  have hx2_le : xy.1 1 0 ≤ 1 := by linarith
  have hy1_le : xy.2 0 0 ≤ 3 / 2 := by linarith
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).2 fun q ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun q ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_⟩
  · fin_cases q <;> fin_cases i <;> dsimp
    · rw [abs_of_nonneg hx1_0]; linarith
    · rw [abs_of_nonneg hx2_0]; linarith
  · fin_cases q <;> fin_cases i <;> dsimp
    · rw [abs_of_nonneg hy1_0]; linarith
    · rw [abs_of_nonneg hy2_0]; linarith

private lemma isCompact_nodeLPSet_epsExampleMIP (nd : DeltaDBNode 2 (Fin 1)) :
    IsCompact (nodeLPSet epsExampleMIP 3 nd) := by
  have hclosed_lp : IsClosed epsExampleMIP.lpRelaxation := by
    have heq : epsExampleMIP.lpRelaxation =
        (⋂ q : Fin 2, ⋂ i : Fin (if q.val = 0 then 3 else 4),
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) | (epsExampleMIP.g q i : ℝ) ≤
            ((epsExampleMIP.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
            ((epsExampleMIP.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i}) ∩
        (⋂ j : Fin 1,
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) | (epsExampleMIP.g_row j : ℝ) ≤
            ∑ q : Fin 2, (((epsExampleMIP.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
              ((epsExampleMIP.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)}) ∩
        (⋂ q : Fin 2, ⋂ j : Fin 1,
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) | 0 ≤ xy.1 q j}) ∩
        (⋂ q : Fin 2, ⋂ j : Fin 1,
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) | 0 ≤ xy.2 q j}) := by
      ext xy
      rw [DecomposedMIP.mem_lpRelaxation_iff]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · refine isClosed_iInter fun q ↦ isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      simp only [mulVec, dotProduct]
      fun_prop
    · refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
      simp only [mulVec, dotProduct]
      fun_prop
    · refine isClosed_iInter fun q ↦ isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      fun_prop
    · refine isClosed_iInter fun q ↦ isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      fun_prop
  have hclosed_node : IsClosed (nodeLPSet epsExampleMIP 3 nd) := by
    have heq : nodeLPSet epsExampleMIP 3 nd =
        epsExampleMIP.lpRelaxation ∩
        (⋂ q : Fin 2, ⋂ v : ℤ, ⋂ _ : nd.objLower q = some v,
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) |
            (v : ℝ) / ((3 : ℕ) : ℝ) ≤ epsExampleMIP.blockObjective q (xy.1 q, xy.2 q)}) ∩
        (⋂ q : Fin 2, ⋂ j : Fin 1, ⋂ w : ℤ, ⋂ _ : nd.rowUpper q j = some w,
          {xy : (∀ q, Fin 1 → ℝ) × (∀ q, Fin 1 → ℝ) |
            epsExampleMIP.blockRowVal q (xy.1 q) (xy.2 q) j ≤ (w : ℝ) / ((3 : ℕ) : ℝ)}) := by
      ext xy
      rw [mem_nodeLPSet_iff]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter hclosed_lp ?_) ?_
    · refine isClosed_iInter fun q ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const ?_
      simp only [DecomposedMIP.blockObjective_mk, dotProduct]
      fun_prop
    · refine isClosed_iInter fun q ↦ isClosed_iInter fun j ↦ isClosed_iInter fun w ↦
        isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
      simp only [DecomposedMIP.blockRowVal_apply, mulVec, dotProduct]
      fun_prop
  have hbdd_lp : Bornology.IsBounded epsExampleMIP.lpRelaxation :=
    isBoundedLPRelaxation_def epsExampleMIP ▸ isBoundedLPRelaxation_epsExampleMIP
  exact Metric.isCompact_of_isClosed_isBounded hclosed_node
    (hbdd_lp.subset fun _ h ↦ (mem_nodeLPSet_iff.mp h).1)

private lemma isCompact_subproblem_epsExampleMIP (q : Fin 2)
    (xLPq : Fin 1 → ℝ) (yLPq : Fin 1 → ℝ) :
    IsCompact (epsExampleMIP.subproblemFeasibleSet q xLPq yLPq) := by
  have hbdd : Bornology.IsBounded (epsExampleMIP.subproblemFeasibleSet q xLPq yLPq) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : _)]
    refine ⟨2, fun uv huv ↦ ?_⟩
    rcases eq_or_ne q 0 with rfl | hq
    · obtain ⟨⟨h0, h1, -⟩, -, hx_nonneg, hy_nonneg, -⟩ :=
        mem_epsExampleMIP_subproblemFeasibleSet_zero_iff.mp huv
      have hx_le : uv.1 0 ≤ 1 := by linarith
      have hy_le : uv.2 0 ≤ 3 / 2 := by linarith
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      constructor
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
        linarith
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [Real.norm_eq_abs, abs_of_nonneg hy_nonneg]
        linarith
    · have hq1 : q = 1 := by omega
      subst hq1
      obtain ⟨⟨h1, h3⟩, -, hx_nonneg, hy_nonneg, -⟩ :=
        mem_epsExampleMIP_subproblemFeasibleSet_one_iff.mp huv
      have hx_le : uv.1 0 ≤ 1 := by linarith
      have hy_le : uv.2 0 ≤ 1 := by linarith
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      constructor
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
        linarith
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [Real.norm_eq_abs, abs_of_nonneg hy_nonneg]
        linarith
  have hclosed : IsClosed (epsExampleMIP.subproblemFeasibleSet q xLPq yLPq) := by
    have heq : epsExampleMIP.subproblemFeasibleSet q xLPq yLPq =
        (⋂ i : Fin (if q.val = 0 then 3 else 4),
          {xyq : (Fin 1 → ℝ) × (Fin 1 → ℝ) | (epsExampleMIP.g q i : ℝ) ≤
            ((epsExampleMIP.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.1) i +
            ((epsExampleMIP.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.2) i}) ∩
        (⋂ j : Fin 1, {xyq : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
          epsExampleMIP.blockRowVal q xLPq yLPq j ≤
            epsExampleMIP.blockRowVal q xyq.1 xyq.2 j}) ∩
        (⋂ j : Fin 1, {xyq : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ xyq.1 j}) ∩
        (⋂ j : Fin 1, {xyq : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ xyq.2 j}) ∩
        {xyq : (Fin 1 → ℝ) × (Fin 1 → ℝ) | xyq.2 ∈ intPoints (Fin 1)} := by
      ext xyq
      rw [DecomposedMIP.mem_subproblemFeasibleSet_iff]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
    · refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      simp only [mulVec, dotProduct]
      fun_prop
    · refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
      simp only [DecomposedMIP.blockRowVal_apply, mulVec, dotProduct]
      fun_prop
    · refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      fun_prop
    · refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
      fun_prop
    · have hclosed_int : IsClosed (intPoints (Fin 1)) := by
        have hint_eq : intPoints (Fin 1) =
            (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
          ext y
          rw [mem_intPoints_iff]
          constructor
          · intro h
            exact h 0
          · rintro ⟨z, hz⟩ i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            exact ⟨z, hz⟩
        rw [hint_eq]
        exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply 0)
      exact hclosed_int.preimage continuous_snd
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma continuous_blockObjective_epsExample (q : Fin 2) :
    Continuous (epsExampleMIP.blockObjective q) := by
  have heq : epsExampleMIP.blockObjective q = fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (epsExampleMIP.c q 0 : ℝ) * uv.1 0 + (epsExampleMIP.d q 0 : ℝ) * uv.2 0 := by
    funext uv
    rw [DecomposedMIP.blockObjective_def, dotProduct, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_one]
  rw [heq]
  fun_prop

private noncomputable def fallbackDeltaDBAction (nd : DeltaDBNode 2 (Fin 1)) :
    DeltaDBNodeAction epsExampleMIP 3 nd := by
  classical
  by_cases hempty : nodeLPSet epsExampleMIP 3 nd = ∅
  · exact .lpInfeasible hempty
  · have hne : (nodeLPSet epsExampleMIP 3 nd).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    have hcont_obj : Continuous (fun xy : (∀ _ : Fin 2, Fin 1 → ℝ) × (∀ _ : Fin 2, Fin 1 → ℝ) ↦
        epsExampleMIP.objective xy.1 xy.2) := by
      have heq : (fun xy : (∀ _ : Fin 2, Fin 1 → ℝ) × (∀ _ : Fin 2, Fin 1 → ℝ) ↦
            epsExampleMIP.objective xy.1 xy.2) =
          fun xy ↦ epsExampleMIP.blockObjective 0 (xy.1 0, xy.2 0) +
            epsExampleMIP.blockObjective 1 (xy.1 1, xy.2 1) := by
        funext xy
        rw [DecomposedMIP.objective_def, Fin.sum_univ_two]
      rw [heq]
      refine Continuous.add ?_ ?_
      · exact (continuous_blockObjective_epsExample 0).comp
          (((continuous_apply 0).comp continuous_fst).prodMk
            ((continuous_apply 0).comp continuous_snd))
      · exact (continuous_blockObjective_epsExample 1).comp
          (((continuous_apply 1).comp continuous_fst).prodMk
            ((continuous_apply 1).comp continuous_snd))
    have hexLP := (isCompact_nodeLPSet_epsExampleMIP nd).exists_isMinOn hne hcont_obj.continuousOn
    let xyLP := hexLP.choose
    have hLP_mem := hexLP.choose_spec.1
    have hLP_opt := hexLP.choose_spec.2
    by_cases hint : ∀ q, xyLP.2 q ∈ intPoints (Fin 1)
    · exact .lpOptimalInt xyLP hLP_mem hLP_opt hint
    · by_cases hsub0 : epsExampleMIP.subproblemFeasibleSet 0 (xyLP.1 0) (xyLP.2 0) = ∅
      · exact .branchInfeasibleSubproblem xyLP hLP_mem hLP_opt 0 hsub0
      · by_cases hsub1 : epsExampleMIP.subproblemFeasibleSet 1 (xyLP.1 1) (xyLP.2 1) = ∅
        · exact .branchInfeasibleSubproblem xyLP hLP_mem hLP_opt 1 hsub1
        · have hne0 : (epsExampleMIP.subproblemFeasibleSet 0 (xyLP.1 0) (xyLP.2 0)).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hsub0
          have hne1 : (epsExampleMIP.subproblemFeasibleSet 1 (xyLP.1 1) (xyLP.2 1)).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hsub1
          have hcont0 : Continuous (epsExampleMIP.blockObjective 0) :=
            continuous_blockObjective_epsExample 0
          have hcont1 : Continuous (epsExampleMIP.blockObjective 1) :=
            continuous_blockObjective_epsExample 1
          have hex0 := (isCompact_subproblem_epsExampleMIP 0 (xyLP.1 0) (xyLP.2 0)).exists_isMinOn
            hne0 hcont0.continuousOn
          let uv0 := hex0.choose
          have huv0_mem := hex0.choose_spec.1
          have huv0_opt := hex0.choose_spec.2
          have hex1 := (isCompact_subproblem_epsExampleMIP 1 (xyLP.1 1) (xyLP.2 1)).exists_isMinOn
            hne1 hcont1.continuousOn
          let uv1 := hex1.choose
          have huv1_mem := hex1.choose_spec.1
          have huv1_opt := hex1.choose_spec.2
          by_cases hgt0 : epsExampleMIP.blockObjective 0 (xyLP.1 0, xyLP.2 0) <
              epsExampleMIP.blockObjective 0 uv0
          · exact .branchFeasibleSubproblem xyLP hLP_mem hLP_opt 0
              (epsExampleMIP.blockObjective 0 uv0) hgt0 huv0_opt
          · by_cases hgt1 : epsExampleMIP.blockObjective 1 (xyLP.1 1, xyLP.2 1) <
                epsExampleMIP.blockObjective 1 uv1
            · exact .branchFeasibleSubproblem xyLP hLP_mem hLP_opt 1
                (epsExampleMIP.blockObjective 1 uv1) hgt1 huv1_opt
            · exact .subproblemsMatch xyLP hLP_mem hLP_opt
                (fun q ↦ if q = 0 then uv0.1 else uv1.1)
                (fun q ↦ if q = 0 then uv0.2 else uv1.2)
                (fun q ↦ by
                  fin_cases q
                  · exact huv0_mem
                  · exact huv1_mem)
                (fun q ↦ by
                  fin_cases q
                  · exact le_of_not_gt hgt0
                  · exact le_of_not_gt hgt1)

/-- Concrete 1-step exact `DeltaDBNodeAction` evaluator for `epsExampleMIP` with `Δ = 3`:
- At the root node, branches on Block 0 at LP optimum `(3/5, 2/5, 1/5, 0)` whose subproblem is
  infeasible;
- At the single child node `(DeltaDBNode.root 2 (Fin 1)).withRowCut 0 0 1` (`x₁ ≤ 1/3`), finds
  the integer-feasible LP optimum `((1/3, 2/3), (1, 0))` and prunes by optimality. -/
noncomputable def epsExampleStep :
    ∀ nd : DeltaDBNode 2 (Fin 1), DeltaDBNodeAction epsExampleMIP 3 nd :=
  fun nd ↦
    @dite _ (nd = DeltaDBNode.root 2 (Fin 1)) (Classical.propDecidable _)
      (fun hroot ↦
        hroot ▸ .branchInfeasibleSubproblem
          (epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0)
          (by
            rw [nodeLPSet_root]
            exact epsExampleMIP_root_lp_opt.1)
          (fun xy hxy ↦ by
            rw [nodeLPSet_root] at hxy
            rw [epsExampleMIP_root_lp_opt.2.1]
            exact (epsExampleMIP_root_lp_opt.2.2 xy hxy).1)
          0
          epsExampleMIP_root_subproblem0_empty)
      (fun _ ↦
        @dite _ (nd = (DeltaDBNode.root 2 (Fin 1)).withRowCut 0 0 1) (Classical.propDecidable _)
          (fun hchild ↦
            hchild ▸ .lpOptimalInt
              (epsExamplePoint (1 / 3) (2 / 3) 1 0)
              (mem_nodeLPSet_iff.mpr ⟨epsExampleMIP_delta3_child_lp_unique_opt.1.1,
                fun q v hv ↦ by
                  simp at hv,
                fun q j w hw ↦ by
                  rcases eq_or_ne q 0 with rfl | hq
                  · have hj : j = 0 := Subsingleton.elim j 0
                    subst hj
                    have hw' : (1 : ℤ) = w := by simpa using hw
                    subst hw'
                    rw [epsExampleMIP_blockRowVal_zero, epsExamplePoint_fst_zero]
                    norm_num
                  · simp [hq] at hw⟩)
              (fun xy hxy ↦ by
                rw [mem_nodeLPSet_iff] at hxy
                have hcut : xy.1 0 0 ≤ 1 / 3 := by
                  have hw := hxy.2.2 0 0 1 (by simp)
                  rw [epsExampleMIP_blockRowVal_zero] at hw
                  norm_num at hw
                  exact hw
                exact (epsExampleMIP_delta3_child_lp_unique_opt.2.2.2 xy hxy.1 hcut).1)
              epsExampleMIP_delta3_child_lp_unique_opt.2.1)
          (fun _ ↦ fallbackDeltaDBAction nd))

/-- Non-vacuous execution of `runDeltaDB` on `epsExampleMIP` with `Δ = 3`: terminates in a
single branch and returns `some (epsExamplePoint (1 / 3) (2 / 3) 1 0)`, the unique exact MIP
optimal solution of `(eq:example:epsilon)`. -/
theorem runDeltaDB_epsExampleMIP :
    runDeltaDB epsExampleMIP
      (Matrix.isMinimalDeltaRegular_iff.mp isMinimalDeltaRegular_epsExampleMIP).1.pos
      isBoundedLPRelaxation_epsExampleMIP epsExampleStep =
      some (epsExamplePoint (1 / 3) (2 / 3) 1 0) := by
  obtain ⟨_, _, hopt, _⟩ := epsExampleMIP_delta3_child_lp_unique_opt
  obtain ⟨xyStar, hrun, hxyStar_opt⟩ := deltaDB_terminates_exact epsExampleMIP
    (Matrix.isMinimalDeltaRegular_iff.mp isMinimalDeltaRegular_epsExampleMIP).1
    isBoundedLPRelaxation_epsExampleMIP epsExampleStep
    ⟨_, (epsExampleMIP.isOptimal_iff.mp hopt).1⟩
  have hxyStar_eq :
      xyStar = epsExamplePoint (xyStar.1 0 0) (xyStar.1 1 0) (xyStar.2 0 0) (xyStar.2 1 0) := by
    ext q i <;> fin_cases q <;> fin_cases i <;> simp
  rw [hxyStar_eq] at hxyStar_opt
  obtain ⟨hx1, hx2, hy1, hy2⟩ := epsExampleMIP_isOptimal_iff.mp hxyStar_opt
  have heq : xyStar = epsExamplePoint (1 / 3) (2 / 3) 1 0 := by
    rw [hxyStar_eq, hx1, hx2, hy1, hy2]
  rw [hrun, heq]

end Papers.arxiv_2410_22147
