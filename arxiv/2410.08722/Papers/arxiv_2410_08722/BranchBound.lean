module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fouilhoux, Lucas Létocart, Yue Zhang,
   "A generic Branch-and-Cut algorithm for bi-objective binary linear programs",
   arXiv:2410.08722 (v1), https://arxiv.org/abs/2410.08722v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4, no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08722.BoundSets

/-!
# Bi-Objective Binary Linear Branch-and-Bound & Lemma 2.1 (`arXiv:2410.08722`, Section 2.1.4)

Formalization of Algorithm 4 and **Lemma 2.1** (`sections/BOBB.tex:L196`) of
Fouilhoux, Létocart, and Zhang (2024), structured around a parametric sound node-evaluation
interface (`NodeEvalResult`, `IsSoundNodeEvaluator`) that instantiates both pure `BOLP`
Branch-and-Bound (`bolpNodeEvaluator`) and all cut-strengthened / partial-$\Lambda$ / Cut&Branch
Branch-and-Cut variants of Section 3:

- **Active-node selection strategies (`NodeSelector`)**: depth-first (`depthFirstSelector`),
  breadth-first (`breadthFirstSelector`), and arbitrary active-node index choice
  (`sections/BOBB.tex:L137`).
- **Algorithm 4 (`\label{algo:B&B}`, `BOBBState`, `bobbStep`, `bobbRun`)**: single-step state
  transition and constructive well-founded recursive execution with zero external fuel, proved to
  terminate via a lexicographic potential on `ℕ × ℕ` combining uncovered feasible images
  `2 ^ n - (coveredImageFinset P st).card` with geometric subtree weights.
- **Lemma 2.1 (`sections/BOBB.tex:L196`, `bobbRun_complete_efficientSet` &
  `bobbRun_complete_nondominatedSet`)**: at termination of `BOBLB&B` (and generic `BOBLB&C`),
  $\mathcal{S}(\mathcal{U}) = \mathcal{X}_E$ (`P.efficientSet`) and
  $\mathcal{U} = \mathcal{Y}_N$ (`P.nondominatedSet`).
-/

@[expose] public section

namespace Papers.arxiv_2410_08722

open scoped Matrix Pointwise

/-! ### 1. Node Evaluation Interface and Canonical `BOLP` Relaxation Evaluator -/

/-- Outcome of evaluating a subproblem node $\eta$ (`BOLP_relaxation(η)` in Algorithm 4 line 7, or
a cut-strengthened / $|\Lambda|$-partial relaxation in Section 3). -/
inductive NodeEvalResult (n : ℕ) where
  /-- Node relaxation is infeasible ($\mathcal{L}$ is `null`, fathoming by infeasibility). -/
  | infeasible : NodeEvalResult n
  /-- Node relaxation yields a lower bound set `lbs`, newly discovered feasible solutions
  `newFound`, and an integrity-fathoming flag `integralFathom`. -/
  | feasible (lbs : Set (Fin 2 → ℝ))
      (newFound : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ)))
      (integralFathom : Bool) : NodeEvalResult n

/-- Soundness contract for a node-evaluation procedure `eval : SubNode n → NodeEvalResult n` on
`P : BOBLP m n`:
1. `.infeasible` implies $\mathcal{X}(\eta) = \emptyset$;
2. `.feasible lbs newFound integralFathom` provides a valid lower bound set `lbs` for
   $\mathcal{Y}(\eta)$ and nonempty binary feasible preimage sets in `newFound`;
3. `integralFathom = true` guarantees that every globally efficient solution in
   $\mathcal{X}(\eta) \cap \mathcal{X}_E$ appears in `newFound`;
4. fully fixed leaves (`freeVarsFinset η = ∅`) never require further branching. -/
def IsSoundNodeEvaluator {m n : ℕ} (P : BOBLP m n)
    (eval : SubNode n → NodeEvalResult n) : Prop :=
  ∀ η : SubNode n,
    match eval η with
    | .infeasible => P.nodeFeasibleSet η = ∅
    | .feasible lbs newFound integralFathom =>
        IsValidLowerBoundSet (P.nodeImageSet η) lbs ∧
          (∀ p ∈ newFound,
            p.2.Nonempty ∧ ∀ x ∈ p.2, x ∈ P.feasibleSet ∧ P.obj x = p.1) ∧
          (integralFathom = true →
            ∀ x ∈ P.nodeFeasibleSet η, x ∈ P.efficientSet →
              ∃ p ∈ newFound, p.1 = P.obj x ∧ x ∈ p.2) ∧
          (freeVarsFinset η = ∅ → integralFathom = true)

/-- Binary feasible fiber $\{x \in \mathcal{X}(\eta) \mid z(x) = y\}$ of `y` inside node $\eta$. -/
noncomputable def nodeBinaryFiber {m n : ℕ} (P : BOBLP m n) (η : SubNode n)
    (y : Fin 2 → ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact P.feasibleFinset.filter (fun x ↦ x ∈ P.nodeFeasibleSet η ∧ P.obj x = y)

/-- Membership characterization for `nodeBinaryFiber P η y`. -/
@[simp]
theorem mem_nodeBinaryFiber_iff {m n : ℕ} {P : BOBLP m n} {η : SubNode n}
    {y : Fin 2 → ℝ} {x : Fin n → ℝ} :
    x ∈ nodeBinaryFiber P η y ↔ x ∈ P.nodeFeasibleSet η ∧ P.obj x = y := by
  classical
  simp only [nodeBinaryFiber, Finset.mem_filter, BOBLP.mem_feasibleFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Canonical exact `BOLP` relaxation evaluator (`BOLP_relaxation(η)`,
`sections/BOBB.tex:L164–176`):
returns `.infeasible` when $\widetilde{\mathcal{X}}(\eta) = \emptyset$, and otherwise computes
$\mathcal{L} = \widetilde{\mathcal{Y}}(\eta)_N$, collects all binary feasible fibers on
$\mathcal{L} \cap \mathcal{Y}(\eta)$, and sets `integralFathom = true` whenever either all
variables are fixed (`freeVarsFinset η = ∅`) or $\mathcal{L} = \{y_0\}$ with $y_0 \in
\mathcal{Y}(\eta)$. -/
noncomputable def bolpNodeEvaluator {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    NodeEvalResult n := by
  classical
  exact
    if hne : (P.nodeRelaxedSet η).Nonempty then
      let lbs : Set (Fin 2 → ℝ) := Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet η)
      let feasPts : Finset (Fin 2 → ℝ) :=
        P.imageFinset.filter (fun y ↦ y ∈ lbs ∧ (nodeBinaryFiber P η y).Nonempty)
      let newFound : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ)) :=
        feasPts.toList.map (fun y ↦ (y, nodeBinaryFiber P η y))
      let isSingletonFeas : Bool :=
        decide (freeVarsFinset η = ∅ ∨ ∃ y₀ ∈ feasPts, lbs = {y₀})
      .feasible lbs newFound isSingletonFeas
    else
      .infeasible

/-- The canonical `BOLP` relaxation evaluator `bolpNodeEvaluator P` satisfies
`IsSoundNodeEvaluator P`. -/
theorem isSoundNodeEvaluator_bolp {m n : ℕ} (P : BOBLP m n) :
    IsSoundNodeEvaluator P (bolpNodeEvaluator P) := by
  classical
  intro η
  unfold bolpNodeEvaluator
  split_ifs with hne
  · let lbs : Set (Fin 2 → ℝ) := Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet η)
    let feasPts : Finset (Fin 2 → ℝ) :=
      P.imageFinset.filter (fun y ↦ y ∈ lbs ∧ (nodeBinaryFiber P η y).Nonempty)
    have hcomp_img : IsCompact (P.nodeRelaxedImageSet η) :=
      (P.isCompact_nodeRelaxedSet η).image P.continuous_obj
    have hL_rel : IsValidLowerBoundSet (P.nodeRelaxedImageSet η) lbs := by
      rw [isValidLowerBoundSet_iff_upperSetlessLe]
      exact Multiobjective.upperSetlessLe_paretoFrontSet_of_isCompact hcomp_img
    have hL_bin : IsValidLowerBoundSet (P.nodeImageSet η) lbs :=
      (Set.image_mono (P.nodeFeasibleSet_subset_nodeRelaxedSet η)).trans hL_rel
    refine ⟨hL_bin, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨y, hy_list, rfl⟩ := List.mem_map.mp hp
      have hy_fp : y ∈ feasPts := Finset.mem_toList.mp hy_list
      obtain ⟨_, _, hfib_ne⟩ := Finset.mem_filter.mp hy_fp
      refine ⟨hfib_ne, fun x hx ↦ ?_⟩
      obtain ⟨hx_node, hx_obj⟩ := mem_nodeBinaryFiber_iff.mp hx
      exact ⟨hx_node.1, hx_obj⟩
    · intro hint x hx_node hx_eff
      rw [decide_eq_true_eq] at hint
      rcases hint with hempty_free | ⟨y₀, hy₀_fp, hlbs_eq⟩
      · obtain ⟨hsub_rel, hbin_rel⟩ :=
          subsingleton_and_binary_of_freeVarsFinset_eq_empty P hempty_free
        have hx_rel : x ∈ P.nodeRelaxedSet η := P.nodeFeasibleSet_subset_nodeRelaxedSet η hx_node
        have hrel_eq : P.nodeRelaxedSet η = {x} :=
          Set.Subset.antisymm (fun z hz ↦ hsub_rel hz hx_rel) (Set.singleton_subset_iff.mpr hx_rel)
        have himg_eq : P.nodeRelaxedImageSet η = {P.obj x} := by
          simp [BOBLP.nodeRelaxedImageSet_def, hrel_eq]
        have hy_in_lbs : P.obj x ∈ lbs := by
          refine ⟨⟨x, hx_rel, rfl⟩, ?_⟩
          rw [himg_eq]
          intro y' hy'
          rw [Set.mem_singleton_iff.mp hy']
          exact lt_irrefl _
        have hx_fib : x ∈ nodeBinaryFiber P η (P.obj x) :=
          mem_nodeBinaryFiber_iff.mpr ⟨hx_node, rfl⟩
        have hy_fp : P.obj x ∈ feasPts :=
          Finset.mem_filter.mpr
            ⟨P.mem_imageFinset_iff.mpr ⟨x, hx_node.1, rfl⟩, hy_in_lbs, ⟨x, hx_fib⟩⟩
        refine ⟨(P.obj x, nodeBinaryFiber P η (P.obj x)), ?_, rfl, hx_fib⟩
        exact List.mem_map.mpr ⟨P.obj x, Finset.mem_toList.mpr hy_fp, rfl⟩
      · have hL_sing : IsValidLowerBoundSet (P.nodeImageSet η) {y₀} := hlbs_eq ▸ hL_bin
        obtain ⟨hy₀_im_fin, _⟩ := Finset.mem_filter.mp hy₀_fp
        have hy₀_im : y₀ ∈ P.imageSet := P.mem_imageFinset_iff.mp hy₀_im_fin
        have hy₀_le : y₀ ≤ P.obj x := by
          obtain ⟨s, hs, hle⟩ := mem_upperImage_iff.mp (hL_sing ⟨x, hx_node, rfl⟩)
          rw [Set.mem_singleton_iff.mp hs] at hle
          exact hle
        have heq_obj : P.obj x = y₀ := by
          by_contra hne_obj
          obtain ⟨x₀, hx₀_feas, rfl⟩ := hy₀_im
          exact hx_eff.2 x₀ hx₀_feas (lt_of_le_of_ne hy₀_le (Ne.symm hne_obj))
        have hx_fib : x ∈ nodeBinaryFiber P η y₀ :=
          mem_nodeBinaryFiber_iff.mpr ⟨hx_node, heq_obj⟩
        refine ⟨(y₀, nodeBinaryFiber P η y₀), ?_, heq_obj.symm, hx_fib⟩
        exact List.mem_map.mpr ⟨y₀, Finset.mem_toList.mpr hy₀_fp, rfl⟩
    · intro hempty_free
      exact decide_eq_true (Or.inl hempty_free)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact fathom_by_infeasibility_sound P η hne

/-! ### 2. Active-Node Selection Strategies (`sections/BOBB.tex:L137`) -/

/-- Strategy selecting an active node index from a nonempty open-node list
(`sections/BOBB.tex:L137`:
depth-first search, breadth-first search, or arbitrary order). -/
def NodeSelector (n : ℕ) : Type :=
  ∀ (openNodes : List (SubNode n)), openNodes ≠ [] → Fin openNodes.length

/-- Depth-first search (`DFS`) active-node selector (picks the front most recently added node). -/
def depthFirstSelector (n : ℕ) : NodeSelector n :=
  fun _openNodes hne ↦ ⟨0, List.length_pos_of_ne_nil hne⟩

/-- Breadth-first search (`BFS`) active-node selector (picks the oldest node at the back when new
successors are prepended, `sections/BOBB.tex:L137, L216`). -/
def breadthFirstSelector (n : ℕ) : NodeSelector n :=
  fun openNodes hne ↦
    ⟨openNodes.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩

/-! ### 3. Algorithm 4 State Machine, Potential Function, and Constructive Termination -/

/-- Iterated incumbent update folding `updateIncumbent` across a list of newly discovered feasible
objective points and preimage fibers (`sections/BOBB.tex:L170–172`). -/
noncomputable def foldUpdateIncumbent {n : ℕ} (st : IncumbentState n)
    (newFound : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ))) : IncumbentState n :=
  newFound.foldl (fun acc p ↦ updateIncumbent acc p.1 p.2) st

/-- `foldUpdateIncumbent` preserves `IsWellFormedIncumbent`, monotonically enlarges
`coveredImageFinset`, strictly increases `(coveredImageFinset ·).card` whenever `points` changes,
and preserves/inserts all globally efficient solutions. -/
theorem foldUpdateIncumbent_props {m n : ℕ} {P : BOBLP m n} {st : IncumbentState n}
    (hst : IsWellFormedIncumbent P st)
    {newFound : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ))}
    (hvalid : ∀ p ∈ newFound, p.2.Nonempty ∧ ∀ x ∈ p.2, x ∈ P.feasibleSet ∧ P.obj x = p.1) :
    let st' := foldUpdateIncumbent st newFound
    IsWellFormedIncumbent P st' ∧
      coveredImageFinset P st ⊆ coveredImageFinset P st' ∧
      (st'.points ≠ st.points →
        (coveredImageFinset P st).card < (coveredImageFinset P st').card) ∧
      (∀ xStar ∈ P.efficientSet,
        (xStar ∈ st.allSolutions → xStar ∈ st'.allSolutions) ∧
          ((∃ p ∈ newFound, p.1 = P.obj xStar ∧ xStar ∈ p.2) → xStar ∈ st'.allSolutions)) := by
  induction newFound generalizing st with
  | nil =>
    refine ⟨hst, Finset.Subset.refl _, fun hne ↦ absurd rfl hne, fun _ _ ↦ ⟨id, ?_⟩⟩
    rintro ⟨_, hp, _⟩
    cases hp
  | cons hd tl ih =>
    have hhd := hvalid hd List.mem_cons_self
    obtain ⟨x₀, hx₀⟩ := hhd.1
    have hhd_im : hd.1 ∈ P.imageSet := ⟨x₀, (hhd.2 x₀ hx₀).1, (hhd.2 x₀ hx₀).2⟩
    let st₁ := updateIncumbent st hd.1 hd.2
    have hst₁ : IsWellFormedIncumbent P st₁ := updateIncumbent_wellFormed hst hhd.1 hhd.2
    have ⟨hcov₁_sub, hcov₁_lt⟩ := coveredImageFinset_mono_and_strict P st hhd_im hd.2
    have htl_valid : ∀ p ∈ tl, p.2.Nonempty ∧ ∀ x ∈ p.2, x ∈ P.feasibleSet ∧ P.obj x = p.1 :=
      fun p hp ↦ hvalid p (List.mem_cons_of_mem hd hp)
    obtain ⟨hst', hcov_tl_sub, hcov_tl_lt, heff_tl⟩ := ih hst₁ htl_valid
    refine ⟨hst', hcov₁_sub.trans hcov_tl_sub, fun hne_pts ↦ ?_, fun xStar hxStar ↦ ?_⟩
    · by_cases h1 : st₁.points = st.points
      · have h2 : (foldUpdateIncumbent st₁ tl).points ≠ st₁.points := by
          rw [h1]
          exact hne_pts
        exact lt_of_le_of_lt (Finset.card_le_card hcov₁_sub) (hcov_tl_lt h2)
      · exact lt_of_lt_of_le (hcov₁_lt h1) (Finset.card_le_card hcov_tl_sub)
    · have ⟨heff₁_keep, heff₁_add⟩ :=
        efficient_mem_updateIncumbent (newSols := hd.2) hst hhd_im hxStar
      have ⟨heff_tl_keep, heff_tl_add⟩ := heff_tl xStar hxStar
      refine ⟨fun hin ↦ heff_tl_keep (heff₁_keep hin), ?_⟩
      rintro ⟨p, hp_mem, hp_obj, hx_in_p⟩
      rcases List.mem_cons.mp hp_mem with rfl | hp_tl
      · exact heff_tl_keep (heff₁_add hp_obj.symm hx_in_p)
      · exact heff_tl_add ⟨p, hp_tl, hp_obj, hx_in_p⟩

/-- Execution state of **Algorithm 4** holding the list of unvisited tree
nodes `openNodes` and the global incumbent state `incumbent` (`sections/BOBB.tex:L151–188`). -/
structure BOBBState (n : ℕ) where
  /-- Currently active / unvisited subproblem nodes in `Tree`. -/
  openNodes : List (SubNode n)
  /-- Global upper bound set $\mathcal{U}$ and equivalent-solution dictionary $\mathcal{S}$. -/
  incumbent : IncumbentState n

/-- Initial `BOBBState` (`sections/BOBB.tex:L151–157`): root node in `Tree` and empty
$(\mathcal{U}, \mathcal{S})$. -/
def BOBBState.init (n : ℕ) : BOBBState n where
  openNodes := [SubNode.root n]
  incumbent := IncumbentState.empty n

/-- Bundled valid execution state pairing `BOBBState n` with `IsWellFormedIncumbent P`. -/
structure BOBBValidState {m n : ℕ} (P : BOBLP m n) where
  /-- Underlying algorithm state. -/
  state : BOBBState n
  /-- Well-formedness of the global incumbent set and solution dictionary. -/
  wellFormed : IsWellFormedIncumbent P state.incumbent

/-- Initial valid state for `P`. -/
def BOBBValidState.init {m n : ℕ} (P : BOBLP m n) : BOBBValidState P where
  state := BOBBState.init n
  wellFormed := isWellFormedIncumbent_empty P

/-- Node rank `2 * |freeVars| + epbFlag` relative to a local nadir list `nadirs`. -/
noncomputable def nodeRank {n : ℕ} (nadirs : List (Fin 2 → ℝ)) (η : SubNode n) : ℕ := by
  classical
  exact
    2 * (freeVarsFinset η).card +
      if nadirs ≠ [] ∧ ∀ u ∈ nadirs, u ∉ η.predNadir then 1 else 0

/-- Branching base `B(nadirs) = max nadirs.length 2 + 1 ≥ 3`. -/
def branchBase (nadirs : List (Fin 2 → ℝ)) : ℕ :=
  max nadirs.length 2 + 1

/-- Geometric potential weight $B^{\mathrm{nodeRank}(\mathrm{nadirs}, \eta)} \ge 1$ of a single
subproblem node. -/
noncomputable def nodeWeight {n : ℕ} (nadirs : List (Fin 2 → ℝ)) (η : SubNode n) : ℕ :=
  (branchBase nadirs) ^ (nodeRank nadirs η)

/-- Total open-tree weight $\sum_{\eta \in \mathrm{openNodes}} \mathrm{nodeWeight}(\mathrm{nadirs},
\eta)$. -/
noncomputable def treeWeight {n : ℕ} (nadirs : List (Fin 2 → ℝ))
    (openNodes : List (SubNode n)) : ℕ :=
  (openNodes.map (nodeWeight nadirs)).sum

/-- `treeWeight` distributes over list append. -/
theorem treeWeight_append {n : ℕ} (nadirs : List (Fin 2 → ℝ))
    (l₁ l₂ : List (SubNode n)) :
    treeWeight nadirs (l₁ ++ l₂) = treeWeight nadirs l₁ + treeWeight nadirs l₂ := by
  simp [treeWeight, List.map_append, List.sum_append]

/-- Splitting a list at index `idx : Fin l.length` decomposes `treeWeight` into the chosen node's
weight plus the remaining list's `treeWeight`. -/
theorem treeWeight_eraseIdx {n : ℕ} (nadirs : List (Fin 2 → ℝ))
    (l : List (SubNode n)) (idx : Fin l.length) :
    treeWeight nadirs l =
      nodeWeight nadirs l[idx] + treeWeight nadirs (l.eraseIdx idx.1) := by
  induction l with
  | nil => exact Fin.elim0 idx
  | cons hd tl ih =>
    rcases idx with ⟨i, hi⟩
    cases i with
    | zero =>
      simp [treeWeight]
    | succ k =>
      have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih ⟨k, hk⟩
      have hget :
          (hd :: tl)[(⟨k + 1, hi⟩ : Fin (hd :: tl).length)] =
            tl[(⟨k, hk⟩ : Fin tl.length)] :=
        rfl
      rw [hget]
      simp only [treeWeight, List.map_cons, List.sum_cons, List.eraseIdx_cons_succ] at hrec ⊢
      omega

/-- Key rank decrease lemma: when `nadirs ≠ []`, every child produced by `branchSubNode η hne_free
nadirs` has strictly smaller `nodeRank nadirs` than `η`, and the total `treeWeight` of all produced
children is strictly smaller than `nodeWeight nadirs η`. -/
theorem treeWeight_branchSubNode_lt {n : ℕ} {η : SubNode n}
    (hne_free : (freeVarsFinset η).Nonempty) {nadirs : List (Fin 2 → ℝ)}
    (hne_nad : nadirs ≠ []) :
    treeWeight nadirs (branchSubNode η hne_free nadirs) < nodeWeight nadirs η := by
  classical
  let B := branchBase nadirs
  have hB_pos : 0 < B := by
    simp only [B, branchBase]
    omega
  rw [branchSubNode_def]
  split_ifs with hepb
  · have hrank_parent : nodeRank nadirs η = 2 * (freeVarsFinset η).card + 1 := by
      unfold nodeRank
      split_ifs
      rfl
    have hchild_wt : ∀ u ∈ nadirs,
        nodeWeight nadirs (epbChild η u nadirs) = B ^ (2 * (freeVarsFinset η).card) := by
      intro u _
      have hnot_epb : ¬ (nadirs ≠ [] ∧ ∀ w ∈ nadirs, w ∉ (epbChild η u nadirs).predNadir) := by
        rintro ⟨_, hall⟩
        cases nadirs with
        | nil => exact hne_nad rfl
        | cons u₀ rest => exact hall u₀ List.mem_cons_self List.mem_cons_self
      simp [nodeWeight, nodeRank, hnot_epb, B]
    have hmap_sum :
        treeWeight nadirs (nadirs.map (fun u ↦ epbChild η u nadirs)) =
          nadirs.length * B ^ (2 * (freeVarsFinset η).card) := by
      unfold treeWeight
      rw [List.map_map]
      have hcongr :
          List.map ((nodeWeight nadirs) ∘ fun u ↦ epbChild η u nadirs) nadirs =
            List.replicate nadirs.length (B ^ (2 * (freeVarsFinset η).card)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          have hi_nad : i < nadirs.length := by simpa using hi1
          simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
          exact hchild_wt (nadirs[i]'hi_nad) (List.getElem_mem hi_nad)
      rw [hcongr, List.sum_replicate, smul_eq_mul]
    rw [hmap_sum]
    simp only [nodeWeight, hrank_parent, pow_succ', B]
    have hlt_B : nadirs.length < branchBase nadirs := by
      simp only [branchBase]
      omega
    exact Nat.mul_lt_mul_of_pos_right hlt_B (Nat.pow_pos hB_pos)
  · have hcard_pos : 1 ≤ (freeVarsFinset η).card := Finset.card_pos.mpr hne_free
    have hrank_parent : nodeRank nadirs η = 2 * (freeVarsFinset η).card := by
      simp [nodeRank, hepb]
    let j := nextFreeVar η hne_free
    have hj_mem : j ∈ freeVarsFinset η := (freeVarsFinset η).min'_mem hne_free
    have hchild_le : ∀ b : Bool,
        nodeWeight nadirs (fixVarChild η j b nadirs) ≤
          B ^ (2 * (freeVarsFinset η).card - 1) := by
      intro b
      have hcard_b := card_freeVarsFinset_fixVarChild hj_mem b nadirs
      have hrank_le : nodeRank nadirs (fixVarChild η j b nadirs) ≤
          2 * (freeVarsFinset η).card - 1 := by
        unfold nodeRank
        split_ifs
        · omega
        · omega
      exact Nat.pow_le_pow_right hB_pos hrank_le
    have hsum_two :
        treeWeight nadirs [fixVarChild η j false nadirs, fixVarChild η j true nadirs] ≤
          2 * B ^ (2 * (freeVarsFinset η).card - 1) := by
      simp only [treeWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 := hchild_le false
      have h1 := hchild_le true
      dsimp only [B] at h0 h1 ⊢
      omega
    have hlt_parent :
        2 * B ^ (2 * (freeVarsFinset η).card - 1) < nodeWeight nadirs η := by
      simp only [nodeWeight, hrank_parent]
      have hexp : 2 * (freeVarsFinset η).card = (2 * (freeVarsFinset η).card - 1) + 1 := by omega
      rw [hexp, pow_succ']
      have h2_lt_B : 2 < branchBase nadirs := by
        simp only [branchBase]
        omega
      exact Nat.mul_lt_mul_of_pos_right h2_lt_B (Nat.pow_pos hB_pos)
    exact lt_of_le_of_lt hsum_two hlt_parent

/-- Lexicographic termination measure on `BOBBValidState P` in `ℕ × ℕ`:
first component is uncovered feasible objective vectors `2 ^ n - |coveredImageFinset|`, second
component is `treeWeight` relative to the sentinel local nadir points of `state.incumbent`. -/
noncomputable def bobbMeasure {m n : ℕ} {P : BOBLP m n} (M : Fin 2 → ℝ)
    (vs : BOBBValidState P) : ℕ × ℕ :=
  let nadirs := sentinelLocalNadirPoints M vs.state.incumbent.points vs.wellFormed.1.2
  (2 ^ n - (coveredImageFinset P vs.state.incumbent).card,
    treeWeight nadirs vs.state.openNodes)

/-- Single iteration (`bobbStep`) of **Algorithm 4 (`\label{algo:B&B}`, Bi-objective Binary Linear
Branch&Bound / Branch&Cut)** (`sections/BOBB.tex:L159–187`). -/
noncomputable def bobbStep {m n : ℕ} (P : BOBLP m n) (M : Fin 2 → ℝ)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) (vs : BOBBValidState P)
    (hne_open : vs.state.openNodes ≠ []) : BOBBValidState P := by
  classical
  let idx := sel vs.state.openNodes hne_open
  let η := vs.state.openNodes[idx]
  let rest := vs.state.openNodes.eraseIdx idx.1
  have hsound_η := heval η
  exact
    match hres : eval η with
    | .infeasible =>
        { state := { openNodes := rest, incumbent := vs.state.incumbent }
          wellFormed := vs.wellFormed }
    | .feasible lbs newFound integralFathom =>
        have hprops :
            IsValidLowerBoundSet (P.nodeImageSet η) lbs ∧
              (∀ p ∈ newFound,
                p.2.Nonempty ∧ ∀ x ∈ p.2, x ∈ P.feasibleSet ∧ P.obj x = p.1) ∧
              (integralFathom = true →
                ∀ x ∈ P.nodeFeasibleSet η, x ∈ P.efficientSet →
                  ∃ p ∈ newFound, p.1 = P.obj x ∧ x ∈ p.2) ∧
              (freeVarsFinset η = ∅ → integralFathom = true) := by
          simpa [hres] using hsound_η
        let st' := foldUpdateIncumbent vs.state.incumbent newFound
        have hst' : IsWellFormedIncumbent P st' :=
          (foldUpdateIncumbent_props vs.wellFormed hprops.2.1).1
        let nadirs' := sentinelLocalNadirPoints M st'.points hst'.1.2
        if hint : integralFathom = true then
          { state := { openNodes := rest, incumbent := st' }
            wellFormed := hst' }
        else if hdom : IsDominatedByUpperSet nadirs' lbs then
          { state := { openNodes := rest, incumbent := st' }
            wellFormed := hst' }
        else
          have hne_free : (freeVarsFinset η).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hint (hprops.2.2.2 hemp)
          let children := branchSubNode η hne_free nadirs'
          { state := { openNodes := children ++ rest, incumbent := st' }
            wellFormed := hst' }

/-- Proof-irrelevant congruence for `sentinelLocalNadirPoints` under equal point sets. -/
theorem sentinelLocalNadirPoints_congr (M : Fin 2 → ℝ) {U₁ U₂ : Finset (Fin 2 → ℝ)}
    (hU : U₁ = U₂)
    (h₁ : ∀ u₁ ∈ (U₁ : Set (Fin 2 → ℝ)), ∀ u₂ ∈ (U₁ : Set (Fin 2 → ℝ)), ¬ u₁ < u₂)
    (h₂ : ∀ u₁ ∈ (U₂ : Set (Fin 2 → ℝ)), ∀ u₂ ∈ (U₂ : Set (Fin 2 → ℝ)), ¬ u₁ < u₂) :
    sentinelLocalNadirPoints M U₁ (fun u₁ hu₁ u₂ hu₂ ↦ h₁ u₁ hu₁ u₂ hu₂) =
      sentinelLocalNadirPoints M U₂ (fun u₁ hu₁ u₂ hu₂ ↦ h₂ u₁ hu₁ u₂ hu₂) := by
  subst hU
  rfl

/-- Every step of `bobbStep` strictly decreases `bobbMeasure M` in `Prod.Lex (· < ·) (· < ·)`. -/
theorem bobbStep_measure_lt {m n : ℕ} (P : BOBLP m n) (M : Fin 2 → ℝ)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) (vs : BOBBValidState P)
    (hne_open : vs.state.openNodes ≠ []) :
    Prod.Lex (· < ·) (· < ·)
      (bobbMeasure M (bobbStep P M eval heval sel vs hne_open))
      (bobbMeasure M vs) := by
  classical
  have hwt_pos :
      0 <
        nodeWeight
          (sentinelLocalNadirPoints M vs.state.incumbent.points vs.wellFormed.1.2)
          vs.state.openNodes[sel vs.state.openNodes hne_open] := by
    apply Nat.pow_pos
    simp only [branchBase]
    omega
  have hsplit :=
    treeWeight_eraseIdx
      (sentinelLocalNadirPoints M vs.state.incumbent.points vs.wellFormed.1.2)
      vs.state.openNodes
      (sel vs.state.openNodes hne_open)
  unfold bobbStep
  dsimp only
  split
  · unfold bobbMeasure
    dsimp only
    refine Prod.Lex.right _ ?_
    omega
  · rename_i lbs newFound integralFathom hres
    have hsound_η := heval vs.state.openNodes[sel vs.state.openNodes hne_open]
    rw [hres] at hsound_η
    obtain ⟨hst', _, hcov_lt, _⟩ := foldUpdateIncumbent_props vs.wellFormed hsound_η.2.1
    have hcov_sub_im :
        coveredImageFinset P (foldUpdateIncumbent vs.state.incumbent newFound) ⊆
          P.imageFinset :=
      fun _ hz ↦ (mem_coveredImageFinset_iff.mp hz).1
    have hcov_le_pow :
        (coveredImageFinset P (foldUpdateIncumbent vs.state.incumbent newFound)).card ≤ 2 ^ n :=
      (Finset.card_le_card hcov_sub_im).trans P.card_imageFinset_le
    by_cases hpts_eq :
        (foldUpdateIncumbent vs.state.incumbent newFound).points = vs.state.incumbent.points
    · have hcov_eq :
          coveredImageFinset P (foldUpdateIncumbent vs.state.incumbent newFound) =
            coveredImageFinset P vs.state.incumbent := by
        ext z
        simp [mem_coveredImageFinset_iff, hpts_eq]
      have hnad_eq :
          ∀ hanti :
              ∀ u₁ ∈ (foldUpdateIncumbent vs.state.incumbent newFound).points,
                ∀ u₂ ∈ (foldUpdateIncumbent vs.state.incumbent newFound).points, ¬ u₁ < u₂,
            sentinelLocalNadirPoints M
              (foldUpdateIncumbent vs.state.incumbent newFound).points hanti =
              sentinelLocalNadirPoints M vs.state.incumbent.points vs.wellFormed.1.2 :=
        fun hanti ↦
          sentinelLocalNadirPoints_congr M hpts_eq
            (fun u₁ hu₁ u₂ hu₂ ↦ hanti u₁ hu₁ u₂ hu₂) vs.wellFormed.1.2
      split_ifs with hint hdom
      · unfold bobbMeasure
        dsimp only
        rw [hcov_eq, hnad_eq]
        refine Prod.Lex.right _ ?_
        omega
      · unfold bobbMeasure
        dsimp only
        rw [hcov_eq, hnad_eq]
        refine Prod.Lex.right _ ?_
        omega
      · unfold bobbMeasure
        dsimp only
        rw [hcov_eq, hnad_eq]
        refine Prod.Lex.right _ ?_
        have hne_free :
            (freeVarsFinset vs.state.openNodes[sel vs.state.openNodes hne_open]).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hint (hsound_η.2.2.2 hemp)
        have hne_nad₀ :
            sentinelLocalNadirPoints M vs.state.incumbent.points vs.wellFormed.1.2 ≠ [] :=
          sentinelLocalNadirPoints_ne_nil M vs.state.incumbent.points vs.wellFormed.1.2
        have hbranch_lt := treeWeight_branchSubNode_lt hne_free hne_nad₀
        rw [treeWeight_append]
        omega
    · have hcard_lt := hcov_lt hpts_eq
      split_ifs with hint hdom
      · unfold bobbMeasure
        dsimp only
        refine Prod.Lex.left _ _ ?_
        omega
      · unfold bobbMeasure
        dsimp only
        refine Prod.Lex.left _ _ ?_
        omega
      · unfold bobbMeasure
        dsimp only
        refine Prod.Lex.left _ _ ?_
        omega

/-- Loop invariant for **Algorithm 4**: every globally efficient binary
solution $x^* \in \mathcal{X}_E$ is either already stored in `vs.state.incumbent.allSolutions`
($\mathcal{S}(\mathcal{U})$) or belongs to $\mathcal{X}(\eta)$ for at least one open node
$\eta \in \mathrm{openNodes}$. -/
def BOBBCompletenessInvariant {m n : ℕ} (P : BOBLP m n) (vs : BOBBValidState P) : Prop :=
  ∀ xStar ∈ P.efficientSet,
    xStar ∈ vs.state.incumbent.allSolutions ∨
      ∃ η ∈ vs.state.openNodes, xStar ∈ P.nodeFeasibleSet η

/-- The initial state `[SubNode.root n]` with empty incumbent satisfies
`BOBBCompletenessInvariant P`. -/
theorem bobbCompletenessInvariant_init {m n : ℕ} (P : BOBLP m n) :
    BOBBCompletenessInvariant P (BOBBValidState.init P) := by
  intro xStar hxStar
  right
  refine ⟨SubNode.root n, List.mem_singleton.mpr rfl, ?_⟩
  rw [(P.nodeSets_root).1]
  exact hxStar.1

/-- Membership helper for `List.eraseIdx`: every element of `l` either sits at `l[idx]` or remains
in `l.eraseIdx idx.1`. -/
theorem mem_getElem_or_mem_eraseIdx {α : Type*} {l : List α} (idx : Fin l.length) {a : α}
    (ha : a ∈ l) :
    a = l[idx] ∨ a ∈ l.eraseIdx idx.1 := by
  induction l with
  | nil => exact Fin.elim0 idx
  | cons hd tl ih =>
    rcases idx with ⟨i, hi⟩
    cases i with
    | zero =>
      rcases List.mem_cons.mp ha with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr htl
    | succ k =>
      rcases List.mem_cons.mp ha with rfl | htl
      · exact Or.inr List.mem_cons_self
      · rcases ih ⟨k, Nat.lt_of_succ_lt_succ hi⟩ htl with heq | her
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem hd her)

/-- **Step Soundness & Completeness Preservation**: `bobbStep` preserves
`BOBBCompletenessInvariant P` whenever `M` upper-bounds `P.imageSet`. -/
theorem bobbStep_preserves_invariant {m n : ℕ} {P : BOBLP m n} {M : Fin 2 → ℝ}
    (hM : ∀ y ∈ P.imageSet, y ≤ M)
    {eval : SubNode n → NodeEvalResult n} (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) {vs : BOBBValidState P}
    (hinv : BOBBCompletenessInvariant P vs) (hne_open : vs.state.openNodes ≠ []) :
    BOBBCompletenessInvariant P (bobbStep P M eval heval sel vs hne_open) := by
  classical
  intro xStar hxStar
  let idx := sel vs.state.openNodes hne_open
  let η := vs.state.openNodes[idx]
  let rest := vs.state.openNodes.eraseIdx idx.1
  have hsound_η := heval η
  unfold bobbStep
  dsimp only
  split
  · rename_i hres
    rw [hres] at hsound_η
    rcases hinv xStar hxStar with hin_inc | ⟨η', hη'_mem, hx_η'⟩
    · exact Or.inl hin_inc
    · rcases mem_getElem_or_mem_eraseIdx idx hη'_mem with rfl | hrest
      · exfalso
        change xStar ∈ P.nodeFeasibleSet η at hx_η'
        rw [hsound_η] at hx_η'
        exact Set.notMem_empty xStar hx_η'
      · exact Or.inr ⟨η', hrest, hx_η'⟩
  · rename_i lbs newFound integralFathom hres
    rw [hres] at hsound_η
    let st' := foldUpdateIncumbent vs.state.incumbent newFound
    obtain ⟨hst', _, _, heff_fold⟩ := foldUpdateIncumbent_props vs.wellFormed hsound_η.2.1
    have ⟨heff_keep, heff_add⟩ := heff_fold xStar hxStar
    rcases hinv xStar hxStar with hin_inc | ⟨η', hη'_mem, hx_η'⟩
    · have hin_st' : xStar ∈ st'.allSolutions := heff_keep hin_inc
      split_ifs
      · exact Or.inl hin_st'
      · exact Or.inl hin_st'
      · exact Or.inl hin_st'
    · rcases mem_getElem_or_mem_eraseIdx idx hη'_mem with rfl | hrest
      · change xStar ∈ P.nodeFeasibleSet η at hx_η'
        split_ifs with hint hdom
        · exact Or.inl (heff_add (hsound_η.2.2.1 hint xStar hx_η' hxStar))
        · exfalso
          exact (fathom_by_dominance_sound hsound_η.1 hst'.1 hM hdom).2 xStar hx_η' hxStar
        · right
          have hne_free : (freeVarsFinset η).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hint (hsound_η.2.2.2 hemp)
          obtain ⟨child, hchild_mem, hx_child⟩ :=
            branchSubNode_preserves_efficient hne_free hst'.1 hM hx_η' hxStar
          exact ⟨child, List.mem_append_left _ hchild_mem, hx_child⟩
      · split_ifs
        · exact Or.inr ⟨η', hrest, hx_η'⟩
        · exact Or.inr ⟨η', hrest, hx_η'⟩
        · exact Or.inr ⟨η', List.mem_append_right _ hrest, hx_η'⟩

/-- Constructive well-founded execution loop of **Algorithm 4** running from
any valid state `vs` until `openNodes = []`. -/
noncomputable def bobbRunFrom {m n : ℕ} (P : BOBLP m n) (M : Fin 2 → ℝ)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) : BOBBValidState P → BOBBValidState P :=
  WellFounded.fix
    (InvImage.wf (bobbMeasure M) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
    (fun vs rec ↦
      if hne : vs.state.openNodes ≠ [] then
        rec (bobbStep P M eval heval sel vs hne)
          (bobbStep_measure_lt P M eval heval sel vs hne)
      else
        vs)

/-- Unfolding equation for `bobbRunFrom`. -/
theorem bobbRunFrom_eq {m n : ℕ} (P : BOBLP m n) (M : Fin 2 → ℝ)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) (vs : BOBBValidState P) :
    bobbRunFrom P M eval heval sel vs =
      if hne : vs.state.openNodes ≠ [] then
        bobbRunFrom P M eval heval sel
          (bobbStep P M eval heval sel vs hne)
      else
        vs :=
  WellFounded.fix_eq _ _ vs

/-- Full execution (`bobbRun`) of **Algorithm 4** starting from
`BOBBValidState.init P` with `M = P.strictGlobalUpper`. -/
noncomputable def bobbRun {m n : ℕ} (P : BOBLP m n)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) : BOBBValidState P :=
  bobbRunFrom P P.strictGlobalUpper eval heval sel (BOBBValidState.init P)

/-- Termination and invariant preservation of `bobbRunFrom`: the returned state always has
`openNodes = []` and preserves `BOBBCompletenessInvariant P`. -/
theorem bobbRunFrom_terminates_and_invariant {m n : ℕ} {P : BOBLP m n} {M : Fin 2 → ℝ}
    (hM : ∀ y ∈ P.imageSet, y ≤ M)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) (vs : BOBBValidState P) :
    (bobbRunFrom P M eval heval sel vs).state.openNodes = [] ∧
      (BOBBCompletenessInvariant P vs →
        BOBBCompletenessInvariant P (bobbRunFrom P M eval heval sel vs)) := by
  refine
    @WellFounded.induction (BOBBValidState P) _
      (InvImage.wf (bobbMeasure M) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (fun cur ↦
        (bobbRunFrom P M eval heval sel cur).state.openNodes = [] ∧
          (BOBBCompletenessInvariant P cur →
            BOBBCompletenessInvariant P (bobbRunFrom P M eval heval sel cur)))
      vs ?_
  intro cur ih
  rw [bobbRunFrom_eq]
  split_ifs with hne
  · have hlt := bobbStep_measure_lt P M eval heval sel cur hne
    obtain ⟨hend, hinv_ih⟩ := ih (bobbStep P M eval heval sel cur hne) hlt
    exact ⟨hend, fun hinv ↦ hinv_ih (bobbStep_preserves_invariant hM heval sel hinv hne)⟩
  · push Not at hne
    exact ⟨hne, id⟩

/-! ### 4. Lemma 2.1: Exactness of `BOBLB&B` and Generic `BOBLB&C` -/

/-- **Lemma 2.1 (`sections/BOBB.tex:L196`, Solution-Space Exactness)**: at the end of `BOBLB&B`
(and any generic `BOBLB&C` instantiated with a sound node evaluator `eval`), the set of binary
equivalent solutions $\mathcal{S}(\mathcal{U})$ (`allSolutions`) equals the complete efficient set
$\mathcal{X}_E$ (`P.efficientSet`). -/
theorem bobbRun_complete_efficientSet {m n : ℕ} (P : BOBLP m n)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) :
    ((bobbRun P eval heval sel).state.incumbent.allSolutions : Set (Fin n → ℝ)) =
      P.efficientSet := by
  let out := bobbRun P eval heval sel
  obtain ⟨hempty_open, hinv_imp⟩ :=
    bobbRunFrom_terminates_and_invariant
      (fun _ hy ↦ P.le_strictGlobalUpper_of_mem_imageSet hy) eval heval sel
      (BOBBValidState.init P)
  have hinv_out : BOBBCompletenessInvariant P out := hinv_imp (bobbCompletenessInvariant_init P)
  have hwf_out : IsWellFormedIncumbent P out.state.incumbent := out.wellFormed
  have heff_sub :
      P.efficientSet ⊆ (out.state.incumbent.allSolutions : Set (Fin n → ℝ)) := by
    intro xStar hxStar
    rcases hinv_out xStar hxStar with hin | ⟨η, hη, _⟩
    · exact hin
    · dsimp only [out, bobbRun] at hη
      rw [hempty_open] at hη
      cases hη
  apply Set.Subset.antisymm _ heff_sub
  intro x hx_all
  obtain ⟨y, hy_pts, hx_dict⟩ :=
    IncumbentState.mem_allSolutions_iff.mp (Finset.mem_coe.mp hx_all)
  obtain ⟨hx_feas, hx_obj⟩ := (hwf_out.2.1 y hy_pts).2 x hx_dict
  by_contra hnot_eff
  obtain ⟨xStar, hxStar_eff, hle⟩ := P.exists_efficient_le hx_feas
  have hlt : P.obj xStar < y := by
    rw [← hx_obj]
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hx_eff : x ∈ P.efficientSet := by
      rw [P.mem_efficientSet_iff_mem_nondominatedSet hx_feas, ← heq]
      exact (P.mem_efficientSet_iff_mem_nondominatedSet hxStar_eff.1).mp hxStar_eff
    exact hnot_eff hx_eff
  have hxStar_all : xStar ∈ out.state.incumbent.allSolutions := heff_sub hxStar_eff
  obtain ⟨yStar, hyStar_pts, hxStar_dict⟩ := IncumbentState.mem_allSolutions_iff.mp hxStar_all
  have hyStar_eq : yStar = P.obj xStar :=
    ((hwf_out.2.1 yStar hyStar_pts).2 xStar hxStar_dict).2.symm
  rw [← hyStar_eq] at hlt
  exact hwf_out.1.2 yStar hyStar_pts y hy_pts hlt

/-- **Algorithm 4 Exactness (`\label{algo:B&B}`, Criteria-Space Exactness)**: at the end of
`BOBLB&B` (and generic `BOBLB&C`), the global upper bound set $\mathcal{U}$ equals the exact
non-dominated set $\mathcal{Y}_N$ (`P.nondominatedSet`). -/
theorem bobbRun_complete_nondominatedSet {m n : ℕ} (P : BOBLP m n)
    (eval : SubNode n → NodeEvalResult n) (heval : IsSoundNodeEvaluator P eval)
    (sel : NodeSelector n) :
    ((bobbRun P eval heval sel).state.incumbent.points : Set (Fin 2 → ℝ)) =
      P.nondominatedSet := by
  let out := bobbRun P eval heval sel
  have hwf_out : IsWellFormedIncumbent P out.state.incumbent := out.wellFormed
  have hall_eq := bobbRun_complete_efficientSet P eval heval sel
  rw [← P.image_efficientSet_eq_nondominatedSet, ← hall_eq]
  ext y
  constructor
  · intro hy_pts
    obtain ⟨x, hx_dict⟩ := (hwf_out.2.1 y hy_pts).1
    have hx_obj := ((hwf_out.2.1 y hy_pts).2 x hx_dict).2
    refine ⟨x, ?_, hx_obj⟩
    exact Finset.mem_coe.mpr (IncumbentState.mem_allSolutions_iff.mpr ⟨y, hy_pts, hx_dict⟩)
  · rintro ⟨x, hx_all, rfl⟩
    obtain ⟨z, hz_pts, hx_dict⟩ :=
      IncumbentState.mem_allSolutions_iff.mp (Finset.mem_coe.mp hx_all)
    have hz_eq := ((hwf_out.2.1 z hz_pts).2 x hx_dict).2
    rw [hz_eq]
    exact hz_pts

/-- Specialization of **Lemma 2.1 (`sections/BOBB.tex:L196`)** to pure `BOLP` Branch-and-Bound
(`bolpNodeEvaluator P`) under any active-node selection order (`DFS`, `BFS`, or arbitrary). -/
theorem bobb_bolp_exact {m n : ℕ} (P : BOBLP m n) (sel : NodeSelector n) :
    ((bobbRun P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P) sel
        ).state.incumbent.allSolutions : Set (Fin n → ℝ)) = P.efficientSet ∧
      ((bobbRun P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P) sel
        ).state.incumbent.points : Set (Fin 2 → ℝ)) = P.nondominatedSet :=
  ⟨bobbRun_complete_efficientSet P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P) sel,
    bobbRun_complete_nondominatedSet P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P) sel⟩

end Papers.arxiv_2410_08722
