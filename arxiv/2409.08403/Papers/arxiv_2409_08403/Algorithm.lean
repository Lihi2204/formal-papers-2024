module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.DynamicEpigraph


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dynamic Constraint Retention and Successive Refinement Algorithm

Formalization of dynamic constraint retention, successive refinement state invariants, finite
termination, fixed-candidate `\varepsilon`-optimality, and intended-domain witnesses from Hugh
Medal and Samuel Affar, *A Successive Refinement for Solving Stochastic Programs with
Decision-Dependent Random Capacities* (`arXiv:2409.08403`), proved under standard Lean axioms:

1. **Dynamic constraint retention (`refineLeaf_recourse_constraint_retention`)**: convexity of
   `RecourseLP.recourseVal` ensures that splitting leaf `l` preserves all historical leaf
   epigraph constraints while tightening the optimal epigraph lower bound.
2. **Successive refinement state, finite termination & `\varepsilon`-optimality (`SraTreeState`,
   `sraStep`, `exists_iterate_sraStep_eps_optimal`)**: leaf-count increment `+ K`, global upper
   bound `(K + 1) ^ n` via `isScenarioPartition_leafCell`, finite refinement budget bound
   `(K + 1) ^ n - 1`, fixed-candidate iterate halting within `remainingLeafBudget`, and
   `\varepsilon`-optimality certificate.
3. **Intended-domain witnesses (`exists_sra_refinement_witness`,
   `exists_expectedChildGap_argmin_discrepancy_witness`)**: concrete `n = 2, K = 1` recourse LP
   witnesses verifying exact `sraStep` gap reduction and halting, and demonstrating the
   Section 5.2 child-gap weighting discrepancy.

## Main declarations

- `refineLeaf_recourse_constraint_retention`, `refineLeaf_epiMasterLowerBound_mono`.
- `SraTreeState`, `SraTreeState.root`, `SraTreeState.tree_root`, `SraTreeState.full`,
  `SraTreeState.tree_full`, `SraTreeState.refineAt`, `SraTreeState.tree_refineAt`,
  `SraTreeState.root_refines`, `SraTreeState.refines_refineAt`, `refineLeaf_ne_self`,
  `SraTreeState.refineAt_ne_self`, `card_supportLeaf_refineLeaf`,
  `SraTreeState.card_leaf_refineAt`, `card_supportLeaf_le_full`,
  `SraTreeState.remainingLeafBudget`, `SraTreeState.remainingLeafBudget_def`,
  `SraTreeState.remainingLeafBudget_root`, `SraTreeState.remainingLeafBudget_full`,
  `remainingLeafBudget_refineAt_add`, `remainingLeafBudget_refineAt_lt`,
  `refinement_chain_length_le_budget`, `sraStep`, `sraStep_def`, `sraStep_eq_self_iff`,
  `sraStep_refines`, `sraStep_remainingLeafBudget_lt`, `eps_optimality_of_maxLeafGap_le`,
  `recourseExpectation_sub_treeLowerBound_le`, `sraStep_halt_eps_optimal`,
  `exists_iterate_sraStep_halt`, `exists_iterate_sraStep_halt_root`,
  `exists_iterate_sraStep_eps_optimal`.
- `exists_sra_refinement_witness`, `exists_expectedChildGap_argmin_discrepancy_witness`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 5.3 (lines 428–431): dynamic constraint retention.
- Section 5.4 (Algorithm 1, lines 432–467): successive refinement
  algorithm (`sraStep`), finite termination, and `\varepsilon`-optimality.

## Formalization Notes

In `ArXiV.tex` (Section 5.2 and Algorithm 1, lines 424 and 453),
the component selection objective writes `\sum_{\kappa=0}^K (\sum_{\ell=0}^L f_i(\kappa;\ell)
x_{i\ell}) D^{\Lambda(\lambda,i,\kappa)}(\mathbf{x})`, double-counting the transition
probability factor already present inside `D^{\Lambda(\lambda,i,\kappa)}(\mathbf{x})`. This can
select a component yielding a strictly larger post-refinement bound gap than `refinedChildGapSum`
(`exists_expectedChildGap_argmin_discrepancy_witness`; see also
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_08403

/-! ### 1. Dynamic constraint retention -/

section DynamicConstraintRetention

private lemma isTreeEpigraphFeasible_mono_leaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : Optimization.SupportPartitionTree n K} {g₁ g₂ : Optimization.SupportLeaf T → ℝ}
      {θ : Optimization.SupportNode T → ℝ},
      (∀ l, g₁ l ≤ g₂ l) → Optimization.IsTreeEpigraphFeasible p T g₂ θ →
      Optimization.IsTreeEpigraphFeasible p T g₁ θ
  | .leaf, _, _, θ, hg, hFeas => by
    rw [Optimization.isTreeEpigraphFeasible_leaf_iff] at hFeas ⊢; exact (hg .here).trans hFeas
  | .branch _ c, g₁, g₂, θ, hg, hFeas => by
    rw [Optimization.isTreeEpigraphFeasible_branch_iff] at hFeas ⊢
    exact ⟨hFeas.1,
      fun κ ↦ isTreeEpigraphFeasible_mono_leaf p (fun l ↦ hg (.child κ l)) (hFeas.2 κ)⟩

/-- **Dynamic constraint retention under leaf splitting**: splitting leaf `l` of `T` on an unfixed
coordinate `i ∉ l.fixedCoords` into `T' = T.refineLeaf l i` preserves all retained leaf recourse
constraints `P.recourseVal (leafCondExp ... T l) ≤ θ' (liftRefineNode l i l.toNode)` for every
epigraph-feasible solution `(θ', y')` on `T'`, and yields a canonical epigraph solution attaining
`treeLowerBound f P.recourseVal T' x ≥ treeLowerBound f P.recourseVal T x`. -/
theorem refineLeaf_recourse_constraint_retention {m n n₂ K L : ℕ}
    (P : RecourseLP m n n₂) {X : Set (Fin n → Fin (L + 1) → ℝ)}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {T : Optimization.SupportPartitionTree n K} (l : Optimization.SupportLeaf T)
    {i : Fin n} (hi : i ∉ l.fixedCoords) {x : Fin n → Fin (L + 1) → ℝ} (hxX : x ∈ X)
    (hm : ∀ j, Optimization.IsProbWeights (discreteMarginalProb f x j))
    (hT : T.IsPathDistinct)
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    let T' := T.refineLeaf l i
    let p := discreteMarginalProb f x
    (∀ (θ' : Optimization.SupportNode T' → ℝ) (y' : Optimization.SupportLeaf T' → Fin n₂ → ℝ),
      IsEpiRecourseFeasible X f P T' x θ' y' →
        P.recourseVal (Optimization.leafCondExp p T l) ≤
          θ' (Optimization.liftRefineNode l i l.toNode)) ∧
    (∃ (θStar : Optimization.SupportNode T' → ℝ)
        (yStar : Optimization.SupportLeaf T' → Fin n₂ → ℝ),
      IsEpiRecourseFeasible X f P T' x θStar yStar ∧
      P.recourseVal (Optimization.leafCondExp p T l) ≤
        θStar (Optimization.liftRefineNode l i l.toNode) ∧
      θStar (.rootNode T') = treeLowerBound f P.recourseVal T' x ∧
      treeLowerBound f P.recourseVal T x ≤ θStar (.rootNode T')) := by
  classical
  intro T' p
  let g : Optimization.SupportLeaf T → ℝ := fun a ↦ P.recourseVal (Optimization.leafCondExp p T a)
  let g' : Optimization.SupportLeaf T' → ℝ :=
    fun a ↦ P.recourseVal (Optimization.leafCondExp p T' a)
  have hConv := P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox n K) hP hD
  have hSplit : g l ≤ ∑ κ : Fin (K + 1), p i κ * g' (Optimization.refinedChildLeaf l i κ) :=
    Optimization.le_sum_mul_refinedChildLeaf_of_convexOn hm l hi hConv
  have hEp := Optimization.refineLeaf_epigraph_equiv (fun j κ ↦ (hm j).nonneg κ) l hSplit
  have hRetain : ∀ (θ' : Optimization.SupportNode T' → ℝ)
      (y' : Optimization.SupportLeaf T' → Fin n₂ → ℝ), IsEpiRecourseFeasible X f P T' x θ' y' →
      P.recourseVal (Optimization.leafCondExp p T l) ≤
        θ' (Optimization.liftRefineNode l i l.toNode) := by
    intro θ' y' hFeas
    exact hEp.1 θ' (isTreeEpigraphFeasible_mono_leaf p (fun l' ↦
      P.recourseVal_le (P.bddBelow_of_dualFeasible hD _) (hFeas.leafFeasible l'))
      hFeas.treeEpigraph)
  have hLeafP : ∀ l' : Optimization.SupportLeaf T',
      ∃ y₀, P.IsFeasible (Optimization.leafCondExp p T' l') y₀ :=
    fun l' ↦ hP _ (Optimization.leafCondExp_mem_box hm l')
  let yStar : Optimization.SupportLeaf T' → Fin n₂ → ℝ :=
    fun l' ↦ (P.exists_primalOptimal_and_dualOptimal_recourse (hLeafP l') hD).choose
  have hyStar : ∀ l' : Optimization.SupportLeaf T',
      P.IsPrimalOptimal (Optimization.leafCondExp p T' l') (yStar l') := fun l' ↦
    (P.exists_primalOptimal_and_dualOptimal_recourse
      (hLeafP l') hD).choose_spec.choose_spec.choose_spec.1
  let θStar := Optimization.canonicalTreeEpigraph p T' (fun l' ↦ P.q ⬝ᵥ yStar l')
  have hStarFeas : IsEpiRecourseFeasible X f P T' x θStar yStar :=
    ⟨hxX, Optimization.isTreeEpigraphFeasible_canonicalTreeEpigraph p T' _,
      fun l' ↦ (hyStar l').isFeasible⟩
  have hRootEq : θStar (.rootNode T') = treeLowerBound f P.recourseVal T' x := by
    dsimp only [θStar]; rw [Optimization.canonicalTreeEpigraph_root_eq, treeLowerBound_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ by rw [(hyStar l').dotProduct_eq_recourseVal]
  have hMono : treeLowerBound f P.recourseVal T x ≤ treeLowerBound f P.recourseVal T' x :=
    treeLowerBound_mono_refine_of_probWeights hm
      (Optimization.SupportPartitionTree.isPathDistinct_refineLeaf hT l hi)
      (T.refines_refineLeaf l i) hConv
  exact ⟨hRetain, θStar, yStar, hStarFeas, hRetain θStar yStar hStarFeas, hRootEq, hRootEq ▸ hMono⟩

/-- Single-leaf refinement monotonically tightens `epiMasterLowerBound`. -/
theorem refineLeaf_epiMasterLowerBound_mono {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    {T : Optimization.SupportPartitionTree n K} (hT : T.IsPathDistinct)
    (l : Optimization.SupportLeaf T) {i : Fin n} (hi : i ∉ l.fixedCoords)
    (hNe : X.Nonempty) (hX : ∀ x ∈ X, IsOneHotBinary x)
    (hf : ∀ j l₀, Optimization.IsProbWeights (fun κ ↦ f j κ l₀))
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    epiMasterLowerBound X cost f P T ≤ epiMasterLowerBound X cost f P (T.refineLeaf l i) :=
  epiMasterLowerBound_mono_refine cost f P hNe hX hf
    (Optimization.SupportPartitionTree.isPathDistinct_refineLeaf hT l hi)
    (T.refines_refineLeaf l i) hP hD

end DynamicConstraintRetention

/-! ### 2. Successive refinement algorithm state, finite termination, and ε-optimality -/

section SraTermination

/-- Partition-tree state in the successive refinement algorithm carrying a
`SupportPartitionTree n K` together with its path-distinctness invariant. -/
@[ext] structure SraTreeState (n K : ℕ) where
  /-- Current coordinate-splitting partition tree. -/
  tree : Optimization.SupportPartitionTree n K
  /-- Path distinctness along every root-to-leaf path. -/
  pathDistinct : tree.IsPathDistinct

/-- Initial root state `Optimization.rootTree n K` of the successive refinement algorithm. -/
@[expose] def SraTreeState.root (n K : ℕ) : SraTreeState n K where
  tree := Optimization.rootTree n K
  pathDistinct := by
    rw [Optimization.rootTree_eq]
    exact Optimization.SupportPartitionTree.isPathDistinct_leaf n K

lemma SraTreeState.tree_root (n K : ℕ) :
    (SraTreeState.root n K).tree = Optimization.rootTree n K := rfl

/-- Full-partition state `Optimization.fullTree n K`. -/
@[expose] def SraTreeState.full (n K : ℕ) : SraTreeState n K where
  tree := Optimization.fullTree n K
  pathDistinct := Optimization.isPathDistinct_fullTree n K

@[simp, grind =] lemma SraTreeState.tree_full (n K : ℕ) :
    (SraTreeState.full n K).tree = Optimization.fullTree n K := rfl

/-- Single-leaf refinement step splitting leaf `l` on an unfixed coordinate `i ∉ l.fixedCoords`.
-/
@[expose] def SraTreeState.refineAt {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    SraTreeState n K where
  tree := st.tree.refineLeaf l i
  pathDistinct := Optimization.SupportPartitionTree.isPathDistinct_refineLeaf st.pathDistinct l hi

@[simp, grind =] lemma SraTreeState.tree_refineAt {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    (st.refineAt l i hi).tree = st.tree.refineLeaf l i := rfl

/-- The initial root tree refines into any state's partition tree. -/
theorem SraTreeState.root_refines {n K : ℕ} (st : SraTreeState n K) :
    (SraTreeState.root n K).tree.Refines st.tree := by
  rw [SraTreeState.tree_root, Optimization.rootTree_eq]; exact .leaf st.tree

/-- Every `refineAt` step produces a super tree of the previous tree. -/
theorem SraTreeState.refines_refineAt {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    st.tree.Refines (st.refineAt l i hi).tree :=
  st.tree.refines_refineLeaf l i

/-- Splitting any leaf `l` strictly changes the partition tree. -/
theorem refineLeaf_ne_self {n K : ℕ} (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) : T.refineLeaf l i ≠ T := by
  induction T with
  | leaf =>
    cases l
    rw [Optimization.SupportPartitionTree.refineLeaf_leaf]
    intro h
    cases h
  | branch j c ih =>
    cases l with
    | child κ l' =>
      rw [Optimization.SupportPartitionTree.refineLeaf_branch]
      intro h
      injection h with _ hc
      exact ih κ l' (by simpa using congrFun hc κ)

/-- Every `SraTreeState.refineAt` step strictly changes the algorithm state. -/
theorem SraTreeState.refineAt_ne_self {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    st.refineAt l i hi ≠ st :=
  fun h ↦ refineLeaf_ne_self st.tree l i (congrArg SraTreeState.tree h)

/-- Splitting a single leaf adds exactly `K` leaves:
`Fintype.card (SupportLeaf (T.refineLeaf l i)) = Fintype.card (SupportLeaf T) + K`. -/
theorem card_supportLeaf_refineLeaf {n K : ℕ} (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) :
    Fintype.card (Optimization.SupportLeaf (T.refineLeaf l i)) =
      Fintype.card (Optimization.SupportLeaf T) + K := by
  classical
  have hSum := Optimization.sum_supportLeaf_refineLeaf (M := ℕ) l i (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hSum
  have hPos : 0 < Fintype.card (Optimization.SupportLeaf T) := Fintype.card_pos
  have hSub : Fintype.card {x : Optimization.SupportLeaf T // x ≠ l} + 1 =
      Fintype.card (Optimization.SupportLeaf T) := by
    have h1 := Fintype.card_subtype_compl (fun x : Optimization.SupportLeaf T ↦ x = l)
    change Fintype.card {x : Optimization.SupportLeaf T // x ≠ l} = _ at h1
    have h2 : Fintype.card {x : Optimization.SupportLeaf T // x = l} = 1 := by
      simp [Fintype.card_unique]
    omega
  have hCardFin : Fintype.card (Fin (K + 1)) = K + 1 := Fintype.card_fin (K + 1)
  omega

/-- Leaf-count increment under `SraTreeState.refineAt`. -/
theorem SraTreeState.card_leaf_refineAt {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    Fintype.card (Optimization.SupportLeaf (st.refineAt l i hi).tree) =
      Fintype.card (Optimization.SupportLeaf st.tree) + K :=
  card_supportLeaf_refineLeaf st.tree l i

/-- Any path-distinct partition tree has at most `(K + 1) ^ n` leaves. -/
theorem card_supportLeaf_le_full {n K : ℕ} {T : Optimization.SupportPartitionTree n K}
    (hT : T.IsPathDistinct) : Fintype.card (Optimization.SupportLeaf T) ≤ (K + 1) ^ n := by
  simpa [Fintype.card_fun, Fintype.card_fin] using
    (Optimization.isScenarioPartition_leafCell hT).card_le

/-- Remaining leaf-slot budget `(K + 1) ^ n - Fintype.card (SupportLeaf st.tree)` for
termination of single-leaf refinements. -/
@[expose] def SraTreeState.remainingLeafBudget {n K : ℕ} (st : SraTreeState n K) : ℕ :=
  (K + 1) ^ n - Fintype.card (Optimization.SupportLeaf st.tree)

lemma SraTreeState.remainingLeafBudget_def {n K : ℕ} (st : SraTreeState n K) :
    st.remainingLeafBudget = (K + 1) ^ n - Fintype.card (Optimization.SupportLeaf st.tree) := rfl

/-- Initial remaining leaf budget at `SraTreeState.root n K` is `(K + 1) ^ n - 1`. -/
theorem SraTreeState.remainingLeafBudget_root (n K : ℕ) :
    (SraTreeState.root n K).remainingLeafBudget = (K + 1) ^ n - 1 := by
  rw [SraTreeState.remainingLeafBudget_def, SraTreeState.tree_root, Optimization.rootTree_eq]
  rw [show Fintype.card
      (Optimization.SupportLeaf (.leaf : Optimization.SupportPartitionTree n K)) = 1
    from by rw [Fintype.card_eq_sum_ones, Optimization.sum_supportLeaf_leaf]]

/-- Full-partition state `SraTreeState.full n K` has zero remaining leaf budget. -/
theorem SraTreeState.remainingLeafBudget_full (n K : ℕ) :
    (SraTreeState.full n K).remainingLeafBudget = 0 := by
  rw [SraTreeState.remainingLeafBudget_def, SraTreeState.tree_full,
    Fintype.card_congr (Optimization.fullTreeLeafEquiv n K), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_self]

/-- Each `refineAt` step consumes `K` leaf slots from `remainingLeafBudget`. -/
theorem remainingLeafBudget_refineAt_add {n K : ℕ} (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    (st.refineAt l i hi).remainingLeafBudget + K = st.remainingLeafBudget := by
  have hLe := card_supportLeaf_le_full (st.refineAt l i hi).pathDistinct
  have hInc := st.card_leaf_refineAt l i hi
  simp only [SraTreeState.remainingLeafBudget_def]; omega

/-- When `1 ≤ K`, every single-leaf refinement strictly decreases `remainingLeafBudget`. -/
theorem remainingLeafBudget_refineAt_lt {n K : ℕ} (hK : 1 ≤ K) (st : SraTreeState n K)
    (l : Optimization.SupportLeaf st.tree) (i : Fin n) (hi : i ∉ l.fixedCoords) :
    (st.refineAt l i hi).remainingLeafBudget < st.remainingLeafBudget := by
  have hAdd := remainingLeafBudget_refineAt_add st l i hi; omega

/-- Finite refinement-step cap: starting from any state `seq 0` and performing a chain of `r`
single-leaf refinements when `1 ≤ K`, the step count `r` is bounded by
`(seq 0).remainingLeafBudget` (at most `(K + 1) ^ n - 1` from `SraTreeState.root n K`). -/
theorem refinement_chain_length_le_budget {n K : ℕ} (hK : 1 ≤ K) :
    ∀ (r : ℕ) (seq : Fin (r + 1) → SraTreeState n K),
      (∀ k : Fin r, ∃ (l : Optimization.SupportLeaf (seq k.castSucc).tree)
        (i : Fin n) (hi : i ∉ l.fixedCoords),
        seq k.succ = (seq k.castSucc).refineAt l i hi) →
      r ≤ (seq 0).remainingLeafBudget
  | 0, _, _ => Nat.zero_le _
  | r + 1, seq, hStep => by
    obtain ⟨l, i, hi, h1⟩ := hStep 0
    have ih := refinement_chain_length_le_budget hK r (fun k ↦ seq k.succ) (fun k ↦ hStep k.succ)
    rw [Fin.succ_zero_eq_one] at ih
    have hDec : (seq 1).remainingLeafBudget < (seq 0).remainingLeafBudget := by
      have h1' : seq 1 = (seq 0).refineAt l i hi := h1
      rw [h1']; exact remainingLeafBudget_refineAt_lt hK (seq 0) l i hi
    omega

/-- One iteration step of the successive refinement algorithm at fixed candidate `x` and
tolerance `ε`: returns the next `SraTreeState` (refining the max-gap leaf on
`selectMinExpectedGapCoord` when the max leaf gap exceeds `ε` and an unfixed coordinate exists,
and otherwise leaving `st` unchanged). -/
@[expose] noncomputable def sraStep {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ)
    (st : SraTreeState n K) : SraTreeState n K :=
  let lStar := selectMaxGapLeaf f Θ Θtilde st.tree x
  if h : ε < leafGap f Θ Θtilde st.tree x lStar ∧ ∃ i : Fin n, i ∉ lStar.fixedCoords then
    let iStar := selectMinExpectedGapCoord f Θ Θtilde st.tree lStar x h.2
    st.refineAt lStar iStar.1 iStar.2
  else st

lemma sraStep_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ)
    (st : SraTreeState n K) :
    sraStep f Θ Θtilde x ε st =
      let lStar := selectMaxGapLeaf f Θ Θtilde st.tree x
      if h : ε < leafGap f Θ Θtilde st.tree x lStar ∧
          ∃ i : Fin n, i ∉ lStar.fixedCoords then
        let iStar := selectMinExpectedGapCoord f Θ Θtilde st.tree lStar x h.2
        st.refineAt lStar iStar.1 iStar.2
      else st := rfl

/-- `sraStep` leaves `st` unchanged if and only if the refinement condition fails at the max-gap
leaf. -/
theorem sraStep_eq_self_iff {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ)
    (st : SraTreeState n K) :
    sraStep f Θ Θtilde x ε st = st ↔
      ¬ (ε < leafGap f Θ Θtilde st.tree x (selectMaxGapLeaf f Θ Θtilde st.tree x) ∧
        ∃ i : Fin n, i ∉ (selectMaxGapLeaf f Θ Θtilde st.tree x).fixedCoords) := by
  rw [sraStep_def]
  dsimp only
  split_ifs with h
  · exact ⟨fun hEq ↦ absurd hEq (SraTreeState.refineAt_ne_self _ _ _ _),
      fun hNot ↦ absurd h hNot⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- One `sraStep` produces a partition tree refining `st.tree`. -/
theorem sraStep_refines {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ)
    (st : SraTreeState n K) :
    st.tree.Refines (sraStep f Θ Θtilde x ε st).tree := by
  rw [sraStep_def]
  dsimp only
  split_ifs
  · exact st.refines_refineAt _ _ _
  · exact Optimization.SupportPartitionTree.Refines.refl st.tree

/-- When `1 ≤ K`, every non-halting `sraStep` strictly decreases `remainingLeafBudget`. -/
theorem sraStep_remainingLeafBudget_lt {n K L : ℕ} (hK : 1 ≤ K)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ} {ε : ℝ} {st : SraTreeState n K}
    (hStep : sraStep f Θ Θtilde x ε st ≠ st) :
    (sraStep f Θ Θtilde x ε st).remainingLeafBudget < st.remainingLeafBudget := by
  rw [sraStep_def]
  dsimp only
  split_ifs with h
  · exact remainingLeafBudget_refineAt_lt hK st _ _ _
  · exact absurd ((sraStep_eq_self_iff f Θ Θtilde x ε st).mpr h) hStep

/-- `ε`-optimality certificate between the tree upper and lower bounds whenever every leaf gap
is at most `ε`. -/
theorem eps_optimality_of_maxLeafGap_le {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) {ε : ℝ}
    (hEps : ∀ l : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l ≤ ε) :
    treeUpperBound f Θtilde T x - treeLowerBound f Θ T x ≤
      (Fintype.card (Optimization.SupportLeaf T) : ℝ) * ε := by
  rw [← sum_leafGap_eq_sub]
  calc ∑ l : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l
      ≤ ∑ _l : Optimization.SupportLeaf T, ε := Finset.sum_le_sum fun l _ ↦ hEps l
    _ = (Fintype.card (Optimization.SupportLeaf T) : ℝ) * ε := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- `ε`-optimality certificate between the true expected recourse `recourseExpectation f Θ x`
and the partition-tree lower bound `treeLowerBound f Θ T x`. -/
theorem recourseExpectation_sub_treeLowerBound_le {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ} {ε : ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hT : T.IsPathDistinct) (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde)
    (hDom : ∀ ξ : Fin n → Fin (K + 1), Θ (fun i ↦ (ξ i : ℝ)) ≤ Θtilde (fun i ↦ (ξ i : ℝ)))
    (hEps : ∀ l : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l ≤ ε) :
    recourseExpectation f Θ x - treeLowerBound f Θ T x ≤
      (Fintype.card (Optimization.SupportLeaf T) : ℝ) * ε := by
  have hUb := expectation_le_treeUpperBound hf hx hT hΘtilde hDom
  have hGap := eps_optimality_of_maxLeafGap_le f Θ Θtilde T x hEps; linarith

/-- Whenever `sraStep` stops without refining on a problem where `Θtilde` agrees with `Θ` on grid
points and `0 ≤ ε`, every leaf satisfies `leafGap ≤ ε` and the `ε`-optimality bound holds. -/
theorem sraStep_halt_eps_optimal {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hGrid : ∀ ξ : Fin n → Fin (K + 1), Θtilde (fun i ↦ (ξ i : ℝ)) = Θ (fun i ↦ (ξ i : ℝ)))
    (st : SraTreeState n K) (hHalt : sraStep f Θ Θtilde x ε st = st) :
    (∀ l : Optimization.SupportLeaf st.tree, leafGap f Θ Θtilde st.tree x l ≤ ε) ∧
      treeUpperBound f Θtilde st.tree x - treeLowerBound f Θ st.tree x ≤
        (Fintype.card (Optimization.SupportLeaf st.tree) : ℝ) * ε := by
  have hCond := (sraStep_eq_self_iff f Θ Θtilde x ε st).mp hHalt
  let lStar := selectMaxGapLeaf f Θ Θtilde st.tree x
  have hMaxLe : leafGap f Θ Θtilde st.tree x lStar ≤ ε := by
    by_contra hGt; push Not at hGt
    exact hCond ⟨hGt, exists_unfixed_of_leafGap_pos (lt_of_le_of_lt hε hGt) hGrid⟩
  have hAll : ∀ l : Optimization.SupportLeaf st.tree, leafGap f Θ Θtilde st.tree x l ≤ ε :=
    fun l ↦ (selectMaxGapLeaf_spec f Θ Θtilde st.tree x l).trans hMaxLe
  exact ⟨hAll, eps_optimality_of_maxLeafGap_le f Θ Θtilde st.tree x hAll⟩

/-- Starting from any partition-tree state `st₀` when `1 ≤ K`, iterating `sraStep` at fixed `x`
reaches a halting state within `st₀.remainingLeafBudget` steps. -/
theorem exists_iterate_sraStep_halt {n K L : ℕ} (hK : 1 ≤ K)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ) (st₀ : SraTreeState n K) :
    ∃ k ≤ st₀.remainingLeafBudget,
      sraStep f Θ Θtilde x ε ((sraStep f Θ Θtilde x ε)^[k] st₀) =
        (sraStep f Θ Θtilde x ε)^[k] st₀ := by
  by_contra hNo
  push Not at hNo
  let step := sraStep f Θ Θtilde x ε
  let r : ℕ := st₀.remainingLeafBudget + 1
  let seq : Fin (r + 1) → SraTreeState n K := fun k ↦ step^[k.val] st₀
  have hChain : ∀ k : Fin r, ∃ (l : Optimization.SupportLeaf (seq k.castSucc).tree)
      (i : Fin n) (hi : i ∉ l.fixedCoords), seq k.succ = (seq k.castSucc).refineAt l i hi := by
    intro k
    dsimp only [seq]
    rw [Fin.val_succ, Function.iterate_succ_apply', Fin.val_castSucc]
    have hNe : step (step^[k.val] st₀) ≠ step^[k.val] st₀ :=
      hNo k.val (Nat.lt_succ_iff.mp k.isLt)
    have hCond : ε < leafGap f Θ Θtilde (step^[k.val] st₀).tree x
          (selectMaxGapLeaf f Θ Θtilde (step^[k.val] st₀).tree x) ∧
        ∃ i : Fin n,
          i ∉ (selectMaxGapLeaf f Θ Θtilde (step^[k.val] st₀).tree x).fixedCoords :=
      by_contra fun hNot ↦ hNe ((sraStep_eq_self_iff f Θ Θtilde x ε _).mpr hNot)
    let lStar := selectMaxGapLeaf f Θ Θtilde (step^[k.val] st₀).tree x
    let iStar := selectMinExpectedGapCoord f Θ Θtilde (step^[k.val] st₀).tree lStar x hCond.2
    refine ⟨lStar, iStar.1, iStar.2, ?_⟩
    dsimp only [step]
    rw [sraStep_def]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hCond h
  have hLen := refinement_chain_length_le_budget hK r seq hChain
  change r ≤ (step^[0] st₀).remainingLeafBudget at hLen
  rw [Function.iterate_zero_apply] at hLen
  omega

/-- Starting from `SraTreeState.root n K` when `1 ≤ K`, iterating `sraStep` at fixed `x` halts
within `(K + 1) ^ n - 1` steps. -/
theorem exists_iterate_sraStep_halt_root {n K L : ℕ} (hK : 1 ≤ K)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (ε : ℝ) :
    ∃ k ≤ (K + 1) ^ n - 1,
      sraStep f Θ Θtilde x ε ((sraStep f Θ Θtilde x ε)^[k] (SraTreeState.root n K)) =
        (sraStep f Θ Θtilde x ε)^[k] (SraTreeState.root n K) := by
  simpa [SraTreeState.remainingLeafBudget_root] using
    exists_iterate_sraStep_halt hK f Θ Θtilde x ε (SraTreeState.root n K)

/-- Starting from any partition-tree state `st₀` when `1 ≤ K`, if `0 ≤ ε` and `Θtilde` agrees
with `Θ` on grid points, iterating `sraStep` at fixed `x` terminates within
`st₀.remainingLeafBudget` steps at a refinement `st` satisfying the `ε`-optimality bound. -/
theorem exists_iterate_sraStep_eps_optimal {n K L : ℕ} (hK : 1 ≤ K)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hGrid : ∀ ξ : Fin n → Fin (K + 1), Θtilde (fun i ↦ (ξ i : ℝ)) = Θ (fun i ↦ (ξ i : ℝ)))
    (st₀ : SraTreeState n K) :
    ∃ k ≤ st₀.remainingLeafBudget,
      let st := (sraStep f Θ Θtilde x ε)^[k] st₀
      sraStep f Θ Θtilde x ε st = st ∧ st₀.tree.Refines st.tree ∧
        (∀ l : Optimization.SupportLeaf st.tree, leafGap f Θ Θtilde st.tree x l ≤ ε) ∧
        treeUpperBound f Θtilde st.tree x - treeLowerBound f Θ st.tree x ≤
          (Fintype.card (Optimization.SupportLeaf st.tree) : ℝ) * ε := by
  obtain ⟨k, hk, hHalt⟩ := exists_iterate_sraStep_halt hK f Θ Θtilde x ε st₀
  have hRef : ∀ j : ℕ, st₀.tree.Refines ((sraStep f Θ Θtilde x ε)^[j] st₀).tree := by
    intro j
    induction j with
    | zero => exact Optimization.SupportPartitionTree.Refines.refl st₀.tree
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (sraStep_refines f Θ Θtilde x ε _)
  obtain ⟨hAll, hGap⟩ := sraStep_halt_eps_optimal hε hGrid _ hHalt
  exact ⟨k, hk, hHalt, hRef k, hAll, hGap⟩

end SraTermination

/-! ### 3. Non-degenerate witnesses -/

section Witnesses

private noncomputable def sraWitnessLP (b₀ : ℝ) : RecourseLP 1 2 3 where
  hn := by decide
  q := ![0, 1, 3]
  W := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ b₀
  u := fun _ ↦ 1

private lemma sraWitnessLP_isFeasible_iff (b₀ : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (sraWitnessLP b₀).IsFeasible ξ y ↔
      y 0 + y 1 + y 2 = b₀ ∧ y 0 ≤ ξ 0 ∧ y 1 ≤ ξ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  rw [RecourseLP.isFeasible_iff]
  refine ⟨fun ⟨hW, hCap, hy0⟩ ↦ ⟨?_, by simpa [sraWitnessLP] using hCap 0,
      by simpa [sraWitnessLP] using hCap 1, hy0 0, hy0 1, hy0 2⟩,
      fun ⟨hsum, h0, h1, hy0, hy1, hy2⟩ ↦ ⟨funext fun r ↦ ?_,
        fun i ↦ by fin_cases i <;> simpa [sraWitnessLP], fun j ↦ by fin_cases j <;> assumption⟩⟩
  · simpa [sraWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using
      congrFun hW 0
  · fin_cases r; simp [sraWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith

private lemma sraWitnessLP_isPenalizedFeasible_iff (b₀ : ℝ) (y : Fin 3 → ℝ) :
    (sraWitnessLP b₀).IsPenalizedFeasible y ↔
      y 0 + y 1 + y 2 = b₀ ∧ y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  simpa [RecourseLP.isPenalizedFeasible_iff, RecourseLP.isFeasible_iff] using
    sraWitnessLP_isFeasible_iff b₀ (fun _ ↦ 1) y

private lemma sraWitnessLP_isDualFeasible (b₀ α₀ β₀ β₁ : ℝ)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (h0 : α₀ - β₀ ≤ 0) (h1 : α₀ - β₁ ≤ 1) (h2 : α₀ ≤ 3) :
    (sraWitnessLP b₀).IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] :=
  ⟨fun i ↦ by fin_cases i <;> assumption,
    fun j ↦ by fin_cases j <;> simp [sraWitnessLP, Matrix.mulVec, dotProduct] <;> linarith⟩

private lemma sraWitness54_rec_formula {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1)
    (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    (sraWitnessLP (5 / 4)).recourseVal ![ξ₀, ξ₁] =
      max (5 / 4 - ξ₀) (15 / 4 - 3 * ξ₀ - 2 * ξ₁) := by
  have hD32 := sraWitnessLP_isDualFeasible (5 / 4) 3 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hCmp : ξ₀ + ξ₁ ≤ 5 / 4
  · rw [max_eq_right (by linarith)]
    have hP : (sraWitnessLP (5 / 4)).IsFeasible ![ξ₀, ξ₁] ![ξ₀, ξ₁, 5 / 4 - ξ₀ - ξ₁] :=
      (sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr
        ⟨by simp, le_rfl, le_rfl, hξ0.1, hξ1.1, by simp; linarith⟩
    refine le_antisymm ?_ (le_csInf ⟨_, _, hP, rfl⟩ ?_)
    · have hq : (sraWitnessLP (5 / 4)).q ⬝ᵥ ![ξ₀, ξ₁, 5 / 4 - ξ₀ - ξ₁] =
          15 / 4 - 3 * ξ₀ - 2 * ξ₁ := by simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]; ring
      exact hq ▸ (sraWitnessLP (5 / 4)).recourseVal_le
        ((sraWitnessLP (5 / 4)).bddBelow_of_dualFeasible ⟨_, _, hD32⟩ _) hP
    · rintro _ ⟨y, hy, rfl⟩; obtain ⟨hs, h0, h1, _, _, _⟩ :=
        (sraWitnessLP_isFeasible_iff (5 / 4) _ _).mp hy
      simp [sraWitnessLP, dotProduct, Fin.sum_univ_three] at hs h0 h1 ⊢; linarith
  · rw [max_eq_left (by linarith)]
    have hP : (sraWitnessLP (5 / 4)).IsFeasible ![ξ₀, ξ₁] ![ξ₀, 5 / 4 - ξ₀, 0] :=
      (sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr
        ⟨by simp, le_rfl, by simp; linarith, hξ0.1, by simp; linarith, le_rfl⟩
    refine le_antisymm ?_ (le_csInf ⟨_, _, hP, rfl⟩ ?_)
    · have hq : (sraWitnessLP (5 / 4)).q ⬝ᵥ ![ξ₀, 5 / 4 - ξ₀, 0] = 5 / 4 - ξ₀ := by
        simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]
      exact hq ▸ (sraWitnessLP (5 / 4)).recourseVal_le
        ((sraWitnessLP (5 / 4)).bddBelow_of_dualFeasible ⟨_, _, hD32⟩ _) hP
    · rintro _ ⟨y, hy, rfl⟩; obtain ⟨hs, h0, _, _, _, hy2⟩ :=
        (sraWitnessLP_isFeasible_iff (5 / 4) _ _).mp hy
      simp [sraWitnessLP, dotProduct, Fin.sum_univ_three] at hs h0 ⊢; linarith

private lemma sraWitness54_pen_formula {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1)
    (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    (sraWitnessLP (5 / 4)).penalizedRecourseVal ![3, 2] ![ξ₀, ξ₁] =
      min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) := by
  have hD32 := sraWitnessLP_isDualFeasible (5 / 4) 3 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hξ : ![ξ₀, ξ₁] ∈ Optimization.supportBox 2 1 :=
    fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hDM : ∃ α β, (sraWitnessLP (5 / 4)).IsDualFeasible α β ∧
      ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i :=
    ⟨fun _ ↦ 3, ![3, 2], hD32, fun i ↦ by fin_cases i <;> norm_num⟩
  have hBdd := (sraWitnessLP (5 / 4)).penalizedRecourseVal_bddBelow_of_dualFeasible hξ hDM
  have hObjEq : ∀ w : Fin 3 → ℝ, (sraWitnessLP (5 / 4)).q ⬝ᵥ w + ∑ i : Fin 2,
        (![3, 2] : Fin 2 → ℝ) i * (1 - ![ξ₀, ξ₁] i) * w (Fin.castLE (sraWitnessLP (5 / 4)).hn i) =
      (3 - 3 * ξ₀) * w 0 + (3 - 2 * ξ₁) * w 1 + 3 * w 2 := fun w ↦ by
    have hc0 : Fin.castLE (sraWitnessLP (5 / 4)).hn 0 = (0 : Fin 3) := rfl
    have hc1 : Fin.castLE (sraWitnessLP (5 / 4)).hn 1 = (1 : Fin 3) := rfl
    simp only [sraWitnessLP, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hc0, hc1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]; ring
  rw [RecourseLP.penalizedRecourseVal_apply]
  let wStar : Fin 3 → ℝ := if 3 - 3 * ξ₀ ≤ 3 - 2 * ξ₁ then ![1, 1 / 4, 0] else ![1 / 4, 1, 0]
  have hwP : (sraWitnessLP (5 / 4)).IsPenalizedFeasible wStar := by
    dsimp only [wStar]; split_ifs <;>
      exact (sraWitnessLP_isPenalizedFeasible_iff (5 / 4) _).mpr (by norm_num)
  refine le_antisymm ?_ (le_csInf ⟨_, wStar, hwP, rfl⟩ ?_)
  · have hAtt : (3 - 3 * ξ₀) * wStar 0 + (3 - 2 * ξ₁) * wStar 1 + 3 * wStar 2 =
        min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) := by
      dsimp only [wStar]; split_ifs with hCmp
      · rw [min_eq_left (by linarith)]; simp; ring
      · rw [min_eq_right (by linarith)]; simp; ring
    rw [← hAtt, ← hObjEq wStar]; exact csInf_le hBdd ⟨wStar, hwP, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hObjEq w]
    obtain ⟨hs, h0, h1, hy0, hy1, hy2⟩ := (sraWitnessLP_isPenalizedFeasible_iff (5 / 4) w).mp hw
    by_cases hCmp : 3 - 3 * ξ₀ ≤ 3 - 2 * ξ₁
    · rw [min_eq_left (by linarith)]; nlinarith [hξ0.1, hξ0.2, hξ1.1, hξ1.2]
    · rw [min_eq_right (by linarith)]; nlinarith [hξ0.1, hξ0.2, hξ1.1, hξ1.2]

private lemma sraWitness54_gap_eval {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1)
    (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    (sraWitnessLP (5 / 4)).penalizedRecourseVal ![3, 2] ![ξ₀, ξ₁] -
        (sraWitnessLP (5 / 4)).recourseVal ![ξ₀, ξ₁] =
      min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) -
        max (5 / 4 - ξ₀) (15 / 4 - 3 * ξ₀ - 2 * ξ₁) := by
  rw [sraWitness54_pen_formula hξ0 hξ1, sraWitness54_rec_formula hξ0 hξ1]

private lemma sraWitness_split_gap_general (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (Θ Θtilde : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ) (i : Fin 2)
    (p₀ p₁ : Fin 2 → ℝ) (e₀ e₁ : ℝ)
    (hm : discreteMarginalProb f x = fun j κ ↦ if j = 0 then p₀ κ else p₁ κ)
    (hExp : Optimization.prodExpectation (discreteMarginalProb f x) = ![e₀, e₁]) :
    refinedChildGapSum f Θ Θtilde (.leaf : Optimization.SupportPartitionTree 2 1) .here i x =
      (if i = 0 then p₀ 0 else p₁ 0) *
          (Θtilde (Function.update ![e₀, e₁] i 0) - Θ (Function.update ![e₀, e₁] i 0)) +
        (if i = 0 then p₀ 1 else p₁ 1) *
          (Θtilde (Function.update ![e₀, e₁] i 1) - Θ (Function.update ![e₀, e₁] i 1)) ∧
    expectedChildGap f Θ Θtilde (.leaf : Optimization.SupportPartitionTree 2 1) .here i x =
      (if i = 0 then p₀ 0 else p₁ 0) ^ 2 *
          (Θtilde (Function.update ![e₀, e₁] i 0) - Θ (Function.update ![e₀, e₁] i 0)) +
        (if i = 0 then p₀ 1 else p₁ 1) ^ 2 *
          (Θtilde (Function.update ![e₀, e₁] i 1) - Θ (Function.update ![e₀, e₁] i 1)) := by
  have hGapK : ∀ κ : Fin 2,
      leafGap f Θ Θtilde ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here i) x
          (Optimization.refinedChildLeaf .here i κ) =
        (if i = 0 then p₀ κ else p₁ κ) *
          (Θtilde (Function.update ![e₀, e₁] i (κ : ℝ)) -
            Θ (Function.update ![e₀, e₁] i (κ : ℝ))) := fun κ ↦ by
    rw [leafGap_apply, Optimization.leafProb_refinedChildLeaf,
      Optimization.leafCondExp_refinedChildLeaf _ .here (by simp), Optimization.leafProb_leaf,
      one_mul, Optimization.leafCondExp_leaf, hExp, hm]
  refine ⟨?_, ?_⟩
  · rw [refinedChildGapSum_apply, Fin.sum_univ_two, hGapK 0, hGapK 1]; simp
  · rw [expectedChildGap_apply, Fin.sum_univ_two, hGapK 0, hGapK 1, hm]
    fin_cases i <;> simp <;> ring

private lemma sraWitness54_upd0 (a b κ : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 0 κ = ![κ, b] := by
  ext j; fin_cases j <;> simp [Function.update]

private lemma sraWitness54_upd1 (a b κ : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 1 κ = ![a, κ] := by
  ext j; fin_cases j <;> simp [Function.update]

private lemma sraWitness54_dualOptimal :
    ∀ ξ : Fin 2 → Fin 2,
      ∃ α β, (sraWitnessLP (5 / 4)).IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧
        ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i := by
  intro ξ
  have hD32 := sraWitnessLP_isDualFeasible (5 / 4) 3 3 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hD10 := sraWitnessLP_isDualFeasible (5 / 4) 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hSub : ∀ (ξR : Fin 2 → ℝ) (α₀ β₀ β₁ : ℝ) (y : Fin 3 → ℝ),
      (fun i ↦ (ξ i : ℝ)) = ξR → (sraWitnessLP (5 / 4)).IsFeasible ξR y →
      (sraWitnessLP (5 / 4)).IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] →
      (sraWitnessLP (5 / 4)).q ⬝ᵥ y =
        (sraWitnessLP (5 / 4)).dualObj ξR (fun _ ↦ α₀) ![β₀, β₁] →
      β₀ ≤ 3 → β₁ ≤ 2 →
      ∃ α β, (sraWitnessLP (5 / 4)).IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧
        ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i := by
    rintro ξR α₀ β₀ β₁ y rfl hy hD hEq hβ₀ hβ₁
    exact ⟨fun _ ↦ α₀, ![β₀, β₁],
      ⟨hD, fun α' β' hD' ↦ hEq ▸ (sraWitnessLP (5 / 4)).weak_duality_recourse hy hD'⟩,
      fun i ↦ by fin_cases i <;> simpa⟩
  generalize h0 : ξ 0 = κ₀; generalize h1 : ξ 1 = κ₁
  fin_cases κ₀ <;> fin_cases κ₁
  · refine hSub ![0, 0] 3 3 2 ![0, 0, 5 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
      ((sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr (by norm_num)) hD32
      (by rw [RecourseLP.dualObj_apply]; simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]
          norm_num) (by norm_num) (by norm_num)
  · refine hSub ![0, 1] 3 3 2 ![0, 1, 1 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
      ((sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr (by norm_num)) hD32
      (by rw [RecourseLP.dualObj_apply]; simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]
          norm_num) (by norm_num) (by norm_num)
  · refine hSub ![1, 0] 3 3 2 ![1, 0, 1 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
      ((sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr (by norm_num)) hD32
      (by rw [RecourseLP.dualObj_apply]; simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]
          norm_num) (by norm_num) (by norm_num)
  · refine hSub ![1, 1] 1 1 0 ![1, 1 / 4, 0] (by ext i; fin_cases i <;> simp [h0, h1])
      ((sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr (by norm_num)) hD10
      (by rw [RecourseLP.dualObj_apply]; simp [sraWitnessLP, dotProduct, Fin.sum_univ_three]
          norm_num) (by norm_num) (by norm_num)

/-- **Non-degenerate intended-domain witness for the successive refinement algorithm**:
on the `n = 2, K = 1, L = 1` recourse LP `sraWitnessLP (5 / 4)` with `M = ![3, 2]` and uniform
allocation `x₀`:
- `st₀ = SraTreeState.root 2 1` has `epiMasterLowerBound = 5 / 4`, `leafGap = 3 / 4`, and
  `remainingLeafBudget = 3`.
- At `st₀`, `selectMaxGapLeaf` picks `.here`; `expectedChildGap` equals `1 / 16` at `i = 0` and
  `5 / 32` at `i = 1`, so `selectMinExpectedGapCoord` selects `i = 0`.
- Applying `sraStep` with tolerance `ε = 1 / 2` refines `st₀` at `(.here, 0)` into
  `st₁ := sraStep f P.recourseVal (P.penalizedRecourseVal M) x₀ (1 / 2) st₀`, yielding `2` leaves,
  `remainingLeafBudget = 2`, total gap `1 / 8`, max leaf gap `1 / 8 ≤ 1 / 2`, and halting
  `sraStep ... st₁ = st₁`. -/
theorem exists_sra_refinement_witness :
    ∃ (P : RecourseLP 1 2 3) (M : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → Fin 2 → ℝ)) (cost : (Fin 2 → Fin 2 → ℝ) → ℝ)
      (x₀ : Fin 2 → Fin 2 → ℝ) (st₀ st₁ : SraTreeState 2 1)
      (l₀ : Optimization.SupportLeaf st₀.tree) (i₀ : {i : Fin 2 // i ∉ l₀.fixedCoords}),
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧
      (∀ x ∈ X, IsOneHotBinary x) ∧ X.Nonempty ∧ x₀ ∈ X ∧
      (∀ i, 0 ≤ P.u i) ∧
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      (∃ α β, P.IsDualFeasible α β) ∧
      (∀ ξ : Fin 2 → Fin 2,
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) ∧
      (∃ x θ y, IsEpiRecourseFeasible X f P st₀.tree x θ y ∧
        cost x + θ (.rootNode st₀.tree) = epiMasterLowerBound X cost f P st₀.tree) ∧
      epiMasterLowerBound X cost f P st₀.tree = 5 / 4 ∧
      leafGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree x₀ l₀ = 3 / 4 ∧
      i₀.1 = 0 ∧ st₁ = st₀.refineAt l₀ i₀.1 i₀.2 ∧
      st₁ = sraStep f P.recourseVal (P.penalizedRecourseVal M) x₀ (1 / 2) st₀ ∧
      sraStep f P.recourseVal (P.penalizedRecourseVal M) x₀ (1 / 2) st₁ = st₁ ∧
      Fintype.card (Optimization.SupportLeaf st₁.tree) = 2 ∧ st₁.remainingLeafBudget = 2 ∧
      treeUpperBound f (P.penalizedRecourseVal M) st₁.tree x₀ -
        treeLowerBound f P.recourseVal st₁.tree x₀ = 1 / 8 ∧
      leafGap f P.recourseVal (P.penalizedRecourseVal M) st₁.tree x₀
        (selectMaxGapLeaf f P.recourseVal (P.penalizedRecourseVal M) st₁.tree x₀) = 1 / 8 := by
  classical
  let P : RecourseLP 1 2 3 := sraWitnessLP (5 / 4)
  let M : Fin 2 → ℝ := ![3, 2]
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun _ κ l ↦ if l = 0 then (1 / 2 : ℝ) else if κ = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  let x₁ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 1]).1
  let X : Set (Fin 2 → Fin 2 → ℝ) := {x₀, x₁}
  let cost : (Fin 2 → Fin 2 → ℝ) → ℝ := fun x ↦ x 0 1 + x 1 1
  let st₀ : SraTreeState 2 1 := SraTreeState.root 2 1
  let l₀ : Optimization.SupportLeaf st₀.tree :=
    selectMaxGapLeaf f P.recourseVal (P.penalizedRecourseVal M) st₀.tree x₀
  have hUnf₀ : ∃ i : Fin 2, i ∉ l₀.fixedCoords :=
    ⟨0, by cases l₀; change (0 : Fin 2) ∉ (∅ : Finset (Fin 2)); exact Finset.notMem_empty 0⟩
  let i₀ : {i : Fin 2 // i ∉ l₀.fixedCoords} :=
    selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M) st₀.tree l₀ x₀ hUnf₀
  let st₁ : SraTreeState 2 1 := sraStep f P.recourseVal (P.penalizedRecourseVal M) x₀ (1 / 2) st₀
  have hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l) := fun i l ↦
    ⟨fun κ ↦ by fin_cases l <;> fin_cases κ <;> norm_num [f],
      by fin_cases l <;> rw [Fin.sum_univ_two] <;> norm_num [f]⟩
  have hx₀ : IsOneHotBinary x₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hx₁ : IsOneHotBinary x₁ := ((oneHotEquiv 2 1).symm ![0, 1]).2
  have hX : ∀ x ∈ X, IsOneHotBinary x := fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
  have hm0 : discreteMarginalProb f x₀ = fun _ _ ↦ (1 / 2 : ℝ) := by
    ext i κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₀ i κ, (oneHotEquiv 2 1).apply_symm_apply]
    fin_cases i <;> simp [f]
  have hm1 : discreteMarginalProb f x₁ =
      fun i κ ↦ if i = 0 then (1 / 2 : ℝ) else if κ = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := by
    ext i κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₁ i κ, (oneHotEquiv 2 1).apply_symm_apply]
    fin_cases i <;> fin_cases κ <;> norm_num [f]
  have hP : ∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 0, 5 / 4], (sraWitnessLP_isFeasible_iff (5 / 4) ξ _).mpr
      ⟨by norm_num, (hξ 0).1, (hξ 1).1, le_rfl, le_rfl, by norm_num⟩⟩
  have hD32 : (sraWitnessLP (5 / 4)).IsDualFeasible (fun _ ↦ 3) ![3, 2] :=
    sraWitnessLP_isDualFeasible (5 / 4) 3 3 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hMean0 : meanCapacityVec f x₀ = ![1 / 2, 1 / 2] := by
    ext i; rw [meanCapacityVec_apply, hm0, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hMean1 : meanCapacityVec f x₁ = ![1 / 2, 3 / 4] := by
    ext i; rw [meanCapacityVec_apply, hm1, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hl0Eq : l₀ = Optimization.SupportLeaf.here := by cases l₀; rfl
  have hEpiVal : epiMasterLowerBound X cost f P st₀.tree = 5 / 4 := by
    rw [epiMasterLowerBound_eq_treeMasterLowerBound X cost f P st₀.tree hX hf hP ⟨_, _, hD32⟩,
      treeMasterLowerBound_apply, show X = {x₀, x₁} from rfl, Set.image_pair]
    have hLb0 : treeLowerBound f P.recourseVal st₀.tree x₀ = 5 / 4 := by
      rw [show st₀.tree = Optimization.rootTree 2 1 from rfl, treeLowerBound_rootTree_eq_mvp,
        hMean0]; dsimp only [P]; rw [sraWitness54_rec_formula (by norm_num) (by norm_num)]; norm_num
    have hLb1 : treeLowerBound f P.recourseVal st₀.tree x₁ = 3 / 4 := by
      rw [show st₀.tree = Optimization.rootTree 2 1 from rfl, treeLowerBound_rootTree_eq_mvp,
        hMean1]; dsimp only [P]; rw [sraWitness54_rec_formula (by norm_num) (by norm_num)]; norm_num
    rw [show cost x₀ = 0 by simp [cost, x₀, oneHotEquiv_symm_apply],
      show cost x₁ = 1 by simp [cost, x₁, oneHotEquiv_symm_apply], hLb0, hLb1, csInf_pair]
    norm_num
  have hEpiAtt : ∃ x θ y, IsEpiRecourseFeasible X f P st₀.tree x θ y ∧
      cost x + θ (.rootNode st₀.tree) = epiMasterLowerBound X cost f P st₀.tree := by
    let y : Optimization.SupportLeaf st₀.tree → Fin 3 → ℝ := fun _ ↦ ![1 / 2, 1 / 2, 1 / 4]
    let θ : Optimization.SupportNode st₀.tree → ℝ := fun _ ↦ 5 / 4
    refine ⟨x₀, θ, y, ⟨Set.mem_insert _ _, ?_, ?_⟩, ?_⟩
    · change Optimization.IsTreeEpigraphFeasible (discreteMarginalProb f x₀)
          (.leaf : Optimization.SupportPartitionTree 2 1)
          (fun _ : Optimization.SupportLeaf .leaf ↦ P.q ⬝ᵥ ![1 / 2, 1 / 2, 1 / 4])
          (fun _ : Optimization.SupportNode .leaf ↦ (5 / 4 : ℝ))
      rw [Optimization.isTreeEpigraphFeasible_leaf_iff]
      simp only [P, sraWitnessLP, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · intro l; cases l
      change P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x₀) .leaf .here) _
      rw [Optimization.leafCondExp_leaf, ← meanCapacityVec_def, hMean0]
      exact (sraWitnessLP_isFeasible_iff (5 / 4) _ _).mpr (by dsimp only [y]; norm_num)
    · rw [hEpiVal]; simp [cost, x₀, oneHotEquiv_symm_apply, θ]
  have hGap0 : leafGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree x₀ l₀ = 3 / 4 := by
    rw [hl0Eq]; change leafGap f P.recourseVal (P.penalizedRecourseVal M) .leaf x₀ .here = 3 / 4
    rw [leafGap_apply, Optimization.leafProb_leaf, one_mul, Optimization.leafCondExp_leaf,
      ← meanCapacityVec_def, hMean0]; dsimp only [P, M]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hSt1Refine : st₁ = st₀.refineAt l₀ i₀.1 i₀.2 := by
    dsimp only [st₁]
    rw [sraStep_def]
    dsimp only
    split_ifs with h
    · rfl
    · exfalso
      apply h
      refine ⟨?_, hUnf₀⟩
      change (1 / 2 : ℝ) < leafGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree x₀ l₀
      rw [hGap0]
      norm_num
  have hm0Split : discreteMarginalProb f x₀ = fun j _ ↦ if j = 0 then (1 / 2 : ℝ) else 1 / 2 := by
    ext j κ; rw [hm0]; split_ifs <;> rfl
  have hExp0Vec : Optimization.prodExpectation (discreteMarginalProb f x₀) = ![1 / 2, 1 / 2] :=
    by rw [← meanCapacityVec_def]; exact hMean0
  have hSplit0 := sraWitness_split_gap_general f P.recourseVal (P.penalizedRecourseVal M) x₀ 0
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) hm0Split hExp0Vec
  have hSplit1 := sraWitness_split_gap_general f P.recourseVal (P.penalizedRecourseVal M) x₀ 1
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) hm0Split hExp0Vec
  have hRef0Val : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 1 / 8 := by
    rw [hSplit0.1, sraWitness54_upd0, sraWitness54_upd0]; dsimp only [P, M]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hExp0Val : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 1 / 16 := by
    rw [hSplit0.2, sraWitness54_upd0, sraWitness54_upd0]; dsimp only [P, M]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hExp1Val : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 5 / 32 := by
    rw [hSplit1.2, sraWitness54_upd1, sraWitness54_upd1]; dsimp only [P, M]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hi0Eq : i₀.1 = 0 := by
    have hSpec := selectMinExpectedGapCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      st₀.tree l₀ x₀ hUnf₀ 0
      (by rw [hl0Eq]; change (0 : Fin 2) ∉ (∅ : Finset (Fin 2)); exact Finset.notMem_empty 0)
    have hEq0 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree l₀ 0 x₀ =
        1 / 16 := by simpa [st₀, SraTreeState.tree_root, hl0Eq] using hExp0Val
    have hEq1 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree l₀ 1 x₀ =
        5 / 32 := by simpa [st₀, SraTreeState.tree_root, hl0Eq] using hExp1Val
    by_contra hNe
    have h1 : i₀.1 = 1 := Fin.ext (by have := i₀.1.isLt; omega)
    change expectedChildGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree l₀ i₀.1 x₀ ≤
      expectedChildGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree l₀ 0 x₀ at hSpec
    rw [h1, hEq1, hEq0] at hSpec; norm_num at hSpec
  have hCard1 : Fintype.card (Optimization.SupportLeaf st₁.tree) = 2 := by
    rw [hSt1Refine, st₀.card_leaf_refineAt]
    rw [show Fintype.card (Optimization.SupportLeaf st₀.tree) = 1 from by
      rw [Fintype.card_eq_sum_ones]; exact Optimization.sum_supportLeaf_leaf _]
  have hBud1 : st₁.remainingLeafBudget = 2 := by
    rw [SraTreeState.remainingLeafBudget_def, hCard1]; norm_num
  have hSubGap1 : treeUpperBound f (P.penalizedRecourseVal M) st₁.tree x₀ -
      treeLowerBound f P.recourseVal st₁.tree x₀ = 1 / 8 := by
    rw [hSt1Refine, ← sum_leafGap_eq_sub]
    have hRootSum : ∑ l : Optimization.SupportLeaf st₀.tree,
        leafGap f P.recourseVal (P.penalizedRecourseVal M) st₀.tree x₀ l = 3 / 4 := by
      rw [show st₀.tree = .leaf from rfl, Optimization.sum_supportLeaf_leaf]; exact hl0Eq ▸ hGap0
    have hRef0' : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
        st₀.tree l₀ i₀.1 x₀ = 1 / 8 := by
      simpa [st₀, SraTreeState.tree_root, hl0Eq, hi0Eq] using hRef0Val
    change ∑ l' : Optimization.SupportLeaf (st₀.tree.refineLeaf l₀ i₀.1),
      leafGap f P.recourseVal (P.penalizedRecourseVal M) (st₀.tree.refineLeaf l₀ i₀.1) x₀ l' =
      1 / 8
    rw [sum_leafGap_refineLeaf_eq, hRootSum, hGap0, hRef0']; norm_num
  have hMaxGap1 : leafGap f P.recourseVal (P.penalizedRecourseVal M) st₁.tree x₀
        (selectMaxGapLeaf f P.recourseVal (P.penalizedRecourseVal M) st₁.tree x₀) = 1 / 8 := by
    rw [hSt1Refine]
    have hC0 : Optimization.leafCondExp (discreteMarginalProb f x₀) st₀.tree l₀ =
        ![1 / 2, 1 / 2] := by
      rw [hl0Eq]; exact (Optimization.leafCondExp_leaf _).trans (meanCapacityVec_def f x₀ ▸ hMean0)
    have hP0 : Optimization.leafProb (discreteMarginalProb f x₀) st₀.tree l₀ = 1 := by
      rw [hl0Eq]; exact Optimization.leafProb_leaf _
    have hChild0 : leafGap f P.recourseVal (P.penalizedRecourseVal M)
          (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀ (Optimization.refinedChildLeaf l₀ i₀.1 0) = 0 := by
      change leafGap f P.recourseVal (P.penalizedRecourseVal M) (st₀.tree.refineLeaf l₀ i₀.1) x₀
        (Optimization.refinedChildLeaf l₀ i₀.1 0) = 0
      rw [leafGap_apply, Optimization.leafProb_refinedChildLeaf,
        Optimization.leafCondExp_refinedChildLeaf _ l₀ i₀.2, hP0, hC0, hm0, hi0Eq,
        Fin.val_zero, Nat.cast_zero, sraWitness54_upd0]; dsimp only [P, M]
      rw [sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
    have hChild1 : leafGap f P.recourseVal (P.penalizedRecourseVal M)
          (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀
          (Optimization.refinedChildLeaf l₀ i₀.1 1) = 1 / 8 := by
      change leafGap f P.recourseVal (P.penalizedRecourseVal M) (st₀.tree.refineLeaf l₀ i₀.1) x₀
        (Optimization.refinedChildLeaf l₀ i₀.1 1) = 1 / 8
      rw [leafGap_apply, Optimization.leafProb_refinedChildLeaf,
        Optimization.leafCondExp_refinedChildLeaf _ l₀ i₀.2, hP0, hC0, hm0, hi0Eq,
        Fin.val_one, Nat.cast_one, sraWitness54_upd0]; dsimp only [P, M]
      rw [sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
    have hMem : ∀ l : Optimization.SupportLeaf (st₀.refineAt l₀ i₀.1 i₀.2).tree,
        l = Optimization.refinedChildLeaf l₀ i₀.1 0 ∨
          l = Optimization.refinedChildLeaf l₀ i₀.1 1 := by
      change ∀ l : Optimization.SupportLeaf (st₀.tree.refineLeaf l₀ i₀.1), _; intro l
      have hInd := Optimization.sum_supportLeaf_refineLeaf (M := ℕ) l₀ i₀.1
        (fun a ↦ if a = l then 1 else 0)
      have hEmpty : IsEmpty {x : Optimization.SupportLeaf st₀.tree // x ≠ l₀} :=
        ⟨fun ⟨x, hx⟩ ↦ hx (by cases x; exact hl0Eq.symm)⟩
      rw [show (∑ l' : {x : Optimization.SupportLeaf st₀.tree // x ≠ l₀},
        if Optimization.unsplitLeaf l₀ i₀.1 l' = l then 1 else 0) = 0 from Fintype.sum_empty _,
        zero_add, Fin.sum_univ_two, Finset.sum_ite_eq'] at hInd
      simp only [Finset.mem_univ, ↓reduceIte] at hInd
      split_ifs at hInd with h0 h1 h2 <;>
        first | exact Or.inl h0.symm | exact Or.inr h2.symm | norm_num at hInd
    let lMax := selectMaxGapLeaf f P.recourseVal (P.penalizedRecourseVal M)
      (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀
    have hGe : leafGap f P.recourseVal (P.penalizedRecourseVal M)
          (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀ (Optimization.refinedChildLeaf l₀ i₀.1 1) ≤
        leafGap f P.recourseVal (P.penalizedRecourseVal M)
          (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀ lMax :=
      selectMaxGapLeaf_spec f P.recourseVal (P.penalizedRecourseVal M)
        (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀ _
    change leafGap f P.recourseVal (P.penalizedRecourseVal M)
      (st₀.refineAt l₀ i₀.1 i₀.2).tree x₀ lMax = 1 / 8
    rcases hMem lMax with h0 | h1
    · exfalso; rw [h0, hChild0, hChild1] at hGe; norm_num at hGe
    · rw [h1, hChild1]
  have hHalt1 : sraStep f P.recourseVal (P.penalizedRecourseVal M) x₀ (1 / 2) st₁ = st₁ := by
    rw [sraStep_eq_self_iff]
    intro ⟨hGt, _⟩
    rw [hMaxGap1] at hGt
    norm_num at hGt
  exact ⟨P, M, f, X, cost, x₀, st₀, st₁, l₀, i₀, hf, hX, ⟨x₀, Set.mem_insert _ _⟩,
    Set.mem_insert _ _, fun _ ↦ zero_le_one, hP, ⟨_, _, hD32⟩, sraWitness54_dualOptimal,
    hEpiAtt, hEpiVal, hGap0, hi0Eq, hSt1Refine, rfl, hHalt1, hCard1, hBud1, hSubGap1, hMaxGap1⟩

/-- **Section 5.2 child-gap weighting discrepancy witness**: on `sraWitnessLP (5 / 4)` with
`M = ![3, 2]` and product marginals `p₀ = (3 / 4, 1 / 4)` and `p₁ = (9 / 10, 1 / 10)`,
`selectMinExpectedGapCoord` selects `i = 1` (`expectedChildGap = 9 / 1600 < 3 / 320`), whereas
`selectMinRefinedGapCoord` selects `i = 0` (`refinedChildGapSum = 3 / 80 < 9 / 160`), yielding a
strictly smaller post-refinement bound gap. -/
theorem exists_expectedChildGap_argmin_discrepancy_witness :
    ∃ (P : RecourseLP 1 2 3) (M : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (x₀ : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 ≤ P.u i) ∧
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      (∀ ξ : Fin 2 → Fin 2,
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) ∧
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧ IsOneHotBinary x₀ ∧
      (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 ∧
      (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 ∧
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ <
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ := by
  let P : RecourseLP 1 2 3 := sraWitnessLP (5 / 4)
  let M : Fin 2 → ℝ := ![3, 2]
  let p₀ : Fin 2 → ℝ := fun κ ↦ if κ = 0 then 3 / 4 else 1 / 4
  let p₁ : Fin 2 → ℝ := fun κ ↦ if κ = 0 then 9 / 10 else 1 / 10
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i κ _ ↦ if i = 0 then p₀ κ else p₁ κ
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  have hP : ∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 0, 5 / 4], (sraWitnessLP_isFeasible_iff (5 / 4) ξ _).mpr
      ⟨by norm_num, (hξ 0).1, (hξ 1).1, le_rfl, le_rfl, by norm_num⟩⟩
  have hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l) := fun i _ ↦
    ⟨fun κ ↦ by fin_cases i <;> fin_cases κ <;> norm_num [f, p₀, p₁],
      by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [f, p₀, p₁]⟩
  have hx₀ : IsOneHotBinary x₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hm : discreteMarginalProb f x₀ = fun j κ ↦ if j = 0 then p₀ κ else p₁ κ := by
    ext j κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₀ j κ]
  have hExp : Optimization.prodExpectation (discreteMarginalProb f x₀) = ![1 / 4, 1 / 10] := by
    ext j; rw [Optimization.prodExpectation_apply, hm, Fin.sum_univ_two]
    fin_cases j <;> norm_num [p₀, p₁]
  have hS0 := sraWitness_split_gap_general f P.recourseVal (P.penalizedRecourseVal M) x₀ 0
    p₀ p₁ (1 / 4) (1 / 10) hm hExp
  have hS1 := sraWitness_split_gap_general f P.recourseVal (P.penalizedRecourseVal M) x₀ 1
    p₀ p₁ (1 / 4) (1 / 10) hm hExp
  have hRef0 : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 3 / 80 := by
    rw [hS0.1, sraWitness54_upd0, sraWitness54_upd0]; dsimp only [P, M]
    simp only [Fin.isValue, ↓reduceIte, p₀, one_ne_zero]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hRef1 : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 9 / 160 := by
    rw [hS1.1, sraWitness54_upd1, sraWitness54_upd1]; dsimp only [P, M]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, p₁]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hExp0 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 3 / 320 := by
    rw [hS0.2, sraWitness54_upd0, sraWitness54_upd0]; dsimp only [P, M]
    simp only [Fin.isValue, ↓reduceIte, p₀, one_ne_zero]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hExp1 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 9 / 1600 := by
    rw [hS1.2, sraWitness54_upd1, sraWitness54_upd1]; dsimp only [P, M]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, p₁]
    rw [sraWitness54_gap_eval (by norm_num) (by norm_num),
      sraWitness54_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hSelExp : (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 := by
    have hSpec := selectMinExpectedGapCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩ 1 (by simp)
    by_contra hNe
    have h0 : (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 :=
      Fin.ext (by have := (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1.isLt; omega)
    rw [h0, hExp0, hExp1] at hSpec; norm_num at hSpec
  have hSelRef : (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 := by
    have hSpec := selectMinRefinedGapCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩ 0 (by simp)
    by_contra hNe
    have h1 : (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 :=
      Fin.ext (by have := (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1.isLt; omega)
    rw [h1, hRef0, hRef1] at hSpec; norm_num at hSpec
  refine ⟨P, M, f, x₀, fun _ ↦ zero_le_one, hP, sraWitness54_dualOptimal, hf, hx₀,
    hSelExp, hSelRef, ?_⟩
  rw [← sum_leafGap_eq_sub, ← sum_leafGap_eq_sub, sum_leafGap_refineLeaf_eq,
    sum_leafGap_refineLeaf_eq, hRef0, hRef1]; norm_num

end Witnesses

end Papers.arxiv_2409_08403
