module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isolde Adler, Eva Fluck, "Monotonicity of
   the cops and robber game for bounded depth treewidth", arXiv:2402.09139 (v1),
   https://arxiv.org/abs/2402.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessSteps
public import Papers.arxiv_2402_09139.StrategyTree

/-!
# BFS Exactification Construction and Exactness Lemma

Formalizes the breadth-first exactification construction of Section 5 (`\label{sec:make-exact}`),
`\label{obs:only-remove}`, and `\label{lem:exact}` from `arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».BfsOrder`, `Papers.«arxiv-2402.09139».BfsOrder.ofFinite`,
  `Papers.«arxiv-2402.09139».bfsSubtreeVerts`: breadth-first orderings $s_1, \dots, s_{n_T}$ and
  growing subtrees $T_i$.
* `Papers.«arxiv-2402.09139».IsValidStepChoice`, `Papers.«arxiv-2402.09139».stepUnion`,
  `Papers.«arxiv-2402.09139».stepComplement`, `Papers.«arxiv-2402.09139».optStepChoice`,
  `Papers.«arxiv-2402.09139».exactStepCones`, `Papers.«arxiv-2402.09139».exactStepBags`,
  `Papers.«arxiv-2402.09139».exactSeqCones`, `Papers.«arxiv-2402.09139».exactSeqBags`:
  the BFS exactification sequence $(T, r, \beta_i, \gamma_i)_{0 \le i \le n_T}$.
* `Papers.«arxiv-2402.09139».exactSeqCones_subset_initial_of_lt`,
  `Papers.«arxiv-2402.09139».exactSeqCones_outside_eq_initial`: `\label{obs:only-remove}` and
  invariance outside $V(T_i)$.
* `Papers.«arxiv-2402.09139».isPreTreeDecomp_exactSeq`,
  `Papers.«arxiv-2402.09139».isExactEdge_exactSeq`,
  `Papers.«arxiv-2402.09139».isExactPreTreeDecomp_exactSeq_final`: `\label{lem:exact}`.

## Formalization notes

* L609 / L621 update domain: in step $i$, `exactStepCones` restricts the frontier update
  $\gamma_i(c, p) = \gamma_{i-1}(c, p) \cup F^i$ to $c \in V(T_i)$ (leaving all outgoing cones from
  nodes outside $V(T_i)$ untouched, matching L607 and L647/L657/L740); see
  `not_nodeConePartition_if_unvisited_child_updated` in `ExactnessWidth.lean`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Breadth-First Orderings and Growing Subtrees $T_i$ -/

/-- A breadth-first ordering of a finite rooted tree $(T, r)$: an enumeration `Fin n ≃ I` that is
monotone with respect to root distance `T.vertexLength r`. -/
abbrev BfsOrder {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) : Type _ :=
  SimpleGraph.PlacementCopRobber.BfsOrder hT r

/-- Canonical `BfsOrder` on any finite rooted tree $(T, r)$. -/
noncomputable abbrev BfsOrder.ofFinite {I : Type*} [Finite I] {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) : BfsOrder hT r := SimpleGraph.PlacementCopRobber.BfsOrder.ofFinite hT r

namespace BfsOrder

theorem pos {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) :
    0 < bfs.n := SimpleGraph.PlacementCopRobber.BfsOrder.pos bfs

theorem zero_eq_root {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfs.equiv ⟨0, bfs.pos⟩ = r :=
  SimpleGraph.PlacementCopRobber.BfsOrder.zero_eq_root bfs

theorem symm_root_val {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : (bfs.equiv.symm r).1 = 0 :=
  SimpleGraph.PlacementCopRobber.BfsOrder.symm_root_val bfs

theorem idx_lt_of_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r p c : I}
    (bfs : BfsOrder hT r) (hpc : hT.IsChild r p c) : bfs.equiv.symm p < bfs.equiv.symm c :=
  SimpleGraph.PlacementCopRobber.BfsOrder.idx_lt_of_isChild bfs hpc

theorem idx_lt_of_isAncestor_ne {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s t : I}
    (bfs : BfsOrder hT r) (hst : hT.IsAncestor r s t) (hne : s ≠ t) :
    bfs.equiv.symm s < bfs.equiv.symm t :=
  SimpleGraph.PlacementCopRobber.BfsOrder.idx_lt_of_isAncestor_ne bfs hst hne

end BfsOrder

/-- Vertex set $V(T_m)$ of the modified subtree after $m$ BFS steps ($0 \le m \le n_T$). -/
abbrev bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) : Set I := SimpleGraph.PlacementCopRobber.bfsSubtreeVerts bfs m

theorem bfsSubtreeVerts_def {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) :
    bfsSubtreeVerts bfs m =
      {t : I | t = r ∨ ∃ j : Fin bfs.n, j.1 < m ∧ hT.IsChild r (bfs.equiv j) t} :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_def bfs m

theorem mem_bfsSubtreeVerts_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {bfs : BfsOrder hT r} {m : ℕ} {t : I} :
    t ∈ bfsSubtreeVerts bfs m ↔
      t = r ∨ ∃ j : Fin bfs.n, j.1 < m ∧ hT.IsChild r (bfs.equiv j) t :=
  SimpleGraph.PlacementCopRobber.mem_bfsSubtreeVerts_iff

theorem bfsSubtreeVerts_zero {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfsSubtreeVerts bfs 0 = {r} :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_zero bfs

theorem root_mem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) : r ∈ bfsSubtreeVerts bfs m :=
  SimpleGraph.PlacementCopRobber.root_mem_bfsSubtreeVerts bfs m

theorem bfsSubtreeVerts_mono {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    bfsSubtreeVerts bfs m₁ ⊆ bfsSubtreeVerts bfs m₂ :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_mono bfs hle

/-- Equivalence of `bfsSubtreeVerts` for $m \ge 1$ with the paper's formula
$\{s_1, \dots, s_m\} \cup N_T(\{s_1, \dots, s_m\})$ (L550). -/
theorem bfsSubtreeVerts_eq_visited_union_neighbors {I : Type*} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) {m : ℕ} (hm : 1 ≤ m) :
    bfsSubtreeVerts bfs m =
      {t : I | ∃ j : Fin bfs.n, j.1 < m ∧ bfs.equiv j = t} ∪
        {t : I | ∃ j : Fin bfs.n, j.1 < m ∧ T.Adj (bfs.equiv j) t} :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_eq_visited_union_neighbors bfs hm

theorem mem_bfsSubtreeVerts_of_lt {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {j : Fin bfs.n} {m : ℕ} (hjm : j.1 ≤ m) :
    bfs.equiv j ∈ bfsSubtreeVerts bfs m :=
  SimpleGraph.PlacementCopRobber.mem_bfsSubtreeVerts_of_lt bfs hjm

theorem s_mem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (i : Fin bfs.n) : bfs.equiv i ∈ bfsSubtreeVerts bfs i.1 :=
  SimpleGraph.PlacementCopRobber.s_mem_bfsSubtreeVerts bfs i

theorem child_notMem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {i : Fin bfs.n} {m : ℕ} (hmi : m ≤ i.1) {c : I}
    (hc : hT.IsChild r (bfs.equiv i) c) : c ∉ bfsSubtreeVerts bfs m :=
  SimpleGraph.PlacementCopRobber.child_notMem_bfsSubtreeVerts bfs hmi hc

theorem bfsSubtreeVerts_succ {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (i : Fin bfs.n) :
    bfsSubtreeVerts bfs (i.1 + 1) = bfsSubtreeVerts bfs i.1 ∪ hT.children r (bfs.equiv i) :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_succ bfs i

theorem bfsSubtreeVerts_downward_closed {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {m : ℕ} {s t : I} (ht : t ∈ bfsSubtreeVerts bfs m)
    (hanc : hT.IsAncestor r s t) : s ∈ bfsSubtreeVerts bfs m :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_downward_closed bfs ht hanc

theorem bfsSubtreeVerts_full {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfsSubtreeVerts bfs bfs.n = Set.univ :=
  SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_full bfs

/-- Geodesic convexity of `bfsSubtreeVerts bfs m`. -/
theorem mem_uniquePath_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r : I} (bfs : BfsOrder hT r) {m : ℕ} {x y z : I}
    (hx : x ∈ bfsSubtreeVerts bfs m) (hy : y ∈ bfsSubtreeVerts bfs m)
    (hz : z ∈ (hT.uniquePath x y).support) : z ∈ bfsSubtreeVerts bfs m :=
  SimpleGraph.PlacementCopRobber.mem_uniquePath_bfsSubtreeVerts bfs hx hy hz

/-! ### 2. Optimal Extension Choice and Stepwise Modification -/

/-- Valid pairwise-disjoint edge-extension family $(F_c)_{c \in \mathrm{children}(s)}$ at node $s$
for cone map $\gamma$ on $G^\circ$. -/
abbrev IsValidStepChoice {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) : Prop :=
  SimpleGraph.PlacementCopRobber.IsStepChoice G hT r γ s F_fam

theorem isValidStepChoice_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) :
    IsValidStepChoice G hT r γ s F_fam =
      ((∀ c : I, ¬ hT.IsChild r s c → F_fam c = ∅) ∧
        (∀ c : I, hT.IsChild r s c → F_fam c ⊆ E(loopClosure G) \ (γ c s ∪ γ s c)) ∧
        (hT.children r s).PairwiseDisjoint F_fam) :=
  SimpleGraph.PlacementCopRobber.isStepChoice_def G hT r γ s F_fam

theorem isValidStepChoice_iff {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set (Sym2 V)} {s : I} {F_fam : I → Set (Sym2 V)} :
    IsValidStepChoice G hT r γ s F_fam ↔
      (∀ c : I, ¬ hT.IsChild r s c → F_fam c = ∅) ∧
        (∀ c : I, hT.IsChild r s c → F_fam c ⊆ E(loopClosure G) \ (γ c s ∪ γ s c)) ∧
        (hT.children r s).PairwiseDisjoint F_fam := SimpleGraph.PlacementCopRobber.isStepChoice_iff

theorem isValidStepChoice_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) :
    IsValidStepChoice G hT r γ s (fun _ ↦ ∅) :=
  SimpleGraph.PlacementCopRobber.isStepChoice_empty G hT r γ s

/-- Combined edge set $F^i = \bigcup_{c \in \mathrm{children}(s)} F_c$. -/
abbrev stepUnion {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (F_fam : I → Set (Sym2 V)) : Set (Sym2 V) :=
  SimpleGraph.PlacementCopRobber.stepUnion hT r s F_fam

theorem stepUnion_def {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (F_fam : I → Set (Sym2 V)) :
    stepUnion hT r s F_fam = ⋃ c ∈ hT.children r s, F_fam c :=
  SimpleGraph.PlacementCopRobber.stepUnion_def hT r s F_fam

theorem stepUnion_empty {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I) :
    stepUnion hT r s (fun _ ↦ (∅ : Set (Sym2 V))) = ∅ :=
  SimpleGraph.PlacementCopRobber.stepUnion_empty hT r s

theorem subset_stepUnion_of_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s c : I}
    (hc : hT.IsChild r s c) (F_fam : I → Set (Sym2 V)) :
    F_fam c ⊆ stepUnion hT r s F_fam :=
  SimpleGraph.PlacementCopRobber.subset_stepUnion_of_isChild hc F_fam

theorem IsValidStepChoice.stepUnion_subset_edgeSet {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r s : I} {γ : I → I → Set (Sym2 V)}
    {F_fam : I → Set (Sym2 V)} (hv : IsValidStepChoice G hT r γ s F_fam) :
    stepUnion hT r s F_fam ⊆ E(loopClosure G) :=
  SimpleGraph.PlacementCopRobber.IsStepChoice.stepUnion_subset_edgeSet hv

/-- Complementary child-extension set
$F^{*i}_c = ((E(G^\circ) \setminus (\gamma(c, s) \cup \gamma(s, c))) \cup F^i) \setminus F_c$. -/
abbrev stepComplement {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) (c : I) :
    Set (Sym2 V) := SimpleGraph.PlacementCopRobber.stepComplement G hT r γ s F_fam c

theorem stepComplement_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) (c : I) :
    stepComplement G hT r γ s F_fam c =
      ((E(loopClosure G) \ (γ c s ∪ γ s c)) ∪ stepUnion hT r s F_fam) \ F_fam c :=
  SimpleGraph.PlacementCopRobber.stepComplement_def G hT r γ s F_fam c

/-- Candidate outgoing cones at node $s$ after applying $(F_c)_c$. -/
abbrev candConesAt {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) (u : I) : Set (Sym2 V) :=
  SimpleGraph.PlacementCopRobber.candConesAt hT r s γ F_fam u

theorem candConesAt_of_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s u : I}
    (hu : hT.IsChild r s u) (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) :
    candConesAt hT r s γ F_fam u = (γ s u \ stepUnion hT r s F_fam) ∪ F_fam u :=
  SimpleGraph.PlacementCopRobber.candConesAt_of_isChild hu γ F_fam

theorem candConesAt_of_not_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s u : I}
    (hu : ¬ hT.IsChild r s u) (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) :
    candConesAt hT r s γ F_fam u = γ s u \ stepUnion hT r s F_fam :=
  SimpleGraph.PlacementCopRobber.candConesAt_of_not_isChild hu γ F_fam

theorem candConesAt_empty {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (γ : I → I → Set (Sym2 V)) (u : I) :
    candConesAt hT r s γ (fun _ ↦ ∅) u = γ s u :=
  SimpleGraph.PlacementCopRobber.candConesAt_empty hT r s γ u

/-- Resulting partition boundary size $|\delta_{G^\circ}(\pi^*)|$ at node $s$. -/
noncomputable abbrev candBoundaryCard {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) : ℕ :=
  SimpleGraph.PlacementCopRobber.candBoundaryCard G hT r γ s F_fam

theorem candBoundaryCard_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) :
    candBoundaryCard G hT r γ s F_fam =
      (⋃ u ∈ T.neighborSet s,
        edgeBoundary (loopClosure G) (candConesAt hT r s γ F_fam u)).ncard :=
  SimpleGraph.PlacementCopRobber.candBoundaryCard_def G hT r γ s F_fam

/-- Optimal family $(F^i_c)_c$ at node $s$ minimizing $|\delta(\pi^*)|$ first and $|F^i|$ second
(L589–590). -/
noncomputable abbrev optStepChoice {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) : I → Set (Sym2 V) :=
  SimpleGraph.PlacementCopRobber.optStepChoice G hT r γ s

theorem optStepChoice_valid {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) :
    IsValidStepChoice G hT r γ s (optStepChoice G hT r γ s) :=
  SimpleGraph.PlacementCopRobber.optStepChoice_valid G hT r γ s

theorem optStepChoice_boundary_le {V I : Type*} [Finite V] (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) {F_fam : I → Set (Sym2 V)}
    (hvalid : IsValidStepChoice G hT r γ s F_fam) :
    candBoundaryCard G hT r γ s (optStepChoice G hT r γ s) ≤
      candBoundaryCard G hT r γ s F_fam :=
  SimpleGraph.PlacementCopRobber.optStepChoice_boundary_le G hT r γ s hvalid

theorem optStepChoice_union_le_of_boundary_eq {V I : Type*} (G : SimpleGraph V)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I)
    {F_fam : I → Set (Sym2 V)} (hvalid : IsValidStepChoice G hT r γ s F_fam)
    (heq : candBoundaryCard G hT r γ s (optStepChoice G hT r γ s) =
      candBoundaryCard G hT r γ s F_fam) :
    (stepUnion hT r s (optStepChoice G hT r γ s)).ncard ≤ (stepUnion hT r s F_fam).ncard :=
  SimpleGraph.PlacementCopRobber.optStepChoice_union_le_of_boundary_eq G hT r γ s hvalid heq

/-- Updated cones $\gamma_i$ after considering node $s = s_i$ at step $i$ (L553, L596–612). -/
noncomputable abbrev exactStepCones {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (γ : I → I → Set (Sym2 V)) (u v : I) : Set (Sym2 V) :=
  SimpleGraph.PlacementCopRobber.exactStepCones G bfs i γ u v

/-- Updated bags $\beta_i$ after considering node $s_i$ at step $i$ (L553, L615–618). -/
noncomputable abbrev exactStepBags {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (β_bag : I → Set V) (γ_next : I → I → Set (Sym2 V)) (t : I) : Set V :=
  SimpleGraph.PlacementCopRobber.exactStepBags G bfs i β_bag γ_next t

/-- Iterated cone and bag sequence $(\beta_m, \gamma_m)$ for $0 \le m \le n_T$. -/
noncomputable abbrev exactSeqState {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    ℕ → (S.I → Set V) × (S.I → S.I → Set (Sym2 V)) :=
  SimpleGraph.PlacementCopRobber.exactSeqState S bfs

/-- Cone map $\gamma_m$ after $m$ BFS steps. -/
noncomputable abbrev exactSeqCones {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (m : ℕ) :
    S.I → S.I → Set (Sym2 V) := SimpleGraph.PlacementCopRobber.exactSeqCones S bfs m

/-- Bag map $\beta_m$ after $m$ BFS steps. -/
noncomputable abbrev exactSeqBags {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (m : ℕ) : S.I → Set V :=
  SimpleGraph.PlacementCopRobber.exactSeqBags S bfs m

theorem exactSeqCones_zero {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    exactSeqCones S bfs 0 = S.γ := SimpleGraph.PlacementCopRobber.exactSeqCones_zero S bfs

theorem exactSeqBags_zero {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    exactSeqBags S bfs 0 = S.bag := SimpleGraph.PlacementCopRobber.exactSeqBags_zero S bfs

theorem exactSeqCones_succ {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) :
    exactSeqCones S bfs (i.1 + 1) = exactStepCones G bfs i (exactSeqCones S bfs i.1) :=
  SimpleGraph.PlacementCopRobber.exactSeqCones_succ S bfs i

theorem exactSeqBags_succ {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) :
    exactSeqBags S bfs (i.1 + 1) =
      exactStepBags G bfs i (exactSeqBags S bfs i.1) (exactSeqCones S bfs (i.1 + 1)) :=
  SimpleGraph.PlacementCopRobber.exactSeqBags_succ S bfs i

/-! ### 3. Stepwise Simplifications, Invariance Outside $V(T_i)$, and `obs:only-remove` -/

theorem exactStepCones_of_children_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) = ∅) (γ : I → I → Set (Sym2 V)) :
    exactStepCones G bfs i γ = γ :=
  SimpleGraph.PlacementCopRobber.exactStepCones_of_children_empty G bfs i hch γ

theorem exactStepBags_of_children_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) = ∅) (β_bag : I → Set V)
    (γ_next : I → I → Set (Sym2 V)) :
    exactStepBags G bfs i β_bag γ_next = β_bag :=
  SimpleGraph.PlacementCopRobber.exactStepBags_of_children_empty G bfs i hch β_bag γ_next

theorem exactStepBags_of_mem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (β_bag : I → Set V)
    (γ_next : I → I → Set (Sym2 V)) {t : I} (ht : t ∈ bfsSubtreeVerts bfs (i.1 + 1)) :
    exactStepBags G bfs i β_bag γ_next t =
      nodePartBoundary (loopClosure G) hT r γ_next t :=
  SimpleGraph.PlacementCopRobber.exactStepBags_of_mem_succ G bfs i hch β_bag γ_next ht

theorem exactStepBags_of_notMem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (β_bag : I → Set V) (γ_next : I → I → Set (Sym2 V))
    {t : I} (ht : t ∉ bfsSubtreeVerts bfs (i.1 + 1)) :
    exactStepBags G bfs i β_bag γ_next t = β_bag t :=
  SimpleGraph.PlacementCopRobber.exactStepBags_of_notMem_succ G bfs i β_bag γ_next ht

theorem exactStepCones_s {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u : I} (hadj : T.Adj (bfs.equiv i) u) :
    exactStepCones G bfs i γ (bfs.equiv i) u =
      candConesAt hT r (bfs.equiv i) γ (optStepChoice G hT r γ (bfs.equiv i)) u :=
  SimpleGraph.PlacementCopRobber.exactStepCones_s G bfs i hch γ hadj

theorem exactStepCones_child_par {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {c : I} (hsc : hT.IsChild r (bfs.equiv i) c) :
    exactStepCones G bfs i γ c (bfs.equiv i) =
      γ c (bfs.equiv i) ∪
        stepComplement G hT r γ (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) c :=
  SimpleGraph.PlacementCopRobber.exactStepCones_child_par G bfs i hch γ hsc

theorem exactStepCones_child_other {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {c w : I} (hsc : hT.IsChild r (bfs.equiv i) c) (hadj : T.Adj c w) (hws : w ≠ bfs.equiv i) :
    exactStepCones G bfs i γ c w =
      γ c w \
        stepComplement G hT r γ (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) c :=
  SimpleGraph.PlacementCopRobber.exactStepCones_child_other G bfs i hch γ hsc hadj hws

theorem exactStepCones_prev_par {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u : I} (hu : u ∈ bfsSubtreeVerts bfs i.1) (hus : u ≠ bfs.equiv i) :
    exactStepCones G bfs i γ u (hT.treeParent (bfs.equiv i) u) =
      γ u (hT.treeParent (bfs.equiv i) u) ∪
        stepUnion hT r (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) :=
  SimpleGraph.PlacementCopRobber.exactStepCones_prev_par G bfs i hch γ hu hus

theorem exactStepCones_prev_other {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u w : I} (hu : u ∈ bfsSubtreeVerts bfs i.1) (hus : u ≠ bfs.equiv i) (hadj : T.Adj u w)
    (hw : w ≠ hT.treeParent (bfs.equiv i) u) :
    exactStepCones G bfs i γ u w =
      γ u w \ stepUnion hT r (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) :=
  SimpleGraph.PlacementCopRobber.exactStepCones_prev_other G bfs i hch γ hu hus hadj hw

theorem exactStepCones_of_notMem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (γ : I → I → Set (Sym2 V)) {u : I} (hu : u ∉ bfsSubtreeVerts bfs (i.1 + 1)) (v : I) :
    exactStepCones G bfs i γ u v = γ u v :=
  SimpleGraph.PlacementCopRobber.exactStepCones_of_notMem_succ G bfs i γ hu v

/-- Nodes outside $V(T_m)$ have untouched outgoing cones and bags (L647, L657, L740, L742). -/
theorem exactSeqCones_outside_eq_initial {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} {u : S.I}
    (hu : u ∉ bfsSubtreeVerts bfs m) (v : S.I) :
    exactSeqCones S bfs m u v = S.γ u v ∧ exactSeqBags S bfs m u = S.bag u :=
  SimpleGraph.PlacementCopRobber.exactSeqCones_outside_eq_initial S bfs hu v

/-- Observation (`\label{obs:only-remove}`): if $s_i$ is the parent of $c$, then before step $i$
is executed ($\alpha \le i$), outgoing cones from $s_i$ to $c$ only lose edges:
$\gamma_\alpha(s_i, c) \subseteq \gamma(s_i, c)$ (and $\gamma_\alpha(c, s_i) = \gamma(c, s_i)$). -/
theorem exactSeqCones_subset_initial_of_lt {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {i : Fin bfs.n} {c : S.I}
    (hc : S.hT.IsChild S.r (bfs.equiv i) c) {α : ℕ} (hα : α ≤ i.1) :
    exactSeqCones S bfs α (bfs.equiv i) c ⊆ S.γ (bfs.equiv i) c ∧
      exactSeqCones S bfs α c (bfs.equiv i) = S.γ c (bfs.equiv i) :=
  SimpleGraph.PlacementCopRobber.exactSeqCones_subset_initial_of_lt S bfs hc hα

/-! ### 4. Exactness Lemma (`lem:exact`) -/

/-- Lemma (`\label{lem:exact}`, part 1): at every BFS step $m \le n_T$, $(T, r, \beta_m, \gamma_m)$
is a pre-tree decomposition of $G^\circ$. -/
theorem isPreTreeDecomp_exactSeq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    IsPreTreeDecomp (loopClosure G) S.hT S.r (exactSeqBags S bfs m) (exactSeqCones S bfs m) :=
  SimpleGraph.PlacementCopRobber.isPreTreeDecomp_exactSeq S bfs hm

/-- Lemma (`\label{lem:exact}`, part 2): at every BFS step $m \le n_T$, all edges in $E(T_m)$ are
exact in $\gamma_m$. -/
theorem isExactEdge_exactSeq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {u v : S.I} (hu : u ∈ bfsSubtreeVerts bfs m) (hv : v ∈ bfsSubtreeVerts bfs m)
    (hadj : S.T.Adj u v) :
    IsExactEdge (loopClosure G) (exactSeqCones S bfs m) u v :=
  SimpleGraph.PlacementCopRobber.isExactEdge_exactSeq S bfs hm hu hv hadj

/-- At every BFS step $m \le n_T$ and every $t \in V(T_m)$, $\beta_m(t) = \delta(\pi^m_t)$. -/
theorem exactSeqBags_eq_nodePartBoundary {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {t : S.I} (ht : t ∈ bfsSubtreeVerts bfs m) :
    exactSeqBags S bfs m t =
      nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) t :=
  SimpleGraph.PlacementCopRobber.exactSeqBags_eq_nodePartBoundary S bfs hm ht

/-- Root-edge invariance: for every BFS step $m \le n_T$ and every child $c$ of $r$,
$\gamma_m(r, c) = \gamma(r, c)$ and $\gamma_m(c, r) = \gamma(c, r)$. -/
theorem exactSeqCones_root_eq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {c : S.I} (hc : S.hT.IsChild S.r S.r c) :
    exactSeqCones S bfs m S.r c = S.γ S.r c ∧
      exactSeqCones S bfs m c S.r = S.γ c S.r :=
  SimpleGraph.PlacementCopRobber.exactSeqCones_root_eq S bfs hm hc

/-- At step $n_T$, $(T, r, \beta_{n_T}, \gamma_{n_T})$ is an exact pre-tree decomposition of
$G^\circ$. -/
theorem isExactPreTreeDecomp_exactSeq_final {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    IsExactPreTreeDecomp (loopClosure G) S.hT S.r
      (exactSeqBags S bfs bfs.n) (exactSeqCones S bfs bfs.n) :=
  SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_exactSeq_final S bfs

end Papers.arxiv_2402_09139
