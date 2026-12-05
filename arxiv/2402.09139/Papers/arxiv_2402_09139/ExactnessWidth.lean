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

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessWidth
public import Papers.arxiv_2402_09139.ExactnessSteps

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Pointwise and Global Width Monotonicity (`lem:width`)

Formalizes Lemma `\label{lem:width}` of Section 5 (`\label{sec:make-exact}`) from
`arXiv:2402.09139v1`: at every BFS step of the exactification sequence $(T, r, \beta_i, \gamma_i)$,
the bag size $|\beta_i(t)|$ is non-increasing at every tree node $t \in V(T)$, so the width of
every intermediate and final pre-tree decomposition is bounded by the width of the initial strategy
tree pre-tree decomposition.

## Main declarations

* `Papers.«arxiv-2402.09139».ncard_exactSeqBags_step_le`: pointwise step monotonicity
  $|\beta_{i+1}(t)| \le |\beta_i(t)|$.
* `Papers.«arxiv-2402.09139».ncard_exactSeqBags_le_initial`: $|\beta_m(t)| \le |\beta(t)|$ for all
  $m \le n_T$.
* `Papers.«arxiv-2402.09139».preTdWidth_exactSeqBags_le`:
  $\mathrm{wd}(T, r, \beta_m, \gamma_m) \le \mathrm{wd}(T, r, \beta, \gamma)$ (`\label{lem:width}`).
* `Papers.«arxiv-2402.09139».hasPreTdWidthLe_exactSeqBags`: `HasPreTdWidthLe` preservation across
  all BFS steps.
* `Papers.«arxiv-2402.09139».not_nodeConePartition_if_unvisited_child_updated`: counterexample
  showing that the L609 BFS update requires $c \in V(T_i)$ before adding $F^i$ to $\gamma_i(c, p)$.

## Source correspondence

* `\label{lem:width}` (L673–703) — `ncard_exactSeqBags_step_le`, `ncard_exactSeqBags_le_initial`,
  `preTdWidth_exactSeqBags_le`, `hasPreTdWidthLe_exactSeqBags`.
* L609 discrepancy witness — `not_nodeConePartition_if_unvisited_child_updated`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-- Pointwise step monotonicity of bag sizes (`\label{lem:width}`): for every step $i$ and every
node $t \in V(T)$, $|\beta_{i+1}(t)| \le |\beta_i(t)|$. -/
theorem ncard_exactSeqBags_step_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) (t : S.I) :
    (exactSeqBags S bfs (i.1 + 1) t).ncard ≤ (exactSeqBags S bfs i.1 t).ncard :=
  SimpleGraph.PlacementCopRobber.ncard_exactSeqBags_step_le S bfs i t

/-- Pointwise bag-size bound against the initial strategy tree bags (`\label{lem:width}`). -/
theorem ncard_exactSeqBags_le_initial {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) (t : S.I) :
    (exactSeqBags S bfs m t).ncard ≤ (S.bag t).ncard :=
  SimpleGraph.PlacementCopRobber.ncard_exactSeqBags_le_initial S bfs hm t

/-- Lemma (`\label{lem:width}`): $\mathrm{wd}(T, r, \beta_m, \gamma_m) \le
\mathrm{wd}(T, r, \beta, \gamma)$ for all $m \le n_T$. -/
theorem preTdWidth_exactSeqBags_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    preTdWidth (exactSeqBags S bfs m) ≤ preTdWidth S.bag :=
  SimpleGraph.PlacementCopRobber.preTdWidth_exactSeqBags_le S bfs hm

/-- At every step $m \le n_T$, `exactSeqBags S bfs m` satisfies `HasPreTdWidthLe ... k`. -/
theorem hasPreTdWidthLe_exactSeqBags {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    HasPreTdWidthLe (exactSeqBags S bfs m) k :=
  SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_exactSeqBags S bfs hm

/-! ### Counterexample for Unvisited Frontier Children in the BFS Update (L609) -/

private def p5Par (v : Fin 27) : Fin 27 :=
  match v.1 with
  | 0 => 0 | 1 => 0
  | 2 => 1 | 3 => 1 | 4 => 1
  | 5 => 3 | 6 => 3 | 7 => 3
  | 8 => 4 | 9 => 4 | 10 => 4
  | 11 => 10 | 12 => 10
  | 13 => 7
  | 14 => 13 | 15 => 13 | 16 => 13
  | 17 => 15 | 18 => 15 | 19 => 15
  | 20 => 16 | 21 => 16 | 22 => 16
  | 23 => 19 | 24 => 19
  | 25 => 22 | 26 => 22
  | _ => 0

private def p5Depth (v : Fin 27) : ℕ :=
  match v.1 with
  | 0 => 0
  | 1 => 1
  | 2 | 3 | 4 => 2
  | 5 | 6 | 7 | 8 | 9 | 10 => 3
  | 11 | 12 | 13 => 4
  | 14 | 15 | 16 => 5
  | 17 | 18 | 19 | 20 | 21 | 22 => 6
  | 23 | 24 | 25 | 26 => 7
  | _ => 0

private def p5TreeAdjB (u v : Fin 27) : Bool :=
  (u != 0 && p5Par u == v) || (v != 0 && p5Par v == u)

private theorem p5TreeAdjB_symm :
    ∀ a b : Fin 27, p5TreeAdjB a b = true → p5TreeAdjB b a = true := by
  decide

private theorem p5TreeAdjB_irrefl : ∀ a : Fin 27, p5TreeAdjB a a = false := by decide

private def p5Tree : SimpleGraph (Fin 27) where
  Adj u v := p5TreeAdjB u v = true
  symm := ⟨fun u v h ↦ p5TreeAdjB_symm u v h⟩
  loopless := ⟨fun x h ↦ Bool.false_ne_true ((p5TreeAdjB_irrefl x).symm.trans h)⟩

private theorem p5Par_lt {v : Fin 27} (hv : v ≠ 0) : p5Par v < v :=
  (by decide : ∀ x : Fin 27, x ≠ 0 → p5Par x < x) v hv

private theorem p5Tree_adj_par {v : Fin 27} (hv : v ≠ 0) : p5Tree.Adj (p5Par v) v := by
  change p5TreeAdjB (p5Par v) v = true
  simp [p5TreeAdjB, hv]

private def p5Tree_toRootAux : ∀ (k : ℕ) (v : Fin 27), v.1 ≤ k →
    { p : p5Tree.Walk 0 v // p.IsPath ∧ ∀ x ∈ p.support, x ≤ v }
  | 0, v, hk => by
    have hv : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hv
    exact ⟨.nil, Walk.IsPath.nil,
      fun x hx ↦ by simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact le_rfl⟩
  | k + 1, v, hk => by
    by_cases hv : v = 0
    · subst hv
      exact ⟨.nil, Walk.IsPath.nil,
        fun x hx ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact le_rfl⟩
    · have hlt : p5Par v < v := p5Par_lt hv
      have hle : (p5Par v).1 ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)
      obtain ⟨p, hp, hmax⟩ := p5Tree_toRootAux k (p5Par v) hle
      have hv_notMem : v ∉ p.support := fun hmem ↦ (not_le_of_gt hlt) (hmax v hmem)
      refine ⟨p.concat (p5Tree_adj_par hv), hp.concat hv_notMem (p5Tree_adj_par hv), ?_⟩
      intro x hx
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact le_trans (hmax x hx) (le_of_lt hlt)
      · exact le_rfl

private def p5ToRoot (v : Fin 27) :
    { p : p5Tree.Walk 0 v // p.IsPath ∧ ∀ x ∈ p.support, x ≤ v } :=
  p5Tree_toRootAux v.1 v le_rfl

private theorem p5Tree_par_mem_toRoot {v : Fin 27} (hv : v ≠ 0) :
    p5Par v ∈ (p5ToRoot v).1.support := by
  have hvpos : 0 < v.1 := Fin.pos_iff_ne_zero.mpr hv
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
  suffices h : ∀ (m : ℕ) (hm : v.1 ≤ m), m = k + 1 →
      p5Par v ∈ (p5Tree_toRootAux m v hm).1.support from h v.1 le_rfl hk
  rintro _ hm rfl
  rw [p5Tree_toRootAux, dite_eq_right hv, Walk.support_concat, List.mem_append]
  exact Or.inl (Walk.end_mem_support _)

private theorem p5Tree_edge_max_ne :
    ∀ a b : Fin 27, p5TreeAdjB a b = true → max a b ≠ 0 := by decide

private theorem p5Tree_edge_order :
    ∀ a b : Fin 27, p5TreeAdjB a b = true → (a < b ∧ p5Par b = a) ∨ (b < a ∧ p5Par a = b) := by
  decide

private theorem p5Tree_card_nonzero : Fintype.card {v : Fin 27 // v ≠ 0} + 1 = 27 := by decide

private theorem p5Tree_isTree : p5Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ⟨(p5ToRoot u).1.reverse.append (p5ToRoot v).1⟩⟩, ?_⟩
  let maxEnd : Sym2 (Fin 27) → Fin 27 := Sym2.lift ⟨max, fun a b ↦ max_comm a b⟩
  have hmax_mem : ∀ {e : Sym2 (Fin 27)}, e ∈ p5Tree.edgeSet → maxEnd e ≠ 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact p5Tree_edge_max_ne a b he
  let eEquiv : {v : Fin 27 // v ≠ 0} ≃ p5Tree.edgeSet :=
    { toFun := fun v ↦ ⟨s(p5Par v.1, v.1), p5Tree.mem_edgeSet.mpr (p5Tree_adj_par v.2)⟩
      invFun := fun e ↦ ⟨maxEnd e.1, hmax_mem e.2⟩
      left_inv := fun v ↦ by
        ext1
        change max (p5Par v.1) v.1 = v.1
        exact max_eq_right (le_of_lt (p5Par_lt v.2))
      right_inv := fun e ↦ by
        ext1
        obtain ⟨e_val, he⟩ := e
        induction e_val using Sym2.ind with
        | _ a b =>
          change s(p5Par (max a b), max a b) = s(a, b)
          rcases p5Tree_edge_order a b he with ⟨hab, hpb⟩ | ⟨hba, hpa⟩
          · rw [max_eq_right (le_of_lt hab), hpb]
          · rw [max_eq_left (le_of_lt hba), hpa, Sym2.eq_swap] }
  rw [← Nat.card_congr eEquiv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact p5Tree_card_nonzero

private theorem p5Tree_isChild_iff {p c : Fin 27} :
    p5Tree_isTree.IsChild 0 p c ↔ c ≠ 0 ∧ p5Par c = p := by
  constructor
  · intro hc
    have hc0 : c ≠ 0 := fun h0 ↦ by
      subst h0
      have hanc := hc.2
      rw [p5Tree_isTree.isAncestor_root_iff] at hanc
      subst hanc
      exact p5Tree.loopless.irrefl 0 hc.1
    have hpc : p5Tree_isTree.IsChild 0 (p5Par c) c := by
      rw [p5Tree_isTree.isChild_def, p5Tree_isTree.isAncestor_def,
        ← p5Tree_isTree.uniquePath_eq_of_isPath (p5ToRoot c).2.1]
      exact ⟨p5Tree_adj_par hc0, p5Tree_par_mem_toRoot hc0⟩
    exact ⟨hc0, (hc.unique_parent hpc).symm⟩
  · rintro ⟨hc0, rfl⟩
    rw [p5Tree_isTree.isChild_def, p5Tree_isTree.isAncestor_def,
      ← p5Tree_isTree.uniquePath_eq_of_isPath (p5ToRoot c).2.1]
    exact ⟨p5Tree_adj_par hc0, p5Tree_par_mem_toRoot hc0⟩

private theorem p5Tree_treeParent_eq {v : Fin 27} (hv : v ≠ 0) :
    p5Tree_isTree.treeParent 0 v = p5Par v :=
  p5Tree_isTree.isAncestor_treeParent_of_isChild (p5Tree_isChild_iff.mpr ⟨hv, rfl⟩)

private def p5IsAncAux : ℕ → Fin 27 → Fin 27 → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
    if u == v then true else if v == 0 then false else p5IsAncAux k u (p5Par v)

private def p5IsAncB (u v : Fin 27) : Bool :=
  p5IsAncAux v.1 u v

private theorem p5IsAncAux_eq_of_le :
    ∀ (k : ℕ) (u v : Fin 27), v.1 ≤ k → p5IsAncAux k u v = p5IsAncB u v
  | 0, u, v, hk => by
    have hv : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hv; rfl
  | k + 1, u, v, hk => by
    by_cases hv : v = 0
    · subst hv; by_cases hu : u = 0 <;> simp [p5IsAncB, p5IsAncAux, hu]
    · have hvpos : 0 < v.1 := Fin.pos_iff_ne_zero.mpr hv
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
      have hlt : (p5Par v).1 ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le (p5Par_lt hv) hk)
      have hlt_m : (p5Par v).1 ≤ m :=
        Nat.le_of_lt_succ (hm ▸ (p5Par_lt hv : (p5Par v).1 < v.1))
      have heq_rhs : p5IsAncAux v.1 u v = p5IsAncAux (m + 1) u v := by congr 1
      change p5IsAncAux (k + 1) u v = p5IsAncAux v.1 u v
      rw [heq_rhs, p5IsAncAux, p5IsAncAux]
      by_cases huv : u = v
      · simp [huv]
      · rw [ite_eq_right (by simp [huv]), ite_eq_right (by simp [hv]),
          ite_eq_right (by simp [huv]), ite_eq_right (by simp [hv])]
        exact (p5IsAncAux_eq_of_le k u (p5Par v) hlt).trans
          (p5IsAncAux_eq_of_le m u (p5Par v) hlt_m).symm

private theorem p5Tree_isAncestor_iff (u v : Fin 27) :
    p5Tree_isTree.IsAncestor 0 u v ↔ p5IsAncB u v = true := by
  suffices h : ∀ k : ℕ, ∀ v : Fin 27, v.1 ≤ k →
      (p5Tree_isTree.IsAncestor 0 u v ↔ p5IsAncAux k u v = true) by
    exact (h v.1 v le_rfl)
  intro k
  induction k with
  | zero =>
    intro v hk
    have hv : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hv; rw [p5Tree_isTree.isAncestor_root_iff]; simp [p5IsAncAux]
  | succ k ih =>
    intro v hk
    by_cases hv : v = 0
    · subst hv; rw [p5Tree_isTree.isAncestor_root_iff]; simp [p5IsAncAux]
    · rw [p5Tree_isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv, p5Tree_treeParent_eq hv]
      have hlt : (p5Par v).1 ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le (p5Par_lt hv) hk)
      rw [ih (p5Par v) hlt, p5IsAncAux]
      by_cases huv : u = v
      · simp [huv]
      · rw [ite_eq_right (by simp [huv]), ite_eq_right (by simp [hv])]; simp [huv]

private theorem p5Depth_par_add_one : ∀ x : Fin 27, x ≠ 0 → p5Depth (p5Par x) + 1 = p5Depth x := by
  decide

private theorem p5Tree_vertexLength_eq (v : Fin 27) :
    p5Tree.vertexLength 0 v = p5Depth v := by
  suffices h : ∀ k : ℕ, ∀ v : Fin 27, v.1 ≤ k → p5Tree.vertexLength 0 v = p5Depth v from
    h v.1 v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hk; have hv : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk); subst hv; simp [p5Depth]
  | succ k ih =>
    intro v hk
    by_cases hv : v = 0
    · subst hv; simp [p5Depth]
    · have hlen := p5Tree_isTree.vertexLength_treeParent_add_one (o := 0) hv
      rw [p5Tree_treeParent_eq hv] at hlen
      have hih := ih (p5Par v) (Nat.le_of_lt_succ (lt_of_lt_of_le (p5Par_lt hv) hk))
      have hdp := p5Depth_par_add_one v hv
      omega

private def p5IsLeafB (v : Fin 27) : Bool :=
  v != 0 && !(Finset.univ.filter fun c : Fin 27 ↦ c != 0 && p5Par c == v).Nonempty

private theorem p5Tree_isNonRootLeaf_iff {v : Fin 27} :
    SimpleGraph.PlacementCopRobber.IsNonRootLeaf p5Tree_isTree 0 v ↔ p5IsLeafB v = true := by
  rw [SimpleGraph.PlacementCopRobber.isNonRootLeaf_iff_forall_not_isChild]
  simp only [p5IsLeafB, p5Tree_isChild_iff, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hv, hnc⟩
    refine ⟨hv, ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty,
      Finset.filter_eq_empty_iff]
    intro c _
    simp only [beq_iff_eq]
    exact fun hc ↦ hnc c hc
  · rintro ⟨hv, hne⟩
    refine ⟨hv, fun c hc ↦ ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty,
      Finset.filter_eq_empty_iff] at hne
    have hfalse := hne (Finset.mem_univ c)
    simp only [beq_iff_eq] at hfalse
    exact hfalse hc

private def p5EdgeB (x y : Fin 5) : Bool :=
  x == y || x.1 + 1 == y.1 || y.1 + 1 == x.1

private def p5Sym2EdgeB : Sym2 (Fin 5) → Bool :=
  Sym2.lift ⟨p5EdgeB, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩

private def p5EdgesH : Finset (Sym2 (Fin 5)) :=
  Finset.univ.filter fun e : Sym2 (Fin 5) ↦ p5Sym2EdgeB e = true

private theorem p5_mem_edgeSet_iff (e : Sym2 (Fin 5)) :
    e ∈ E(loopClosure (pathGraph 5)) ↔ e ∈ p5EdgesH := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet_loopClosure_iff, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet,
      pathGraph_adj]
    fin_cases x <;> fin_cases y <;> decide

private theorem p5_inc_iff (e : Sym2 (Fin 5)) (v : Fin 5) :
    (loopClosure (pathGraph 5)).Inc e v ↔ e ∈ p5EdgesH ∧ v ∈ e := by
  rw [loopClosure_inc_iff_mem_edgeSet, p5_mem_edgeSet_iff]

private def p5EdgeBoundaryFS (F : Finset (Sym2 (Fin 5))) : Finset (Fin 5) :=
  Finset.univ.filter fun v ↦
    (∃ e ∈ F, e ∈ p5EdgesH ∧ v ∈ e) ∧ (∃ e' ∈ p5EdgesH \ F, v ∈ e')

private theorem p5_mem_edgeBoundary_iff {F : Finset (Sym2 (Fin 5))} {v : Fin 5} :
    v ∈ edgeBoundary (loopClosure (pathGraph 5)) (F : Set (Sym2 (Fin 5))) ↔
      v ∈ p5EdgeBoundaryFS F := by
  rw [mem_edgeBoundary_iff_sdiff]
  simp only [mem_sdiff, Finset.mem_coe, p5_mem_edgeSet_iff, p5_inc_iff, p5EdgeBoundaryFS,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, heF, e', ⟨he'H, he'F⟩, ⟨heH, hve⟩, ⟨_, hve'⟩⟩
    exact ⟨⟨e, heF, heH, hve⟩, ⟨e', Finset.mem_sdiff.mpr ⟨he'H, he'F⟩, hve'⟩⟩
  · rintro ⟨⟨e, heF, heH, hve⟩, ⟨e', he', hve'⟩⟩
    obtain ⟨he'H, he'F⟩ := Finset.mem_sdiff.mp he'
    exact ⟨e, heF, e', ⟨he'H, he'F⟩, ⟨heH, hve⟩, ⟨he'H, hve'⟩⟩

private theorem p5H_isLink {a b : Fin 5} (hadj : (pathGraph 5).Adj a b) :
    (loopClosure (pathGraph 5)).IsLink s(a, b) a b :=
  loopClosure_isLink_iff.mpr ⟨rfl, Or.inr hadj⟩

private theorem p5_walk_from_zero (x : Fin 5) :
    Nonempty ((loopClosure (pathGraph 5)).Walk 0 x) := by
  have h01 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 0 1)
  have h12 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 1 2)
  have h23 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 2 3)
  have h34 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 3 4)
  fin_cases x
  · exact ⟨.nil⟩
  · exact ⟨.cons s(0, 1) h01 .nil⟩
  · exact ⟨.cons s(0, 1) h01 (.cons s(1, 2) h12 .nil)⟩
  · exact ⟨.cons s(0, 1) h01 (.cons s(1, 2) h12 (.cons s(2, 3) h23 .nil))⟩
  · exact ⟨.cons s(0, 1) h01 (.cons s(1, 2) h12 (.cons s(2, 3) h23 (.cons s(3, 4) h34 .nil)))⟩

private theorem p5H_walk_all (u v : Fin 5) :
    Nonempty ((loopClosure (pathGraph 5)).Walk u v) := by
  obtain ⟨p⟩ := p5_walk_from_zero u
  obtain ⟨q⟩ := p5_walk_from_zero v
  exact ⟨p.reverse.append q⟩

private theorem p5H_edgeSet_component_eq (C : (loopClosure (pathGraph 5)).ConnectedComponent) :
    E(C.1) = E(loopClosure (pathGraph 5)) := by
  let H := loopClosure (pathGraph 5)
  obtain ⟨w, hw⟩ := C.property.nonempty
  have hwalk_mem : ∀ {a b : Fin 5}, H.Walk a b → a ∈ V(C.1) → b ∈ V(C.1) := by
    intro a b p
    induction p with
    | nil => exact fun ha ↦ ha
    | @cons a b c e hlink _ ih =>
      intro ha
      have heC : e ∈ E(C.1) := C.property.isClosedSubgraph.closed hlink.inc_left ha
      obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet heC
      have hb_mem : b ∈ V(C.1) := by
        rcases hlink.symm.left_eq_or_eq (hxy.mono C.property.le) with rfl | rfl
        · exact hxy.left_mem
        · exact hxy.right_mem
      exact ih hb_mem
  refine Subset.antisymm C.property.le.edgeSet_mono fun e he ↦ ?_
  obtain ⟨a, _, hab⟩ := H.exists_isLink_of_mem_edgeSet he
  obtain ⟨p⟩ := p5H_walk_all w a
  exact C.property.isClosedSubgraph.closed hab.inc_left (hwalk_mem p hw)

private theorem p5_edgeBoundary_empty_iff {F : Set (Sym2 (Fin 5))}
    (hFE : F ⊆ E(loopClosure (pathGraph 5)))
    (hbd : edgeBoundary (loopClosure (pathGraph 5)) F = ∅) :
    F = ∅ ∨ F = E(loopClosure (pathGraph 5)) := by
  let H := loopClosure (pathGraph 5)
  by_cases hne : F.Nonempty
  · right
    refine Subset.antisymm hFE ?_
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨u₀, _, hlink₀⟩ := H.exists_isLink_of_mem_edgeSet (hFE he₀)
    have hstep : ∀ {x : Fin 5}, (∃ e ∈ F, H.Inc e x) → ∀ e', H.Inc e' x → e' ∈ F := by
      intro x ⟨e, heF, hinc⟩ e' hinc'
      by_contra he'F
      have hx_bd : x ∈ edgeBoundary H F :=
        mem_edgeBoundary_iff.mpr ⟨e, heF, e', he'F, hinc, hinc'⟩
      rw [hbd] at hx_bd
      exact hx_bd
    have hwalk_reach : ∀ {a b : Fin 5}, H.Walk a b →
        (∃ e ∈ F, H.Inc e a) → ∃ e ∈ F, H.Inc e b := by
      intro a b p
      induction p with
      | nil => exact fun ha ↦ ha
      | @cons a b c e hlink _ ih =>
        intro ha
        exact ih ⟨e, hstep ha e hlink.inc_left, hlink.inc_right⟩
    intro e' he'
    obtain ⟨a, _, hab⟩ := H.exists_isLink_of_mem_edgeSet he'
    obtain ⟨p⟩ := p5H_walk_all u₀ a
    exact hstep (hwalk_reach p ⟨e₀, he₀, hlink₀.inc_left⟩) e' hab.inc_left
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

private theorem p5_edgeComponent_of_closed_block {X S : Finset (Fin 5)}
    (hdisj : Disjoint S X)
    (hclosed : ∀ a ∈ S, ∀ b : Fin 5, b ∉ X → (loopClosure (pathGraph 5)).Adj a b → b ∈ S)
    (hconn : ∀ a ∈ S, ∀ b ∈ S,
      ∃ p : (loopClosure (pathGraph 5)).Walk a b, ∀ w ∈ p.support, w ∉ X)
    {e : Sym2 (Fin 5)} (heH : e ∈ p5EdgesH) {u : Fin 5} (huS : u ∈ S) (hue : u ∈ e) :
    edgeComponent (loopClosure (pathGraph 5)) (X : Set (Fin 5)) e =
      ((p5EdgesH.filter fun e' ↦ ∃ w ∈ S, w ∈ e' : Finset (Sym2 (Fin 5))) :
        Set (Sym2 (Fin 5))) := by
  let H := loopClosure (pathGraph 5)
  have hu_inc : H.Inc e u := (p5_inc_iff e u).mpr ⟨heH, hue⟩
  have huX : u ∉ (X : Set (Fin 5)) := Finset.disjoint_left.mp hdisj huS
  have hwalk_S : ∀ {a b : Fin 5} (p : H.Walk a b), a ∈ S → (∀ w ∈ p.support, w ∉ X) → b ∈ S := by
    intro a b p
    induction p with
    | nil => exact fun ha _ ↦ ha
    | @cons a b c f hlink _ ih =>
      intro haS hp
      have hbX : b ∉ X := hp b (by simp [Graph.Walk.support_cons])
      exact ih (hclosed a haS b hbX hlink.adj)
        (fun w hw ↦ hp w (by simp [Graph.Walk.support_cons, hw]))
  ext e'
  rw [mem_edgeComponent_iff_exists_walk, Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨x, y, hinc_x, hinc_y, hxX, _, p, hp⟩)
    · exact ⟨heH, u, huS, hue⟩
    · have hxS : x ∈ S := by
        obtain ⟨a, ha⟩ := hu_inc
        rcases hinc_x.eq_or_eq_of_isLink ha with rfl | rfl
        · exact huS
        · exact hclosed u huS x (by simpa using hxX) ha.adj
      have hyS : y ∈ S := hwalk_S p hxS (fun w hw ↦ by simpa using hp w hw)
      obtain ⟨he'H, hye'⟩ := (p5_inc_iff e' y).mp hinc_y
      exact ⟨he'H, y, hyS, hye'⟩
  · rintro ⟨he'H, w, hwS, hwe'⟩
    have hwX : w ∉ (X : Set (Fin 5)) := Finset.disjoint_left.mp hdisj hwS
    obtain ⟨p, hp⟩ := hconn u huS w hwS
    exact Or.inr ⟨u, w, hu_inc, (p5_inc_iff e' w).mpr ⟨he'H, hwe'⟩, huX, hwX, p, hp⟩

private def p5EdgeCompFS (X : Finset (Fin 5)) (e : Sym2 (Fin 5)) : Finset (Sym2 (Fin 5)) :=
  if e ∉ p5EdgesH then ∅
  else if ∀ v : Fin 5, v ∈ e → v ∈ X then {e}
  else if X == ∅ then p5EdgesH
  else if X == {2} then
    if ∃ u ∈ ({0, 1} : Finset (Fin 5)), u ∈ e then
      p5EdgesH.filter fun e' ↦ ∃ w ∈ ({0, 1} : Finset (Fin 5)), w ∈ e'
    else p5EdgesH.filter fun e' ↦ ∃ w ∈ ({3, 4} : Finset (Fin 5)), w ∈ e'
  else if X == ({1, 2} : Finset (Fin 5)) && (0 : Fin 5) ∈ e then
    p5EdgesH.filter fun e' ↦ (0 : Fin 5) ∈ e'
  else if X == ({2, 3} : Finset (Fin 5)) && (4 : Fin 5) ∈ e then
    p5EdgesH.filter fun e' ↦ (4 : Fin 5) ∈ e'
  else ∅

private theorem p5_edgeComponent_captured {X : Finset (Fin 5)} {e : Sym2 (Fin 5)}
    (heH : e ∈ p5EdgesH) (hcap : ∀ v : Fin 5, v ∈ e → v ∈ X) :
    edgeComponent (loopClosure (pathGraph 5)) (X : Set (Fin 5)) e =
      (p5EdgeCompFS X e : Set (Sym2 (Fin 5))) := by
  rw [edgeComponent_eq_singleton_of_captured ((p5_mem_edgeSet_iff e).mpr heH)
    fun v hv ↦ hcap v ((p5_inc_iff e v).mp hv).2]
  rw [p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_left hcap]
  simp

private theorem p5_edgeComponent_empty {e : Sym2 (Fin 5)} (heH : e ∈ p5EdgesH) :
    edgeComponent (loopClosure (pathGraph 5)) ((∅ : Finset (Fin 5)) : Set (Fin 5)) e =
      (p5EdgeCompFS ∅ e : Set (Sym2 (Fin 5))) := by
  have hncap : ¬ ∀ v : Fin 5, v ∈ e → v ∈ (∅ : Finset (Fin 5)) := by
    intro h
    induction e using Sym2.ind with
    | _ x y => exact absurd (h x (Sym2.mem_mk_left x y)) (Finset.notMem_empty x)
  obtain ⟨u, hue⟩ : ∃ u : Fin 5, u ∈ e := by
    induction e using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  rw [p5_edgeComponent_of_closed_block (X := ∅) (S := Finset.univ)
    (Finset.disjoint_empty_right _)
    (fun _ _ b _ _ ↦ Finset.mem_univ b)
    (fun a _ b _ ↦ by obtain ⟨p⟩ := p5H_walk_all a b; exact ⟨p, fun _ _ ↦ by simp⟩)
    heH (Finset.mem_univ u) hue]
  have hfe : p5EdgesH.filter (fun e' ↦ ∃ w ∈ (Finset.univ : Finset (Fin 5)), w ∈ e') =
      p5EdgesH := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; induction e' using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  rw [hfe, p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_right hncap]
  simp

private theorem p5_adj_closed01 :
    ∀ a ∈ ({0, 1} : Finset (Fin 5)), ∀ b : Fin 5, b ∉ ({2} : Finset (Fin 5)) →
      (a = b ∨ (pathGraph 5).Adj a b) → b ∈ ({0, 1} : Finset (Fin 5)) := by
  intro a ha b hb hadj; rw [pathGraph_adj] at hadj; revert a ha b hb hadj; decide

private theorem p5_adj_closed34 :
    ∀ a ∈ ({3, 4} : Finset (Fin 5)), ∀ b : Fin 5, b ∉ ({2} : Finset (Fin 5)) →
      (a = b ∨ (pathGraph 5).Adj a b) → b ∈ ({3, 4} : Finset (Fin 5)) := by
  intro a ha b hb hadj; rw [pathGraph_adj] at hadj; revert a ha b hb hadj; decide

private theorem p5_adj_closed0 :
    ∀ a ∈ ({0} : Finset (Fin 5)), ∀ b : Fin 5, b ∉ ({1, 2} : Finset (Fin 5)) →
      (a = b ∨ (pathGraph 5).Adj a b) → b ∈ ({0} : Finset (Fin 5)) := by
  intro a ha b hb hadj; rw [pathGraph_adj] at hadj; revert a ha b hb hadj; decide

private theorem p5_adj_closed4 :
    ∀ a ∈ ({4} : Finset (Fin 5)), ∀ b : Fin 5, b ∉ ({2, 3} : Finset (Fin 5)) →
      (a = b ∨ (pathGraph 5).Adj a b) → b ∈ ({4} : Finset (Fin 5)) := by
  intro a ha b hb hadj; rw [pathGraph_adj] at hadj; revert a ha b hb hadj; decide

private theorem p5_edgeComponent_two {e : Sym2 (Fin 5)} (heH : e ∈ p5EdgesH) :
    edgeComponent (loopClosure (pathGraph 5)) (({2} : Finset (Fin 5)) : Set (Fin 5)) e =
      (p5EdgeCompFS {2} e : Set (Sym2 (Fin 5))) := by
  have h01 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 0 1)
  have h34 := p5H_isLink (by simp [pathGraph_adj] : (pathGraph 5).Adj 3 4)
  by_cases hcap : ∀ v : Fin 5, v ∈ e → v ∈ ({2} : Finset (Fin 5))
  · exact p5_edgeComponent_captured heH hcap
  · have hconn01 : ∀ a ∈ ({0, 1} : Finset (Fin 5)), ∀ b ∈ ({0, 1} : Finset (Fin 5)),
        ∃ p : (loopClosure (pathGraph 5)).Walk a b,
          ∀ w ∈ p.support, w ∉ ({2} : Finset (Fin 5)) := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨.nil, by simp⟩
      · rw [Finset.mem_singleton] at hb; subst hb; exact ⟨.cons s(0, 1) h01 .nil, by simp⟩
      · rw [Finset.mem_singleton] at ha; subst ha; exact ⟨.cons s(0, 1) h01.symm .nil, by simp⟩
      · rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact ⟨.nil, by simp⟩
    have hconn34 : ∀ a ∈ ({3, 4} : Finset (Fin 5)), ∀ b ∈ ({3, 4} : Finset (Fin 5)),
        ∃ p : (loopClosure (pathGraph 5)).Walk a b,
          ∀ w ∈ p.support, w ∉ ({2} : Finset (Fin 5)) := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨.nil, by simp⟩
      · rw [Finset.mem_singleton] at hb; subst hb; exact ⟨.cons s(3, 4) h34 .nil, by simp⟩
      · rw [Finset.mem_singleton] at ha; subst ha; exact ⟨.cons s(3, 4) h34.symm .nil, by simp⟩
      · rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact ⟨.nil, by simp⟩
    by_cases h01_e : ∃ u ∈ ({0, 1} : Finset (Fin 5)), u ∈ e
    · obtain ⟨u, huS, hue⟩ := h01_e
      rw [p5_edgeComponent_of_closed_block (X := {2}) (S := {0, 1}) (by decide)
        (fun a ha b hb hadj ↦ p5_adj_closed01 a ha b hb (loopClosure_adj_iff.mp hadj))
        hconn01 heH huS hue]
      rw [p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_right hcap]
      have h01_mem : ∃ u ∈ ({0, 1} : Finset (Fin 5)), u ∈ e := ⟨u, huS, hue⟩
      rw [ite_eq_right (by decide : ¬ (({2} : Finset (Fin 5)) == ∅) = true),
        ite_eq_left (by decide : (({2} : Finset (Fin 5)) == {2}) = true), ite_eq_left h01_mem]
    · have h34_e : ∃ u ∈ ({3, 4} : Finset (Fin 5)), u ∈ e := by
        push Not at hcap; obtain ⟨u, hue, hu2⟩ := hcap
        fin_cases u
        · exact (h01_e ⟨0, by decide, hue⟩).elim
        · exact (h01_e ⟨1, by decide, hue⟩).elim
        · exact (hu2 (by decide)).elim
        · exact ⟨3, by decide, hue⟩
        · exact ⟨4, by decide, hue⟩
      obtain ⟨u, huS, hue⟩ := h34_e
      rw [p5_edgeComponent_of_closed_block (X := {2}) (S := {3, 4}) (by decide)
        (fun a ha b hb hadj ↦ p5_adj_closed34 a ha b hb (loopClosure_adj_iff.mp hadj))
        hconn34 heH huS hue]
      rw [p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_right hcap]
      rw [ite_eq_right (by decide : ¬ (({2} : Finset (Fin 5)) == ∅) = true),
        ite_eq_left (by decide : (({2} : Finset (Fin 5)) == {2}) = true), ite_eq_right h01_e]

private theorem p5_edgeComponent_one_two {e : Sym2 (Fin 5)} (heH : e ∈ p5EdgesH)
    (h012 : ∀ v : Fin 5, v ∈ e → v ∈ ({1, 2} : Finset (Fin 5)) ∨ v = 0) :
    edgeComponent (loopClosure (pathGraph 5)) (({1, 2} : Finset (Fin 5)) : Set (Fin 5)) e =
      (p5EdgeCompFS {1, 2} e : Set (Sym2 (Fin 5))) := by
  by_cases hcap : ∀ v : Fin 5, v ∈ e → v ∈ ({1, 2} : Finset (Fin 5))
  · exact p5_edgeComponent_captured heH hcap
  · have h0 : (0 : Fin 5) ∈ e := by
      push Not at hcap; obtain ⟨v, hve, hv⟩ := hcap
      rcases h012 v hve with hv12 | rfl
      · exact (hv hv12).elim
      · exact hve
    rw [p5_edgeComponent_of_closed_block (X := {1, 2}) (S := {0}) (by decide)
      (fun a ha b hb hadj ↦ p5_adj_closed0 a ha b hb (loopClosure_adj_iff.mp hadj))
      (fun a ha b hb ↦ by
        rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact ⟨.nil, by simp⟩)
      heH (Finset.mem_singleton_self 0) h0]
    have hfilt : (p5EdgesH.filter fun e' ↦ ∃ w ∈ ({0} : Finset (Fin 5)), w ∈ e') =
        p5EdgesH.filter fun e' ↦ (0 : Fin 5) ∈ e' := by ext e'; simp
    rw [hfilt, p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_right hcap]
    simp [h0]

private theorem p5_edgeComponent_two_three {e : Sym2 (Fin 5)} (heH : e ∈ p5EdgesH)
    (h234 : ∀ v : Fin 5, v ∈ e → v ∈ ({2, 3} : Finset (Fin 5)) ∨ v = 4) :
    edgeComponent (loopClosure (pathGraph 5)) (({2, 3} : Finset (Fin 5)) : Set (Fin 5)) e =
      (p5EdgeCompFS {2, 3} e : Set (Sym2 (Fin 5))) := by
  by_cases hcap : ∀ v : Fin 5, v ∈ e → v ∈ ({2, 3} : Finset (Fin 5))
  · exact p5_edgeComponent_captured heH hcap
  · have h4 : (4 : Fin 5) ∈ e := by
      push Not at hcap; obtain ⟨v, hve, hv⟩ := hcap
      rcases h234 v hve with hv23 | rfl
      · exact (hv hv23).elim
      · exact hve
    rw [p5_edgeComponent_of_closed_block (X := {2, 3}) (S := {4}) (by decide)
      (fun a ha b hb hadj ↦ p5_adj_closed4 a ha b hb (loopClosure_adj_iff.mp hadj))
      (fun a ha b hb ↦ by
        rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact ⟨.nil, by simp⟩)
      heH (Finset.mem_singleton_self 4) h4]
    have hfilt : (p5EdgesH.filter fun e' ↦ ∃ w ∈ ({4} : Finset (Fin 5)), w ∈ e') =
        p5EdgesH.filter fun e' ↦ (4 : Fin 5) ∈ e' := by ext e'; simp
    rw [hfilt, p5EdgeCompFS, ite_eq_right (not_not.mpr heH), ite_eq_right hcap]
    rw [ite_eq_right (by decide : ¬ (({2, 3} : Finset (Fin 5)) == ∅) = true),
      ite_eq_right (by decide : ¬ (({2, 3} : Finset (Fin 5)) == {2}) = true),
      ite_eq_right (fun h ↦ by
        rw [Bool.and_eq_true] at h
        exact absurd h.1 (by decide : ¬ (({2, 3} : Finset (Fin 5)) == {1, 2}) = true)),
      ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨by decide, by simp [h4]⟩)]

private def p5BagFS (t : Fin 27) : Finset (Fin 5) :=
  match t.1 with
  | 0 | 7 => ∅
  | 1 | 2 | 13 | 14 => {2}
  | 3 | 5 | 6 | 16 | 20 | 21 => {2, 3}
  | 4 | 8 | 9 | 15 | 17 | 18 => {1, 2}
  | 10 | 11 | 12 | 19 | 23 | 24 => {0, 1, 2}
  | 22 | 25 | 26 => {2, 3, 4}
  | _ => ∅

private def p5DownCone (c : Fin 27) : Finset (Sym2 (Fin 5)) :=
  match c.1 with
  | 1 | 13 => p5EdgesH
  | 2 | 14 => {s(2, 2)}
  | 3 | 16 => {s(2, 3), s(3, 3), s(3, 4), s(4, 4)}
  | 4 | 15 => {s(0, 0), s(0, 1), s(1, 1), s(1, 2)}
  | 5 | 20 => {s(2, 3)}
  | 6 | 21 => {s(3, 3)}
  | 7 | 22 => {s(3, 4), s(4, 4)}
  | 8 | 17 => {s(1, 1)}
  | 9 | 18 => {s(1, 2)}
  | 10 | 19 => {s(0, 0), s(0, 1)}
  | 11 | 23 => {s(0, 0)}
  | 12 | 24 => {s(0, 1)}
  | 25 => {s(3, 4)}
  | 26 => {s(4, 4)}
  | _ => ∅

private def p5ConeFS (u v : Fin 27) : Finset (Sym2 (Fin 5)) :=
  if v != 0 && p5Par v == u then p5DownCone v
  else if u != 0 && p5Par u == v then
    if u == 7 then ∅ else p5EdgesH \ p5DownCone u
  else ∅

private def p5IsPlace (t : Fin 27) : Bool :=
  match t.1 with
  | 1 | 3 | 4 | 10 | 13 | 15 | 16 | 19 | 22 => true
  | _ => false

private def p5PlacedVertex (t : Fin 27) : Option (Fin 5) :=
  match t.1 with
  | 1 | 13 => some 2
  | 3 | 16 => some 3
  | 4 | 15 => some 1
  | 10 | 19 => some 0
  | 22 => some 4
  | _ => none

-- Decidable finite verification helpers for `p5StrategyTree`.
private theorem p5_downCone_sub_edgesH : ∀ s : Fin 27, ∀ e ∈ p5DownCone s, e ∈ p5EdgesH := by
  decide
private theorem p5_downCone_in_234 : ∀ s : Fin 27, s = 3 ∨ s = 16 →
    ∀ e ∈ p5DownCone s, ∀ v : Fin 5, v ∈ e → v ∈ ({2, 3} : Finset (Fin 5)) ∨ v = 4 := by decide
private theorem p5_downCone_in_120 : ∀ s : Fin 27, s = 4 ∨ s = 15 →
    ∀ e ∈ p5DownCone s, ∀ v : Fin 5, v ∈ e → v ∈ ({1, 2} : Finset (Fin 5)) ∨ v = 0 := by decide
private theorem p5_downCone_captured_bag : ∀ s : Fin 27, s = 10 ∨ s = 19 ∨ s = 22 →
    ∀ e ∈ p5DownCone s, ∀ v : Fin 5, v ∈ e → v ∈ p5BagFS s := by decide
private theorem p5_child_downCone_in_234 : ∀ s c : Fin 27, s = 3 ∨ s = 16 → c ≠ 0 ∧ p5Par c = s →
    ∀ e ∈ p5DownCone c, ∀ v : Fin 5, v ∈ e → v ∈ ({2, 3} : Finset (Fin 5)) ∨ v = 4 := by decide
private theorem p5_child_downCone_in_120 : ∀ s c : Fin 27, s = 4 ∨ s = 15 → c ≠ 0 ∧ p5Par c = s →
    ∀ e ∈ p5DownCone c, ∀ v : Fin 5, v ∈ e → v ∈ ({1, 2} : Finset (Fin 5)) ∨ v = 0 := by decide
private theorem p5_child_downCone_captured : ∀ s c : Fin 27, s = 10 ∨ s = 19 ∨ s = 22 →
    c ≠ 0 ∧ p5Par c = s → ∀ e ∈ p5DownCone c, ∀ v : Fin 5, v ∈ e → v ∈ p5BagFS s := by decide
private theorem p5_leaf_ne_zero : ∀ x : Fin 27, p5IsLeafB x = true → x ≠ 0 := by decide
private theorem p5_leaf_cone_card_le :
    ∀ x : Fin 27, p5IsLeafB x = true → (p5ConeFS (p5Par x) x).card ≤ 1 := by decide
private theorem p5_leaf_back_sub :
    ∀ x : Fin 27, p5IsLeafB x = true → ∀ e ∈ p5ConeFS x (p5Par x), e ∈ p5EdgesH := by decide
private theorem p5_internal_sub : ∀ x : Fin 27, p5IsLeafB x = false →
    ∀ u : Fin 27, p5TreeAdjB x u = true → ∀ e ∈ p5ConeFS x u, e ∈ p5EdgesH := by decide
private theorem p5_internal_disj : ∀ x : Fin 27, p5IsLeafB x = false →
    ∀ u v : Fin 27, p5TreeAdjB x u = true → p5TreeAdjB x v = true → u ≠ v →
      ∀ e ∈ p5ConeFS x u, e ∉ p5ConeFS x v := by decide
private theorem p5_internal_union : ∀ x : Fin 27, p5IsLeafB x = false →
    ∀ e : Sym2 (Fin 5), (∃ u : Fin 27, p5TreeAdjB x u = true ∧ e ∈ p5ConeFS x u) ↔
      e ∈ p5EdgesH := by decide
private theorem p5_boundary_sub : ∀ x y : Fin 27, p5TreeAdjB x y = true →
    ∀ v ∈ p5EdgeBoundaryFS (p5ConeFS x y), v ∈ p5BagFS x := by decide
private theorem p5_edge_disj : ∀ x y : Fin 27, p5TreeAdjB x y = true →
    ∀ e ∈ p5ConeFS x y, e ∉ p5ConeFS y x := by decide
private theorem p5_bag_card_le : ∀ x : Fin 27, (p5BagFS x).card ≤ 3 := by decide
private theorem p5_anc_place_card_le : ∀ x : Fin 27, (Finset.univ.filter fun s : Fin 27 ↦
    s ≠ 0 ∧ p5IsAncB s x = true ∧ p5IsPlace s = true).card ≤ 5 := by decide
private theorem p5_leaf_bag_sub : ∀ x : Fin 27, p5IsLeafB x = true →
    ∀ v ∈ p5BagFS x, v ∈ p5BagFS (p5Par x) := by decide
private theorem p5_leaf_exact_dec : ∀ x : Fin 27, p5IsLeafB x = true → ∀ e : Sym2 (Fin 5),
    e ∈ p5ConeFS (p5Par x) x ∨ e ∈ p5ConeFS x (p5Par x) ↔ e ∈ p5EdgesH := by decide
private theorem p5_leaf_not_place_dec :
    ∀ x : Fin 27, p5IsLeafB x = true → p5IsPlace x = false := by decide
private theorem p5_leaf_down_nonempty :
    ∀ x : Fin 27, p5IsLeafB x = true → (p5DownCone x).Nonempty := by decide
private theorem p5_leaf_cone_eq_sing : ∀ x : Fin 27, p5IsLeafB x = true →
    ∀ e ∈ p5DownCone x, ∀ f : Sym2 (Fin 5), f ∈ p5ConeFS (p5Par x) x ↔ f = e := by decide
private theorem p5_leaf_captured_dec : ∀ x : Fin 27, p5IsLeafB x = true →
    ∀ e ∈ p5DownCone x, ∀ v : Fin 5, (e ∈ p5EdgesH ∧ v ∈ e) → v ∈ p5BagFS (p5Par x) := by decide
private theorem p5_place_exact_dec : ∀ p c : Fin 27, (c ≠ 0 ∧ p5Par c = p) → p5IsPlace c = true →
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS p c ∨ e ∈ p5ConeFS c p ↔ e ∈ p5EdgesH := by decide
private theorem p5_place_some :
    ∀ x : Fin 27, p5IsPlace x = true → (p5PlacedVertex x).isSome = true := by decide
private theorem p5_place_fresh : ∀ x : Fin 27, p5IsPlace x = true →
    ∀ v : Fin 5, p5PlacedVertex x = some v → v ∉ p5BagFS (p5Par x) := by decide
private theorem p5_place_bag_eq : ∀ x : Fin 27, p5IsPlace x = true →
    ∀ v : Fin 5, p5PlacedVertex x = some v →
      ∀ w : Fin 5, w ∈ p5BagFS x ↔ w = v ∨ w ∈ p5BagFS (p5Par x) := by decide
private theorem p5_nonPlace_sub_dec : ∀ p c : Fin 27, (c ≠ 0 ∧ p5Par c = p) →
    p5IsPlace c = false → ∀ v ∈ p5BagFS c, v ∈ p5BagFS p := by decide
private theorem p5_nonPlace_ssub_dec : ∀ p c : Fin 27, (c ≠ 0 ∧ p5Par c = p) →
    p5IsPlace c = false → p5IsLeafB c = false → p5BagFS c ≠ p5BagFS p := by decide
private theorem p5_branch_ne_zero : ∀ x : Fin 27, p5IsPlace x = true → x ≠ 0 := by decide
private theorem p5_branch_loop : ∀ x : Fin 27, p5IsPlace x = true →
    ∀ v : Fin 5, p5PlacedVertex x = some v → s(v, v) ∈ p5ConeFS (p5Par x) x := by decide
private theorem p5_internal_child_nonempty : ∀ s c : Fin 27, p5IsLeafB s = false →
    (c ≠ 0 ∧ p5Par c = s) → (p5ConeFS s c).Nonempty := by decide
private theorem p5_internal_child_cone_sub_edgesH : ∀ s c : Fin 27, p5IsLeafB s = false →
    (c ≠ 0 ∧ p5Par c = s) → ∀ e ∈ p5ConeFS s c, e ∈ p5EdgesH := by decide
private theorem p5_internal_cases : ∀ s : Fin 27, s ≠ 0 → p5IsLeafB s = false →
    s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 7 ∨ s = 10 ∨
      s = 13 ∨ s = 15 ∨ s = 16 ∨ s = 19 ∨ s = 22 := by decide
private theorem p5_internal_child_cone_eq_comp : ∀ s c : Fin 27, p5IsLeafB s = false →
    (c ≠ 0 ∧ p5Par c = s) → ∀ e ∈ p5ConeFS s c, ∀ f : Sym2 (Fin 5),
      f ∈ p5ConeFS s c ↔ f ∈ p5EdgeCompFS (p5BagFS s) e := by decide
private theorem p5_children_union_left : ∀ s : Fin 27, s ≠ 0 → p5IsLeafB s = false →
    ∀ c : Fin 27, (c ≠ 0 ∧ p5Par c = s) →
      ∀ f ∈ p5ConeFS s c, ∃ e ∈ p5DownCone s, f ∈ p5EdgeCompFS (p5BagFS s) e := by decide
private theorem p5_children_union_right : ∀ s : Fin 27, s ≠ 0 → p5IsLeafB s = false →
    ∀ e ∈ p5DownCone s, ∀ f ∈ p5EdgeCompFS (p5BagFS s) e,
      ∃ c : Fin 27, (c ≠ 0 ∧ p5Par c = s) ∧ f ∈ p5ConeFS s c := by decide
private theorem p5_incoming_sub_edgesH : ∀ p s : Fin 27, (s ≠ 0 ∧ p5Par s = p) →
    p5IsLeafB s = false → ∀ e ∈ p5ConeFS p s, e ∈ p5EdgesH := by decide
private theorem p5_incoming_uncaptured_dec : ∀ p s : Fin 27, (s ≠ 0 ∧ p5Par s = p) →
    p5IsLeafB s = false → ∀ e ∈ p5ConeFS p s, ¬ ∀ v : Fin 5, v ∈ e → v ∈ p5BagFS p := by decide

private theorem p5_edgeComponent_at_node {s : Fin 27} (hs0 : s ≠ 0) (hs_lf : p5IsLeafB s = false)
    {e : Sym2 (Fin 5)} (he : e ∈ p5DownCone s) :
    SimpleGraph.PlacementCopRobber.edgeComponent (loopClosure (pathGraph 5))
      (p5BagFS s : Set (Fin 5)) e =
      (p5EdgeCompFS (p5BagFS s) e : Set (Sym2 (Fin 5))) := by
  have heH : e ∈ p5EdgesH := p5_downCone_sub_edgesH s e he
  rcases p5_internal_cases s hs0 hs_lf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p5_edgeComponent_two heH
  · exact p5_edgeComponent_two_three heH (p5_downCone_in_234 3 (Or.inl rfl) e he)
  · exact p5_edgeComponent_one_two heH (p5_downCone_in_120 4 (Or.inl rfl) e he)
  · exact p5_edgeComponent_empty heH
  · exact p5_edgeComponent_captured heH (p5_downCone_captured_bag 10 (Or.inl rfl) e he)
  · exact p5_edgeComponent_two heH
  · exact p5_edgeComponent_one_two heH (p5_downCone_in_120 15 (Or.inr rfl) e he)
  · exact p5_edgeComponent_two_three heH (p5_downCone_in_234 16 (Or.inr rfl) e he)
  · exact p5_edgeComponent_captured heH (p5_downCone_captured_bag 19 (Or.inr (Or.inl rfl)) e he)
  · exact p5_edgeComponent_captured heH (p5_downCone_captured_bag 22 (Or.inr (Or.inr rfl)) e he)

private noncomputable def p5StrategyTree : StrategyTreeData (pathGraph 5) 3 5 where
  I := Fin 27
  finiteI := inferInstance
  T := p5Tree
  hT := p5Tree_isTree
  r := 0
  bag := fun t ↦ (p5BagFS t : Set (Fin 5))
  γ := fun u v ↦ (p5ConeFS u v : Set (Sym2 (Fin 5)))
  isPlace := p5IsPlace
  isBranching := p5IsPlace
  placedVertex := p5PlacedVertex
  preTD := by
    refine ⟨by simp [p5BagFS], ?_, ?_, ?_, ?_, ?_⟩
    · intro C
      refine ⟨1, p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩, ?_⟩
      rw [p5H_edgeSet_component_eq C]
      ext e
      rw [p5_mem_edgeSet_iff]
      simp [p5ConeFS, p5DownCone, p5Par]
    · intro ℓ hℓ
      rw [p5Tree_isNonRootLeaf_iff] at hℓ
      rw [p5Tree_treeParent_eq (p5_leaf_ne_zero ℓ hℓ)]
      refine ⟨?_, Finset.finite_toSet _⟩
      rw [Set.ncard_coe_finset]
      exact p5_leaf_cone_card_le ℓ hℓ
    · intro t
      by_cases hleaf : SimpleGraph.PlacementCopRobber.IsNonRootLeaf p5Tree_isTree 0 t
      · rw [SimpleGraph.PlacementCopRobber.isNodeConePartition_of_isNonRootLeaf hleaf,
          p5Tree_treeParent_eq (p5_leaf_ne_zero t (p5Tree_isNonRootLeaf_iff.mp hleaf))]
        intro e he
        rw [Finset.mem_coe] at he; rw [p5_mem_edgeSet_iff]
        exact p5_leaf_back_sub t (p5Tree_isNonRootLeaf_iff.mp hleaf) e he
      · rw [SimpleGraph.PlacementCopRobber.isNodeConePartition_of_not_isNonRootLeaf hleaf]
        have hleaf_f : p5IsLeafB t = false :=
          Bool.eq_false_iff.mpr fun h ↦ hleaf (p5Tree_isNonRootLeaf_iff.mpr h)
        refine ⟨fun u hu e he ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩
        · rw [Finset.mem_coe] at he; rw [p5_mem_edgeSet_iff]
          exact p5_internal_sub t hleaf_f u hu e he
        · dsimp only [Function.onFun]; rw [Set.disjoint_left]
          intro e heu hev
          exact p5_internal_disj t hleaf_f u v hu hv huv e heu hev
        · ext e
          simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, p5_mem_edgeSet_iff]
          exact p5_internal_union t hleaf_f e
    · intro t v hv
      rw [mem_nodePartBoundary_iff] at hv
      rcases hv with ⟨u, hadj, hbd⟩
      rw [p5_mem_edgeBoundary_iff] at hbd
      rw [Finset.mem_coe]
      exact p5_boundary_sub t u hadj v hbd
    · intro a b hadj
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      exact p5_edge_disj a b hadj
  width_le := by
    rw [SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_iff]
    intro t
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset]
    exact p5_bag_card_le t
  place_count_le := by
    intro t
    refine le_trans (Finset.card_le_card fun s hs ↦ ?_) (p5_anc_place_card_le t)
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.IsTree.mem_ancestorFinset_iff,
      Finset.mem_univ, true_and, p5Tree_isAncestor_iff] at hs ⊢
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  root_not_place := rfl
  leaf_bag_subset_parent := by
    intro ℓ hℓ
    rw [p5Tree_isNonRootLeaf_iff] at hℓ
    rw [p5Tree_treeParent_eq (p5_leaf_ne_zero ℓ hℓ)]
    exact Finset.coe_subset.mpr (p5_leaf_bag_sub ℓ hℓ)
  leaf_exact := by
    intro ℓ hℓ
    rw [p5Tree_isNonRootLeaf_iff] at hℓ
    rw [p5Tree_treeParent_eq (p5_leaf_ne_zero ℓ hℓ), SimpleGraph.PlacementCopRobber.isExactEdge_iff]
    ext e
    simp only [Set.mem_union, Finset.mem_coe, p5_mem_edgeSet_iff]
    exact p5_leaf_exact_dec ℓ hℓ e
  leaf_not_place := by
    intro ℓ hℓ
    rw [p5Tree_isNonRootLeaf_iff] at hℓ
    exact p5_leaf_not_place_dec ℓ hℓ
  leaf_cone_captured := by
    intro ℓ hℓ
    rw [p5Tree_isNonRootLeaf_iff] at hℓ
    rw [p5Tree_treeParent_eq (p5_leaf_ne_zero ℓ hℓ)]
    obtain ⟨e, he⟩ := p5_leaf_down_nonempty ℓ hℓ
    refine ⟨e, ?_, ?_⟩
    · ext f
      simp only [Finset.mem_coe, Set.mem_singleton_iff]
      exact p5_leaf_cone_eq_sing ℓ hℓ e he f
    · rw [SimpleGraph.PlacementCopRobber.isCapturedBy_iff]
      intro v hv
      rw [p5_inc_iff] at hv; rw [Finset.mem_coe]
      exact p5_leaf_captured_dec ℓ hℓ e he v hv
  place_exact := by
    intro p c hpc hc
    rw [p5Tree_isChild_iff] at hpc
    rw [SimpleGraph.PlacementCopRobber.isExactEdge_iff]
    ext e
    simp only [Set.mem_union, Finset.mem_coe, p5_mem_edgeSet_iff]
    exact p5_place_exact_dec p c hpc hc e
  place_spec := by
    intro p c hpc hc
    rw [p5Tree_isChild_iff] at hpc
    rcases hpc with ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (p5_place_some c hc)
    refine ⟨v, hv, ?_, ?_⟩
    · rw [Finset.mem_coe]; exact p5_place_fresh c hc v hv
    · ext w; simp only [Finset.mem_coe, Set.mem_insert_iff]; exact p5_place_bag_eq c hc v hv w
  nonPlace_subset := by
    intro p c hpc hc
    rw [p5Tree_isChild_iff] at hpc
    exact Finset.coe_subset.mpr (p5_nonPlace_sub_dec p c hpc hc)
  nonPlace_internal_ssubset := by
    intro p c hpc hc hnleaf
    rw [p5Tree_isChild_iff] at hpc
    have hleaf_f : p5IsLeafB c = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnleaf (p5Tree_isNonRootLeaf_iff.mpr h)
    exact Finset.coe_ssubset.mpr (Finset.ssubset_iff_subset_ne.mpr
      ⟨p5_nonPlace_sub_dec p c hpc hc, p5_nonPlace_ssub_dec p c hpc hc hleaf_f⟩)
  branching_iff := by
    intro t
    constructor
    · intro ht
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (p5_place_some t ht)
      refine ⟨ht, p5Par t, v, p5Tree_isChild_iff.mpr ⟨p5_branch_ne_zero t ht, rfl⟩, hv, ?_⟩
      rw [Finset.mem_coe]; exact p5_branch_loop t ht v hv
    · rintro ⟨ht, _⟩; exact ht
  child_cone_is_component := by
    intro s c hs_leaf hsc
    rw [p5Tree_isChild_iff] at hsc
    have hs_lf : p5IsLeafB s = false :=
      Bool.eq_false_iff.mpr fun h ↦ hs_leaf (p5Tree_isNonRootLeaf_iff.mpr h)
    obtain ⟨e, he⟩ := p5_internal_child_nonempty s c hs_lf hsc
    refine ⟨e, he, ?_⟩
    have heH : e ∈ p5EdgesH := p5_internal_child_cone_sub_edgesH s c hs_lf hsc e he
    have he_down : e ∈ p5DownCone c := by simpa [p5ConeFS, hsc.1, hsc.2] using he
    have hs_bag_eq :
        SimpleGraph.PlacementCopRobber.edgeComponent (loopClosure (pathGraph 5))
          (p5BagFS s : Set (Fin 5)) e =
          (p5EdgeCompFS (p5BagFS s) e : Set (Sym2 (Fin 5))) := by
      by_cases hs0 : s = 0
      · subst hs0; exact p5_edgeComponent_empty heH
      · rcases p5_internal_cases s hs0 hs_lf with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact p5_edgeComponent_two heH
        · exact p5_edgeComponent_two_three heH
            (p5_child_downCone_in_234 3 c (Or.inl rfl) hsc e he_down)
        · exact p5_edgeComponent_one_two heH
            (p5_child_downCone_in_120 4 c (Or.inl rfl) hsc e he_down)
        · exact p5_edgeComponent_empty heH
        · exact p5_edgeComponent_captured heH
            (p5_child_downCone_captured 10 c (Or.inl rfl) hsc e he_down)
        · exact p5_edgeComponent_two heH
        · exact p5_edgeComponent_one_two heH
            (p5_child_downCone_in_120 15 c (Or.inr rfl) hsc e he_down)
        · exact p5_edgeComponent_two_three heH
            (p5_child_downCone_in_234 16 c (Or.inr rfl) hsc e he_down)
        · exact p5_edgeComponent_captured heH
            (p5_child_downCone_captured 19 c (Or.inr (Or.inl rfl)) hsc e he_down)
        · exact p5_edgeComponent_captured heH
            (p5_child_downCone_captured 22 c (Or.inr (Or.inr rfl)) hsc e he_down)
    change (p5ConeFS s c : Set (Sym2 (Fin 5))) =
      SimpleGraph.PlacementCopRobber.edgeComponent (loopClosure (pathGraph 5))
        (p5BagFS s : Set (Fin 5)) e
    rw [hs_bag_eq]
    ext f
    simp only [Finset.mem_coe]
    exact p5_internal_child_cone_eq_comp s c hs_lf hsc e he f
  internal_children_union := by
    intro p s hps hs_leaf
    rw [p5Tree_isChild_iff] at hps
    have hs_lf : p5IsLeafB s = false :=
      Bool.eq_false_iff.mpr fun h ↦ hs_leaf (p5Tree_isNonRootLeaf_iff.mpr h)
    ext f
    simp only [Set.mem_iUnion, p5Tree_isTree.mem_children_iff, p5Tree_isChild_iff,
      Finset.mem_coe, exists_prop]
    have hcone_ps : p5ConeFS p s = p5DownCone s := by simp [p5ConeFS, hps.1, hps.2]
    change (∃ c : Fin 27, (c ≠ 0 ∧ p5Par c = s) ∧ f ∈ p5ConeFS s c) ↔
      ∃ e ∈ (p5ConeFS p s : Set (Sym2 (Fin 5))),
        f ∈ SimpleGraph.PlacementCopRobber.edgeComponent (loopClosure (pathGraph 5))
          (p5BagFS s : Set (Fin 5)) e
    rw [hcone_ps]
    constructor
    · rintro ⟨c, hcp, hf⟩
      obtain ⟨e, he, hfe⟩ := p5_children_union_left s hps.1 hs_lf c hcp f hf
      refine ⟨e, he, ?_⟩
      rw [p5_edgeComponent_at_node hps.1 hs_lf he]
      exact hfe
    · rintro ⟨e, he, hf⟩
      rw [p5_edgeComponent_at_node hps.1 hs_lf he, Finset.mem_coe] at hf
      exact p5_children_union_right s hps.1 hs_lf e he f hf
  internal_incoming_uncaptured := by
    intro p s hps hs_leaf e he hcap
    rw [p5Tree_isChild_iff] at hps
    have hs_lf : p5IsLeafB s = false :=
      Bool.eq_false_iff.mpr fun h ↦ hs_leaf (p5Tree_isNonRootLeaf_iff.mpr h)
    rw [SimpleGraph.PlacementCopRobber.isCapturedBy_iff] at hcap
    have heH : e ∈ p5EdgesH := p5_incoming_sub_edgesH p s hps hs_lf e he
    exact p5_incoming_uncaptured_dec p s hps hs_lf e he fun v hv ↦
      hcap v ((p5_inc_iff e v).mpr ⟨heH, hv⟩)

private theorem p5Depth_mono : ∀ a b : Fin 27, a ≤ b → p5Depth a ≤ p5Depth b := by decide

private theorem exactStepCones_eq_of_exact_children_adj {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n)
    {γ : S.I → S.I → Set (Sym2 V)}
    (hex : ∀ c : S.I, S.hT.IsChild S.r (bfs.equiv i) c →
      IsExactEdge (loopClosure G) γ (bfs.equiv i) c)
    {u v : S.I} (hadj : S.T.Adj u v) :
    exactStepCones G bfs i γ u v = γ u v := by
  classical
  let s := bfs.equiv i
  let F_fam := optStepChoice G S.hT S.r γ s
  have hvalid := SimpleGraph.PlacementCopRobber.isStepChoice_iff.mp
    (optStepChoice_valid G S.hT S.r γ s)
  have hF_zero : ∀ c : S.I, F_fam c = ∅ := fun c ↦ by
    by_cases hc : S.hT.IsChild S.r s c
    · have hsub := hvalid.2.1 c hc
      have heq := SimpleGraph.PlacementCopRobber.isExactEdge_iff.mp (hex c hc)
      rw [union_comm, heq, Set.sdiff_self] at hsub
      exact Set.eq_empty_of_subset_empty hsub
    · exact hvalid.1 c hc
  have hF_fun : F_fam = fun _ ↦ ∅ := funext hF_zero
  have hF_union : stepUnion S.hT S.r s F_fam = ∅ := by
    rw [hF_fun]; exact stepUnion_empty _ _ _
  have hcomp_zero : ∀ c : S.I, S.hT.IsChild S.r s c →
      stepComplement G S.hT S.r γ s F_fam c = ∅ := fun c hc ↦ by
    rw [stepComplement_def, hF_union, hF_zero c, union_comm (γ c s),
      SimpleGraph.PlacementCopRobber.isExactEdge_iff.mp (hex c hc), Set.sdiff_self,
      union_empty, sdiff_empty]
  by_cases hch : S.hT.children S.r s = ∅
  · rw [exactStepCones_of_children_empty G bfs i hch]
  · by_cases hus : u = bfs.equiv i
    · subst hus
      rw [exactStepCones_s G bfs i hch γ hadj]
      change candConesAt S.hT S.r s γ F_fam v = γ s v
      rw [hF_fun, candConesAt_empty]
    · by_cases hsc : S.hT.IsChild S.r s u
      · by_cases hvs : v = bfs.equiv i
        · subst hvs
          rw [exactStepCones_child_par G bfs i hch γ hsc]
          change γ u s ∪ stepComplement G S.hT S.r γ s F_fam u = γ u s
          rw [hcomp_zero u hsc, union_empty]
        · rw [exactStepCones_child_other G bfs i hch γ hsc hadj hvs]
          change γ u v \ stepComplement G S.hT S.r γ s F_fam u = γ u v
          rw [hcomp_zero u hsc, sdiff_empty]
      · by_cases hu_prev : u ∈ bfsSubtreeVerts bfs i.1
        · by_cases hv_par : v = S.hT.treeParent (bfs.equiv i) u
          · rw [hv_par, exactStepCones_prev_par G bfs i hch γ hu_prev hus]
            change γ u (S.hT.treeParent s u) ∪ stepUnion S.hT S.r s F_fam =
              γ u (S.hT.treeParent s u)
            rw [hF_union, union_empty]
          · rw [exactStepCones_prev_other G bfs i hch γ hu_prev hus hadj hv_par]
            change γ u v \ stepUnion S.hT S.r s F_fam = γ u v
            rw [hF_union, sdiff_empty]
        · have hu_not : u ∉ bfsSubtreeVerts bfs (i.1 + 1) := by
            rw [bfsSubtreeVerts_succ]; rintro (h | h)
            · exact hu_prev h
            · exact hsc (S.hT.mem_children_iff.mp h)
          rw [exactStepCones_of_notMem_succ G bfs i γ hu_not v]

private theorem p5_exact_at_0 : ∀ c : Fin 27, (c ≠ 0 ∧ p5Par c = 0) → ∀ e : Sym2 (Fin 5),
    e ∈ p5ConeFS 0 c ∨ e ∈ p5ConeFS c 0 ↔ e ∈ p5EdgesH := by decide
private theorem p5_exact_at_1 : ∀ c : Fin 27, (c ≠ 0 ∧ p5Par c = 1) → ∀ e : Sym2 (Fin 5),
    e ∈ p5ConeFS 1 c ∨ e ∈ p5ConeFS c 1 ↔ e ∈ p5EdgesH := by decide
private theorem p5_no_child_2 : ∀ c : Fin 27, ¬ (c ≠ 0 ∧ p5Par c = 2) := by decide

private theorem p5_exactSeqCones_three_adj
    (bfs : BfsOrder p5StrategyTree.hT p5StrategyTree.r) (hn : bfs.n = 27)
    (h0eq : bfs.equiv ⟨0, by omega⟩ = (0 : Fin 27))
    (h1eq : bfs.equiv ⟨1, by omega⟩ = (1 : Fin 27))
    (h2eq : bfs.equiv ⟨2, by omega⟩ = (2 : Fin 27))
    {u v : Fin 27} (hadj : p5Tree.Adj u v) :
    exactSeqCones p5StrategyTree bfs 3 u v = p5StrategyTree.γ u v := by
  let i₀ : Fin bfs.n := ⟨0, by omega⟩
  let i₁ : Fin bfs.n := ⟨1, by omega⟩
  let i₂ : Fin bfs.n := ⟨2, by omega⟩
  have h1 : ∀ {a b : Fin 27}, p5Tree.Adj a b →
      exactSeqCones p5StrategyTree bfs 1 a b = p5StrategyTree.γ a b := by
    intro a b hab
    have h1s := exactSeqCones_succ p5StrategyTree bfs i₀
    rw [show i₀.1 + 1 = 1 from rfl, exactSeqCones_zero] at h1s
    rw [h1s]
    refine exactStepCones_eq_of_exact_children_adj p5StrategyTree bfs i₀ ?_ hab
    intro c hc
    let c' : Fin 27 := c
    have hc0 : p5StrategyTree.hT.IsChild p5StrategyTree.r (0 : Fin 27) c := h0eq ▸ hc
    have hc' : p5Tree_isTree.IsChild 0 0 c' := hc0
    rw [p5Tree_isChild_iff] at hc'
    rw [isExactEdge_iff, h0eq]; ext e
    simp only [Set.mem_union, p5_mem_edgeSet_iff]
    exact p5_exact_at_0 c' hc' e
  have h2 : ∀ {a b : Fin 27}, p5Tree.Adj a b →
      exactSeqCones p5StrategyTree bfs 2 a b = p5StrategyTree.γ a b := by
    intro a b hab
    have h2s := exactSeqCones_succ p5StrategyTree bfs i₁
    rw [show i₁.1 + 1 = 2 from rfl] at h2s
    rw [h2s]
    refine (exactStepCones_eq_of_exact_children_adj p5StrategyTree bfs i₁ ?_
      hab).trans (h1 hab)
    intro c hc
    let c' : Fin 27 := c
    have hc1_init : p5StrategyTree.hT.IsChild p5StrategyTree.r (1 : Fin 27) c := h1eq ▸ hc
    have hc' : p5Tree_isTree.IsChild 0 1 c' := hc1_init
    have h1c : exactSeqCones p5StrategyTree bfs 1 (1 : Fin 27) c' =
        p5StrategyTree.γ (1 : Fin 27) c' := h1 hc'.adj
    have hc1 : exactSeqCones p5StrategyTree bfs 1 c' (1 : Fin 27) =
        p5StrategyTree.γ c' (1 : Fin 27) := h1 hc'.adj.symm
    rw [isExactEdge_iff, h1eq]
    change exactSeqCones p5StrategyTree bfs 1 (1 : Fin 27) c' ∪
      exactSeqCones p5StrategyTree bfs 1 c' (1 : Fin 27) = E(loopClosure (pathGraph 5))
    rw [h1c, hc1]
    rw [p5Tree_isChild_iff] at hc'
    ext e
    simp only [Set.mem_union, p5_mem_edgeSet_iff]
    exact p5_exact_at_1 c' hc' e
  have h3s := exactSeqCones_succ p5StrategyTree bfs i₂
  rw [show i₂.1 + 1 = 3 from rfl] at h3s
  rw [h3s, exactStepCones_of_children_empty (pathGraph 5) bfs i₂ ?_]
  · exact h2 hadj
  · ext c
    simp only [SimpleGraph.IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hc
    let c' : Fin 27 := c
    have hc2 : p5StrategyTree.hT.IsChild p5StrategyTree.r (2 : Fin 27) c := h2eq ▸ hc
    have hc' : p5Tree_isTree.IsChild 0 2 c' := hc2
    rw [p5Tree_isChild_iff] at hc'
    exact p5_no_child_2 c' hc'

private theorem p5_cone_3_7_subset :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 3 7 → e ∈ p5EdgesH ∧ e ∈ p5DownCone 7 := by decide
private theorem p5_cone_7_3_sub_down :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 7 3 → e ∈ p5DownCone 7 := by decide
private theorem p5_cand7_full_dec : ∀ e : Sym2 (Fin 5),
    ((e ∈ p5ConeFS 3 7 ∧ ¬ (e ∈ p5EdgesH ∧ e ∉ p5DownCone 7)) ∨
      (e ∈ p5EdgesH ∧ e ∉ p5DownCone 7)) ↔ e ∈ p5EdgesH := by decide
private theorem p5_child3_other_cases :
    ∀ u : Fin 27, (u ≠ 0 ∧ p5Par u = 3) → u ≠ 7 → u = 5 ∨ u = 6 := by decide
private theorem p5_cone_3_5_sub :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 3 5 → e ∈ p5EdgesH ∧ e ∉ p5DownCone 7 := by decide
private theorem p5_cone_3_6_sub :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 3 6 → e ∈ p5EdgesH ∧ e ∉ p5DownCone 7 := by decide
private theorem p5_cone_3_1_sub :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 3 1 → e ∈ p5EdgesH ∧ e ∉ p5DownCone 7 := by decide
private theorem p5_adj3_not_child :
    ∀ u : Fin 27, p5TreeAdjB 3 u = true → ¬ (u ≠ 0 ∧ p5Par u = 3) → u = 1 := by decide
private theorem p5_exact_5_3 :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 5 3 ∨ e ∈ p5ConeFS 3 5 ↔ e ∈ p5EdgesH := by decide
private theorem p5_exact_6_3 :
    ∀ e : Sym2 (Fin 5), e ∈ p5ConeFS 6 3 ∨ e ∈ p5ConeFS 3 6 ↔ e ∈ p5EdgesH := by decide
private theorem p5_child3_cases :
    ∀ x : Fin 27, x ≠ 0 → p5Par x = 3 → x = 5 ∨ x = 6 ∨ x = 7 := by decide
private theorem p5_isChild_1_4 : p5Tree_isTree.IsChild 0 1 4 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_isChild_3_5 : p5Tree_isTree.IsChild 0 3 5 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_isChild_3_6 : p5Tree_isTree.IsChild 0 3 6 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_isChild_3_7 : p5Tree_isTree.IsChild 0 3 7 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_isChild_4_10 : p5Tree_isTree.IsChild 0 4 10 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_isChild_10_11 : p5Tree_isTree.IsChild 0 10 11 :=
  p5Tree_isChild_iff.mpr ⟨by decide, rfl⟩
private theorem p5_not_isChild_3_4 : ¬ p5Tree_isTree.IsChild 0 3 4 := by
  rw [p5Tree_isChild_iff]; decide
private theorem p5_not_isChild_10_4 : ¬ p5Tree_isTree.IsChild 0 10 4 := by
  rw [p5Tree_isChild_iff]; decide
private theorem p5_not_isChild_11_10 : ¬ p5Tree_isTree.IsChild 0 11 10 := by
  rw [p5Tree_isChild_iff]; decide
private theorem p5_not_isAncestor_10_3 : ¬ p5Tree_isTree.IsAncestor 0 10 3 := by
  rw [p5Tree_isAncestor_iff]; decide
private theorem p5_not_leaf_10 :
    ¬ SimpleGraph.PlacementCopRobber.IsNonRootLeaf p5Tree_isTree 0 10 := by
  rw [p5Tree_isNonRootLeaf_iff]; decide
private theorem p5_adj_3_5 : p5Tree.Adj 3 5 := p5_isChild_3_5.adj
private theorem p5_adj_3_6 : p5Tree.Adj 3 6 := p5_isChild_3_6.adj
private theorem p5_adj_3_7 : p5Tree.Adj 3 7 := p5_isChild_3_7.adj
private theorem p5_adj_10_4 : p5Tree.Adj 10 4 := p5_isChild_4_10.adj.symm
private theorem p5_adj_10_11 : p5Tree.Adj 10 11 := p5_isChild_10_11.adj
private theorem p5_mem_s34_cone37 : s(3, 4) ∈ p5ConeFS 3 7 := by decide
private theorem p5_mem_s00_edgesH : s(0, 0) ∈ p5EdgesH := by decide
private theorem p5_notMem_s00_cone37 : s(0, 0) ∉ p5ConeFS 3 7 := by decide
private theorem p5_mem_s00_cone1011 : s(0, 0) ∈ p5ConeFS 10 11 := by decide
private theorem p5_fin_4_ne_3 : (4 : Fin 27) ≠ 3 := by decide
private theorem p5_fin_4_ne_11 : (4 : Fin 27) ≠ 11 := by decide
private theorem p5_fin_10_ne_0 : (10 : Fin 27) ≠ 0 := by decide

/-- Genuine-carrier counterexample to applying L609
(`\gamma_i(c, p) := \gamma_{i-1}(c, p) \cup F^i`)
when $p \in V(T_{i-1}) \setminus \{s_1, \dots, s_i\}$ has an unvisited child $c \notin V(T_i)$:
on `G = pathGraph 5` ($0 - 1 - 2 - 3 - 4$), the concrete strategy tree `S : StrategyTreeData
(pathGraph 5) 3 5` (27 nodes) and its canonical BFS ordering `bfs` reach step `i = 3` (`s_3 = 3`,
with `p = 4 \in V(T_2) \setminus \{s_0, s_1, s_2, s_3\}` and unvisited child `c = 10 \notin V(T_4)`
having child `gc = 11`), where `optStepChoice` at `s_3` produces `F^3` containing `s(0, 0)`.
Applying the literal L596–612 cone update `γ_lit` sets `γ_lit 10 4 := S.γ 10 4 ∪ F^3` while
leaving `γ_lit 10 11 = S.γ 10 11 = {s(0, 0)}` untouched, violating `IsNodeConePartition` (`(PT3)`)
at node `c = 10`. -/
theorem not_nodeConePartition_if_unvisited_child_updated :
    ∃ (S : StrategyTreeData (pathGraph 5) 3 5) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n)
      (p c gc : S.I),
      let s := bfs.equiv i
      let γ_prev := exactSeqCones S bfs i.1
      let F_fam := optStepChoice (pathGraph 5) S.hT S.r γ_prev s
      let F := stepUnion S.hT S.r s F_fam
      let γ_lit : S.I → S.I → Set (Sym2 (Fin 5)) := by
        classical
        exact fun u v ↦
          if S.hT.children S.r s = ∅ then γ_prev u v
          else if S.hT.IsChild S.r u v ∧ u ∈ bfsSubtreeVerts bfs (i.1 + 1) then
            if u = s then (γ_prev s v \ F) ∪ F_fam v
            else if S.hT.IsChild S.r s u then
              γ_prev u v \ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam u
            else if S.hT.IsAncestor S.r v s then γ_prev u v ∪ F
            else γ_prev u v \ F
          else if S.hT.IsChild S.r v u ∧ v ∈ bfsSubtreeVerts bfs (i.1 + 1) then
            if v = s then γ_prev u s ∪ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam u
            else if S.hT.IsChild S.r s v then γ_prev u v
            else if S.hT.IsAncestor S.r u s then γ_prev u v \ F
            else γ_prev u v ∪ F
          else γ_prev u v
      p ∈ bfsSubtreeVerts bfs i.1 ∧ p ≠ s ∧ ¬ S.hT.IsChild S.r s p ∧
        S.hT.IsChild S.r p c ∧ c ∉ bfsSubtreeVerts bfs (i.1 + 1) ∧
        ¬ S.hT.IsAncestor S.r c s ∧ S.hT.IsChild S.r c gc ∧
        F.Nonempty ∧ ¬ IsNodeConePartition (loopClosure (pathGraph 5)) S.hT S.r γ_lit c := by
  classical
  let S := p5StrategyTree
  let bfs : BfsOrder S.hT S.r :=
    { n := 27
      equiv := Equiv.refl S.I
      mono_depth := fun i j hij ↦ by
        change p5Tree.vertexLength 0 i ≤ p5Tree.vertexLength 0 j
        simp only [p5Tree_vertexLength_eq]
        exact p5Depth_mono i j hij }
  let i : Fin bfs.n := ⟨3, by change 3 < 27; omega⟩
  let s : S.I := (3 : Fin 27)
  let p : S.I := (4 : Fin 27)
  let c : S.I := (10 : Fin 27)
  let gc : S.I := (11 : Fin 27)
  let n5 : S.I := (5 : Fin 27)
  let n6 : S.I := (6 : Fin 27)
  let n7 : S.I := (7 : Fin 27)
  have hs_n5 : S.hT.IsChild S.r s n5 := p5_isChild_3_5
  have hs_n6 : S.hT.IsChild S.r s n6 := p5_isChild_3_6
  have hs_n7 : S.hT.IsChild S.r s n7 := p5_isChild_3_7
  have hp_c : S.hT.IsChild S.r p c := p5_isChild_4_10
  have hc_gc : S.hT.IsChild S.r c gc := p5_isChild_10_11
  have hs_adj_n5 : S.T.Adj s n5 := p5_adj_3_5
  have hs_adj_n6 : S.T.Adj s n6 := p5_adj_3_6
  have hs_adj_n7 : S.T.Adj s n7 := p5_adj_3_7
  have hc_adj_gc : S.T.Adj c gc := p5_adj_10_11
  have hp_ne_s : p ≠ s := p5_fin_4_ne_3
  have hp_not_ch : ¬ S.hT.IsChild S.r s p := p5_not_isChild_3_4
  have hc_not_anc : ¬ S.hT.IsAncestor S.r c s := p5_not_isAncestor_10_3
  let γ_prev := exactSeqCones S bfs i.1
  have hγ3 : ∀ {u v : S.I}, S.T.Adj u v → γ_prev u v = S.γ u v := fun hadj ↦
    p5_exactSeqCones_three_adj bfs rfl rfl rfl rfl hadj
  let F_fam := optStepChoice (pathGraph 5) S.hT S.r γ_prev s
  let F := stepUnion S.hT S.r s F_fam
  have hvalid := isValidStepChoice_iff.mp
    (optStepChoice_valid (pathGraph 5) S.hT S.r γ_prev s)
  let F₀ : S.I → Set (Sym2 (Fin 5)) := fun u ↦
    if u = n7 then ((p5EdgesH \ p5DownCone 7 : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) else ∅
  have hvalid₀ : IsValidStepChoice (pathGraph 5) S.hT S.r γ_prev s F₀ := by
    rw [isValidStepChoice_iff]
    refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_, fun x₁ _ x₂ _ hne ↦ ?_⟩
    · have hx7 : x ≠ n7 := fun h ↦ hx (h ▸ hs_n7)
      dsimp only [F₀]; rw [ite_eq_right hx7]
    · by_cases hx7 : x = n7
      · subst hx7; intro e he
        dsimp only [F₀] at he
        rw [ite_eq_left rfl, Finset.mem_coe, Finset.mem_sdiff] at he
        refine ⟨(p5_mem_edgeSet_iff e).mpr he.1, ?_⟩
        rw [hγ3 hs_adj_n7.symm, hγ3 hs_adj_n7]
        rintro (h1 | h2)
        · apply he.2
          simp only [S, p5StrategyTree, n7, s, Finset.mem_coe] at h1
          exact p5_cone_7_3_sub_down e h1
        · apply he.2
          simp only [S, p5StrategyTree, n7, s, Finset.mem_coe] at h2
          exact (p5_cone_3_7_subset e h2).2
      · dsimp only [F₀]; rw [ite_eq_right hx7]; exact Set.empty_subset _
    · by_cases h1 : x₁ = n7 <;> by_cases h2 : x₂ = n7
      · exact (hne (h1.trans h2.symm)).elim
      · dsimp only [Function.onFun, F₀]; rw [ite_eq_right h2]; exact disjoint_empty _
      · dsimp only [Function.onFun, F₀]; rw [ite_eq_right h1]; exact empty_disjoint _
      · dsimp only [Function.onFun, F₀]; rw [ite_eq_right h1,
        ite_eq_right h2]; exact empty_disjoint _
  have hF₀_union : stepUnion S.hT S.r s F₀ =
      ((p5EdgesH \ p5DownCone 7 : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
    ext e
    simp only [SimpleGraph.PlacementCopRobber.stepUnion_def, Set.mem_iUnion,
      SimpleGraph.IsTree.mem_children_iff, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨x, _, hx⟩
      by_cases hx7 : x = n7
      · subst hx7; dsimp only [F₀] at hx; rwa [ite_eq_left rfl, Finset.mem_coe] at hx
      · dsimp only [F₀] at hx; rw [ite_eq_right hx7] at hx; exact hx.elim
    · intro he
      refine ⟨n7, hs_n7, ?_⟩
      dsimp only [F₀]; rwa [ite_eq_left rfl, Finset.mem_coe]
  have hcard₀ : candBoundaryCard (pathGraph 5) S.hT S.r γ_prev s F₀ = 0 := by
    rw [candBoundaryCard_def]
    have hemp : (⋃ u ∈ S.T.neighborSet s,
        edgeBoundary (loopClosure (pathGraph 5)) (candConesAt S.hT S.r s γ_prev F₀ u)) = ∅ := by
      refine Set.eq_empty_of_subset_empty (Set.iUnion₂_subset fun u hu ↦ ?_)
      have hbd_eq : candConesAt S.hT S.r s γ_prev F₀ u = ∅ ∨
          candConesAt S.hT S.r s γ_prev F₀ u = E(loopClosure (pathGraph 5)) := by
        by_cases hu7 : u = n7
        · subst hu7; right
          rw [candConesAt_of_isChild hs_n7, hF₀_union, hγ3 hu]
          dsimp only [F₀]; rw [ite_eq_left rfl]
          ext e
          simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff,
            p5_mem_edgeSet_iff]
          exact p5_cand7_full_dec e
        · left
          by_cases hch : S.hT.IsChild S.r s u
          · rw [candConesAt_of_isChild hch, hF₀_union, hγ3 hu]
            dsimp only [F₀]; rw [ite_eq_right hu7, Set.union_empty]
            refine Set.eq_empty_iff_forall_notMem.mpr fun e ⟨he, hne⟩ ↦ hne ?_
            let u' : Fin 27 := u
            have hch' : p5Tree_isTree.IsChild 0 3 u' := hch
            rw [p5Tree_isChild_iff] at hch'
            have hu7' : u' ≠ 7 := hu7
            have he' : e ∈ p5ConeFS 3 u' := he
            rw [Finset.mem_coe, Finset.mem_sdiff]
            rcases p5_child3_other_cases u' hch' hu7' with hu5 | hu6
            · rw [hu5] at he'; exact p5_cone_3_5_sub e he'
            · rw [hu6] at he'; exact p5_cone_3_6_sub e he'
          · rw [candConesAt_of_not_isChild hch, hF₀_union, hγ3 hu]
            let u' : Fin 27 := u
            have hadj : p5TreeAdjB 3 u' = true := hu
            have hch' : ¬ p5Tree_isTree.IsChild 0 3 u' := hch
            rw [p5Tree_isChild_iff] at hch'
            have hu1 : u' = 1 := p5_adj3_not_child u' hadj hch'
            refine Set.eq_empty_iff_forall_notMem.mpr fun e ⟨he, hne⟩ ↦ hne ?_
            have he' : e ∈ p5ConeFS 3 u' := he
            rw [Finset.mem_coe, Finset.mem_sdiff]
            rw [hu1] at he'
            exact p5_cone_3_1_sub e he'
      rcases hbd_eq with h | h <;> rw [h]
      · exact (edgeBoundary_empty _).subset
      · exact (edgeBoundary_edgeSet _).subset
    rw [hemp, Set.ncard_empty]
  have hle_opt := optStepChoice_boundary_le (pathGraph 5) S.hT S.r γ_prev s hvalid₀
  rw [hcard₀, Nat.le_zero, candBoundaryCard_def] at hle_opt
  have hemp_opt : (⋃ u ∈ S.T.neighborSet s,
      edgeBoundary (loopClosure (pathGraph 5))
        (candConesAt S.hT S.r s γ_prev F_fam u)) = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hle_opt
  have hbd_7 : edgeBoundary (loopClosure (pathGraph 5))
      (candConesAt S.hT S.r s γ_prev F_fam n7) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    have he_mem : e ∈ ⋃ u ∈ S.T.neighborSet s,
        edgeBoundary (loopClosure (pathGraph 5)) (candConesAt S.hT S.r s γ_prev F_fam u) :=
      Set.mem_biUnion (show n7 ∈ S.T.neighborSet s from hs_adj_n7) he
    rw [hemp_opt] at he_mem
    exact he_mem
  have hF_5 : F_fam n5 = ∅ := by
    have hsub := hvalid.2.1 n5 hs_n5
    rw [hγ3 hs_adj_n5.symm, hγ3 hs_adj_n5] at hsub
    have heq : S.γ n5 s ∪ S.γ s n5 = E(loopClosure (pathGraph 5)) := by
      ext e; simp only [Set.mem_union, p5_mem_edgeSet_iff]; exact p5_exact_5_3 e
    rw [heq, Set.sdiff_self] at hsub; exact Set.eq_empty_of_subset_empty hsub
  have hF_6 : F_fam n6 = ∅ := by
    have hsub := hvalid.2.1 n6 hs_n6
    rw [hγ3 hs_adj_n6.symm, hγ3 hs_adj_n6] at hsub
    have heq : S.γ n6 s ∪ S.γ s n6 = E(loopClosure (pathGraph 5)) := by
      ext e; simp only [Set.mem_union, p5_mem_edgeSet_iff]; exact p5_exact_6_3 e
    rw [heq, Set.sdiff_self] at hsub; exact Set.eq_empty_of_subset_empty hsub
  have hF_eq_7 : F = F_fam n7 := by
    ext e
    simp only [F, SimpleGraph.PlacementCopRobber.stepUnion_def, Set.mem_iUnion,
      SimpleGraph.IsTree.mem_children_iff, exists_prop]
    constructor
    · rintro ⟨x, hx_ch, hx⟩
      let x' : Fin 27 := x
      have hx_ch' : p5Tree_isTree.IsChild 0 3 x' := hx_ch
      rw [p5Tree_isChild_iff] at hx_ch'
      rcases p5_child3_cases x' hx_ch'.1 hx_ch'.2 with hx5 | hx6 | hx7
      · have hx' : e ∈ F_fam n5 := (show x = n5 from hx5) ▸ hx
        rw [hF_5] at hx'; exact hx'.elim
      · have hx' : e ∈ F_fam n6 := (show x = n6 from hx6) ▸ hx
        rw [hF_6] at hx'; exact hx'.elim
      · exact (show x = n7 from hx7) ▸ hx
    · exact fun hx ↦ ⟨n7, hs_n7, hx⟩
  have hF_7_sub : F_fam n7 ⊆ E(loopClosure (pathGraph 5)) \ (S.γ n7 s ∪ S.γ s n7) := by
    have hsub := hvalid.2.1 n7 hs_n7
    rwa [hγ3 hs_adj_n7.symm, hγ3 hs_adj_n7] at hsub
  have he34_not_F : s(3, 4) ∉ F := by
    rw [hF_eq_7]; intro hmem
    exact (hF_7_sub hmem).2 (Or.inr p5_mem_s34_cone37)
  have hcand7_sub : candConesAt S.hT S.r s γ_prev F_fam n7 ⊆ E(loopClosure (pathGraph 5)) := by
    rw [candConesAt_of_isChild hs_n7, hγ3 hs_adj_n7]
    refine Set.union_subset ?_ (hF_7_sub.trans Set.sdiff_subset)
    refine Set.sdiff_subset.trans ?_
    intro e he
    change e ∈ p5ConeFS 3 7 at he
    rw [p5_mem_edgeSet_iff]
    exact (p5_cone_3_7_subset e he).1
  have he34_cand : s(3, 4) ∈ candConesAt S.hT S.r s γ_prev F_fam n7 := by
    rw [candConesAt_of_isChild hs_n7, hγ3 hs_adj_n7]
    exact Or.inl ⟨p5_mem_s34_cone37, he34_not_F⟩
  have hcand7_eq : candConesAt S.hT S.r s γ_prev F_fam n7 = E(loopClosure (pathGraph 5)) := by
    rcases p5_edgeBoundary_empty_iff hcand7_sub hbd_7 with h0 | hfull
    · rw [h0] at he34_cand; exact he34_cand.elim
    · exact hfull
  have he00_E : s(0, 0) ∈ E(loopClosure (pathGraph 5)) :=
    (p5_mem_edgeSet_iff s(0, 0)).mpr p5_mem_s00_edgesH
  have he00_F : s(0, 0) ∈ F := by
    rw [← hcand7_eq, candConesAt_of_isChild hs_n7, hγ3 hs_adj_n7] at he00_E
    rcases he00_E with ⟨h37, _⟩ | h7
    · exact (p5_notMem_s00_cone37 h37).elim
    · rwa [hF_eq_7]
  refine ⟨S, bfs, i, p, c, gc, ?_, hp_ne_s, hp_not_ch, hp_c, ?_,
    hc_not_anc, hc_gc, ⟨s(0, 0), he00_F⟩, ?_⟩
  · rw [mem_bfsSubtreeVerts_iff]
    exact Or.inr ⟨⟨1, by change 1 < 27; omega⟩, by change 1 < 3; omega, p5_isChild_1_4⟩
  · rw [mem_bfsSubtreeVerts_iff]
    rintro (h0 | ⟨j, hj, hjc⟩)
    · exact p5_fin_10_ne_0 h0
    · let j' : Fin 27 := bfs.equiv j
      have hjc' : p5Tree_isTree.IsChild 0 j' 10 := hjc
      rw [p5Tree_isChild_iff] at hjc'
      have hj_val : j.1 = 4 := congrArg Fin.val hjc'.2.symm
      exact absurd hj (by change ¬ j.1 < 4; omega)
  · intro hpart
    have hdisj := ((SimpleGraph.PlacementCopRobber.isNodeConePartition_of_not_isNonRootLeaf
      p5_not_leaf_10).mp hpart).2.1 p5_adj_10_4 hc_adj_gc p5_fin_4_ne_11
    have hch_ne : S.hT.children S.r s ≠ ∅ := by
      intro hemp
      have h7 : n7 ∈ S.hT.children S.r s := S.hT.mem_children_iff.mpr hs_n7
      rw [hemp] at h7; exact h7
    have hp4_sub : p ∈ bfsSubtreeVerts bfs (i.1 + 1) := by
      rw [mem_bfsSubtreeVerts_iff]
      exact Or.inr ⟨⟨1, by change 1 < 27; omega⟩, by change 1 < 4; omega, p5_isChild_1_4⟩
    have hc_not_ch_p : ¬ (S.hT.IsChild S.r c p ∧ c ∈ bfsSubtreeVerts bfs (i.1 + 1)) :=
      fun ⟨hcp, _⟩ ↦ p5_not_isChild_10_4 hcp
    have hc_not_sub : ¬ (S.hT.IsChild S.r c gc ∧ c ∈ bfsSubtreeVerts bfs (i.1 + 1)) := by
      rintro ⟨_, hsub⟩
      rw [mem_bfsSubtreeVerts_iff] at hsub
      rcases hsub with h0 | ⟨j, hj, hjc⟩
      · exact p5_fin_10_ne_0 h0
      · let j' : Fin 27 := bfs.equiv j
        have hjc' : p5Tree_isTree.IsChild 0 j' 10 := hjc
        rw [p5Tree_isChild_iff] at hjc'
        have hj_val : j.1 = 4 := congrArg Fin.val hjc'.2.symm
        exact absurd hj (by change ¬ j.1 < 4; omega)
    have hgc_not_sub : ¬ (S.hT.IsChild S.r gc c ∧ gc ∈ bfsSubtreeVerts bfs (i.1 + 1)) :=
      fun ⟨hgc, _⟩ ↦ p5_not_isChild_11_10 hgc
    have he00_left : s(0, 0) ∈
        (if S.hT.children S.r s = ∅ then γ_prev c p
        else if S.hT.IsChild S.r c p ∧ c ∈ bfsSubtreeVerts bfs (i.1 + 1) then
          if c = s then (γ_prev s p \ F) ∪ F_fam p
          else if S.hT.IsChild S.r s c then
            γ_prev c p \ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam c
          else if S.hT.IsAncestor S.r p s then γ_prev c p ∪ F
          else γ_prev c p \ F
        else if S.hT.IsChild S.r p c ∧ p ∈ bfsSubtreeVerts bfs (i.1 + 1) then
          if p = s then γ_prev c s ∪ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam c
          else if S.hT.IsChild S.r s p then γ_prev c p
          else if S.hT.IsAncestor S.r c s then γ_prev c p \ F
          else γ_prev c p ∪ F
        else γ_prev c p) := by
      rw [ite_eq_right hch_ne, ite_eq_right hc_not_ch_p,
        ite_eq_left ⟨hp_c, hp4_sub⟩, ite_eq_right hp_ne_s,
        ite_eq_right hp_not_ch, ite_eq_right hc_not_anc]
      exact Or.inr he00_F
    have he00_right : s(0, 0) ∈
        (if S.hT.children S.r s = ∅ then γ_prev c gc
        else if S.hT.IsChild S.r c gc ∧ c ∈ bfsSubtreeVerts bfs (i.1 + 1) then
          if c = s then (γ_prev s gc \ F) ∪ F_fam gc
          else if S.hT.IsChild S.r s c then
            γ_prev c gc \ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam c
          else if S.hT.IsAncestor S.r gc s then γ_prev c gc ∪ F
          else γ_prev c gc \ F
        else if S.hT.IsChild S.r gc c ∧ gc ∈ bfsSubtreeVerts bfs (i.1 + 1) then
          if gc = s then γ_prev c s ∪ stepComplement (pathGraph 5) S.hT S.r γ_prev s F_fam c
          else if S.hT.IsChild S.r s gc then γ_prev c gc
          else if S.hT.IsAncestor S.r c s then γ_prev c gc \ F
          else γ_prev c gc ∪ F
        else γ_prev c gc) := by
      rw [ite_eq_right hch_ne, ite_eq_right hc_not_sub, ite_eq_right hgc_not_sub,
        hγ3 hc_adj_gc]
      exact p5_mem_s00_cone1011
    exact Set.disjoint_left.mp hdisj he00_left he00_right

end Papers.arxiv_2402_09139

