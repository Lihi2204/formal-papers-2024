module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2404_04065.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heavy-Path Decomposition of Finite Trees (Section 2.1)

Formalizes the heavy-path decomposition of any finite tree `G.IsTree` used in Section 2.1 of
Aronov–Farhana–Katz–Ramesh (arXiv:2404.04065) unconditionally under standard Lean axioms:

* `treePath` & `graphFrechetDist_isTree_eq`: unique simple paths in `G.IsTree`.
* `HeavyPathDecomp` & `exists_heavyPathDecomp`: stores both forward and reversed orientations of
  every heavy path (total vertex count `= 2 * |V|`) and decomposes every simple path `Π_{uv}`
  into at most `2 * Nat.log 2 |V| + 2` contiguous forward slices whose concatenation equals
  `(treePath hG u v).1.support`.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 2: Heavy-Path Decomposition of Finite Trees -/

/-- The unique simple path `Π_{uv}` in a tree `G` (`hG : G.IsTree`). -/
@[expose] noncomputable def treePath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) :
    G.Path u v :=
  let hex := (SimpleGraph.isTree_iff_existsUnique_path.mp hG).2 u v
  ⟨hex.choose, hex.choose_spec.1⟩

/-- In a tree `G.IsTree`, `graphFrechetDist` coincides with the discrete Fréchet distance along the
unique simple path `treePath hG u v`. -/
theorem graphFrechetDist_isTree_eq {V : Type*} {d k : ℕ} (hk : 1 ≤ k) {G : SimpleGraph V}
    (hG : G.IsTree) (pos : V → Point d) (Q : Curve (Point d) k) (u v : V) :
    graphFrechetDist G pos hk Q u v =
      discreteFrechet Q (walkCurve pos (treePath hG u v).1) (by omega) (Nat.succ_pos _) := by
  rw [graphFrechetDist_eq_sInf]
  have hset : { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
      c = discreteFrechet Q (walkCurve pos w) (by omega) (Nat.succ_pos _) } =
      { discreteFrechet Q (walkCurve pos (treePath hG u v).1) (by omega) (Nat.succ_pos _) } := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have heq : (⟨w, hw⟩ : G.Path u v) = treePath hG u v :=
        (hG.isAcyclic.subsingleton_path _ _).elim _ _
      have hw_eq : w = (treePath hG u v).1 := congrArg Subtype.val heq
      rw [hw_eq]
    · intro hc; exact ⟨(treePath hG u v).1, (treePath hG u v).2, hc⟩
  rw [hset, csInf_singleton]

private noncomputable def treeDepth {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : ℕ :=
  (treePath hG r u).1.length

private lemma takeUntil_treePath {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    {r x y : V} (hx : x ∈ (treePath hG r y).1.support) :
    (treePath hG r y).1.takeUntil x hx = (treePath hG r x).1 := by
  have hp : ((treePath hG r y).1.takeUntil x hx).IsPath := (treePath hG r y).2.takeUntil hx
  exact congrArg Subtype.val ((hG.isAcyclic.subsingleton_path _ _).elim ⟨_, hp⟩ (treePath hG r x))

private lemma getVert_append_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  rw [SimpleGraph.Walk.getVert_append]
  by_cases hlt : i < p.length
  · simp only [hlt, ↓reduceIte]
  · have heq : i = p.length := by omega
    subst heq
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length]

private lemma getVert_append_ge {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  rw [SimpleGraph.Walk.getVert_append]
  have hnot : ¬ i < p.length := by omega
  simp only [hnot, ↓reduceIte]

private lemma getVert_dropUntil_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    {r a u : V} (ha : a ∈ (treePath hG r u).1.support) (i : ℕ) :
    ((treePath hG r u).1.dropUntil a ha).getVert i =
      (treePath hG r u).1.getVert (treeDepth hG r a + i) := by
  have hsp := (treePath hG r u).1.take_spec ha
  have htu := takeUntil_treePath hG ha
  have hlen : ((treePath hG r u).1.takeUntil a ha).length = treeDepth hG r a := by
    rw [htu]; rfl
  have happ := getVert_append_ge ((treePath hG r u).1.takeUntil a ha)
    ((treePath hG r u).1.dropUntil a ha) (i := treeDepth hG r a + i) (by omega)
  rw [hsp, hlen, Nat.add_sub_cancel_left] at happ
  exact happ.symm

private lemma getVert_depth_of_anc {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r x y : V} (hx : x ∈ (treePath hG r y).1.support) :
    treeDepth hG r x ≤ treeDepth hG r y ∧ (treePath hG r y).1.getVert (treeDepth hG r x) = x := by
  classical
  have hspec := (treePath hG r y).1.take_spec hx
  have htu := takeUntil_treePath hG hx
  have hlen : treeDepth hG r x + ((treePath hG r y).1.dropUntil x hx).length =
      treeDepth hG r y := by
    dsimp only [treeDepth]; rw [← htu, ← SimpleGraph.Walk.length_append, hspec]
  refine ⟨by omega, ?_⟩
  have hle : treeDepth hG r x ≤ ((treePath hG r y).1.takeUntil x hx).length := by
    rw [htu]; exact le_rfl
  have hget := getVert_append_le ((treePath hG r y).1.takeUntil x hx)
    ((treePath hG r y).1.dropUntil x hx) hle
  rw [hspec, htu] at hget
  rw [hget]; exact SimpleGraph.Walk.getVert_length _

private lemma anc_trans {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r x y z : V} (hxy : x ∈ (treePath hG r y).1.support)
    (hyz : y ∈ (treePath hG r z).1.support) :
    x ∈ (treePath hG r z).1.support := by
  classical
  rw [← takeUntil_treePath hG hyz] at hxy
  exact SimpleGraph.Walk.support_takeUntil_subset_support _ hyz hxy

private lemma anc_antisymm {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r x y : V} (hxy : x ∈ (treePath hG r y).1.support)
    (hyx : y ∈ (treePath hG r x).1.support) : x = y := by
  have h1 := getVert_depth_of_anc hG hxy
  have h2 := getVert_depth_of_anc hG hyx
  have hdeq : treeDepth hG r x = treeDepth hG r y := le_antisymm h1.1 h2.1
  rw [← h1.2, hdeq]
  exact SimpleGraph.Walk.getVert_length _

private noncomputable def parentOpt {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : Option V :=
  match (treePath hG r u).1.reverse with
  | .nil => none
  | .cons (v := p) _ _ => some p

private lemma parentOpt_eq_none_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : parentOpt hG r u = none ↔ u = r := by
  dsimp only [parentOpt]
  cases hr : (treePath hG r u).1.reverse with
  | nil => simp
  | cons hadj rest =>
    simp only [reduceCtorEq, false_iff]
    intro heq; subst heq
    have hloop : (treePath hG u u).1 = SimpleGraph.Walk.nil :=
      congrArg Subtype.val (SimpleGraph.Path.loop_eq (treePath hG u u))
    rw [hloop] at hr; cases hr

private lemma parentOpt_spec {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r u p : V} (hp : parentOpt hG r u = some p) :
    G.Adj p u ∧ treeDepth hG r u = treeDepth hG r p + 1 ∧
      (treePath hG r u).1.support = (treePath hG r p).1.support ++ [u] := by
  dsimp only [parentOpt] at hp
  cases hr : (treePath hG r u).1.reverse with
  | nil => rw [hr] at hp; cases hp
  | @cons _ p' _ hadj rest =>
    rw [hr] at hp; injection hp with hv; subst p'
    have hrev_path : ((treePath hG r u).1.reverse).IsPath := (treePath hG r u).2.reverse
    rw [hr] at hrev_path
    have hrest_path : rest.IsPath := hrev_path.of_cons
    have hrev_eq : rest.reverse = (treePath hG r p).1 :=
      congrArg Subtype.val ((hG.isAcyclic.subsingleton_path _ _).elim
        ⟨rest.reverse, hrest_path.reverse⟩ (treePath hG r p))
    have hwalk_eq : (treePath hG r u).1 = (SimpleGraph.Walk.cons hadj rest).reverse := by
      rw [← hr, SimpleGraph.Walk.reverse_reverse]
    refine ⟨hadj.symm, ?_, ?_⟩
    · dsimp only [treeDepth]
      rw [hwalk_eq, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
        ← SimpleGraph.Walk.length_reverse rest, hrev_eq]
    · rw [hwalk_eq, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
        List.reverse_cons, ← SimpleGraph.Walk.support_reverse rest, hrev_eq]

private lemma mem_support_of_parentOpt {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r u p x : V} (hp : parentOpt hG r u = some p) :
    x ∈ (treePath hG r u).1.support ↔ x = u ∨ x ∈ (treePath hG r p).1.support := by
  rw [(parentOpt_spec hG hp).2.2, List.mem_append, List.mem_singleton, or_comm]

private noncomputable def subtreeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ x ∈ (treePath hG r y).1.support

private noncomputable def subtreeSize {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r x : V) : ℕ :=
  (subtreeFinset hG r x).card

private lemma subtreeSize_pos {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r x : V) : 1 ≤ subtreeSize hG r x := by
  classical
  have hmem : x ∈ subtreeFinset hG r x := by
    simp [subtreeFinset]
  exact Finset.card_pos.mpr ⟨x, hmem⟩

private lemma subtreeSize_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r x : V) : subtreeSize hG r x ≤ Fintype.card V :=
  Finset.card_le_univ _

private lemma subtree_subset_of_anc {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r x y : V} (hxy : x ∈ (treePath hG r y).1.support) :
    subtreeFinset hG r y ⊆ subtreeFinset hG r x := by
  classical
  intro z hz
  simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact anc_trans hG hxy hz

private lemma disjoint_subtree_of_children {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {r p c1 c2 : V}
    (hc1 : parentOpt hG r c1 = some p) (hc2 : parentOpt hG r c2 = some p) (hne : c1 ≠ c2) :
    Disjoint (subtreeFinset hG r c1) (subtreeFinset hG r c2) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
  have h1 := (getVert_depth_of_anc hG hy1).2
  have h2 := (getVert_depth_of_anc hG hy2).2
  have hd1 := (parentOpt_spec hG hc1).2.1
  have hd2 := (parentOpt_spec hG hc2).2.1
  rw [hd1] at h1; rw [hd2] at h2
  exact hne (h1.symm.trans h2)

private noncomputable def childrenFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r p : V) : Finset V := by
  classical
  exact Finset.univ.filter fun c ↦ parentOpt hG r c = some p

private noncomputable def heavyChild {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r p : V) : Option V := by
  classical
  exact if h : (childrenFinset hG r p).Nonempty then
    some (Finset.exists_max_image (childrenFinset hG r p) (subtreeSize hG r) h).choose
  else none

private lemma heavyChild_spec {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r p c : V} (hc : heavyChild hG r p = some c) :
    parentOpt hG r c = some p ∧
      ∀ c', parentOpt hG r c' = some p → subtreeSize hG r c' ≤ subtreeSize hG r c := by
  classical
  by_cases hne : (childrenFinset hG r p).Nonempty
  · simp only [heavyChild, hne, ↓reduceDIte] at hc
    injection hc with heq; subst heq
    have hsp := (Finset.exists_max_image (childrenFinset hG r p) (subtreeSize hG r) hne).choose_spec
    refine ⟨(Finset.mem_filter.mp hsp.1).2, fun c' hc' ↦ hsp.2 c' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ c', hc'⟩)⟩
  · simp only [heavyChild, hne, ↓reduceDIte] at hc; cases hc

private lemma light_edge_double {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r p c : V} (hc : parentOpt hG r c = some p) (hlight : heavyChild hG r p ≠ some c) :
    2 * subtreeSize hG r c ≤ subtreeSize hG r p := by
  classical
  have hne : (childrenFinset hG r p).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  have hch_eq : heavyChild hG r p =
      some (Finset.exists_max_image (childrenFinset hG r p) (subtreeSize hG r) hne).choose := by
    dsimp only [heavyChild]; simp [hne]
  set ch := (Finset.exists_max_image (childrenFinset hG r p) (subtreeSize hG r) hne).choose
  have hch_ne : c ≠ ch := fun h ↦ hlight (hch_eq.trans (congrArg some h.symm))
  obtain ⟨hch_par, hch_max⟩ := heavyChild_spec hG hch_eq
  have hdisj := disjoint_subtree_of_children hG hc hch_par hch_ne
  have hsub_c : subtreeFinset hG r c ⊆ subtreeFinset hG r p :=
    subtree_subset_of_anc hG ((mem_support_of_parentOpt hG hc).mpr (Or.inr (by simp)))
  have hsub_ch : subtreeFinset hG r ch ⊆ subtreeFinset hG r p :=
    subtree_subset_of_anc hG ((mem_support_of_parentOpt hG hch_par).mpr (Or.inr (by simp)))
  have hunion : subtreeFinset hG r c ∪ subtreeFinset hG r ch ⊆ subtreeFinset hG r p :=
    Finset.union_subset hsub_c hsub_ch
  have hcard_le : (subtreeFinset hG r c ∪ subtreeFinset hG r ch).card ≤ subtreeSize hG r p :=
    Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard_le
  have hle := hch_max c hc
  dsimp only [subtreeSize] at hle hcard_le ⊢
  omega

private lemma treeDepth_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : treeDepth hG r u < Fintype.card V := by
  classical
  have hnodup : (treePath hG r u).1.support.Nodup := (treePath hG r u).2.support_nodup
  have hlen : (treePath hG r u).1.support.length ≤ Fintype.card V := by
    have := Finset.card_le_univ (treePath hG r u).1.support.toFinset
    rwa [List.toFinset_card_of_nodup hnodup] at this
  have hsup := SimpleGraph.Walk.length_support (treePath hG r u).1
  dsimp only [treeDepth]; omega

/-- A vertex `u` is the top of a heavy path if it is the root `r` or its parent edge is light. -/
private def isHeavyTop {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : Prop :=
  match parentOpt hG r u with
  | none => True
  | some p => heavyChild hG r p ≠ some u

/-- Walk up heavy edges from `u` to the top vertex of `u`'s heavy path. -/
private noncomputable def heavyHead {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : V :=
  have : DecidableEq V := Classical.decEq V
  match hp : parentOpt hG r u with
  | none => u
  | some p =>
    have : treeDepth hG r p < treeDepth hG r u := by
      have := (parentOpt_spec hG hp).2.1; omega
    if _ : heavyChild hG r p = some u then heavyHead hG r p else u
termination_by treeDepth hG r u

private lemma heavyHead_of_none {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u : V} (hp : parentOpt hG r u = none) : heavyHead hG r u = u := by
  conv_lhs => unfold heavyHead
  split
  · rfl
  · rename_i p hp'; rw [hp] at hp'; cases hp'

private lemma heavyHead_of_some_eq {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u p : V} (hp : parentOpt hG r u = some p) (hc : heavyChild hG r p = some u) :
    heavyHead hG r u = heavyHead hG r p := by
  conv_lhs => unfold heavyHead
  split
  · rename_i hp'; rw [hp] at hp'; cases hp'
  · rename_i p' hp'
    rw [hp] at hp'; injection hp' with hpeq; subst hpeq
    simp only [hc, ↓reduceDIte]

private lemma heavyHead_of_some_ne {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u p : V} (hp : parentOpt hG r u = some p) (hc : heavyChild hG r p ≠ some u) :
    heavyHead hG r u = u := by
  conv_lhs => unfold heavyHead
  split
  · rename_i hp'; exact absurd (hp.symm.trans hp') (by simp)
  · rename_i p' hp'
    rw [hp] at hp'; injection hp' with hpeq; subst hpeq
    simp only [hc, ↓reduceDIte]

private lemma heavyHead_of_isHeavyTop {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u : V} (htop : isHeavyTop hG r u) : heavyHead hG r u = u := by
  dsimp only [isHeavyTop] at htop
  cases hp : parentOpt hG r u with
  | none => exact heavyHead_of_none hG hp
  | some p => rw [hp] at htop; exact heavyHead_of_some_ne hG hp htop

private lemma heavyHead_spec {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) :
    isHeavyTop hG r (heavyHead hG r u) ∧ heavyHead hG r u ∈ (treePath hG r u).1.support := by
  have hmain : ∀ d : ℕ, ∀ u : V, treeDepth hG r u = d →
      isHeavyTop hG r (heavyHead hG r u) ∧ heavyHead hG r u ∈ (treePath hG r u).1.support := by
    intro d
    induction d with
    | zero =>
      intro u hd
      have hur : u = r := by
        by_contra hne
        cases hp : parentOpt hG r u with
        | none => exact hne ((parentOpt_eq_none_iff hG r u).mp hp)
        | some p => have := (parentOpt_spec hG hp).2.1; omega
      subst hur
      have hp : parentOpt hG u u = none := (parentOpt_eq_none_iff hG u u).mpr rfl
      rw [heavyHead_of_none hG hp]
      refine ⟨by dsimp [isHeavyTop]; rw [hp]; trivial, by simp⟩
    | succ d ih =>
      intro u hd
      cases hp : parentOpt hG r u with
      | none =>
        rw [heavyHead_of_none hG hp]
        refine ⟨by dsimp [isHeavyTop]; rw [hp]; trivial, by simp⟩
      | some p =>
        have hdp := (parentOpt_spec hG hp).2.1
        by_cases hch : heavyChild hG r p = some u
        · rw [heavyHead_of_some_eq hG hp hch]
          obtain ⟨htop, hanc⟩ := ih p (by omega)
          exact ⟨htop, (mem_support_of_parentOpt hG hp).mpr (Or.inr hanc)⟩
        · rw [heavyHead_of_some_ne hG hp hch]
          exact ⟨by dsimp [isHeavyTop]; rw [hp]; exact hch, by simp⟩
  exact hmain (treeDepth hG r u) u rfl

/-- Follow `heavyChild` downward from `u` to obtain the remaining heavy chain starting at `u`. -/
private noncomputable def heavyChainFrom {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : List V :=
  u :: match hc : heavyChild hG r u with
    | none => []
    | some c =>
      have : Fintype.card V - treeDepth hG r c < Fintype.card V - treeDepth hG r u := by
        have hdp := (parentOpt_spec hG (heavyChild_spec hG hc).1).2.1
        have hlt := treeDepth_lt_card hG r c
        omega
      heavyChainFrom hG r c
termination_by Fintype.card V - treeDepth hG r u

private lemma heavyChainFrom_of_none {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u : V} (hc : heavyChild hG r u = none) : heavyChainFrom hG r u = [u] := by
  conv_lhs => unfold heavyChainFrom
  split
  · rfl
  · rename_i c hc'; rw [hc] at hc'; cases hc'

private lemma heavyChainFrom_of_some {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r u c : V} (hc : heavyChild hG r u = some c) :
    heavyChainFrom hG r u = u :: heavyChainFrom hG r c := by
  conv_lhs => unfold heavyChainFrom
  split
  · rename_i hc'; rw [hc] at hc'; cases hc'
  · rename_i c' hc'; rw [hc] at hc'; injection hc' with hceq; subst hceq; rfl

private lemma heavyChainFrom_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : 0 < (heavyChainFrom hG r u).length := by
  cases hc : heavyChild hG r u with
  | none => rw [heavyChainFrom_of_none hG hc]; simp
  | some c => rw [heavyChainFrom_of_some hG hc]; simp

private lemma heavyChainFrom_head_zero {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : (heavyChainFrom hG r u)[0]'(heavyChainFrom_nonempty hG r u) = u := by
  cases hc : heavyChild hG r u with
  | none => simp only [heavyChainFrom_of_none hG hc, List.getElem_cons_zero]
  | some c => simp only [heavyChainFrom_of_some hG hc, List.getElem_cons_zero]

private lemma heavyChainFrom_head_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u x : V) (htop : isHeavyTop hG r u) (hx : x ∈ heavyChainFrom hG r u) :
    heavyHead hG r x = u ∧ u ∈ (treePath hG r x).1.support := by
  have hchain_rec : ∀ m' : ℕ, ∀ v : V, Fintype.card V - treeDepth hG r v = m' →
      heavyHead hG r v = u → u ∈ (treePath hG r v).1.support →
      x ∈ heavyChainFrom hG r v →
      heavyHead hG r x = u ∧ u ∈ (treePath hG r x).1.support := by
    intro m'
    induction m' using Nat.strong_induction_on with
    | ind m' ih' =>
      intro v hm' hv_hd hv_anc hxv
      cases hc' : heavyChild hG r v with
      | none =>
        rw [heavyChainFrom_of_none hG hc', List.mem_singleton] at hxv
        subst hxv; exact ⟨hv_hd, hv_anc⟩
      | some c' =>
        rw [heavyChainFrom_of_some hG hc', List.mem_cons] at hxv
        rcases hxv with rfl | hxv'
        · exact ⟨hv_hd, hv_anc⟩
        · have hpar' := (heavyChild_spec hG hc').1
          have hdp' := (parentOpt_spec hG hpar').2.1
          have hlt' := treeDepth_lt_card hG r c'
          have hc'_hd : heavyHead hG r c' = u := by
            rw [heavyHead_of_some_eq hG hpar' hc']; exact hv_hd
          have hc'_anc : u ∈ (treePath hG r c').1.support :=
            (mem_support_of_parentOpt hG hpar').mpr (Or.inr hv_anc)
          exact ih' (Fintype.card V - treeDepth hG r c') (by omega) c' rfl hc'_hd hc'_anc hxv'
  exact hchain_rec (Fintype.card V - treeDepth hG r u) u rfl
    (heavyHead_of_isHeavyTop hG htop) (by simp) hx

private lemma heavyChainFrom_getElem_eq {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r t u : V) (hu_hd : heavyHead hG r u = t) :
    let idx := treeDepth hG r u - treeDepth hG r t
    ∃ hidx : idx < (heavyChainFrom hG r t).length,
      (heavyChainFrom hG r t)[idx]'hidx = u ∧
      ∀ (k : ℕ) (hk : k ≤ idx),
        (heavyChainFrom hG r t)[k]'(by omega) =
          (treePath hG r u).1.getVert (treeDepth hG r t + k) := by
  classical
  have hmain : ∀ d : ℕ, ∀ u : V, treeDepth hG r u = d → heavyHead hG r u = t →
      ∃ hidx : treeDepth hG r u - treeDepth hG r t < (heavyChainFrom hG r t).length,
        (heavyChainFrom hG r t)[treeDepth hG r u - treeDepth hG r t]'hidx = u ∧
        ∀ (k : ℕ) (hk : k ≤ treeDepth hG r u - treeDepth hG r t),
          (heavyChainFrom hG r t)[k]'(by omega) =
            (treePath hG r u).1.getVert (treeDepth hG r t + k) := by
    intro d
    induction d with
    | zero =>
      intro u hd hhd
      have hanc := (heavyHead_spec hG r u).2
      rw [hhd] at hanc
      have ht_le := (getVert_depth_of_anc hG hanc).1
      have htu : t = u := by
        have hget := (getVert_depth_of_anc hG hanc).2
        have hdt0 : treeDepth hG r t = 0 := by omega
        rw [hdt0, SimpleGraph.Walk.getVert_zero] at hget
        have hur : u = r := by
          by_contra hne
          cases hp : parentOpt hG r u with
          | none => exact hne ((parentOpt_eq_none_iff hG r u).mp hp)
          | some p => have := (parentOpt_spec hG hp).2.1; omega
        exact hget.symm.trans hur.symm
      subst htu
      refine ⟨by rw [Nat.sub_self]; exact heavyChainFrom_nonempty hG r t, ?_, ?_⟩
      · simp only [Nat.sub_self]; exact heavyChainFrom_head_zero hG r t
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero]
        have hget := (getVert_depth_of_anc hG (by simp : t ∈ (treePath hG r t).1.support)).2
        rw [heavyChainFrom_head_zero hG r t]; exact hget.symm
    | succ d ih =>
      intro u hd hhd
      by_cases hut : u = t
      · subst hut
        refine ⟨by rw [Nat.sub_self]; exact heavyChainFrom_nonempty hG r u, ?_, ?_⟩
        · simp only [Nat.sub_self]; exact heavyChainFrom_head_zero hG r u
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; rw [Nat.add_zero]
          have hget := (getVert_depth_of_anc hG (by simp : u ∈ (treePath hG r u).1.support)).2
          rw [heavyChainFrom_head_zero hG r u]; exact hget.symm
      · have hp_ne : parentOpt hG r u ≠ none := by
          intro hnone
          have : heavyHead hG r u = u := heavyHead_of_none hG hnone
          exact hut (this.symm.trans hhd)
        cases hp : parentOpt hG r u with
        | none => exact absurd hp hp_ne
        | some p =>
          have hch : heavyChild hG r p = some u := by
            by_contra hnot
            have : heavyHead hG r u = u := heavyHead_of_some_ne hG hp hnot
            exact hut (this.symm.trans hhd)
          have hp_hd : heavyHead hG r p = t := by
            rw [heavyHead_of_some_eq hG hp hch] at hhd; exact hhd
          have hdp := (parentOpt_spec hG hp).2.1
          have ht_le_p : treeDepth hG r t ≤ treeDepth hG r p := by
            have := (heavyHead_spec hG r p).2; rw [hp_hd] at this
            exact (getVert_depth_of_anc hG this).1
          obtain ⟨hidx_p, hget_p, hpre_p⟩ := ih p (by omega) hp_hd
          have hstep_chain : ∀ m' : ℕ, ∀ v : V, Fintype.card V - treeDepth hG r v = m' →
              ∀ (j : ℕ) (hj : j < (heavyChainFrom hG r v).length),
                (heavyChainFrom hG r v)[j]'hj = p →
                ∃ hj1 : j + 1 < (heavyChainFrom hG r v).length,
                  (heavyChainFrom hG r v)[j + 1]'hj1 = u := by
            intro m'
            induction m' using Nat.strong_induction_on with
            | ind m' ihm =>
              intro v hm' j hj hgv
              cases j with
              | zero =>
                have hvp : v = p := (heavyChainFrom_head_zero hG r v).symm.trans hgv
                subst hvp
                refine ⟨?_, ?_⟩
                · rw [heavyChainFrom_of_some hG hch, List.length_cons]
                  have := heavyChainFrom_nonempty hG r u; omega
                · simp only [heavyChainFrom_of_some hG hch, List.getElem_cons_succ]
                  exact heavyChainFrom_head_zero hG r u
              | succ j =>
                cases hcv : heavyChild hG r v with
                | none =>
                  rw [heavyChainFrom_of_none hG hcv] at hj; simp at hj
                | some c =>
                  simp only [heavyChainFrom_of_some hG hcv, List.length_cons,
                    List.getElem_cons_succ] at hj hgv
                  have hpar_c := (heavyChild_spec hG hcv).1
                  have hdc := (parentOpt_spec hG hpar_c).2.1
                  have hlt_c := treeDepth_lt_card hG r c
                  obtain ⟨hj1, hgu⟩ := ihm (Fintype.card V - treeDepth hG r c) (by omega) c rfl j
                    (by omega) hgv
                  refine ⟨?_, ?_⟩
                  · rw [heavyChainFrom_of_some hG hcv, List.length_cons]; omega
                  · simp only [heavyChainFrom_of_some hG hcv, List.getElem_cons_succ]
                    exact hgu
          obtain ⟨hidx_u', hget_u'⟩ := hstep_chain (Fintype.card V - treeDepth hG r t) t rfl
            (treeDepth hG r p - treeDepth hG r t) hidx_p hget_p
          have hidx_eq : treeDepth hG r u - treeDepth hG r t =
              (treeDepth hG r p - treeDepth hG r t) + 1 := by omega
          refine ⟨hidx_eq ▸ hidx_u', ?_, ?_⟩
          · convert hget_u' using 2
          · intro k hk
            by_cases hkeq : k = treeDepth hG r u - treeDepth hG r t
            · subst hkeq
              have heq_d : treeDepth hG r t + (treeDepth hG r u - treeDepth hG r t) =
                  (treePath hG r u).1.length := by
                dsimp only [treeDepth] at ht_le_p hdp ⊢; omega
              rw [heq_d, SimpleGraph.Walk.getVert_length]
              convert hget_u' using 2
            · have hk_p : k ≤ treeDepth hG r p - treeDepth hG r t := by omega
              rw [hpre_p k hk_p]
              have hp_anc : p ∈ (treePath hG r u).1.support :=
                (mem_support_of_parentOpt hG hp).mpr (Or.inr (by simp))
              have hspec := (treePath hG r u).1.take_spec hp_anc
              have htu := takeUntil_treePath hG hp_anc
              have hle : treeDepth hG r t + k ≤
                  ((treePath hG r u).1.takeUntil p hp_anc).length := by
                rw [htu]; dsimp only [treeDepth] at ht_le_p hk_p ⊢; omega
              have hget := getVert_append_le ((treePath hG r u).1.takeUntil p hp_anc)
                ((treePath hG r u).1.dropUntil p hp_anc) hle
              rw [hspec, htu] at hget
              exact hget.symm
  exact hmain (treeDepth hG r u) u rfl hu_hd

private lemma heavyChainFrom_nodup {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : (heavyChainFrom hG r u).Nodup := by
  have hmain : ∀ m : ℕ, ∀ u : V, Fintype.card V - treeDepth hG r u = m →
      (heavyChainFrom hG r u).Nodup ∧
      ∀ x ∈ heavyChainFrom hG r u, treeDepth hG r u ≤ treeDepth hG r x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hm
      cases hc : heavyChild hG r u with
      | none =>
        rw [heavyChainFrom_of_none hG hc]
        exact ⟨by simp, fun x hx ↦ by
          simp only [List.mem_singleton] at hx; subst hx; exact le_rfl⟩
      | some c =>
        rw [heavyChainFrom_of_some hG hc]
        have hpar := (heavyChild_spec hG hc).1
        have hdp := (parentOpt_spec hG hpar).2.1
        have hlt := treeDepth_lt_card hG r c
        obtain ⟨hnd, hge⟩ := ih (Fintype.card V - treeDepth hG r c) (by omega) c rfl
        refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ by have := hge u hmem; omega, hnd⟩, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact le_rfl
        · have := hge x hx'; omega
  exact (hmain (Fintype.card V - treeDepth hG r u) u rfl).1

/-- Concrete heavy-path decomposition of a finite tree `G.IsTree` storing both forward and reversed
orientations of every heavy path (total length `= 2 * |V|`), together with a path-decomposition map
splitting every unique path `Π_{uv}` into at most `2 * Nat.log 2 |V| +
  2` contiguous forward slices. -/
structure HeavyPathDecomp {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) where
  /-- Number of directed heavy paths stored (both orientations of each heavy path). -/
  numPaths : ℕ
  /-- Vertex count of each directed heavy path. -/
  pathLen : Fin numPaths → ℕ
  pathLen_pos : ∀ a, 1 ≤ pathLen a
  /-- Vertices along directed heavy path `a`. -/
  pathVerts : (a : Fin numPaths) → Fin (pathLen a) → V
  totalLen_eq : ∑ a : Fin numPaths, pathLen a = 2 * Fintype.card V
  /-- Decompose the unique tree path from `u` to `v` into contiguous forward slices. -/
  decompose : V → V →
    List (Σ a : Fin numPaths, { qlr : ℕ × ℕ // qlr.1 ≤ qlr.2 ∧ qlr.2 < pathLen a })
  decompose_nonempty : ∀ u v, decompose u v ≠ []
  decompose_length_le : ∀ u v, (decompose u v).length ≤ 2 * Nat.log 2 (Fintype.card V) + 2
  decompose_flatten_eq : ∀ u v,
    ((decompose u v).map fun s ↦
      (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
        pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩).flatten =
    (treePath hG u v).1.support

/-- Every finite tree `(G : SimpleGraph V)` (`hG : G.IsTree`) admits a `HeavyPathDecomp hG`. -/
theorem exists_heavyPathDecomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) : Nonempty (HeavyPathDecomp hG) := by
  classical
  have hVne : Nonempty V := (SimpleGraph.isTree_iff_existsUnique_path.mp hG).1
  let r : V := Classical.arbitrary V
  let tops : Finset V := Finset.univ.filter (isHeavyTop hG r)
  let topEquiv : Fin tops.card ≃ tops := (Fintype.equivFinOfCardEq (Fintype.card_coe tops)).symm
  let k := tops.card
  -- Paths `0 .. k - 1` are forward heavy chains; paths `k .. 2k - 1` are their reversals.
  let chainOf : Fin (2 * k) → List V := fun a ↦
    if h : a.val < k then
      heavyChainFrom hG r (topEquiv ⟨a.val, h⟩).1
    else
      (heavyChainFrom hG r (topEquiv ⟨a.val - k, by omega⟩).1).reverse
  have hchain_pos : ∀ a : Fin (2 * k), 1 ≤ (chainOf a).length := by
    intro a; dsimp only [chainOf]
    split_ifs
    · exact heavyChainFrom_nonempty hG r _
    · rw [List.length_reverse]; exact heavyChainFrom_nonempty hG r _
  -- Sum of lengths of forward chains equals `Fintype.card V` (they partition `V`).
  have hsum_tops : ∑ t ∈ tops, (heavyChainFrom hG r t).length = Fintype.card V := by
    have hcard_each : ∀ t ∈ tops, (heavyChainFrom hG r t).length =
        (Finset.univ.filter fun u : V ↦ heavyHead hG r u = t).card := by
      intro t ht
      have htop : isHeavyTop hG r t := (Finset.mem_filter.mp ht).2
      rw [← List.toFinset_card_of_nodup (heavyChainFrom_nodup hG r t)]
      congr 1; ext u
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu; exact (heavyChainFrom_head_of_mem hG r t u htop hu).1
      · intro hhd
        obtain ⟨hidx, hget, _⟩ := heavyChainFrom_getElem_eq hG r t u hhd
        rw [← hget]; exact List.getElem_mem hidx
    rw [Finset.sum_congr rfl hcard_each]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := heavyHead hG r)
      (s := (Finset.univ : Finset V)) (t := tops)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heavyHead_spec hG r u).1⟩)
    simpa [Finset.card_univ] using hpart.symm
  have hsum_total : ∑ a : Fin (2 * k), (chainOf a).length = 2 * Fintype.card V := by
    have h1 : ∑ a : Fin k, (heavyChainFrom hG r (topEquiv a).1).length = Fintype.card V := by
      rw [← hsum_tops]
      have := Equiv.sum_comp topEquiv (fun x : tops ↦ (heavyChainFrom hG r x.1).length)
      rw [this, Finset.sum_coe_sort tops (fun x ↦ (heavyChainFrom hG r x).length)]
    have hsplit : ∑ a : Fin (2 * k), (chainOf a).length =
        (∑ a : Fin k, (chainOf ⟨a.val, by omega⟩).length) +
        (∑ a : Fin k, (chainOf ⟨k + a.val, by omega⟩).length) := by
      have heq := Equiv.sum_comp (finCongr (show k + k = 2 * k by omega))
        (fun a : Fin (2 * k) ↦ (chainOf a).length)
      rw [← heq, Fin.sum_univ_add]
      rfl
    rw [hsplit]
    have hL : ∑ a : Fin k, (chainOf ⟨a.val, by omega⟩).length = Fintype.card V := by
      rw [← h1]; congr 1; funext a; simp [chainOf, a.isLt]
    have hR : ∑ a : Fin k, (chainOf ⟨k + a.val, by omega⟩).length = Fintype.card V := by
      rw [← h1]; congr 1; funext a
      have hnot : ¬ k + a.val < k := by omega
      simp only [chainOf, hnot, ↓reduceDIte, List.length_reverse, Nat.add_sub_cancel_left, Fin.eta]
    omega
  -- Slice type abbreviation.
  let Slice := Σ a : Fin (2 * k), { qlr : ℕ × ℕ // qlr.1 ≤ qlr.2 ∧ qlr.2 < (chainOf a).length }
  let sliceVerts (s : Slice) : List V :=
    (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
      (chainOf s.1)[s.2.1.1 + i.val]'(by have := s.2.2; omega)
  -- Helper: decompose any downward ancestor-to-descendant segment `a → u` into `≤ log₂ n + 1`
  -- forward heavy-path slices whose flattened vertex list equals `((treePath r u).dropUntil
  -- a).support`.
  have hdown : ∀ (a u : V) (ha : a ∈ (treePath hG r u).1.support),
      ∃ segs : List Slice,
        segs ≠ [] ∧
        2 ^ (segs.length - 1) * subtreeSize hG r u ≤ subtreeSize hG r a ∧
        (segs.map sliceVerts).flatten = ((treePath hG r u).1.dropUntil a ha).support := by
    have hrec : ∀ d : ℕ, ∀ (a u : V) (ha : a ∈ (treePath hG r u).1.support),
        treeDepth hG r u - treeDepth hG r a = d →
        ∃ segs : List Slice,
          segs ≠ [] ∧
          2 ^ (segs.length - 1) * subtreeSize hG r u ≤ subtreeSize hG r a ∧
          (segs.map sliceVerts).flatten = ((treePath hG r u).1.dropUntil a ha).support := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a u ha hd
        let t := heavyHead hG r u
        have ht_top : isHeavyTop hG r t := (heavyHead_spec hG r u).1
        have ht_anc : t ∈ (treePath hG r u).1.support := (heavyHead_spec hG r u).2
        have ha_d := getVert_depth_of_anc hG ha
        have ht_d := getVert_depth_of_anc hG ht_anc
        let tidx : Fin k := topEquiv.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_top⟩⟩
        have ht_eq : (topEquiv tidx).1 = t := by simp [tidx]
        let aIdx : Fin (2 * k) := ⟨tidx.val, by omega⟩
        have hchain_eq : chainOf aIdx = heavyChainFrom hG r t := by
          simp only [chainOf, aIdx, tidx.isLt, ↓reduceDIte, Fin.eta, ht_eq]
        obtain ⟨hidx_u, hget_u, hpre_u⟩ := heavyChainFrom_getElem_eq hG r t u rfl
        by_cases hta : treeDepth hG r t ≤ treeDepth hG r a
        · -- `a` and `u` lie on the SAME heavy path `heavyChainFrom t`!
          let ql := treeDepth hG r a - treeDepth hG r t
          let qr := treeDepth hG r u - treeDepth hG r t
          have hqlr : ql ≤ qr := by dsimp [ql, qr]; omega
          have hqr : qr < (chainOf aIdx).length := by rw [hchain_eq]; exact hidx_u
          let s : Slice := ⟨aIdx, ⟨(ql, qr), hqlr, hqr⟩⟩
          refine ⟨[s], by simp, ?_, ?_⟩
          · simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul]
            exact Finset.card_le_card (subtree_subset_of_anc hG ha)
          · simp only [List.map_singleton, List.flatten_singleton, sliceVerts, s]
            have hdrop_len : ((treePath hG r u).1.dropUntil a ha).support.length =
                qr - ql + 1 := by
              rw [SimpleGraph.Walk.length_support]
              have hsp := (treePath hG r u).1.take_spec ha
              have htu := takeUntil_treePath hG ha
              have hsum := congrArg SimpleGraph.Walk.length hsp
              rw [SimpleGraph.Walk.length_append, htu] at hsum
              have ha1 := ha_d.1; have ht1 := ht_d.1
              dsimp only [treeDepth, ql, qr] at hsum ha1 ht1 hta ⊢; omega
            apply List.ext_getElem (by simp [hdrop_len])
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
            have hget_chain : (chainOf aIdx)[ql + i]'(by omega) =
                (treePath hG r u).1.getVert (treeDepth hG r t + (ql + i)) := by
              have h1 := hpre_u (ql + i) (by simp only [List.length_map,
                List.length_finRange] at hi1; dsimp [ql, qr] at hi1 ⊢; omega)
              simpa [hchain_eq] using h1
            rw [hget_chain]
            have hi_le : i ≤ ((treePath hG r u).1.dropUntil a ha).length := by
              have := SimpleGraph.Walk.length_support ((treePath hG r u).1.dropUntil a ha); omega
            have hdrop_get : ((treePath hG r u).1.dropUntil a ha).support[i]'hi2 =
                ((treePath hG r u).1.dropUntil a ha).getVert i :=
              (SimpleGraph.Walk.getVert_eq_support_getElem _ hi_le).symm
            rw [hdrop_get, getVert_dropUntil_eq hG ha i]
            congr 1; dsimp [ql]; omega
        · -- `treeDepth a < treeDepth t`: `t` has a light parent `p` with `a` an ancestor of `p`!
          have ht_ne_r : t ≠ r := by
            intro htr
            have h0 : treeDepth hG r r = 0 := by
              dsimp [treeDepth]
              rw [congrArg Subtype.val (SimpleGraph.Path.loop_eq (treePath hG r r))]; rfl
            rw [htr] at hta; omega
          cases hp : parentOpt hG r t with
          | none => exact absurd ((parentOpt_eq_none_iff hG r t).mp hp) ht_ne_r
          | some p =>
            have hlight : heavyChild hG r p ≠ some t := by
              dsimp only [isHeavyTop] at ht_top; rw [hp] at ht_top; exact ht_top
            have hdp := (parentOpt_spec hG hp).2.1
            have hp_anc_u : p ∈ (treePath hG r u).1.support :=
              anc_trans hG ((mem_support_of_parentOpt hG hp).mpr (Or.inr (by simp))) ht_anc
            have ha_anc_p : a ∈ (treePath hG r p).1.support := by
              have htu_t := takeUntil_treePath hG ht_anc
              have hspec_t := (treePath hG r u).1.take_spec ht_anc
              have hle_at : treeDepth hG r a ≤ ((treePath hG r u).1.takeUntil t ht_anc).length := by
                rw [htu_t]; dsimp only [treeDepth] at hta ⊢; omega
              have hget_a := getVert_append_le ((treePath hG r u).1.takeUntil t ht_anc)
                ((treePath hG r u).1.dropUntil t ht_anc) hle_at
              rw [hspec_t, ha_d.2, htu_t] at hget_a
              have ha_in_t : a ∈ (treePath hG r t).1.support := by
                rw [hget_a]; exact SimpleGraph.Walk.getVert_mem_support _ _
              rcases (mem_support_of_parentOpt hG hp).mp ha_in_t with rfl | hap
              · omega
              · exact hap
            have hdp_le : treeDepth hG r a ≤ treeDepth hG r p :=
              (getVert_depth_of_anc hG ha_anc_p).1
            obtain ⟨segs1, hne1, hsz1, hflat1⟩ := ih (treeDepth hG r p - treeDepth hG r a)
              (by omega) a p ha_anc_p rfl
            let qr := treeDepth hG r u - treeDepth hG r t
            have hqr : qr < (chainOf aIdx).length := by rw [hchain_eq]; exact hidx_u
            let s : Slice := ⟨aIdx, ⟨(0, qr), Nat.zero_le _, hqr⟩⟩
            refine ⟨segs1 ++ [s], by simp, ?_, ?_⟩
            · have hdouble := light_edge_double hG hp hlight
              have hu_le_t : subtreeSize hG r u ≤ subtreeSize hG r t :=
                Finset.card_le_card (subtree_subset_of_anc hG ht_anc)
              have hlen_pos : 1 ≤ segs1.length := List.length_pos_of_ne_nil hne1
              have hexp : (segs1 ++ [s]).length - 1 = (segs1.length - 1) + 1 := by simp; omega
              rw [hexp, pow_succ]
              calc 2 ^ (segs1.length - 1) * 2 * subtreeSize hG r u
                  = 2 ^ (segs1.length - 1) * (2 * subtreeSize hG r u) := by ring
                _ ≤ 2 ^ (segs1.length - 1) * subtreeSize hG r p :=
                    Nat.mul_le_mul_left _ (by omega)
                _ ≤ subtreeSize hG r a := hsz1
            · rw [List.map_append, List.flatten_append, hflat1, List.map_singleton,
                List.flatten_singleton]
              have hlen_rhs : (((treePath hG r p).1.dropUntil a ha_anc_p).support ++
                  sliceVerts s).length = treeDepth hG r u - treeDepth hG r a + 1 := by
                rw [List.length_append, SimpleGraph.Walk.length_support]
                have hsp_p := (treePath hG r p).1.take_spec ha_anc_p
                have htu_p := takeUntil_treePath hG ha_anc_p
                have hsum_p := congrArg SimpleGraph.Walk.length hsp_p
                rw [SimpleGraph.Walk.length_append, htu_p] at hsum_p
                simp only [sliceVerts, s, List.length_map, List.length_finRange, Nat.sub_zero]
                have ht1 := ht_d.1
                dsimp only [treeDepth, qr] at hsum_p hdp hdp_le ht1 ⊢; omega
              have hlen_lhs : ((treePath hG r u).1.dropUntil a ha).support.length =
                  treeDepth hG r u - treeDepth hG r a + 1 := by
                rw [SimpleGraph.Walk.length_support]
                have hsp := (treePath hG r u).1.take_spec ha
                have htu := takeUntil_treePath hG ha
                have hsum := congrArg SimpleGraph.Walk.length hsp
                rw [SimpleGraph.Walk.length_append, htu] at hsum
                have ha1 := ha_d.1
                dsimp only [treeDepth] at hsum ha1 ⊢; omega
              apply List.ext_getElem (by omega)
              intro i hi1 hi2
              have hi_le_u : i ≤ ((treePath hG r u).1.dropUntil a ha).length := by
                have := SimpleGraph.Walk.length_support ((treePath hG r u).1.dropUntil a ha); omega
              have hdrop_get : ((treePath hG r u).1.dropUntil a ha).support[i]'hi2 =
                  (treePath hG r u).1.getVert (treeDepth hG r a + i) := by
                rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ hi_le_u]
                exact getVert_dropUntil_eq hG ha i
              rw [hdrop_get]
              have hlen1 : ((treePath hG r p).1.dropUntil a ha_anc_p).support.length =
                  treeDepth hG r p - treeDepth hG r a + 1 := by
                rw [SimpleGraph.Walk.length_support]
                have hsp_p := (treePath hG r p).1.take_spec ha_anc_p
                have htu_p := takeUntil_treePath hG ha_anc_p
                have hsum_p := congrArg SimpleGraph.Walk.length hsp_p
                rw [SimpleGraph.Walk.length_append, htu_p] at hsum_p
                dsimp only [treeDepth] at hsum_p hdp_le ⊢; omega
              by_cases hi_left : i < ((treePath hG r p).1.dropUntil a ha_anc_p).support.length
              · rw [List.getElem_append_left hi_left]
                have hi_le_p : i ≤ ((treePath hG r p).1.dropUntil a ha_anc_p).length := by
                  have := SimpleGraph.Walk.length_support
                    ((treePath hG r p).1.dropUntil a ha_anc_p); omega
                rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ hi_le_p,
                  getVert_dropUntil_eq hG ha_anc_p i]
                have hsp_u := (treePath hG r u).1.take_spec hp_anc_u
                have htu_u := takeUntil_treePath hG hp_anc_u
                have hle_p : treeDepth hG r a + i ≤
                    ((treePath hG r u).1.takeUntil p hp_anc_u).length := by
                  rw [htu_u]; dsimp only [treeDepth] at hlen1 hdp_le ⊢; omega
                have happ_u := getVert_append_le ((treePath hG r u).1.takeUntil p hp_anc_u)
                  ((treePath hG r u).1.dropUntil p hp_anc_u) hle_p
                rw [hsp_u, htu_u] at happ_u
                exact happ_u.symm
              · rw [List.getElem_append_right (by omega)]
                simp only [sliceVerts, s, List.getElem_map, List.getElem_finRange, Fin.val_cast,
                  Nat.zero_add]
                have h1 := hpre_u (i - ((treePath hG r p).1.dropUntil a ha_anc_p).support.length)
                  (by omega)
                have h2 : (chainOf aIdx)[i -
                  ((treePath hG r p).1.dropUntil a ha_anc_p).support.length]'(by omega) =
                    (heavyChainFrom hG r t)[i -
                      ((treePath hG r p).1.dropUntil a ha_anc_p).support.length]'(by omega) := by
                  simp only [hchain_eq]
                rw [h2, h1]; congr 1; omega
    intro a u ha
    exact hrec (treeDepth hG r u - treeDepth hG r a) a u ha rfl
  -- Helper: reverse a forward slice list to obtain an upward slice list of the same length!
  let revSlice (s : Slice) : Slice :=
    if h : s.1.val < k then
      let b : Fin (2 * k) := ⟨k + s.1.val, by omega⟩
      let L := (chainOf s.1).length
      have hLb : (chainOf b).length = L := by
        have hnot : ¬ k + s.1.val < k := by omega
        simp only [chainOf, b, h, hnot, ↓reduceDIte, List.length_reverse, L,
          Nat.add_sub_cancel_left]
      ⟨b, ⟨(L - 1 - s.2.1.2, L - 1 - s.2.1.1),
        (by have := s.2.2; omega),
        (by rw [hLb]; have := s.2.2; have := hchain_pos s.1; omega)⟩⟩
    else s
  have hrev_sliceVerts : ∀ s : Slice, s.1.val < k →
      sliceVerts (revSlice s) = (sliceVerts s).reverse := by
    intro s hs
    simp only [revSlice, hs, ↓reduceDIte]
    let b : Fin (2 * k) := ⟨k + s.1.val, by omega⟩
    let L := (chainOf s.1).length
    have hnot : ¬ k + s.1.val < k := by omega
    have hcb : chainOf b = (chainOf s.1).reverse := by
      simp only [chainOf, b, hs, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hLb : (chainOf b).length = L := by rw [hcb, List.length_reverse]
    have hlen_eq : (sliceVerts ⟨b, ⟨(L - 1 - s.2.1.2, L - 1 - s.2.1.1),
        (by have := s.2.2; omega),
        (by rw [hLb]; have := s.2.2; have := hchain_pos s.1; omega)⟩⟩).length =
        (sliceVerts s).reverse.length := by
      simp only [sliceVerts, List.length_reverse, List.length_map, List.length_finRange]
      have := s.2.2; omega
    apply List.ext_getElem hlen_eq
    intro i hi1 hi2
    simp only [sliceVerts, List.getElem_reverse, List.getElem_map, List.getElem_finRange,
      Fin.val_cast, List.length_map, List.length_finRange] at hi1 hi2 ⊢
    have hs2 := s.2.2
    have h1 : (chainOf b)[L - 1 - s.2.1.2 + i]'(by rw [hLb]; omega) =
        (chainOf s.1)[L - 1 - (L - 1 - s.2.1.2 + i)]'(by omega) := by
      simp only [hcb, List.getElem_reverse, L]
    rw [h1]; congr 1; omega
  have hup : ∀ (a u : V) (ha : a ∈ (treePath hG r u).1.support),
      ∃ segs : List Slice,
        segs ≠ [] ∧
        segs.length ≤ Nat.log 2 (Fintype.card V) + 1 ∧
        (segs.map sliceVerts).flatten = ((treePath hG r u).1.dropUntil a ha).support.reverse := by
    intro a u ha
    obtain ⟨segs, hne, hsz, hflat⟩ := hdown a u ha
    have hlen_le : segs.length ≤ Nat.log 2 (Fintype.card V) + 1 := by
      have h1 := subtreeSize_pos hG r u
      have h2 := subtreeSize_le_card hG r a
      have hpow : 2 ^ (segs.length - 1) ≤ Fintype.card V := by
        calc 2 ^ (segs.length - 1) = 2 ^ (segs.length - 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ (segs.length - 1) * subtreeSize hG r u := Nat.mul_le_mul_left _ h1
          _ ≤ subtreeSize hG r a := hsz
          _ ≤ Fintype.card V := h2
      have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
      have hpos : 1 ≤ segs.length := List.length_pos_of_ne_nil hne
      omega
    let flipSlice (s : Slice) : Slice :=
      if h : s.1.val < k then revSlice s
      else
        let L := (chainOf s.1).length
        let b : Fin (2 * k) := ⟨s.1.val - k, by omega⟩
        have hLb : (chainOf b).length = L := by
          have hlt : s.1.val - k < k := by omega
          simp only [chainOf, b, h, hlt, ↓reduceDIte, List.length_reverse, L]
        ⟨b, ⟨(L - 1 - s.2.1.2, L - 1 - s.2.1.1),
          (by have := s.2.2; omega),
          (by rw [hLb]; have := s.2.2; have := hchain_pos s.1; omega)⟩⟩
    have hflip_eq : ∀ s : Slice, sliceVerts (flipSlice s) = (sliceVerts s).reverse := by
      intro s
      by_cases hs : s.1.val < k
      · simp only [flipSlice, hs, ↓reduceDIte]; exact hrev_sliceVerts s hs
      · simp only [flipSlice, hs, ↓reduceDIte]
        let b : Fin (2 * k) := ⟨s.1.val - k, by omega⟩
        let L := (chainOf s.1).length
        have hlt : s.1.val - k < k := by omega
        have hcb : (chainOf b).reverse = chainOf s.1 := by
          simp only [chainOf, b, hs, hlt, ↓reduceDIte]
        have hLb : (chainOf b).length = L := by rw [← List.length_reverse, hcb]
        have hlen_eq : (sliceVerts ⟨b, ⟨(L - 1 - s.2.1.2, L - 1 - s.2.1.1),
            (by have := s.2.2; omega),
            (by rw [hLb]; have := s.2.2; have := hchain_pos s.1; omega)⟩⟩).length =
            (sliceVerts s).reverse.length := by
          simp only [sliceVerts, List.length_reverse, List.length_map, List.length_finRange]
          have := s.2.2; omega
        apply List.ext_getElem hlen_eq
        intro i hi1 hi2
        simp only [sliceVerts, List.getElem_reverse, List.getElem_map, List.getElem_finRange,
          Fin.val_cast, List.length_map, List.length_finRange] at hi1 hi2 ⊢
        have hs2 := s.2.2
        have h1 : (chainOf s.1)[s.2.1.1 + (s.2.1.2 - s.2.1.1 + 1 - 1 - i)]'(by omega) =
            (chainOf b)[L - 1 - (s.2.1.1 + (s.2.1.2 - s.2.1.1 + 1 - 1 - i))]'(by
              rw [hLb]; omega) := by
          simp only [← hcb, List.getElem_reverse]
          congr 1; dsimp [L] at hLb ⊢; omega
        rw [h1]; congr 1; omega
    refine ⟨(segs.map flipSlice).reverse, by simp [hne], by simpa using hlen_le, ?_⟩
    have hrev_flat : ∀ L : List (List V), (L.map List.reverse).reverse.flatten =
        L.flatten.reverse := by
      intro L; induction L with
      | nil => simp
      | cons a l ih => simp [List.flatten_append, ih]
    rw [← hflat, ← hrev_flat (segs.map sliceVerts), List.map_reverse, List.map_map, List.map_map]
    congr 2; congr 1; funext s; exact hflip_eq s
  -- Now construct `decompose u v` for arbitrary `u, v : V` via LCA!
  have hdecomp : ∀ u v : V,
      ∃ segs : List Slice,
        segs ≠ [] ∧
        segs.length ≤ 2 * Nat.log 2 (Fintype.card V) + 2 ∧
        (segs.map sliceVerts).flatten = (treePath hG u v).1.support := by
    intro u v
    let common : Finset V := Finset.univ.filter fun w ↦
      w ∈ (treePath hG r u).1.support ∧ w ∈ (treePath hG r v).1.support
    have hr_mem : r ∈ common := by simp [common]
    obtain ⟨lca, hlca_mem, hlca_max⟩ := Finset.exists_max_image common (treeDepth hG r) ⟨r, hr_mem⟩
    have hlca_u : lca ∈ (treePath hG r u).1.support := (Finset.mem_filter.mp hlca_mem).2.1
    have hlca_v : lca ∈ (treePath hG r v).1.support := (Finset.mem_filter.mp hlca_mem).2.2
    let pu := (treePath hG r u).1.dropUntil lca hlca_u
    let pv := (treePath hG r v).1.dropUntil lca hlca_v
    have hpu_path : pu.IsPath := (treePath hG r u).2.dropUntil hlca_u
    have hpv_path : pv.IsPath := (treePath hG r v).2.dropUntil hlca_v
    have hinter : ∀ x, x ∈ pu.support → x ∈ pv.support → x = lca := by
      intro x hxu hxv
      have hxu' : x ∈ (treePath hG r u).1.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support _ hlca_u hxu
      have hxv' : x ∈ (treePath hG r v).1.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support _ hlca_v hxv
      have hx_comm : x ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu', hxv'⟩
      have hdx_le : treeDepth hG r x ≤ treeDepth hG r lca := hlca_max x hx_comm
      have hlca_le : treeDepth hG r lca ≤ treeDepth hG r x := by
        obtain ⟨idx, hidx_eq, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxu
        have hsp := (treePath hG r u).1.take_spec hlca_u
        have htu := takeUntil_treePath hG hlca_u
        have hget_x : (treePath hG r u).1.getVert (treeDepth hG r lca + idx) = x := by
          rw [← getVert_dropUntil_eq hG hlca_u idx]; exact hidx_eq
        have hnodup := (treePath hG r u).2.support_nodup
        have hlen_u := SimpleGraph.Walk.length_support (treePath hG r u).1
        have h1 := getVert_depth_of_anc hG hxu'
        have hbound : treeDepth hG r lca + idx ≤ (treePath hG r u).1.length := by
          have hsum := congrArg SimpleGraph.Walk.length hsp
          rw [SimpleGraph.Walk.length_append, htu] at hsum
          dsimp only [pu] at hidx_le
          dsimp only [treeDepth] at hsum ⊢; omega
        have heq_vert : (treePath hG r u).1.support[treeDepth hG r lca + idx]'(by omega) =
            (treePath hG r u).1.support[treeDepth hG r x]'(by
              have := h1.1; dsimp [treeDepth] at this ⊢; omega) := by
          rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ hbound,
              ← SimpleGraph.Walk.getVert_eq_support_getElem _ h1.1, hget_x, h1.2]
        have hinj : (⟨treeDepth hG r lca + idx, by omega⟩ :
              Fin (treePath hG r u).1.support.length) =
            ⟨treeDepth hG r x, by have := h1.1; dsimp [treeDepth] at this ⊢; omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) heq_vert
        have hval := congrArg Fin.val hinj; dsimp at hval; omega
      have hdeq : treeDepth hG r x = treeDepth hG r lca := le_antisymm hdx_le hlca_le
      have h1 := (getVert_depth_of_anc hG hxu').2
      have h2 := (getVert_depth_of_anc hG hlca_u).2
      rw [hdeq] at h1; exact h1.symm.trans h2
    have huv_path : (pu.reverse.append pv).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
        SimpleGraph.Walk.support_reverse, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hpu_path.support_nodup,
        hpv_path.support_nodup.tail, fun x hx1 y hx2 hxy ↦ ?_⟩
      subst hxy
      rw [List.mem_reverse] at hx1
      have hxv : x ∈ pv.support := List.mem_of_mem_tail hx2
      have hxlca : x = lca := hinter x hx1 hxv
      subst x
      have hcons : pv.support = lca :: pv.support.tail := by
        cases pv <;> simp
      have hnd := hpv_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hx2
    have huv_eq : (treePath hG u v).1 = pu.reverse.append pv :=
      congrArg Subtype.val ((hG.isAcyclic.subsingleton_path _ _).elim (treePath hG u v) ⟨_,
        huv_path⟩)
    obtain ⟨segsU, hneU, hlenU, hflatU⟩ := hup lca u hlca_u
    cases hpv_eq : pv with
    | nil =>
      refine ⟨segsU, hneU, by omega, ?_⟩
      rw [hflatU, huv_eq, hpv_eq, SimpleGraph.Walk.append_nil, SimpleGraph.Walk.support_reverse]
    | cons hadj pv' =>
      rename_i v1
      have hv1_anc : v1 ∈ (treePath hG r v).1.support := by
        apply SimpleGraph.Walk.support_dropUntil_subset_support _ hlca_v
        change v1 ∈ pv.support
        rw [hpv_eq]; simp
      have hpv'_eq : pv' = (treePath hG r v).1.dropUntil v1 hv1_anc := by
        have hdrop_path : ((treePath hG r v).1.dropUntil v1 hv1_anc).IsPath :=
          (treePath hG r v).2.dropUntil hv1_anc
        have hpv'_path : pv'.IsPath := by rw [hpv_eq] at hpv_path; exact hpv_path.of_cons
        exact congrArg Subtype.val
          ((hG.isAcyclic.subsingleton_path _ _).elim ⟨pv', hpv'_path⟩ ⟨_, hdrop_path⟩)
      obtain ⟨segsD, hneD, hszD, hflatD⟩ := hdown v1 v hv1_anc
      have hlenD : segsD.length ≤ Nat.log 2 (Fintype.card V) + 1 := by
        have h1 := subtreeSize_pos hG r v
        have h2 := subtreeSize_le_card hG r v1
        have hpow : 2 ^ (segsD.length - 1) ≤ Fintype.card V := by
          calc 2 ^ (segsD.length - 1) = 2 ^ (segsD.length - 1) * 1 := (Nat.mul_one _).symm
            _ ≤ 2 ^ (segsD.length - 1) * subtreeSize hG r v := Nat.mul_le_mul_left _ h1
            _ ≤ subtreeSize hG r v1 := hszD
            _ ≤ Fintype.card V := h2
        have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
        have hpos : 1 ≤ segsD.length := List.length_pos_of_ne_nil hneD
        omega
      refine ⟨segsU ++ segsD, by simp [hneU], by simp; omega, ?_⟩
      rw [List.map_append, List.flatten_append, hflatU, hflatD, ← hpv'_eq, huv_eq,
        SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse, hpv_eq,
        SimpleGraph.Walk.support_cons, List.tail_cons]
  exact ⟨{
    numPaths := 2 * k
    pathLen := fun a ↦ (chainOf a).length
    pathLen_pos := hchain_pos
    pathVerts := fun a i ↦ (chainOf a)[i]
    totalLen_eq := hsum_total
    decompose := fun u v ↦ (hdecomp u v).choose
    decompose_nonempty := fun u v ↦ (hdecomp u v).choose_spec.1
    decompose_length_le := fun u v ↦ (hdecomp u v).choose_spec.2.1
    decompose_flatten_eq := fun u v ↦ (hdecomp u v).choose_spec.2.2
  }⟩


end Papers.arxiv_2404_04065
