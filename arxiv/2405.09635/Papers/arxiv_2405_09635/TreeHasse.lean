module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Hasse-Tree Paths, Order-Connected Subsets, and Rank Function on Finite Graded Posets

This module develops the Hasse-diagram walk, order-interval, connected-subposet, and
Jordan–Dedekind rank infrastructure used throughout `arXiv:2405.09635v2` (*On the number of
$P$-free set systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C. Wigal),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.IsUpwardHasseWalk`: walks in `SimpleGraph.hasse P` whose steps are
  upward covering relations `a ⋖ b`, together with path, interval, and maximal-chain criteria.
* `Papers.arxiv_2405_09635.isChain_Icc_of_isTreePoset`: every closed interval in a finite tree
  poset is empty or a chain.
* `Papers.arxiv_2405_09635.ordConnected_of_connected_induce_hasse`,
  `Papers.arxiv_2405_09635.isTreePoset_of_connected_induce_hasse`: connected induced subgraphs of
  the Hasse diagram of a finite tree poset are order-connected and themselves tree posets.
* `Papers.arxiv_2405_09635.gradedRank`, `Papers.arxiv_2405_09635.CovBy.gradedRank_eq`,
  `Papers.arxiv_2405_09635.isMax_iff_gradedRank_eq_posetHeight_sub_one`: rank function
  `posetHeight (Set.Iic x) - 1` and its $+1$ step along covering edges in finite graded posets.
* `Papers.arxiv_2405_09635.isMin_or_isMax_of_natCard_neighborSet_le_one`: every leaf or isolated
  vertex in `SimpleGraph.hasse P` is minimal or maximal in $P$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * Subsection 2.1 prose (line 216): leaf vertices in graded tree posets are minimal or maximal
    (`isMin_or_isMax_of_natCard_neighborSet_le_one`).
  * Subsection 2.1 prose (line 234): intervals in tree posets are empty or chains
    (`isChain_Icc_of_isTreePoset`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

/-! ### Hasse-tree order characterization, intervals, and connected induced subposets -/

/-- Projection from `IsTreePoset P` to `(SimpleGraph.hasse P).IsTree`. -/
theorem IsTreePoset.isTree {P : Type*} [PartialOrder P] (hP : IsTreePoset P) :
    (SimpleGraph.hasse P).IsTree := (isTreePoset_iff P).mp hP

/-- Projection from `IsTreePoset P` to `(SimpleGraph.hasse P).IsAcyclic`. -/
theorem IsTreePoset.isAcyclic {P : Type*} [PartialOrder P] (hP : IsTreePoset P) :
    (SimpleGraph.hasse P).IsAcyclic := hP.isTree.isAcyclic

/-- Every pair of elements in a tree poset is joined by a unique simple path in the Hasse
diagram. -/
theorem IsTreePoset.existsUnique_path {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    (u v : P) : ∃! p : (SimpleGraph.hasse P).Walk u v, p.IsPath :=
  hP.isTree.existsUnique_path u v

/-- A walk in `SimpleGraph.hasse P` is *upward* if every dart goes along a covering relation
`d.fst ⋖ d.snd`. -/
def IsUpwardHasseWalk {P : Type*} [PartialOrder P] {x y : P}
    (w : (SimpleGraph.hasse P).Walk x y) : Prop :=
  ∀ d ∈ w.darts, d.fst ⋖ d.snd

/-- Definitional unfolding of `IsUpwardHasseWalk`. -/
theorem isUpwardHasseWalk_def {P : Type*} [PartialOrder P] {x y : P}
    (w : (SimpleGraph.hasse P).Walk x y) :
    IsUpwardHasseWalk w = ∀ d ∈ w.darts, d.fst ⋖ d.snd := by rfl

@[simp]
lemma isUpwardHasseWalk_nil {P : Type*} [PartialOrder P] (x : P) :
    IsUpwardHasseWalk (SimpleGraph.Walk.nil : (SimpleGraph.hasse P).Walk x x) := by
  simp [IsUpwardHasseWalk]

@[simp]
lemma isUpwardHasseWalk_cons {P : Type*} [PartialOrder P] {x y z : P}
    (h : (SimpleGraph.hasse P).Adj x y) (w : (SimpleGraph.hasse P).Walk y z) :
    IsUpwardHasseWalk (SimpleGraph.Walk.cons h w) ↔ x ⋖ y ∧ IsUpwardHasseWalk w := by
  simp [IsUpwardHasseWalk]

lemma IsUpwardHasseWalk.append {P : Type*} [PartialOrder P] {x y z : P}
    {w₁ : (SimpleGraph.hasse P).Walk x y} {w₂ : (SimpleGraph.hasse P).Walk y z}
    (h₁ : IsUpwardHasseWalk w₁) (h₂ : IsUpwardHasseWalk w₂) :
    IsUpwardHasseWalk (w₁.append w₂) := fun d hd ↦
  (List.mem_append.mp (SimpleGraph.Walk.darts_append w₁ w₂ ▸ hd)).elim (h₁ d) (h₂ d)

private lemma pairwise_lt_isChain {P : Type*} [PartialOrder P] :
    ∀ {l : List P}, l.Pairwise (· < ·) → IsChain (· ≤ ·) {z : P | z ∈ l}
  | [], _ => fun _ h ↦ False.elim (by simp at h)
  | u :: tail, hp => fun a ha b hb hne ↦ by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp (ha : a ∈ u :: tail) with h1 | h1 <;>
      rcases List.mem_cons.mp (hb : b ∈ u :: tail) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl (h1 ▸ (hp.1 b h2).le)
    · exact Or.inr (h2 ▸ (hp.1 a h1).le)
    · exact pairwise_lt_isChain hp.2 h1 h2 hne

private lemma isUpwardHasseWalk_props {P : Type*} [PartialOrder P] {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) :
    x ≤ y ∧ (∀ z ∈ w.support, x ≤ z ∧ z ≤ y) ∧ w.support.Pairwise (· < ·) := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    obtain ⟨huv, hw'⟩ := (isUpwardHasseWalk_cons hadj w').mp hw
    obtain ⟨hvy, hsupp, hpair⟩ := ih hw'
    refine ⟨huv.lt.le.trans hvy, fun a ha ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons hadj w' ▸ ha) with rfl | ha
      · exact ⟨le_rfl, huv.lt.le.trans hvy⟩
      · exact ⟨huv.lt.le.trans (hsupp a ha).1, (hsupp a ha).2⟩
    · simp only [SimpleGraph.Walk.support_cons, List.pairwise_cons]
      exact ⟨fun a ha ↦ huv.lt.trans_le (hsupp a ha).1, hpair⟩

/-- Every upward Hasse walk implies `x ≤ y`. -/
theorem IsUpwardHasseWalk.le {P : Type*} [PartialOrder P] {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) : x ≤ y :=
  (isUpwardHasseWalk_props hw).1

/-- Every upward Hasse walk is automatically a simple path. -/
theorem IsUpwardHasseWalk.isPath {P : Type*} [PartialOrder P] {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) : w.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]; exact (isUpwardHasseWalk_props hw).2.2.imp ne_of_lt

/-- The vertices of an upward Hasse walk lie in `Set.Icc x y` and form a chain. -/
theorem IsUpwardHasseWalk.isChain_support {P : Type*} [PartialOrder P] {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) :
    {z : P | z ∈ w.support} ⊆ Set.Icc x y ∧ IsChain (· ≤ ·) {z : P | z ∈ w.support} :=
  let ⟨_, hsupp, hpair⟩ := isUpwardHasseWalk_props hw
  ⟨fun z hz ↦ hsupp z hz, pairwise_lt_isChain hpair⟩

private lemma list_nodup_set_ncard {α : Type*} [Finite α] :
    ∀ {l : List α}, l.Nodup → {z : α | z ∈ l}.ncard = l.length
  | [], _ => by simp
  | u :: tail, hnd => by
    rw [List.nodup_cons] at hnd
    have heq : {z : α | z ∈ u :: tail} = insert u {z : α | z ∈ tail} := by ext z; simp
    rw [heq, Set.ncard_insert_of_notMem hnd.1 (Set.toFinite _), list_nodup_set_ncard hnd.2,
      List.length_cons]

/-- The support of any upward Hasse walk in a finite partial order has cardinality
`w.length + 1`. -/
theorem IsUpwardHasseWalk.ncard_support {P : Type*} [PartialOrder P] [Finite P] {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) :
    {z : P | z ∈ w.support}.ncard = w.length + 1 := by
  rw [list_nodup_set_ncard hw.isPath.support_nodup, SimpleGraph.Walk.length_support]

private lemma exists_covBy_le_of_lt_finite {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ⋖ z ∧ z ≤ y := by
  let hwf : WellFounded ((· < ·) : P → P → Prop) := Finite.to_wellFoundedLT
  let S : Set P := {z : P | x < z ∧ z ≤ y}
  have hne : S.Nonempty := ⟨y, hxy, le_rfl⟩
  refine ⟨hwf.min S hne, covBy_iff_lt_and_eq_or_eq.mpr ⟨(hwf.min_mem S hne).1, fun w hxw hwm ↦ ?_⟩,
    (hwf.min_mem S hne).2⟩
  exact (eq_or_lt_of_le hxw).elim (fun h ↦ Or.inl h.symm) fun hxlt ↦
    (eq_or_lt_of_le hwm).elim Or.inr fun hwlt ↦
      False.elim (hwf.not_lt_min S ⟨hxlt, hwlt.le.trans (hwf.min_mem S hne).2⟩ hwlt)

private lemma exists_ge_covBy_of_lt_finite {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ≤ z ∧ z ⋖ y :=
  let ⟨z, hyz, hzx⟩ := exists_covBy_le_of_lt_finite (show OrderDual.toDual y < OrderDual.toDual x
    from hxy)
  ⟨OrderDual.ofDual z, hzx, toDual_covBy_toDual_iff.mp hyz⟩

/-- In a finite partial order, `x ≤ y` implies the existence of an upward Hasse walk from `x`
to `y`. -/
theorem exists_isUpwardHasseWalk_of_le {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x ≤ y) :
    ∃ w : (SimpleGraph.hasse P).Walk x y, IsUpwardHasseWalk w := by
  induction x using (Finite.to_wellFoundedGT (α := P)).induction with
  | ind x ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact ⟨.nil, isUpwardHasseWalk_nil x⟩
    · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt_finite hlt
      obtain ⟨w', hw'⟩ := ih z hxz.lt hzy
      exact ⟨.cons (SimpleGraph.hasse_adj.mpr (Or.inl hxz)) w',
        (isUpwardHasseWalk_cons _ _).mpr ⟨hxz, hw'⟩⟩

private lemma exists_lt_of_not_isMin {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMin x) :
    ∃ z : P, z < x := by
  by_contra! hall
  exact h fun z hzx ↦ (eq_or_lt_of_le hzx).elim (fun e ↦ e ▸ le_rfl) fun l ↦ (hall z l).elim

private lemma exists_gt_of_not_isMax {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMax x) :
    ∃ z : P, x < z := exists_lt_of_not_isMin (P := Pᵒᵈ) h

/-- Every element in a finite partial order has an upward Hasse walk to some maximal element. -/
theorem exists_isUpwardHasseWalk_isMax {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ∃ (y : P) (w : (SimpleGraph.hasse P).Walk x y), IsMax y ∧ IsUpwardHasseWalk w := by
  induction x using (Finite.to_wellFoundedGT (α := P)).induction with
  | ind x ih =>
    by_cases hmax : IsMax x
    · exact ⟨x, .nil, hmax, isUpwardHasseWalk_nil x⟩
    · obtain ⟨u, hxu, _⟩ := exists_covBy_le_of_lt_finite (exists_gt_of_not_isMax hmax).choose_spec
      obtain ⟨y, w', hy, hw'⟩ := ih u hxu.lt
      exact ⟨y, .cons (SimpleGraph.hasse_adj.mpr (Or.inl hxu)) w', hy,
        (isUpwardHasseWalk_cons _ _).mpr ⟨hxu, hw'⟩⟩

/-- In a finite tree poset $P$, `x ≤ y` if and only if the unique path in `SimpleGraph.hasse P`
from `x` to `y` is an upward Hasse walk. -/
theorem le_iff_isUpwardHasseWalk_unique_path {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x y : P) :
    x ≤ y ↔ IsUpwardHasseWalk (hP.existsUnique_path x y).choose :=
  ⟨fun hxy ↦ let ⟨w, hw⟩ := exists_isUpwardHasseWalk_of_le hxy
    (hP.existsUnique_path x y).choose_spec.2 w hw.isPath ▸ hw, fun hw ↦ hw.le⟩

/-- In a finite partial order whose Hasse diagram is acyclic, the support of any upward Hasse
walk from `x` to `y` is equal to the interval `Set.Icc x y`. -/
theorem IsUpwardHasseWalk.support_eq_Icc_of_isAcyclic {P : Type*} [PartialOrder P] [Finite P]
    (hacyc : (SimpleGraph.hasse P).IsAcyclic) {x y : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w) :
    {z : P | z ∈ w.support} = Set.Icc x y := by
  refine Set.Subset.antisymm hw.isChain_support.1 fun z ⟨hxz, hzy⟩ ↦ ?_
  obtain ⟨w₁, hw₁⟩ := exists_isUpwardHasseWalk_of_le hxz
  obtain ⟨w₂, hw₂⟩ := exists_isUpwardHasseWalk_of_le hzy
  have hw_eq : w₁.append w₂ = w := congrArg Subtype.val <|
    (hacyc.subsingleton_path x y).elim ⟨w₁.append w₂, (hw₁.append hw₂).isPath⟩ ⟨w, hw.isPath⟩
  exact hw_eq ▸ SimpleGraph.Walk.support_subset_support_append_right w₁ w₂ w₂.start_mem_support

/-- Every interval `Set.Icc x y` in a finite tree poset $P$ is a chain (empty or linearly
ordered). -/
theorem isChain_Icc_of_isTreePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x y : P) : IsChain (· ≤ ·) (Set.Icc x y) := by
  by_cases hxy : x ≤ y
  · obtain ⟨w, hw⟩ := exists_isUpwardHasseWalk_of_le hxy
    exact hw.support_eq_Icc_of_isAcyclic hP.isAcyclic ▸ hw.isChain_support.2
  · exact (Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ False.elim (hxy (h1.trans h2)), False.elim⟩ :
      Set.Icc x y = ∅) ▸ Set.subsingleton_empty.isChain

/-- For an order-connected subset `S : Set P`, covering in the induced subposet `↑S` agrees with
covering in `P`. -/
theorem covBy_subtype_iff_of_ordConnected {P : Type*} [PartialOrder P] {S : Set P}
    (hS : S.OrdConnected) {x y : S} : x ⋖ y ↔ x.1 ⋖ y.1 := by
  simp only [covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun ⟨hlt, hmid⟩ ↦ ⟨hlt, fun z hxz hzy ↦
      (hmid ⟨z, hS.out x.2 y.2 ⟨hxz, hzy⟩⟩ hxz hzy).imp
        (congrArg Subtype.val) (congrArg Subtype.val)⟩,
    fun ⟨hlt, hmid⟩ ↦ ⟨hlt, fun z hxz hzy ↦ (hmid z.1 hxz hzy).imp Subtype.ext Subtype.ext⟩⟩

/-- For an order-connected subset `S : Set P`, the Hasse diagram of `↑S` is equal to the subgraph
of `SimpleGraph.hasse P` induced on `S`. -/
theorem hasse_subtype_eq_induce_of_ordConnected {P : Type*} [PartialOrder P] {S : Set P}
    (hS : S.OrdConnected) : SimpleGraph.hasse S = (SimpleGraph.hasse P).induce S := by
  ext x y; simp [SimpleGraph.hasse_adj, covBy_subtype_iff_of_ordConnected hS]

/-- Mapping an upward Hasse walk in an order-connected subposet `↑S` into `P` via a graph
homomorphism lifting `Subtype.val` preserves `IsUpwardHasseWalk`. -/
theorem IsUpwardHasseWalk.map_subtype {P : Type*} [PartialOrder P] {S : Set P}
    (hord : S.OrdConnected) (hom : SimpleGraph.hasse S →g SimpleGraph.hasse P)
    (hhom : ∀ u : S, hom u = u.1) :
    ∀ {a b : S} {w : (SimpleGraph.hasse S).Walk a b},
      IsUpwardHasseWalk w → IsUpwardHasseWalk (w.map hom)
  | _, _, .nil, _ => isUpwardHasseWalk_nil _
  | u, _, .cons hadj w', hw => by
    rename_i c; rw [isUpwardHasseWalk_cons] at hw
    have huc : hom u ⋖ hom c := by
      rw [hhom u, hhom c]; exact (covBy_subtype_iff_of_ordConnected hord).mp hw.1
    exact (isUpwardHasseWalk_cons _ _).mpr ⟨huc, hw.2.map_subtype hord hom hhom⟩

/-- In a finite tree poset $P$, every subset `S : Set P` whose induced subgraph in
`SimpleGraph.hasse P` is connected is order-connected (`Set.OrdConnected S`). -/
theorem ordConnected_of_connected_induce_hasse {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {S : Set P} (hconn : ((SimpleGraph.hasse P).induce S).Connected) :
    S.OrdConnected := by
  classical
  refine Set.ordConnected_iff.mpr fun a ha b hb hab z hz ↦ ?_
  obtain ⟨q⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let pP : (SimpleGraph.hasse P).Walk a b := q.toPath.1.map (SimpleGraph.Embedding.induce S).toHom
  have hpP_path : pP.IsPath := SimpleGraph.Walk.IsPath.mk'
    (SimpleGraph.Walk.support_map _ _ ▸ q.toPath.2.support_nodup.map Subtype.val_injective)
  obtain ⟨w, hw⟩ := exists_isUpwardHasseWalk_of_le hab
  have hw_eq : pP = w := congrArg Subtype.val <|
    (hP.isAcyclic.subsingleton_path a b).elim ⟨pP, hpP_path⟩ ⟨w, hw.isPath⟩
  have hz_supp : z ∈ pP.support := hw_eq ▸
    (show z ∈ {u : P | u ∈ w.support} from (hw.support_eq_Icc_of_isAcyclic hP.isAcyclic).symm ▸ hz)
  obtain ⟨⟨_, hu⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ _ ▸ hz_supp)
  exact hu

/-- In a finite tree poset $P$, any subset `S : Set P` inducing a connected subgraph of
`SimpleGraph.hasse P` is itself a tree poset under the induced order. -/
theorem isTreePoset_of_connected_induce_hasse {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {S : Set P} (hconn : ((SimpleGraph.hasse P).induce S).Connected) :
    IsTreePoset S := by
  rw [isTreePoset_iff,
    hasse_subtype_eq_induce_of_ordConnected (ordConnected_of_connected_induce_hasse hP hconn)]
  exact ⟨hconn, hP.isAcyclic.induce S⟩

/-! ### Rank function and maximal chains in finite graded posets -/

private lemma not_mem_support_of_covBy_walk {P : Type*} [PartialOrder P] :
    ∀ {a b : P} {w : (SimpleGraph.hasse P).Walk a b}, IsUpwardHasseWalk w →
      ∀ {z : P}, a ≤ z → z ≤ b → (∀ u ∈ w.support, z ≤ u ∨ u ≤ z) → z ∈ w.support
  | _, _, .nil, _, _, haz, hza, _ => by simp [le_antisymm hza haz]
  | a, b, .cons hadj w', hw, z, haz, hzb, hcomp => by
    rename_i c; rw [isUpwardHasseWalk_cons] at hw
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    refine (eq_or_lt_of_le haz).elim (fun h ↦ Or.inl h.symm) fun hlt ↦ Or.inr ?_
    have hcz : c ≤ z := (hcomp c (by simp)).elim
      (fun hzc ↦ (hw.1.eq_or_eq hlt.le hzc).elim (fun h1 ↦ absurd h1 hlt.ne') fun h2 ↦ h2.ge) id
    exact not_mem_support_of_covBy_walk hw.2 hcz hzb fun u hu ↦ hcomp u (by simp [hu])

/-- The support of any upward Hasse walk from a minimal element to a maximal element is a
maximal chain. -/
theorem IsUpwardHasseWalk.isMaxChain_support {P : Type*} [PartialOrder P] {a b : P}
    {w : (SimpleGraph.hasse P).Walk a b} (hw : IsUpwardHasseWalk w)
    (ha : IsMin a) (hb : IsMax b) : IsMaxChain (· ≤ ·) {z : P | z ∈ w.support} := by
  refine ⟨hw.isChain_support.2, fun D hD hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
  have haz : a ≤ z := (eq_or_ne a z).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (hD (hsub w.start_mem_support) hz hne).elim id fun hza ↦ ha hza
  have hzb : z ≤ b := (eq_or_ne z b).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (hD hz (hsub w.end_mem_support) hne).elim id fun hbz ↦ hb hbz
  exact not_mem_support_of_covBy_walk hw haz hzb fun u hu ↦
    (eq_or_ne z u).elim (fun h ↦ Or.inl (h ▸ le_rfl)) fun hne ↦ hD hz (hsub hu) hne

private lemma isMaxChain_mem_of_comparable {P : Type*} [PartialOrder P] {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {z : P} (hcomp : ∀ c ∈ C, z ≤ c ∨ c ≤ z) : z ∈ C := by
  have hch : IsChain (· ≤ ·) (insert z C) := fun u hu v hv hne ↦ by
    rcases Set.mem_insert_iff.mp hu with rfl | huC <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvC
    · exact absurd rfl hne
    · exact hcomp v hvC
    · exact (hcomp u huC).symm
    · exact hC.1 huC hvC hne
  exact hC.2 hch (Set.subset_insert z C) ▸ Set.mem_insert z C

/-- Every maximal chain in a finite nonempty partial order is the support of an upward Hasse
walk from a minimal element to a maximal element. -/
theorem exists_isUpwardHasseWalk_of_isMaxChain {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] {C : Set P} (hC : IsMaxChain (· ≤ ·) C) :
    ∃ (a b : P) (w : (SimpleGraph.hasse P).Walk a b),
      IsMin a ∧ IsMax b ∧ IsUpwardHasseWalk w ∧ {z : P | z ∈ w.support} = C := by
  have hCne : C.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    obtain ⟨x₀⟩ := ‹Nonempty P›
    exact Set.singleton_ne_empty x₀
      (hC.2 Set.subsingleton_singleton.isChain (Set.empty_subset {x₀})).symm
  let wfLT : WellFounded ((· < ·) : P → P → Prop) := Finite.to_wellFoundedLT
  let wfGT : WellFounded ((· > ·) : P → P → Prop) := Finite.to_wellFoundedGT
  let a := wfLT.min C hCne; let b := wfGT.min C hCne
  have haC : a ∈ C := wfLT.min_mem C hCne; have hbC : b ∈ C := wfGT.min_mem C hCne
  have ha_le : ∀ c ∈ C, a ≤ c := fun c hc ↦ (eq_or_ne a c).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (hC.1 haC hc hne).elim id fun hca ↦
      False.elim (wfLT.not_lt_min C hc (lt_of_le_of_ne hca hne.symm))
  have hb_ge : ∀ c ∈ C, c ≤ b := fun c hc ↦ (eq_or_ne c b).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (hC.1 hc hbC hne).elim id fun hbc ↦
      False.elim (wfGT.not_lt_min C hc (lt_of_le_of_ne hbc hne.symm))
  have ha_min : IsMin a := fun x hxa ↦ by
    by_contra hnot; have hlt := lt_of_le_of_ne hxa fun h ↦ hnot (h ▸ le_rfl)
    exact wfLT.not_lt_min C
      (isMaxChain_mem_of_comparable hC fun c hc ↦ Or.inl (hlt.le.trans (ha_le c hc))) hlt
  have hb_max : IsMax b := fun y hby ↦ by
    by_contra hnot; have hlt := lt_of_le_of_ne hby fun h ↦ hnot (h.symm ▸ le_rfl)
    exact wfGT.not_lt_min C
      (isMaxChain_mem_of_comparable hC fun c hc ↦ Or.inr ((hb_ge c hc).trans hlt.le)) hlt
  have hwalk : ∀ u ∈ C, ∃ w : (SimpleGraph.hasse P).Walk u b,
      IsUpwardHasseWalk w ∧ {z : P | z ∈ w.support} = {z ∈ C | u ≤ z} := fun u ↦ by
    induction u using wfGT.induction with
    | h u ih =>
      intro huC
      by_cases hub : u = b
      · subst hub; refine ⟨.nil, isUpwardHasseWalk_nil b, Set.ext fun z ↦ ?_⟩
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact ⟨fun h ↦ ⟨h ▸ huC, h ▸ le_rfl⟩, fun ⟨hzC, hzu⟩ ↦ le_antisymm (hb_ge z hzC) hzu⟩
      · let S := {c ∈ C | u < c}
        let u' := wfLT.min S ⟨b, hbC, lt_of_le_of_ne (hb_ge u huC) hub⟩
        obtain ⟨hu'C, huu'⟩ := wfLT.min_mem S ⟨b, hbC, lt_of_le_of_ne (hb_ge u huC) hub⟩
        have hsplit : ∀ c ∈ C, c ≤ u ∨ u' ≤ c := fun c hc ↦ by
          by_cases hcu : c ≤ u
          · exact Or.inl hcu
          · have huc : u < c := lt_of_le_of_ne
              ((hC.1 huC hc (fun h ↦ hcu (h.symm ▸ le_rfl))).resolve_right hcu)
              (fun h ↦ hcu (h ▸ le_rfl))
            exact Or.inr ((eq_or_ne u' c).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
              (hC.1 hu'C hc hne).resolve_right fun hcu' ↦
                wfLT.not_lt_min S ⟨hc, huc⟩ (lt_of_le_of_ne hcu' hne.symm))
        have hcov : u ⋖ u' := covBy_iff_lt_and_eq_or_eq.mpr ⟨huu', fun z h1 h2 ↦
          (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm) fun hlt1 ↦
            (eq_or_lt_of_le h2).elim Or.inr fun hlt2 ↦
              False.elim (wfLT.not_lt_min S ⟨isMaxChain_mem_of_comparable hC fun c hc ↦
                (hsplit c hc).elim (fun h ↦ Or.inr (h.trans hlt1.le))
                  (fun h ↦ Or.inl (hlt2.le.trans h)), hlt1⟩ hlt2)⟩
        obtain ⟨w', hw', hsupp'⟩ := ih u' huu' hu'C
        refine ⟨.cons (SimpleGraph.hasse_adj.mpr (Or.inl hcov)) w',
          (isUpwardHasseWalk_cons _ _).mpr ⟨hcov, hw'⟩, Set.ext fun z ↦ ?_⟩
        change z ∈ u :: w'.support ↔ z ∈ C ∧ u ≤ z
        rw [List.mem_cons, show (z ∈ w'.support) = (z ∈ {t : P | t ∈ w'.support}) from rfl, hsupp']
        exact ⟨fun h ↦ h.elim (fun hzu ↦ ⟨hzu ▸ huC, hzu ▸ le_rfl⟩)
          fun ⟨hzC, hu'z⟩ ↦ ⟨hzC, huu'.le.trans hu'z⟩,
          fun ⟨hzC, huz⟩ ↦ (eq_or_lt_of_le huz).elim (fun h ↦ Or.inl h.symm) fun hlt ↦
            Or.inr ⟨hzC, (hsplit z hzC).resolve_left hlt.not_ge⟩⟩
  obtain ⟨w, hw, hsupp⟩ := hwalk a haC
  exact ⟨a, b, w, ha_min, hb_max, hw, hsupp.trans (Set.ext fun z ↦
    ⟨fun h ↦ h.1, fun hzC ↦ ⟨hzC, ha_le z hzC⟩⟩)⟩

/-- In a finite nonempty partial order, every maximal chain induces a connected subgraph of
`SimpleGraph.hasse P`. -/
theorem isConnected_induce_hasse_of_isMaxChain {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] {C : Set P} (hC : IsMaxChain (· ≤ ·) C) :
    ((SimpleGraph.hasse P).induce C).Connected := by
  classical
  obtain ⟨a, _, w, _, _, _, hsupp⟩ := exists_isUpwardHasseWalk_of_isMaxChain hC
  have hwC : ∀ z ∈ w.support, z ∈ C := fun z hz ↦ hsupp ▸ hz
  let wInd := w.induce C hwC; have : Nonempty C := ⟨⟨a, hwC a w.start_mem_support⟩⟩
  have hmem : ∀ x : C, x ∈ wInd.support := fun x ↦ by
    rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
    exact show x.1 ∈ {z : P | z ∈ w.support} from hsupp.symm ▸ x.2
  exact SimpleGraph.Connected.mk fun u v ↦
    (wInd.takeUntil u (hmem u)).reachable.symm.trans (wInd.takeUntil v (hmem v)).reachable

/-- The rank `posetHeight (Set.Iic x) - 1` of an element `x` in a partial order `P`. -/
noncomputable def gradedRank {P : Type*} [PartialOrder P] (x : P) : ℕ :=
  posetHeight (Set.Iic x) - 1

/-- Definitional unfolding of `gradedRank`. -/
theorem gradedRank_def {P : Type*} [PartialOrder P] (x : P) :
    gradedRank x = posetHeight (Set.Iic x) - 1 := by rfl

private lemma gradedRank_add_one_eq_posetHeight_Iic {P : Type*} [PartialOrder P] [Finite P]
    (x : P) : gradedRank x + 1 = posetHeight (Set.Iic x) := by
  have : Nonempty (Set.Iic x) := ⟨⟨x, le_rfl⟩⟩
  have := posetHeight_pos (Set.Iic x); rw [gradedRank_def]; omega

/-- Strict monotonicity of `gradedRank` on any finite partial order: if `x < y`, then
`gradedRank x + 1 ≤ gradedRank y`. -/
theorem gradedRank_add_one_le_of_lt {P : Type*} [PartialOrder P] [Finite P] {x y : P}
    (hxy : x < y) : gradedRank x + 1 ≤ gradedRank y := by
  obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight (Set.Iic x)
  let emb : Set.Iic x → Set.Iic y := fun u ↦ ⟨u.1, u.2.trans hxy.le⟩
  let D : Set (Set.Iic y) := insert ⟨y, le_rfl⟩ (emb '' C)
  have hD_chain : IsChain (· ≤ ·) D := fun a ha b hb hne ↦ by
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨v, hv, rfl⟩
    · exact absurd rfl hne
    · exact Or.inr (v.2.trans hxy.le)
    · exact Or.inl (u.2.trans hxy.le)
    · exact hC hu hv fun h ↦ hne (congrArg emb h)
  have hnotmem : (⟨y, le_rfl⟩ : Set.Iic y) ∉ emb '' C := fun ⟨u, _, hu⟩ ↦
    (congrArg Subtype.val hu ▸ u.2).not_gt hxy
  have hD_card : D.ncard = C.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
      Set.ncard_image_of_injective (f := emb) C
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.Iic y → P) h)]
  have := ncard_le_posetHeight_of_isChain hD_chain
  have := gradedRank_add_one_eq_posetHeight_Iic x
  have := gradedRank_add_one_eq_posetHeight_Iic y; omega

/-- Every element in a finite partial order has `gradedRank x < posetHeight P`. -/
theorem gradedRank_lt_posetHeight {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    gradedRank x < posetHeight P := by
  have := posetHeight_le_of_isWeakSubposet (P := Set.Iic x) (Q := P)
    ⟨Subtype.val, Subtype.val_injective, fun _ _ h ↦ h⟩
  have := gradedRank_add_one_eq_posetHeight_Iic x; omega

/-- An element in a finite partial order is minimal if and only if `gradedRank x = 0`. -/
theorem isMin_iff_gradedRank_eq_zero {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    IsMin x ↔ gradedRank x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hr y hyx ↦ ?_⟩
  · have : Nonempty (Set.Iic x) := ⟨⟨x, le_rfl⟩⟩
    have : Subsingleton (Set.Iic x) :=
      ⟨fun a b ↦ Subtype.ext (le_antisymm (a.2.trans (hmin b.2)) (b.2.trans (hmin a.2)))⟩
    have : Nat.card (Set.Iic x) = 1 := Nat.card_unique
    have := posetHeight_le_natCard (Set.Iic x); rw [gradedRank_def]; omega
  · by_contra hne
    have := gradedRank_add_one_le_of_lt (lt_of_le_of_ne hyx fun h ↦ hne (h ▸ le_rfl)); omega

/-- An element in a finite partial order has `gradedRank x = 0` if and only if it is minimal. -/
@[simp]
theorem gradedRank_eq_zero_iff {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    gradedRank x = 0 ↔ IsMin x :=
  (isMin_iff_gradedRank_eq_zero x).symm

private lemma isUpwardHasseWalk_copy {P : Type*} [PartialOrder P] {x y x' y' : P}
    {w : (SimpleGraph.hasse P).Walk x y} (hw : IsUpwardHasseWalk w)
    (hx : x = x') (hy : y = y') : IsUpwardHasseWalk (w.copy hx hy) := by
  subst hx hy; exact hw

private lemma exists_upwardWalk_from_isMin_length_gradedRank {P : Type*} [PartialOrder P]
    [Finite P] (x : P) :
    ∃ (a : P) (w : (SimpleGraph.hasse P).Walk a x),
      IsMin a ∧ IsUpwardHasseWalk w ∧ w.length = gradedRank x := by
  have : Nonempty (Set.Iic x) := ⟨⟨x, le_rfl⟩⟩
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxChain_ncard_eq_posetHeight (Set.Iic x)
  obtain ⟨a₀, b₀, w₀, ha₀, hb₀, hw₀, hsupp₀⟩ := exists_isUpwardHasseWalk_of_isMaxChain hM
  have hb₀_val : b₀.1 = x := le_antisymm b₀.2 (hb₀ (show b₀ ≤ ⟨x, le_rfl⟩ from b₀.2))
  have hord : (Set.Iic x).OrdConnected := (IsLowerSet.Iic x).ordConnected
  let hom : SimpleGraph.hasse (Set.Iic x) →g SimpleGraph.hasse P :=
    ⟨Subtype.val, fun h ↦ by
      rw [SimpleGraph.hasse_adj] at h ⊢
      exact h.imp (covBy_subtype_iff_of_ordConnected hord).mp
        (covBy_subtype_iff_of_ordConnected hord).mp⟩
  let w : (SimpleGraph.hasse P).Walk a₀.1 x := (w₀.map hom).copy rfl hb₀_val
  have hw : IsUpwardHasseWalk w :=
    isUpwardHasseWalk_copy (hw₀.map_subtype hord hom (fun _ ↦ rfl)) rfl hb₀_val
  have ha : IsMin a₀.1 := fun z hza ↦ ha₀ (show (⟨z, hza.trans a₀.2⟩ : Set.Iic x) ≤ a₀ from hza)
  have hncard := hw₀.ncard_support
  rw [hsupp₀, hMcard, ← gradedRank_add_one_eq_posetHeight_Iic x] at hncard
  have : w.length = w₀.length := by simp [w]
  exact ⟨a₀.1, w, ha, hw, by omega⟩

/-- Jordan–Dedekind property on finite graded posets: every covering relation `x ⋖ y` increases
`gradedRank` by $+1$. -/
theorem CovBy.gradedRank_eq {P : Type*} [PartialOrder P] [Finite P] (hgrad : IsGradedPoset P)
    {x y : P} (hxy : x ⋖ y) : gradedRank y = gradedRank x + 1 := by
  obtain ⟨a₁, w₁, ha₁, hw₁, hlen₁⟩ := exists_upwardWalk_from_isMin_length_gradedRank x
  obtain ⟨a₂, w₂, ha₂, hw₂, hlen₂⟩ := exists_upwardWalk_from_isMin_length_gradedRank y
  obtain ⟨b, w₃, hb, hw₃⟩ := exists_isUpwardHasseWalk_isMax y
  have hu₁ : IsUpwardHasseWalk (w₁.append (.cons (SimpleGraph.hasse_adj.mpr (Or.inl hxy)) w₃)) :=
    hw₁.append ((isUpwardHasseWalk_cons _ _).mpr ⟨hxy, hw₃⟩)
  have hm₁ := (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) _ (hu₁.isMaxChain_support ha₁ hb)
  have hm₂ := (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) _
    ((hw₂.append hw₃).isMaxChain_support ha₂ hb)
  rw [hu₁.ncard_support, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hlen₁] at hm₁
  rw [(hw₂.append hw₃).ncard_support, SimpleGraph.Walk.length_append, hlen₂] at hm₂; omega

/-- In a finite nonempty graded poset $P$, an element `x` is maximal if and only if
`gradedRank x = posetHeight P - 1`. -/
theorem isMax_iff_gradedRank_eq_posetHeight_sub_one {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] (hgrad : IsGradedPoset P) (x : P) :
    IsMax x ↔ gradedRank x = posetHeight P - 1 := by
  refine ⟨fun hmax ↦ ?_, fun hr y hxy ↦ ?_⟩
  · obtain ⟨a, w, ha, hw, hlen⟩ := exists_upwardWalk_from_isMin_length_gradedRank x
    have hm := (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) _
      (hw.isMaxChain_support ha hmax)
    rw [hw.ncard_support, hlen] at hm; omega
  · by_contra hnot
    have := gradedRank_add_one_le_of_lt (lt_of_le_of_ne hxy fun h ↦ hnot (h ▸ le_rfl))
    have := gradedRank_lt_posetHeight y; have := posetHeight_pos P; omega

/-- In any finite partial order, every vertex of degree at most $1$ in `SimpleGraph.hasse P` is
minimal or maximal. -/
theorem isMin_or_isMax_of_natCard_neighborSet_le_one {P : Type*} [PartialOrder P] [Finite P]
    {v : P} (hdeg : Nat.card ((SimpleGraph.hasse P).neighborSet v) ≤ 1) :
    IsMin v ∨ IsMax v := by
  by_contra hnot; push Not at hnot
  obtain ⟨u, _, huv⟩ := exists_ge_covBy_of_lt_finite (exists_lt_of_not_isMin hnot.1).choose_spec
  obtain ⟨w, hvw, _⟩ := exists_covBy_le_of_lt_finite (exists_gt_of_not_isMax hnot.2).choose_spec
  have hsub : ({u, w} : Set P) ⊆ (SimpleGraph.hasse P).neighborSet v := fun z hz ↦
    (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ SimpleGraph.hasse_adj.mpr (Or.inr huv))
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ SimpleGraph.hasse_adj.mpr (Or.inl hvw)
  have htwo : 2 ≤ ((SimpleGraph.hasse P).neighborSet v).ncard := by
    rw [← Set.ncard_pair (ne_of_lt (huv.lt.trans hvw.lt))]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Nat.card_coe_set_eq] at hdeg; omega

end Papers.arxiv_2405_09635
