module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Improved approximation ratio
   for covering pliable set families", arXiv:2404.00683, https://arxiv.org/abs/2404.00683.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2404_00683.HollowChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import Papers.arxiv_2404_00683.LaminarWitness

/-!
# Rooted tree bound and core-degree bound for $\gamma$-pliable families

This module formalizes Lemma `l:no-chain` (`main.tex:452-456`) and Lemma `l:2C`
(`main.tex:360-368`) of Zeev Nutov, *"Improved approximation ratio for covering pliable set
families"* (`arXiv:2404.00683`).

## Main results

* `Papers.arxiv_2404_00683.tree_card_edgeFinset_le_of_partition` and
  `Papers.arxiv_2404_00683.tree_card_edgeFinset_le_of_two_children_root`:
  Lemma `l:no-chain` (`main.tex:452-456`) for finite rooted trees (`SimpleGraph.IsTree`).
* `Papers.arxiv_2404_00683.sum_cutDeg_cores_le` and
  `Papers.arxiv_2404_00683.sum_cutDeg_cores_le_of_isSymmetric`:
  Lemma `l:2C` (`main.tex:360-368`), bounding $\sum_{C \in \mathcal{C}} d_I(C)$ by
  $5(2|\mathcal{C}| - 1)$ for any $\gamma$-pliable family and by $10(|\mathcal{C}| - 1)$
  when $\mathcal{F}$ is also symmetric.
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

section RootedTreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- In any finite rooted tree `(T, r)`, the sum of the numbers of children over all vertices
equals `T.edgeFinset.card`. -/
theorem sum_card_childrenFinset_eq_card_edgeFinset {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) :
    ∑ u : V, (hT.childrenFinset r u).card = T.edgeFinset.card := by
  classical
  have hdisj : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint (hT.childrenFinset r) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (hT.childrenFinset r u₁) (hT.childrenFinset r u₂)
    rw [disjoint_left]
    intro v hv₁ hv₂
    rw [hT.mem_childrenFinset_iff] at hv₁ hv₂
    exact hne (hv₁.unique_parent hv₂)
  have hunion : Finset.univ.biUnion (hT.childrenFinset r) = Finset.univ.erase r := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, hT.mem_childrenFinset_iff, mem_erase, and_true]
    constructor
    · rintro ⟨w, hw⟩
      exact hw.ne_root
    · intro hv
      exact ⟨hT.treeParent r v, hT.isChild_treeParent hv⟩
  have hsum : ∑ u : V, (hT.childrenFinset r u).card = (Finset.univ.erase r).card := by
    rw [← hunion, card_biUnion (fun u₁ h₁ u₂ h₂ hne ↦ hdisj h₁ h₂ hne)]
  have hedge := hT.card_edgeFinset
  rw [hsum, card_erase_of_mem (mem_univ r), card_univ]
  omega

/-- Auxiliary strengthening of Lemma `l:no-chain` when the root `r` lies in `R`:
`|E_T| ≤ 2(|R| - 1)` (with `1 ≤ |R|`). -/
theorem tree_card_edgeFinset_le_of_root_mem_left {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {R W : Finset V} (hdisj : Disjoint R W)
    (hcov : R ∪ W = Finset.univ)
    (hW : ∀ w ∈ W, w ≠ r → 2 ≤ (hT.childrenFinset r w).card) (hr : r ∈ R) :
    T.edgeFinset.card + 2 ≤ 2 * R.card ∧ 1 ≤ R.card ∧ T.edgeFinset.card ≤ 2 * (R.card - 1) := by
  have hsum_all := sum_card_childrenFinset_eq_card_edgeFinset hT r
  have hW_sub : W ⊆ Finset.univ := subset_univ W
  have hrW : r ∉ W := disjoint_left.mp hdisj hr
  have h2W : 2 * W.card ≤ T.edgeFinset.card := by
    calc
      2 * W.card = ∑ _w ∈ W, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ W, (hT.childrenFinset r w).card :=
        Finset.sum_le_sum fun w hw ↦ hW w hw fun h ↦ hrW (h ▸ hw)
      _ ≤ ∑ u : V, (hT.childrenFinset r u).card :=
        Finset.sum_le_sum_of_subset hW_sub
      _ = T.edgeFinset.card := hsum_all
  have hRW : R.card + W.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hcov, card_univ]
  have hedge := hT.card_edgeFinset
  have hR1 : 1 ≤ R.card := card_pos.mpr ⟨r, hr⟩
  omega

/-- Lemma `l:no-chain` (`main.tex:452-456`, first part): for a finite rooted tree `(T, r)` and a
partition `R, W` of `V` where every `w ∈ W \ {r}` has at least `2` children and `R` is nonempty
(equivalently, `r` is not a leaf when `r ∈ W`, matching `main.tex:458`), we have
`|E_T| ≤ 2|R| - 1`. -/
theorem tree_card_edgeFinset_le_of_partition {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {R W : Finset V} (hdisj : Disjoint R W)
    (hcov : R ∪ W = Finset.univ)
    (hW : ∀ w ∈ W, w ≠ r → 2 ≤ (hT.childrenFinset r w).card) (hR : R.Nonempty) :
    T.edgeFinset.card + 1 ≤ 2 * R.card ∧ 1 ≤ R.card ∧ T.edgeFinset.card ≤ 2 * R.card - 1 := by
  by_cases hr : r ∈ R
  · have h := tree_card_edgeFinset_le_of_root_mem_left hT r hdisj hcov hW hr
    omega
  · have hrW : r ∈ W := by
      have : r ∈ R ∪ W := hcov ▸ mem_univ r
      exact (mem_union.mp this).resolve_left hr
    obtain ⟨x, hxR⟩ := hR
    have hxr : x ≠ r := fun h ↦ hr (h ▸ hxR)
    have hcr : 1 ≤ (hT.childrenFinset r r).card := by
      obtain ⟨c, ⟨hrc, _⟩, _⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := x)).mp
          ⟨hT.isAncestor_root r x, hxr⟩
      exact card_pos.mpr ⟨c, hT.mem_childrenFinset_iff.mpr hrc⟩
    have hsum_all := sum_card_childrenFinset_eq_card_edgeFinset hT r
    have hsumW : 1 + 2 * (W.card - 1) ≤ ∑ w ∈ W, (hT.childrenFinset r w).card := by
      rw [← Finset.add_sum_erase _ _ hrW]
      have hrest : 2 * (W.erase r).card ≤ ∑ w ∈ W.erase r, (hT.childrenFinset r w).card := by
        calc
          2 * (W.erase r).card = ∑ _w ∈ W.erase r, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ W.erase r, (hT.childrenFinset r w).card :=
            Finset.sum_le_sum fun w hw ↦ hW w (mem_erase.mp hw).2 (mem_erase.mp hw).1
      rw [card_erase_of_mem hrW] at hrest
      omega
    have hle : ∑ w ∈ W, (hT.childrenFinset r w).card ≤ T.edgeFinset.card :=
      (Finset.sum_le_sum_of_subset (subset_univ W)).trans hsum_all.le
    have hRW : R.card + W.card = Fintype.card V := by
      rw [← card_union_of_disjoint hdisj, hcov, card_univ]
    have hW1 : 1 ≤ W.card := card_pos.mpr ⟨r, hrW⟩
    have hR1 : 1 ≤ R.card := card_pos.mpr ⟨x, hxR⟩
    have hedge := hT.card_edgeFinset
    omega

/-- Lemma `l:no-chain` (`main.tex:452-456`, second part): if moreover the root `r` has at least
`2` children, then `|E_T| ≤ 2(|R| - 1)`. -/
theorem tree_card_edgeFinset_le_of_two_children_root {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {R W : Finset V} (hdisj : Disjoint R W)
    (hcov : R ∪ W = Finset.univ)
    (hW : ∀ w ∈ W, w ≠ r → 2 ≤ (hT.childrenFinset r w).card)
    (hroot2 : 2 ≤ (hT.childrenFinset r r).card) :
    T.edgeFinset.card + 2 ≤ 2 * R.card ∧ 1 ≤ R.card ∧ T.edgeFinset.card ≤ 2 * (R.card - 1) := by
  have hW_all : ∀ w ∈ W, 2 ≤ (hT.childrenFinset r w).card := by
    intro w hw
    by_cases hwr : w = r
    · exact hwr ▸ hroot2
    · exact hW w hw hwr
  have hsum_all := sum_card_childrenFinset_eq_card_edgeFinset hT r
  have h2W : 2 * W.card ≤ T.edgeFinset.card := by
    calc
      2 * W.card = ∑ _w ∈ W, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ W, (hT.childrenFinset r w).card := Finset.sum_le_sum hW_all
      _ ≤ ∑ u : V, (hT.childrenFinset r u).card := Finset.sum_le_sum_of_subset (subset_univ W)
      _ = T.edgeFinset.card := hsum_all
  have hRW : R.card + W.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hcov, card_univ]
  have hedge := hT.card_edgeFinset
  have h2E : 2 ≤ T.edgeFinset.card := by
    calc
      2 ≤ (hT.childrenFinset r r).card := hroot2
      _ ≤ ∑ u : V, (hT.childrenFinset r u).card :=
        Finset.single_le_sum (f := fun u ↦ (hT.childrenFinset r u).card)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
      _ = T.edgeFinset.card := hsum_all
  omega

end RootedTreeBound

section ContractedTree

/-- Simple graph induced by a parent map `p` with strictly increasing rank on non-root nodes. -/
private def parentGraph {α : Type*} (root : α) (p : α → α) (rk : α → ℕ)
    (hinc : ∀ x, x ≠ root → rk x < rk (p x)) : SimpleGraph α where
  Adj u v := (u ≠ root ∧ p u = v) ∨ (v ≠ root ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have := hinc u hu; rw [hp] at this; omega
    · have := hinc u hu; rw [hp] at this; omega⟩

/-- A finite graph on `α` defined by a parent map `p : α → α` with a strictly increasing rank
`rk : α → ℕ` on non-root nodes is a tree, and its `treeParent` coincides with `p`. -/
private theorem isTree_of_parent_map {α : Type*} [Finite α]
    (root : α) (p : α → α) (rk : α → ℕ)
    (hinc : ∀ x, x ≠ root → rk x < rk (p x)) :
    ∃ hG : (parentGraph root p rk hinc).IsTree,
      ∀ u, u ≠ root → hG.treeParent root u = p u := by
  classical
  have := Fintype.ofFinite α
  let G := parentGraph root p rk hinc
  let M : ℕ := Finset.univ.sup rk
  have hleM : ∀ u : α, rk u ≤ M := fun u ↦ Finset.le_sup (f := rk) (mem_univ u)
  -- For every `u`, build a path to `root` whose vertices all have rank ≥ `rk u`
  have hpath : ∀ u : α, ∃ w : G.Walk u root, w.IsPath ∧
      (∀ v ∈ w.support, rk u ≤ rk v) ∧ (∀ (hu : u ≠ root), w.snd = p u) := by
    intro u
    induction hn : M - rk u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      by_cases hu : u = root
      · subst hu
        exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun h ↦ absurd rfl h⟩
      · have hlt_rk : rk u < rk (p u) := hinc u hu
        have hle_p : rk (p u) ≤ M := hleM (p u)
        have hlt_n : M - rk (p u) < n := by omega
        obtain ⟨w', hw'_path, hw'_rk, -⟩ := ih (M - rk (p u)) hlt_n (p u) rfl
        have hadj : G.Adj u (p u) := Or.inl ⟨hu, rfl⟩
        have hu_not_mem : u ∉ w'.support := by
          intro hmem
          have := hw'_rk u hmem
          omega
        refine ⟨.cons hadj w', hw'_path.cons hu_not_mem, ?_, fun _ ↦ by simp⟩
        intro v hv
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact le_rfl
        · exact (hlt_rk.le).trans (hw'_rk v hv')
  have : Nonempty α := ⟨root⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨wu, -, -, -⟩ := hpath u
    obtain ⟨wv, -, -, -⟩ := hpath v
    exact ⟨wu.append wv.reverse⟩
  -- Edge set cardinality is `Fintype.card α - 1`
  have hedge_eq : G.edgeFinset = (Finset.univ.erase root).image fun u ↦ s(u, p u) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, mem_image]
    obtain ⟨u, v⟩ := e
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩, rfl⟩
      · exact ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩, Sym2.eq_swap⟩
    · rintro ⟨x, hx, hxy⟩
      rw [mem_erase] at hx
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx.1, rfl⟩
      · exact Or.inr ⟨hx.1, rfl⟩
  have hinj : Set.InjOn (fun u ↦ s(u, p u)) (Finset.univ.erase root : Set α) := by
    intro u hu v hv huv
    simp only [mem_coe, mem_erase] at hu hv
    rcases Sym2.eq_iff.mp huv with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have hlt1 := hinc u hu.1
      have hlt2 := hinc v hv.1
      rw [h2] at hlt1
      rw [← h1] at hlt2
      omega
  have hcard_finset : G.edgeFinset.card + 1 = Fintype.card α := by
    rw [hedge_eq, card_image_of_injOn hinj, card_erase_of_mem (mem_univ root), card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨root⟩
    omega
  have hcard : Nat.card G.edgeSet + 1 = Nat.card α := by
    have h1 : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card G.edgeSet]
      rfl
    rw [h1, Nat.card_eq_fintype_card]
    exact hcard_finset
  have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  refine ⟨htree, fun u hu ↦ ?_⟩
  obtain ⟨w, hw_path, -, hw_snd⟩ := hpath u
  have huniq : w = htree.uniquePath u root := htree.uniquePath_eq_of_isPath hw_path
  have hp_mem : p u ∈ (htree.uniquePath root u).support := by
    rw [← htree.uniquePath_reverse u root, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      ← huniq, ← hw_snd hu]
    exact w.getVert_mem_support 1
  have hchild : htree.IsChild root (p u) u := ⟨Or.inr ⟨hu, rfl⟩, hp_mem⟩
  exact htree.isAncestor_treeParent_of_isChild hchild

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A set `S` is contracted in the hollow-chain shortcutting iff `S ∈ L`, `S` is hollow in
`augmentedFamily L`, and `S` has exactly one child in `augmentedFamily L`. -/
private def IsContracted (F L : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ L ∧ IsHollow F (augmentedFamily L) S ∧ (laminarChildren (augmentedFamily L) S).card = 1

/-- The retained (non-contracted) nodes `B ⊆ augmentedFamily L`. -/
private noncomputable def retainedNodes (F L : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact (augmentedFamily L).filter fun S ↦ ¬IsContracted F L S

private theorem mem_retainedNodes {F L : Finset (Finset V)} {S : Finset V} :
    S ∈ retainedNodes F L ↔ S ∈ augmentedFamily L ∧ ¬IsContracted F L S := by
  classical
  simp [retainedNodes]

/-- The parent of a nonempty proper set `S ∈ L` in `augmentedFamily L` (defaulting to `univ`
outside `L`). -/
private noncomputable def laminarParent (L : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  exact if h : ∃ T, IsLaminarChild (augmentedFamily L) T S then Classical.choose h else Finset.univ

private theorem laminarParent_isChild {L : Finset (Finset V)} (hlam : IsLaminar L)
    (hempty : (∅ : Finset V) ∉ L) (huniv : (Finset.univ : Finset V) ∉ L)
    {S : Finset V} (hSL : S ∈ L) :
    IsLaminarChild (augmentedFamily L) (laminarParent L S) S := by
  classical
  have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hSL)
  have hSnu : S ≠ Finset.univ := fun h ↦ huniv (h ▸ hSL)
  obtain ⟨T, hT, -⟩ :=
    hlam.augmented.existsUnique_parent (univ_mem_augmentedFamily L) (subset_augmentedFamily L hSL)
      hSne hSnu
  have hex : ∃ T, IsLaminarChild (augmentedFamily L) T S := ⟨T, hT⟩
  simp only [laminarParent, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem laminarParent_eq_of_isChild {L : Finset (Finset V)} (hlam : IsLaminar L)
    (hempty : (∅ : Finset V) ∉ L) (huniv : (Finset.univ : Finset V) ∉ L)
    {S P : Finset V} (hSL : S ∈ L) (hP : IsLaminarChild (augmentedFamily L) P S) :
    laminarParent L S = P := by
  have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hSL)
  have hSnu : S ≠ Finset.univ := fun h ↦ huniv (h ▸ hSL)
  obtain ⟨T, _, huniq⟩ :=
    hlam.augmented.existsUnique_parent (univ_mem_augmentedFamily L) (subset_augmentedFamily L hSL)
      hSne hSnu
  exact (huniq _ (laminarParent_isChild hlam hempty huniv hSL)).trans (huniq P hP).symm

/-- The unique child of a contracted node `S` (defaulting to `∅` if `S` does not have a child). -/
private noncomputable def uniqueChild (L : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  exact if h : ∃ A, IsLaminarChild (augmentedFamily L) S A then Classical.choose h else ∅

private theorem uniqueChild_spec {F L : Finset (Finset V)} {S : Finset V}
    (hcon : IsContracted F L S) :
    ∀ A, IsLaminarChild (augmentedFamily L) S A ↔ A = uniqueChild L S := by
  classical
  obtain ⟨A₀, hA₀⟩ := card_eq_one.mp hcon.2.2
  have hA₀c : IsLaminarChild (augmentedFamily L) S A₀ :=
    mem_laminarChildren.mp (hA₀ ▸ mem_singleton_self A₀)
  have hex : ∃ A, IsLaminarChild (augmentedFamily L) S A := ⟨A₀, hA₀c⟩
  have hch : IsLaminarChild (augmentedFamily L) S (uniqueChild L S) := by
    simp only [uniqueChild, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hch_eq : uniqueChild L S = A₀ := by
    have : uniqueChild L S ∈ laminarChildren (augmentedFamily L) S := mem_laminarChildren.mpr hch
    rw [hA₀, mem_singleton] at this
    exact this
  intro A
  rw [← mem_laminarChildren, hA₀, mem_singleton, hch_eq]

private theorem uniqueChild_card_lt {F L : Finset (Finset V)} {S : Finset V}
    (hcon : IsContracted F L S) : (uniqueChild L S).card < S.card :=
  card_lt_card (((uniqueChild_spec hcon) (uniqueChild L S)).mpr rfl).ssubset

/-- Walk down from `S` along unique children of contracted nodes until hitting a retained node. -/
private noncomputable def chainBottom (F L : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  exact if h : IsContracted F L S then
    chainBottom F L (uniqueChild L S)
  else
    S
termination_by S.card
decreasing_by exact uniqueChild_card_lt h

private theorem chainBottom_of_not_contracted {F L : Finset (Finset V)} {S : Finset V}
    (h : ¬IsContracted F L S) : chainBottom F L S = S := by
  classical
  rw [chainBottom]
  simp [h]

private theorem chainBottom_of_contracted {F L : Finset (Finset V)} {S : Finset V}
    (h : IsContracted F L S) : chainBottom F L S = chainBottom F L (uniqueChild L S) := by
  classical
  rw [chainBottom]
  simp [h]

private theorem chainBottom_mem_retained (F : Finset (Finset V)) {L : Finset (Finset V)}
    {S : Finset V} (hSL : S ∈ L) :
    chainBottom F L S ∈ retainedNodes F L ∧ chainBottom F L S ∈ L := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hcon : IsContracted F L S
    · rw [chainBottom_of_contracted hcon]
      have hch := ((uniqueChild_spec hcon) (uniqueChild L S)).mpr rfl
      have hchL : uniqueChild L S ∈ L := by
        have hM := hch.mem_child
        rw [mem_augmentedFamily] at hM
        rcases hM with heq | hL
        · exfalso
          have hss := hch.ssubset
          rw [heq] at hss
          exact not_lt_of_ge (card_le_univ S) (card_lt_card hss)
        · exact hL
      have hlt : (uniqueChild L S).card < n := hn ▸ uniqueChild_card_lt hcon
      exact ih (uniqueChild L S).card hlt hchL rfl
    · rw [chainBottom_of_not_contracted hcon]
      exact ⟨mem_retainedNodes.mpr ⟨subset_augmentedFamily L hSL, hcon⟩, hSL⟩

/-- Climb up from `S ∈ L` through contracted parents to find the chain length `ℓ` and top node
`S_ℓ ∈ L` (whose parent in `augmentedFamily L` lies in `retainedNodes F L`). -/
private theorem exists_chain_up {F L : Finset (Finset V)} (hlam : IsLaminar L)
    (hempty : (∅ : Finset V) ∉ L) (huniv : (Finset.univ : Finset V) ∉ L)
    {S : Finset V} (hSL : S ∈ L) :
    ∃ (hc : HollowChain F L),
      hc.sets 0 = S ∧
      laminarParent L (hc.sets (Fin.last hc.len)) ∈ retainedNodes F L ∧
      ∀ i : Fin (hc.len + 1), chainBottom F L (hc.sets i) = chainBottom F L S := by
  classical
  induction hn : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    let P := laminarParent L S
    have hPchild : IsLaminarChild (augmentedFamily L) P S :=
      laminarParent_isChild hlam hempty huniv hSL
    by_cases hPcon : IsContracted F L P
    · -- `P` is contracted, so climb from `P` and prepend `S`
      have hPL : P ∈ L := hPcon.1
      have hcard_lt : S.card < P.card := card_lt_card hPchild.ssubset
      have hP_le : P.card ≤ Fintype.card V := card_le_univ P
      have hlt : Fintype.card V - P.card < n := by omega
      obtain ⟨hc', hc'0, hc'top, hc'bot⟩ := ih (Fintype.card V - P.card) hlt hPL rfl
      have hPuniq : ∀ A, IsLaminarChild (augmentedFamily L) P A ↔ A = S := by
        have hS_eq : S = uniqueChild L P := (uniqueChild_spec hPcon S).mp hPchild
        intro A
        rw [uniqueChild_spec hPcon A, hS_eq]
      have hbotP : chainBottom F L P = chainBottom F L S := by
        rw [chainBottom_of_contracted hPcon]
        have hS_eq : S = uniqueChild L P := (uniqueChild_spec hPcon S).mp hPchild
        rw [← hS_eq]
      let sets' : Fin (hc'.len + 1 + 1) → Finset V :=
        Fin.cons S hc'.sets
      let hc : HollowChain F L :=
        { len := hc'.len + 1
          sets := sets'
          mem_L := Fin.cases hSL hc'.mem_L
          ne_univ := by
            rw [← Fin.succ_last]
            exact hc'.ne_univ
          isHollow_succ := Fin.cases (by simpa [sets', hc'0] using hPcon.2.1) hc'.isHollow_succ
          unique_child := Fin.cases (by simpa [sets', hc'0] using hPuniq) hc'.unique_child }
      refine ⟨hc, rfl, ?_, ?_⟩
      · change laminarParent L (sets' (Fin.last (hc'.len + 1))) ∈ retainedNodes F L
        rw [← Fin.succ_last]
        exact hc'top
      · intro i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          change chainBottom F L (hc'.sets j) = chainBottom F L S
          rw [hc'bot j, hbotP]
    · -- `P` is retained: length-0 hollow chain `[S]`
      let hc : HollowChain F L :=
        { len := 0
          sets := fun _ ↦ S
          mem_L := fun _ ↦ hSL
          ne_univ := fun h ↦ huniv (h ▸ hSL)
          isHollow_succ := fun i ↦ Fin.elim0 i
          unique_child := fun i ↦ Fin.elim0 i }
      refine ⟨hc, rfl, mem_retainedNodes.mpr ⟨hPchild.mem_parent, hPcon⟩, fun _ ↦ rfl⟩

/-- Every `X ∈ L` with `chainBottom F L X = S₀` belongs to the hollow chain built up from `S₀`. -/
private theorem mem_chain_of_chainBottom_eq {F L : Finset (Finset V)} (hlam : IsLaminar L)
    (hempty : (∅ : Finset V) ∉ L) (huniv : (Finset.univ : Finset V) ∉ L)
    {S₀ : Finset V} {hc : HollowChain F L} (hc0 : hc.sets 0 = S₀)
    (hctop : laminarParent L (hc.sets (Fin.last hc.len)) ∈ retainedNodes F L)
    {X : Finset V} (hXL : X ∈ L) (hbot : chainBottom F L X = S₀) :
    ∃ i : Fin (hc.len + 1), hc.sets i = X := by
  classical
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hXcon : IsContracted F L X
    · have hch := ((uniqueChild_spec hXcon) (uniqueChild L X)).mpr rfl
      have hchL : uniqueChild L X ∈ L := by
        have hM := hch.mem_child
        rw [mem_augmentedFamily] at hM
        rcases hM with heq | hL
        · exfalso
          have hss := hch.ssubset
          rw [heq] at hss
          exact not_lt_of_ge (card_le_univ X) (card_lt_card hss)
        · exact hL
      have hchbot : chainBottom F L (uniqueChild L X) = S₀ := by
        rw [← chainBottom_of_contracted hXcon]
        exact hbot
      have hlt : (uniqueChild L X).card < n := hn ▸ uniqueChild_card_lt hXcon
      obtain ⟨i, hi⟩ := ih (uniqueChild L X).card hlt hchL hchbot rfl
      -- Since `laminarParent L (uniqueChild L X) = X` is contracted, `i` cannot be `Fin.last`
      have hpar : laminarParent L (hc.sets i) = X := by
        rw [hi]
        exact laminarParent_eq_of_isChild hlam hempty huniv hchL hch
      have hine : i ≠ Fin.last hc.len := by
        intro heq
        rw [heq] at hpar
        have hXret : ¬IsContracted F L X := (mem_retainedNodes.mp (hpar ▸ hctop)).2
        exact hXret hXcon
      have hilt : i.val < hc.len := by
        have := i.isLt
        have : i.val ≠ hc.len := fun h ↦ hine (Fin.ext h)
        omega
      let iFin : Fin hc.len := ⟨i.val, hilt⟩
      have hi_cast : i = iFin.castSucc := Fin.ext rfl
      have hchild_succ : IsLaminarChild (augmentedFamily L) (hc.sets iFin.succ) (hc.sets i) := by
        rw [hi_cast]
        exact (hc.unique_child iFin (hc.sets iFin.castSucc)).mpr rfl
      have heq_succ : hc.sets iFin.succ = X := by
        rw [← hpar]
        exact (laminarParent_eq_of_isChild hlam hempty huniv (hc.mem_L i) hchild_succ).symm
      exact ⟨iFin.succ, heq_succ⟩
    · rw [chainBottom_of_not_contracted hXcon] at hbot
      exact ⟨0, hc0.trans hbot.symm⟩

/-- Lemma `l:2C` (`main.tex:360-368`, core proof handling both general and symmetric cases):
given a nonempty $\gamma$-pliable set family `F` and an inclusion-minimal cover `I` such that
every edge of `I` covers some core in `cores F`, we have
$\sum_{C \in \mathcal{C}} d_I(C) \le 5(2|\mathcal{C}| - 1)$, and if `F` is symmetric then
$\sum_{C \in \mathcal{C}} d_I(C) \le 10(|\mathcal{C}| - 1)$. -/
private theorem sum_cutDeg_cores_le_core {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    (hF : IsGammaPliable ends F) (hFne : F.Nonempty) (hI : IsMinimalCover ends F I)
    (hcov_core : ∀ e ∈ I, ∃ C ∈ cores F, e ∈ Cslib.Multigraph.edgeCut ends C) :
    (∑ C ∈ cores F, cutDeg ends I C ≤ 5 * (2 * (cores F).card - 1) ∧ 1 ≤ (cores F).card) ∧
    (IsSymmetric F →
      ∑ C ∈ cores F, cutDeg ends I C ≤ 10 * ((cores F).card - 1) ∧ 2 ≤ (cores F).card) := by
  classical
  -- Step 1: Obtain a laminar witness family `L ⊆ F` for `I` via Lemma `l:witness`
  obtain ⟨L, hL, hlam⟩ := hF.isPliable.exists_laminar_witnessFamily hI
  have hemptyF : (∅ : Finset V) ∉ F := hI.isCover.notMem_empty
  have hunivF : (Finset.univ : Finset V) ∉ F := hI.isCover.notMem_univ
  have hemptyL : (∅ : Finset V) ∉ L := fun h ↦ hemptyF (hL.subset h)
  have hunivL : (Finset.univ : Finset V) ∉ L := fun h ↦ hunivF (hL.subset h)
  let M : Finset (Finset V) := augmentedFamily L
  let B : Finset (Finset V) := retainedNodes F L
  have hunivB : Finset.univ ∈ B :=
    mem_retainedNodes.mpr ⟨univ_mem_augmentedFamily L, fun h ↦ hunivL h.1⟩
  let root : {S // S ∈ B} := ⟨Finset.univ, hunivB⟩
  -- Step 2: For every retained non-root node `S₀ ∈ B.erase univ`, pick its maximal hollow chain
  have hB_erase_sub_L : ∀ S₀ ∈ B.erase Finset.univ, S₀ ∈ L := by
    intro S₀ hS₀
    rw [mem_erase] at hS₀
    have hM := (mem_retainedNodes.mp hS₀.2).1
    rw [mem_augmentedFamily] at hM
    exact hM.resolve_left hS₀.1
  have hchain_ex : ∀ S₀ : {S // S ∈ B}, S₀ ≠ root →
      ∃ hc : HollowChain F L,
        hc.sets 0 = S₀.1 ∧
        laminarParent L (hc.sets (Fin.last hc.len)) ∈ B ∧
        ∀ i : Fin (hc.len + 1), chainBottom F L (hc.sets i) = S₀.1 := by
    intro S₀ hne
    have hS₀ne : S₀.1 ≠ Finset.univ := fun h ↦ hne (Subtype.ext h)
    have hS₀L : S₀.1 ∈ L := hB_erase_sub_L S₀.1 (mem_erase.mpr ⟨hS₀ne, S₀.2⟩)
    have hS₀ret : ¬IsContracted F L S₀.1 := (mem_retainedNodes.mp S₀.2).2
    obtain ⟨hc, hc0, hctop, hcbot⟩ := exists_chain_up hlam hemptyL hunivL hS₀L
    refine ⟨hc, hc0, hctop, fun i ↦ ?_⟩
    rw [hcbot i, chainBottom_of_not_contracted hS₀ret]
  let chainOf (u : {S // S ∈ B}) (hu : u ≠ root) : HollowChain F L :=
    Classical.choose (hchain_ex u hu)
  have hchainOf_spec (u : {S // S ∈ B}) (hu : u ≠ root) :=
    Classical.choose_spec (hchain_ex u hu)
  -- Step 3: Build the contracted tree `T_B` on `{S // S ∈ B}`
  let pB : {S // S ∈ B} → {S // S ∈ B} := fun u ↦
    if hu : u = root then root
    else ⟨laminarParent L ((chainOf u hu).sets (Fin.last (chainOf u hu).len)),
      (hchainOf_spec u hu).2.1⟩
  have hpB_inc : ∀ u : {S // S ∈ B}, u ≠ root → u.1.card < (pB u).1.card := by
    intro u hu
    simp only [pB, hu, ↓reduceDIte]
    have h0le : u.1.card ≤ ((chainOf u hu).sets (Fin.last (chainOf u hu).len)).card := by
      have h0eq : (chainOf u hu).sets 0 = u.1 := (hchainOf_spec u hu).1
      rw [← h0eq]
      exact card_le_card ((chainOf u hu).subset_of_le (Fin.zero_le _))
    have hpar_lt : ((chainOf u hu).sets (Fin.last (chainOf u hu).len)).card <
        (laminarParent L ((chainOf u hu).sets (Fin.last (chainOf u hu).len))).card :=
      card_lt_card
        (laminarParent_isChild hlam hemptyL hunivL
          ((chainOf u hu).mem_L (Fin.last (chainOf u hu).len))).ssubset
    exact lt_of_le_of_lt h0le hpar_lt
  obtain ⟨hTB, hTB_par⟩ := isTree_of_parent_map root pB (fun u ↦ u.1.card) hpB_inc
  -- Step 4: Every node `w ∈ B` has the same number of children in `T_B` as in `M`
  have hchildren_card : ∀ w : {S // S ∈ B},
      (hTB.childrenFinset root w).card = (laminarChildren M w.1).card := by
    intro w
    refine Finset.card_bij (fun u _ ↦
        if hu : u = root then Finset.univ
        else (chainOf u hu).sets (Fin.last (chainOf u hu).len))
      ?_ ?_ ?_
    · intro u hu_mem
      rw [hTB.mem_childrenFinset_iff] at hu_mem
      have hu_ne : u ≠ root := hu_mem.ne_root
      simp only [hu_ne, ↓reduceDIte, mem_laminarChildren]
      have hpw : pB u = w := by
        rw [← hTB_par u hu_ne]
        exact hTB.isAncestor_treeParent_of_isChild hu_mem
      have hpar_eq : laminarParent L ((chainOf u hu_ne).sets (Fin.last (chainOf u hu_ne).len)) =
          w.1 := by
        have := congrArg Subtype.val hpw
        simpa [pB, hu_ne] using this
      rw [← hpar_eq]
      exact laminarParent_isChild hlam hemptyL hunivL
        ((chainOf u hu_ne).mem_L (Fin.last (chainOf u hu_ne).len))
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [hTB.mem_childrenFinset_iff] at hu₁ hu₂
      have hne₁ : u₁ ≠ root := hu₁.ne_root
      have hne₂ : u₂ ≠ root := hu₂.ne_root
      simp only [hne₁, hne₂, ↓reduceDIte] at heq
      have hb₁ := (hchainOf_spec u₁ hne₁).2.2 (Fin.last _)
      have hb₂ := (hchainOf_spec u₂ hne₂).2.2 (Fin.last _)
      exact Subtype.ext (hb₁.symm.trans (by rw [heq]; exact hb₂))
    · intro A hA
      rw [mem_laminarChildren] at hA
      have hAL : A ∈ L := by
        have hAM := hA.mem_child
        rw [mem_augmentedFamily] at hAM
        rcases hAM with rfl | hL'
        · exact absurd (card_lt_card hA.ssubset) (not_lt_of_ge (card_le_univ w.1))
        · exact hL'
      have hbot := chainBottom_mem_retained F hAL
      let u : {S // S ∈ B} := ⟨chainBottom F L A, hbot.1⟩
      have hu_ne : u ≠ root := fun h ↦ by
        have hval : chainBottom F L A = Finset.univ := congrArg Subtype.val h
        exact hunivL (hval ▸ hbot.2)
      -- Show `A` is the top of `chainOf u hu_ne`
      have hA_in_chain : ∃ i, (chainOf u hu_ne).sets i = A :=
        mem_chain_of_chainBottom_eq hlam hemptyL hunivL
          (hchainOf_spec u hu_ne).1 (hchainOf_spec u hu_ne).2.1 hAL rfl
      obtain ⟨i, hiA⟩ := hA_in_chain
      have hparA : laminarParent L A = w.1 :=
        laminarParent_eq_of_isChild hlam hemptyL hunivL hAL hA
      have hi_last : i = Fin.last (chainOf u hu_ne).len := by
        by_contra hine
        have hilt : i.val < (chainOf u hu_ne).len := by
          have := i.isLt
          have : i.val ≠ (chainOf u hu_ne).len := fun h ↦ hine (Fin.ext h)
          omega
        let iFin : Fin (chainOf u hu_ne).len := ⟨i.val, hilt⟩
        have hch_next : IsLaminarChild M ((chainOf u hu_ne).sets iFin.succ) A := by
          rw [← hiA]
          have : i = iFin.castSucc := Fin.ext rfl
          rw [this]
          exact ((chainOf u hu_ne).unique_child iFin _).mpr rfl
        have hsucc_eq_w : (chainOf u hu_ne).sets iFin.succ = w.1 := by
          rw [← hparA]
          exact (laminarParent_eq_of_isChild hlam hemptyL hunivL hAL hch_next).symm
        have hwnot : ¬IsContracted F L w.1 := (mem_retainedNodes.mp w.2).2
        have hwcon : IsContracted F L w.1 := by
          rw [← hsucc_eq_w]
          refine ⟨(chainOf u hu_ne).mem_L iFin.succ, (chainOf u hu_ne).isHollow_succ iFin, ?_⟩
          have hset : laminarChildren M ((chainOf u hu_ne).sets iFin.succ) =
              {(chainOf u hu_ne).sets iFin.castSucc} := by
            ext T
            rw [mem_laminarChildren, mem_singleton]
            exact (chainOf u hu_ne).unique_child iFin T
          rw [hset, card_singleton]
        exact hwnot hwcon
      have htop_eq : (chainOf u hu_ne).sets (Fin.last (chainOf u hu_ne).len) = A := by
        rw [← hi_last, hiA]
      have hpu_eq : pB u = w := Subtype.ext (by
        simp only [pB, hu_ne, ↓reduceDIte, htop_eq, hparA])
      refine ⟨u, ?_, ?_⟩
      · rw [hTB.mem_childrenFinset_iff, ← hTB.treeParent_eq_iff hu_ne, hTB_par u hu_ne]
        exact hpu_eq
      · simp [hu_ne, htop_eq]
  -- Step 5: Partition `{S // S ∈ B}` into non-hollow (`RB`) and hollow (`WB`) nodes
  let RB : Finset {S // S ∈ B} := Finset.univ.filter fun u ↦ ¬IsHollow F M u.1
  let WB : Finset {S // S ∈ B} := Finset.univ.filter fun u ↦ IsHollow F M u.1
  have hRW_disj : Disjoint RB WB := by
    rw [disjoint_left]
    intro u h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hRW_cov : RB ∪ WB = Finset.univ := by
    ext u
    simp only [RB, WB, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em' (IsHollow F M u.1)
  have hWB_deg : ∀ w ∈ WB, w ≠ root → 2 ≤ (hTB.childrenFinset root w).card := by
    intro w hw hne
    rw [hchildren_card w]
    have hw_hol : IsHollow F M w.1 := (mem_filter.mp hw).2
    have hw_not_con : ¬IsContracted F L w.1 := (mem_retainedNodes.mp w.2).2
    have hwL : w.1 ∈ L := hB_erase_sub_L w.1 (mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), w.2⟩)
    obtain ⟨A, hA⟩ := exists_child_of_isHollow_mem hL.subset hlam hemptyF hwL hw_hol
    have hpos : 1 ≤ (laminarChildren M w.1).card := card_pos.mpr ⟨A, mem_laminarChildren.mpr hA⟩
    have hne1 : (laminarChildren M w.1).card ≠ 1 := fun h1 ↦ hw_not_con ⟨hwL, hw_hol, h1⟩
    omega
  -- `RB.card ≤ (cores F).card` and `RB.Nonempty`
  have hRB_le_cores : RB.card ≤ (cores F).card := by
    have hex_core : ∀ u ∈ RB, ∃ C ∈ cores F, OwnsCore M u.1 C := by
      intro u hu
      have hnh : ¬IsHollow F M u.1 := (mem_filter.mp hu).2
      rw [isHollow_iff] at hnh
      push Not at hnh
      exact hnh (mem_retainedNodes.mp u.2).1
    choose cOf hcOf using hex_core
    refine Finset.card_le_card_of_injOn (fun u ↦ if hu : u ∈ RB then cOf u hu else ∅) ?_ ?_
    · intro u hu
      simp only [mem_coe] at hu ⊢
      simp only [hu, ↓reduceDIte]
      exact (hcOf u hu).1
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_coe] at hu₁ hu₂
      simp only [hu₁, hu₂, ↓reduceDIte] at heq
      have h1 := (hcOf u₁ hu₁).2
      have h2 := (hcOf u₂ hu₂).2
      rw [heq] at h1
      have hCne : (cOf u₂ hu₂).Nonempty :=
        nonempty_iff_ne_empty.mpr fun h ↦ hemptyF (h ▸ cores_subset F (hcOf u₂ hu₂).1)
      obtain ⟨S, -, huniq⟩ := hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
      exact Subtype.ext ((huniq _ h1).trans (huniq _ h2).symm)
  have hcores_pos : 1 ≤ (cores F).card := card_pos.mpr (cores_nonempty_iff.mpr hFne)
  have hRB_ne : RB.Nonempty := by
    obtain ⟨C, hC⟩ := cores_nonempty_iff.mpr hFne
    have hCne : C.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hemptyF (h ▸ cores_subset F hC)
    obtain ⟨SC, hSCowns, -⟩ := hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
    have hSCnh : ¬IsHollow F M SC := fun hhol ↦ hhol.not_ownsCore hC hSCowns
    have hSCB : SC ∈ B := mem_retainedNodes.mpr ⟨hSCowns.mem, fun hcon ↦ hSCnh hcon.2.1⟩
    exact ⟨⟨SC, hSCB⟩, mem_filter.mpr ⟨mem_univ _, hSCnh⟩⟩
  -- Step 6: Bound `∑ C ∈ cores F, d_I(C) ≤ 5 * T_B.edgeFinset.card`
  have htotal_le_five_edges :
      ∑ C ∈ cores F, cutDeg ends I C ≤ 5 * (Finset.univ.erase root).card := by
    rw [sum_cutDeg_cores_eq_sum_coreCoverCount]
    -- Reindex sum over `I` to sum over `L` via the witness bijection
    let edgeOf (S : Finset V) (hS : S ∈ L) : E :=
      Classical.choose (hL.existsUnique_edge hS)
    have hedgeOf_spec (S : Finset V) (hS : S ∈ L) :
        edgeOf S hS ∈ I ∧ IsWitnessSet ends I (edgeOf S hS) S :=
      (Classical.choose_spec (hL.existsUnique_edge hS)).1
    have hsum_L :
        ∑ e ∈ I, coreCoverCount ends F e =
          ∑ S ∈ L, if hS : S ∈ L then coreCoverCount ends F (edgeOf S hS) else 0 := by
      symm
      refine Finset.sum_bij (fun S hS ↦ edgeOf S hS) ?_ ?_ ?_ ?_
      · intro S hS; exact (hedgeOf_spec S hS).1
      · intro S₁ h₁ S₂ h₂ heq
        have hw₁ := (hedgeOf_spec S₁ h₁).2
        have hw₂ := (hedgeOf_spec S₂ h₂).2
        rw [heq] at hw₁
        exact hL.eq_of_isWitnessSet h₁ h₂ hw₁ hw₂
      · intro e he
        obtain ⟨S, hSL, hSe⟩ := hL.exists_witness he
        exact ⟨S, hSL, (hedgeOf_spec S hSL).2.unique_edge hSe⟩
      · intro S hS
        simp [hS]
    rw [hsum_L]
    -- Group `S ∈ L` by `u = ⟨chainBottom F L S, ...⟩ ∈ univ.erase root`
    let proj : Finset V → {S // S ∈ B} := fun S ↦
      if hS : S ∈ L then ⟨chainBottom F L S, (chainBottom_mem_retained F hS).1⟩ else root
    have hmaps : ∀ S ∈ L, proj S ∈ Finset.univ.erase root := by
      intro S hS
      simp only [proj, hS, ↓reduceDIte, mem_erase, mem_univ, and_true]
      intro h
      have hval : chainBottom F L S = Finset.univ := congrArg Subtype.val h
      exact hunivL (hval ▸ (chainBottom_mem_retained F hS).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      ∑ u ∈ Finset.univ.erase root,
          ∑ S ∈ L.filter (fun S ↦ proj S = u),
            (if hS : S ∈ L then coreCoverCount ends F (edgeOf S hS) else 0)
          ≤ ∑ _u ∈ Finset.univ.erase root, 5 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hu_ne : u ≠ root := (mem_erase.mp hu).1
        let hc := chainOf u hu_ne
        obtain ⟨e_seq, a_seq, b_seq, hw_seq⟩ := hc.exists_hasWitnessEdges hL
        have hfib_eq :
            ∑ S ∈ L.filter (fun S ↦ proj S = u),
              (if hS : S ∈ L then coreCoverCount ends F (edgeOf S hS) else 0) =
            ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e_seq i) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ hc.sets i) ?_ ?_ ?_ ?_
          · intro i _
            rw [mem_filter]
            refine ⟨hc.mem_L i, ?_⟩
            simp only [proj, hc.mem_L i, ↓reduceDIte]
            exact Subtype.ext ((hchainOf_spec u hu_ne).2.2 i)
          · intro i₁ _ i₂ _ heq
            exact hc.sets_injective heq
          · intro S hS
            rw [mem_filter] at hS
            have hbot_eq : chainBottom F L S = u.1 := by
              have := congrArg Subtype.val hS.2
              simpa [proj, hS.1] using this
            obtain ⟨i, hi⟩ := mem_chain_of_chainBottom_eq hlam hemptyL hunivL
              (hchainOf_spec u hu_ne).1 (hchainOf_spec u hu_ne).2.1 hS.1 hbot_eq
            exact ⟨i, mem_univ i, hi⟩
          · intro i _
            simp only [hc.mem_L i, ↓reduceDIte]
            have heq_e : e_seq i = edgeOf (hc.sets i) (hc.mem_L i) :=
              (hw_seq.isWitnessSet i).unique_edge (hedgeOf_spec (hc.sets i) (hc.mem_L i)).2
            rw [heq_e]
        rw [hfib_eq]
        exact hc.sum_coreCoverCount_le_five hF hI.isCover hL hlam hcov_core hw_seq
      _ = 5 * (Finset.univ.erase root).card := by simp [mul_comm]
  have hTB_edge_eq :
      (Finset.univ.erase root).card =
        (parentGraph root pB (fun u ↦ u.1.card) hpB_inc).edgeFinset.card := by
    have := hTB.card_edgeFinset
    rw [card_erase_of_mem (mem_univ root), card_univ]
    omega
  -- Step 7: Apply Lemma `l:no-chain` for general and symmetric cases
  constructor
  · have hno := tree_card_edgeFinset_le_of_partition hTB root hRW_disj hRW_cov hWB_deg hRB_ne
    refine ⟨?_, hcores_pos⟩
    calc
      ∑ C ∈ cores F, cutDeg ends I C ≤ 5 * (Finset.univ.erase root).card := htotal_le_five_edges
      _ = 5 * (parentGraph root pB (fun u ↦ u.1.card) hpB_inc).edgeFinset.card := by
        rw [hTB_edge_eq]
      _ ≤ 5 * (2 * RB.card - 1) := Nat.mul_le_mul_left 5 hno.2.2
      _ ≤ 5 * (2 * (cores F).card - 1) := by omega
  · intro hsym
    have h2cores : 2 ≤ (cores F).card := hsym.two_le_card_cores hFne hemptyF
    have htree_sym : (Finset.univ.erase root).card ≤ 2 * (RB.card - 1) := by
      rw [hTB_edge_eq]
      by_cases hrootR : root ∈ RB
      · exact (tree_card_edgeFinset_le_of_root_mem_left hTB root hRW_disj hRW_cov hWB_deg
          hrootR).2.2
      · -- `root` (`Finset.univ`) is hollow, so by symmetry of `F` it must have ≥ 2 children
        have hroot_hol : IsHollow F M Finset.univ := by
          have : root ∈ RB ∪ WB := hRW_cov ▸ mem_univ root
          exact (mem_filter.mp ((mem_union.mp this).resolve_left hrootR)).2
        have hroot2 : 2 ≤ (hTB.childrenFinset root root).card := by
          rw [hchildren_card root]
          change 2 ≤ (laminarChildren M Finset.univ).card
          by_contra hlt2
          have hle1 : (laminarChildren M Finset.univ).card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · -- `0` children: contradicts `F.Nonempty` (since any core is owned by `univ`)
            obtain ⟨C, hC⟩ := cores_nonempty_iff.mpr hFne
            have hCne : C.Nonempty :=
              nonempty_iff_ne_empty.mpr fun h ↦ hemptyF (h ▸ cores_subset F hC)
            obtain ⟨SC, hSCowns, -⟩ :=
              hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
            have hSCne : SC ≠ Finset.univ := fun h ↦ hroot_hol.not_ownsCore hC (h ▸ hSCowns)
            have hSCssub : SC ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ SC, hSCne⟩
            obtain ⟨A, hAchild, -⟩ :=
              exists_child_superset (univ_mem_augmentedFamily L) hSCowns.mem hSCssub
            have hpos : 0 < (laminarChildren M Finset.univ).card :=
              card_pos.mpr ⟨A, mem_laminarChildren.mpr hAchild⟩
            omega
          · -- Unique child `A ∈ L ⊆ F`: then `Aᶜ ∈ F` contains a core owned by `univ`
            obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
            have hAchild : IsLaminarChild M Finset.univ A :=
              mem_laminarChildren.mp (hAeq ▸ mem_singleton_self A)
            have hAL : A ∈ L := by
              have hAM := hAchild.mem_child
              rw [mem_augmentedFamily] at hAM
              exact hAM.resolve_left hAchild.ssubset.ne
            have hAcomplF : Aᶜ ∈ F := hsym.compl_mem (hL.subset hAL)
            obtain ⟨C, hC, hCAc⟩ := exists_core_subset hAcomplF
            have hCne : C.Nonempty :=
              nonempty_iff_ne_empty.mpr fun h ↦ hemptyF (h ▸ cores_subset F hC)
            obtain ⟨SC, hSCowns, -⟩ :=
              hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
            have hSCne : SC ≠ Finset.univ := fun h ↦ hroot_hol.not_ownsCore hC (h ▸ hSCowns)
            have hSCssub : SC ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ SC, hSCne⟩
            obtain ⟨A', hA'child, hSCA'⟩ :=
              exists_child_superset (univ_mem_augmentedFamily L) hSCowns.mem hSCssub
            have hA'eq : A' = A := by
              have : A' ∈ laminarChildren M Finset.univ := mem_laminarChildren.mpr hA'child
              rw [hAeq, mem_singleton] at this
              exact this
            have hCA : C ⊆ A := hSCowns.subset.trans (hA'eq ▸ hSCA')
            obtain ⟨v, hv⟩ := hCne
            exact (mem_compl.mp (hCAc hv)) (hCA hv)
        exact (tree_card_edgeFinset_le_of_two_children_root hTB root hRW_disj hRW_cov hWB_deg
          hroot2).2.2
    refine ⟨?_, h2cores⟩
    calc
      ∑ C ∈ cores F, cutDeg ends I C ≤ 5 * (Finset.univ.erase root).card := htotal_le_five_edges
      _ ≤ 5 * (2 * (RB.card - 1)) := Nat.mul_le_mul_left 5 htree_sym
      _ ≤ 10 * ((cores F).card - 1) := by omega

/-- Lemma `l:2C` (`main.tex:360-365`, Equation `e:2C`): for a nonempty $\gamma$-pliable set
family `F` and an inclusion-minimal cover `I` such that every edge of `I` covers some
$C \in \mathcal{C}_{\mathcal{F}}$, we have
$\sum_{C \in \mathcal{C}_{\mathcal{F}}} d_I(C) \le 5 (2|\mathcal{C}_{\mathcal{F}}| - 1)$. -/
theorem sum_cutDeg_cores_le {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    (hF : IsGammaPliable ends F) (hFne : F.Nonempty) (hI : IsMinimalCover ends F I)
    (hcov_core : ∀ e ∈ I, ∃ C ∈ cores F, e ∈ Cslib.Multigraph.edgeCut ends C) :
    ∑ C ∈ cores F, cutDeg ends I C ≤ 5 * (2 * (cores F).card - 1) :=
  (sum_cutDeg_cores_le_core hF hFne hI hcov_core).1.1

/-- Lemma `l:2C` (`main.tex:366-367`, symmetric case): if in addition `F` is symmetric, then
$\sum_{C \in \mathcal{C}_{\mathcal{F}}} d_I(C) \le 10 (|\mathcal{C}_{\mathcal{F}}| - 1)$. -/
theorem sum_cutDeg_cores_le_of_isSymmetric {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} (hF : IsGammaPliable ends F) (hFne : F.Nonempty)
    (hI : IsMinimalCover ends F I) (hsym : IsSymmetric F)
    (hcov_core : ∀ e ∈ I, ∃ C ∈ cores F, e ∈ Cslib.Multigraph.edgeCut ends C) :
    ∑ C ∈ cores F, cutDeg ends I C ≤ 10 * ((cores F).card - 1) :=
  ((sum_cutDeg_cores_le_core hF hFne hI hcov_core).2 hsym).1

end ContractedTree

end Papers.arxiv_2404_00683
