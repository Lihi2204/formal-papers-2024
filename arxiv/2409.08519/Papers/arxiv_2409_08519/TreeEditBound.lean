module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08519.SubpathSignature
public import Papers.arxiv_2409_08519.TreeEdit
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Subpath-Signature Edit Distance Upper Bound (Xu et al. Theorem 2)

This module establishes the canonical bridge `LabeledTree.toFinRootedTree` from combinatorial
rooted merge trees to finite parent-pointer trees and proves the subpath-signature edit-distance
upper bound from Section 3.3 (`main.tex:293-298`, Xu et al. 2022, Theorem 2) under standard Lean
axioms:

If `1 < t` and `subpathMultiset T₁ t = subpathMultiset T₂ t`, then `T₁.size = T₂.size` and
`treeEditDist T₁.toFinRootedTree T₂.toFinRootedTree ≤ T₁.size - min (t - 1) (T₁.height + 1)`.

## Main definitions

* `Papers.arxiv_2409_08519.LabeledTree.validPosLabels` and
  `Papers.arxiv_2409_08519.LabeledTree.validPositions`: duplicate-free enumeration of all valid
  vertex addresses and labels in a `LabeledTree`.
* `Papers.arxiv_2409_08519.LabeledTree.toFinRootedTree`: canonical conversion to
  `FinRootedTree α`.

## Main results

* `Papers.arxiv_2409_08519.treeEditDist_le_of_subpathMultiset_eq`: exact unit-cost edit
  distance upper bound `T₁.size - min (t - 1) (T₁.height + 1)` via top-down subtree moves along
  a matched ancestor chain.
* `Papers.arxiv_2409_08519.treeEditBound_nonvacuity_witness`: concrete non-degenerate 4-node
  height-2 witness verifying the theorem hypotheses and bound.
-/

public section

namespace Papers.arxiv_2409_08519

/-! ### Top-Down Subtree-Move Construction Along a Shared Ancestor Chain -/

section SubtreeMoveChain

variable {α : Type*}

/-- Fixed-size rooted tree wrapper avoiding dependent `Fin.cast` during subtree-move induction. -/
private structure FixedTree (n : ℕ) (α : Type*) where
  root : Fin n
  parent : Fin n → Option (Fin n)
  label : Fin n → α
  depth : Fin n → ℕ
  parent_root : parent root = none
  parent_isSome_of_ne_root : ∀ v, v ≠ root → (parent v).isSome
  depth_root : depth root = 0
  depth_of_parent : ∀ v p, parent v = some p → depth v = depth p + 1

private def FixedTree.toFinRootedTree {n : ℕ} (T : FixedTree n α) : FinRootedTree α :=
  ⟨n, T.root, T.parent, T.label, T.depth, T.parent_root, T.parent_isSome_of_ne_root,
    T.depth_root, T.depth_of_parent⟩

private def FixedTree.subtreeMove {n : ℕ} (T : FixedTree n α) (v p : Fin n)
    (hv : v ≠ T.root) (hnot : ¬ T.toFinRootedTree.IsAncestor v p) : FixedTree n α :=
  let M := T.toFinRootedTree.subtreeMove v p hv hnot
  ⟨M.root, M.parent, M.label, M.depth, M.parent_root, M.parent_isSome_of_ne_root,
    M.depth_root, M.depth_of_parent⟩

/-- Ancestor-closed sets contain every ancestor of each member. -/
private theorem mem_of_isAncestor_closed {n : ℕ} {T : FixedTree n α} {F : Finset (Fin n)}
    (hclosed : ∀ x ∈ F, ∀ p, T.parent x = some p → p ∈ F)
    {w y : Fin n} (hanc : T.toFinRootedTree.IsAncestor w y) (hy : y ∈ F) : w ∈ F := by
  suffices ∀ a b : Fin T.toFinRootedTree.size, T.toFinRootedTree.IsAncestor a b →
      b ∈ F → a ∈ F from this w y hanc hy
  intro a b hab
  induction hab with
  | refl => exact id
  | @step p v hpar _ ih => exact fun hv => ih (hclosed v hv p hpar)

/-- Inductive invariant step: given `T₁, T₂ : FixedTree n α` sharing root and labels, an
ancestor-closed agreed set `F` containing `root`, and a preserved chain `u₁ → ... → uₘ` whose tail
`C = {u₂, ..., uₘ}` satisfies either `(u₁ ∈ F ∧ C ⊆ F)` or `(u₁ ∉ F ∧ Disjoint F C)`, `T₁` reaches
`T₂` in at most `(Finset.univ \ (F ∪ C)).card` subtree moves. -/
private theorem fixedTree_reach_of_invariant {n : ℕ}
    (T₂ : FixedTree n α) (u₁ : Fin n) (C : Finset (Fin n))
    (hC_chain : ∀ c ∈ C, ∃ p, T₂.parent c = some p ∧ (p = u₁ ∨ p ∈ C)) :
    ∀ k (T₁ : FixedTree n α) (F : Finset (Fin n)),
      T₁.root = T₂.root →
      T₁.label = T₂.label →
      T₂.root ∈ F →
      (∀ x ∈ F, ∀ p, T₁.parent x = some p → p ∈ F) →
      (∀ x ∈ F, T₁.parent x = T₂.parent x) →
      (∀ c ∈ C, T₁.parent c = T₂.parent c) →
      ((u₁ ∈ F ∧ C ⊆ F) ∨ (u₁ ∉ F ∧ Disjoint F C)) →
      (Finset.univ \ (F ∪ C)).card = k →
      ∃ c ≤ k, TreeEditReach T₁.toFinRootedTree T₂.toFinRootedTree c := by
  intro k
  induction k with
  | zero =>
    intro T₁ F hroot hlbl hrF hclosed hagree hCagree hpart hcard
    have huniv : Finset.univ ⊆ F ∪ C := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hcard)
    have hpar : T₁.parent = T₂.parent := by
      funext x
      have hx : x ∈ F ∪ C := huniv (Finset.mem_univ x)
      rcases Finset.mem_union.mp hx with hxF | hxC
      · exact hagree x hxF
      · exact hCagree x hxC
    have heq : T₁.toFinRootedTree = T₂.toFinRootedTree := by
      rcases T₁ with ⟨r₁, p₁, l₁, d₁, _, _, _, _⟩
      rcases T₂ with ⟨r₂, p₂, l₂, d₂, _, _, _, _⟩
      exact FinRootedTree.ext_same_size _ _ _ _ _ _ _ _ hroot hpar hlbl
    exact ⟨0, le_rfl, heq ▸ TreeEditReach.refl _⟩
  | succ k ih =>
    intro T₁ F hroot hlbl hrF hclosed hagree hCagree hpart hcard
    have hrem_nonempty : (Finset.univ \ (F ∪ C)).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hnotF_nonempty : (Finset.univ \ F).Nonempty := by
      obtain ⟨z, hz⟩ := hrem_nonempty
      refine ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
      intro hzF
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left C hzF)
    obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image (Finset.univ \ F) T₂.depth hnotF_nonempty
    have hw_notF : w ∉ F := (Finset.mem_sdiff.mp hw_mem).2
    have hw_ne_r : w ≠ T₂.root := fun h => hw_notF (h ▸ hrF)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T₂.parent_isSome_of_ne_root w hw_ne_r)
    have hpF : p ∈ F := by
      by_contra hpnotF
      have hdp := T₂.depth_of_parent w p hp
      have hle := hw_min p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnotF⟩)
      omega
    have hw_notC : w ∉ C := by
      intro hwC
      obtain ⟨q, hq, hq_case⟩ := hC_chain w hwC
      rw [hp] at hq
      injection hq with hqp
      subst hqp
      rcases hpart with ⟨_, hCF⟩ | ⟨hu1_notF, hdisj⟩
      · exact hw_notF (hCF hwC)
      · rcases hq_case with rfl | hpC
        · exact hu1_notF hpF
        · exact Finset.disjoint_left.mp hdisj hpF hpC
    have hnot_anc : ¬ T₁.toFinRootedTree.IsAncestor w p :=
      fun hanc => hw_notF (mem_of_isAncestor_closed hclosed hanc hpF)
    have hw_ne_r1 : w ≠ T₁.root := hroot.symm ▸ hw_ne_r
    let T₁' := T₁.subtreeMove w p hw_ne_r1 hnot_anc
    have hstep : TreeEditReach T₁.toFinRootedTree T₁'.toFinRootedTree 1 :=
      TreeEditReach.subtreeMove T₁.toFinRootedTree w p hw_ne_r1 hnot_anc
    have hpar_T₁' : ∀ x, T₁'.parent x = if x = w then some p else T₁.parent x := fun _ => rfl
    have hclosed_F : ∀ x ∈ F, ∀ q, T₁'.parent x = some q → q ∈ F := by
      intro x hxF q hq
      have hxw : x ≠ w := fun h => hw_notF (h ▸ hxF)
      rw [hpar_T₁'] at hq
      simp only [hxw, ↓reduceIte] at hq
      exact hclosed x hxF q hq
    have hagree_F : ∀ x ∈ F, T₁'.parent x = T₂.parent x := by
      intro x hxF
      have hxw : x ≠ w := fun h => hw_notF (h ▸ hxF)
      rw [hpar_T₁']
      simp only [hxw, ↓reduceIte]
      exact hagree x hxF
    have hCagree' : ∀ c ∈ C, T₁'.parent c = T₂.parent c := by
      intro c hcC
      have hcw : c ≠ w := fun h => hw_notC (h ▸ hcC)
      rw [hpar_T₁']
      simp only [hcw, ↓reduceIte]
      exact hCagree c hcC
    by_cases hwu : w = u₁
    · subst hwu
      let F' := insert w F ∪ C
      have hsub_eq : Finset.univ \ (F' ∪ C) = (Finset.univ \ (F ∪ C)).erase w := by
        ext x
        simp only [F', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase]
        tauto
      have hw_in_rem : w ∈ Finset.univ \ (F ∪ C) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by
          simp only [Finset.mem_union, not_or]; exact ⟨hw_notF, hw_notC⟩⟩
      have hcard' : (Finset.univ \ (F' ∪ C)).card = k := by
        rw [hsub_eq, Finset.card_erase_of_mem hw_in_rem, hcard]
        omega
      have hclosed' : ∀ x ∈ F', ∀ q, T₁'.parent x = some q → q ∈ F' := by
        intro x hxF' q hq
        simp only [F', Finset.mem_union, Finset.mem_insert] at hxF' ⊢
        rcases hxF' with (rfl | hxF) | hxC
        · rw [hpar_T₁'] at hq
          simp only [↓reduceIte, Option.some.injEq] at hq
          subst hq
          exact Or.inl (Or.inr hpF)
        · exact Or.inl (Or.inr (hclosed_F x hxF q hq))
        · rw [hCagree' x hxC] at hq
          obtain ⟨q', hq', hq'_case⟩ := hC_chain x hxC
          rw [hq] at hq'
          injection hq' with hqq'
          subst hqq'
          rcases hq'_case with rfl | hqC
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hqC
      have hagree' : ∀ x ∈ F', T₁'.parent x = T₂.parent x := by
        intro x hxF'
        simp only [F', Finset.mem_union, Finset.mem_insert] at hxF'
        rcases hxF' with (rfl | hxF) | hxC
        · rw [hpar_T₁', hp]; simp
        · exact hagree_F x hxF
        · exact hCagree' x hxC
      have hpart' : (w ∈ F' ∧ C ⊆ F') ∨ (w ∉ F' ∧ Disjoint F' C) :=
        Or.inl ⟨Finset.mem_union_left C (Finset.mem_insert_self w F), Finset.subset_union_right⟩
      obtain ⟨c, hc, hreach⟩ := ih T₁' F' hroot hlbl
        (Finset.mem_union_left C (Finset.mem_insert_of_mem hrF))
        hclosed' hagree' hCagree' hpart' hcard'
      exact ⟨1 + c, by omega, TreeEditReach.trans hstep hreach⟩
    · let F' := insert w F
      have hsub_eq : Finset.univ \ (F' ∪ C) = (Finset.univ \ (F ∪ C)).erase w := by
        ext x
        simp only [F', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase]
        tauto
      have hw_in_rem : w ∈ Finset.univ \ (F ∪ C) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by
          simp only [Finset.mem_union, not_or]; exact ⟨hw_notF, hw_notC⟩⟩
      have hcard' : (Finset.univ \ (F' ∪ C)).card = k := by
        rw [hsub_eq, Finset.card_erase_of_mem hw_in_rem, hcard]
        omega
      have hclosed' : ∀ x ∈ F', ∀ q, T₁'.parent x = some q → q ∈ F' := by
        intro x hxF' q hq
        simp only [F', Finset.mem_insert] at hxF' ⊢
        rcases hxF' with rfl | hxF
        · rw [hpar_T₁'] at hq
          simp only [↓reduceIte, Option.some.injEq] at hq
          subst hq
          exact Or.inr hpF
        · exact Or.inr (hclosed_F x hxF q hq)
      have hagree' : ∀ x ∈ F', T₁'.parent x = T₂.parent x := by
        intro x hxF'
        simp only [F', Finset.mem_insert] at hxF'
        rcases hxF' with rfl | hxF
        · rw [hpar_T₁', hp]; simp
        · exact hagree_F x hxF
      have hpart' : (u₁ ∈ F' ∧ C ⊆ F') ∨ (u₁ ∉ F' ∧ Disjoint F' C) := by
        rcases hpart with ⟨hu1F, hCF⟩ | ⟨hu1_notF, hdisj⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem hu1F, hCF.trans (Finset.subset_insert w F)⟩
        · refine Or.inr ⟨?_, ?_⟩
          · simp only [F', Finset.mem_insert, not_or]
            exact ⟨Ne.symm hwu, hu1_notF⟩
          · exact Finset.disjoint_insert_left.mpr ⟨hw_notC, hdisj⟩
      obtain ⟨c, hc, hreach⟩ := ih T₁' F' hroot hlbl (Finset.mem_insert_of_mem hrF)
        hclosed' hagree' hCagree' hpart' hcard'
      exact ⟨1 + c, by omega, TreeEditReach.trans hstep hreach⟩

/-- **Top-down subtree-move theorem along a shared chain**: if `T₁, T₂ : FixedTree n α` share the
same root and labels and agree along a nodup chain `u` of length `m ≥ 1`, then `T₁` reaches `T₂`
in at most `n - m` subtree moves. -/
private theorem fixedTree_reach_of_shared_chain {n : ℕ} (T₁ T₂ : FixedTree n α)
    (hroot : T₁.root = T₂.root) (hlbl : T₁.label = T₂.label)
    (u : List (Fin n)) (hu_ne : u ≠ []) (hu_nodup : u.Nodup)
    (hchain : ∀ i (hi : i + 1 < u.length),
      T₁.parent (u[i + 1]) = some (u[i]) ∧ T₂.parent (u[i + 1]) = some (u[i])) :
    ∃ c ≤ n - u.length, TreeEditReach T₁.toFinRootedTree T₂.toFinRootedTree c := by
  cases u with
  | nil => exact absurd rfl hu_ne
  | cons u₁ utail =>
    let C : Finset (Fin n) := utail.toFinset
    have hu1_notC : u₁ ∉ C := by
      simp only [C, List.mem_toFinset]
      exact (List.nodup_cons.mp hu_nodup).1
    have hC_card : C.card = utail.length :=
      List.toFinset_card_of_nodup (List.nodup_cons.mp hu_nodup).2
    have hC_chain : ∀ c ∈ C, ∃ p, T₂.parent c = some p ∧ (p = u₁ ∨ p ∈ C) := by
      intro c hc
      simp only [C, List.mem_toFinset] at hc
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hc
      have hj' : j + 1 < (u₁ :: utail).length := by simp; omega
      have hstep := (hchain j hj').2
      simp only [List.getElem_cons_succ, hcj] at hstep
      cases j with
      | zero => exact ⟨u₁, hstep, Or.inl rfl⟩
      | succ j' =>
        simp only [List.getElem_cons_succ] at hstep
        exact ⟨utail[j'], hstep, Or.inr (List.mem_toFinset.mpr (List.getElem_mem _))⟩
    have hCagree : ∀ c ∈ C, T₁.parent c = T₂.parent c := by
      intro c hc
      simp only [C, List.mem_toFinset] at hc
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hc
      have hj' : j + 1 < (u₁ :: utail).length := by simp; omega
      have hstep := hchain j hj'
      simp only [List.getElem_cons_succ, hcj] at hstep
      exact hstep.1.trans hstep.2.symm
    have hr_notC : T₂.root ∉ C := by
      intro hrC
      obtain ⟨p, hp, _⟩ := hC_chain T₂.root hrC
      rw [T₂.parent_root] at hp
      simp at hp
    by_cases hu1r : u₁ = T₂.root
    · subst hu1r
      let F₀ := insert T₂.root C
      have hF₀_union : F₀ ∪ C = insert T₂.root C := by
        ext x; simp [F₀]
      have hF₀_card : (F₀ ∪ C).card = utail.length + 1 := by
        rw [hF₀_union, Finset.card_insert_of_notMem hu1_notC, hC_card]
      have hclosed : ∀ x ∈ F₀, ∀ p, T₁.parent x = some p → p ∈ F₀ := by
        intro x hx p hp
        simp only [F₀, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxC
        · rw [← hroot, T₁.parent_root] at hp; simp at hp
        · rw [hCagree x hxC] at hp
          obtain ⟨q, hq, hq_case⟩ := hC_chain x hxC
          rw [hp] at hq
          injection hq with hqp
          subst hqp
          exact hq_case
      have hagree : ∀ x ∈ F₀, T₁.parent x = T₂.parent x := by
        intro x hx
        simp only [F₀, Finset.mem_insert] at hx
        rcases hx with rfl | hxC
        · rw [← hroot, T₁.parent_root, hroot, T₂.parent_root]
        · exact hCagree x hxC
      have hrem : (Finset.univ \ (F₀ ∪ C)).card = n - (T₂.root :: utail).length := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hF₀_card, List.length_cons]
      exact fixedTree_reach_of_invariant T₂ T₂.root C hC_chain
        (n - (T₂.root :: utail).length) T₁ F₀ hroot hlbl (Finset.mem_insert_self _ _)
        hclosed hagree hCagree
        (Or.inl ⟨Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩) hrem
    · let F₀ : Finset (Fin n) := {T₂.root}
      have hF₀_card : (F₀ ∪ C).card = utail.length + 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hr_notC),
          Finset.card_singleton, hC_card, Nat.add_comm]
      have hclosed : ∀ x ∈ F₀, ∀ p, T₁.parent x = some p → p ∈ F₀ := by
        intro x hx p hp
        simp only [F₀, Finset.mem_singleton] at hx
        subst hx
        rw [← hroot, T₁.parent_root] at hp
        simp at hp
      have hagree : ∀ x ∈ F₀, T₁.parent x = T₂.parent x := by
        intro x hx
        simp only [F₀, Finset.mem_singleton] at hx
        subst hx
        rw [← hroot, T₁.parent_root, hroot, T₂.parent_root]
      have hrem : (Finset.univ \ (F₀ ∪ C)).card = n - (u₁ :: utail).length := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hF₀_card, List.length_cons]
      have hpart : (u₁ ∈ F₀ ∧ C ⊆ F₀) ∨ (u₁ ∉ F₀ ∧ Disjoint F₀ C) :=
        Or.inr ⟨by simp [F₀, hu1r], Finset.disjoint_singleton_left.mpr hr_notC⟩
      exact fixedTree_reach_of_invariant T₂ u₁ C hC_chain (n - (u₁ :: utail).length) T₁ F₀
        hroot hlbl (Finset.mem_singleton_self _) hclosed hagree hCagree hpart hrem

end SubtreeMoveChain

/-! ### Canonical Bridge `LabeledTree.toFinRootedTree` -/

namespace LabeledTree

variable {α : Type*}

/-- Complete list of `(address, label)` pairs for all vertices of a `LabeledTree`, starting with
the root `([], T.rootLabel)`. -/
def validPosLabels : LabeledTree α → List (List ℕ × α)
  | .node x cs => ([], x) :: validPosLabelsList 0 cs
where
  /-- Concatenate child `(address, label)` lists shifted by child index `idx`. -/
  validPosLabelsList (idx : ℕ) : List (LabeledTree α) → List (List ℕ × α)
    | [] => []
    | c :: cs =>
      (c.validPosLabels.map fun p => (idx :: p.1, p.2)) ++ validPosLabelsList (idx + 1) cs

/-- Complete duplicate-free list of all valid vertex addresses in a `LabeledTree`. -/
def validPositions (T : LabeledTree α) : List (List ℕ) :=
  T.validPosLabels.map Prod.fst

/-- Length of `validPosLabels` equals `T.size`. -/
theorem length_validPosLabels (T : LabeledTree α) : T.validPosLabels.length = T.size := by
  cases T with
  | node x cs =>
    rw [validPosLabels, size_node, List.length_cons]
    suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (∀ c ∈ l, c.validPosLabels.length = c.size) →
        (validPosLabels.validPosLabelsList idx l).length = (l.map size).sum by
      rw [h 0 cs fun c _ => length_validPosLabels c]
      omega
    intro idx l
    induction l generalizing idx with
    | nil => intro _; simp [validPosLabels.validPosLabelsList]
    | cons a as ih =>
      intro hrec
      simp only [validPosLabels.validPosLabelsList, List.length_append, List.length_map,
        List.map_cons, List.sum_cons]
      rw [hrec a (List.mem_cons_self ..),
        ih (idx + 1) (fun c hc => hrec c (List.mem_cons_of_mem _ hc))]
termination_by sizeOf T

/-- Length of `validPositions` equals `T.size`. -/
theorem length_validPositions (T : LabeledTree α) : T.validPositions.length = T.size := by
  rw [validPositions, List.length_map, length_validPosLabels]

/-- The labels in `validPosLabels` form the exact multiset `T.allLabels`. -/
theorem map_snd_validPosLabels (T : LabeledTree α) :
    ((T.validPosLabels.map Prod.snd : List α) : Multiset α) = T.allLabels := by
  cases T with
  | node x cs =>
    rw [validPosLabels, allLabels_node, List.map_cons]
    change x ::ₘ ((validPosLabels.validPosLabelsList 0 cs).map Prod.snd : Multiset α) =
      x ::ₘ (cs.map allLabels).sum
    congr 1
    suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (∀ c ∈ l, ((c.validPosLabels.map Prod.snd : List α) : Multiset α) = c.allLabels) →
        (((validPosLabels.validPosLabelsList idx l).map Prod.snd : List α) : Multiset α) =
          (l.map allLabels).sum by
      exact h 0 cs fun c _ => map_snd_validPosLabels c
    intro idx l
    induction l generalizing idx with
    | nil => intro _; simp [validPosLabels.validPosLabelsList]
    | cons a as ih =>
      intro hrec
      simp only [validPosLabels.validPosLabelsList, List.map_append, List.map_map,
        List.map_cons, List.sum_cons]
      have hcomp : (Prod.snd ∘ fun p : List ℕ × α => (idx :: p.1, p.2)) = Prod.snd := rfl
      rw [hcomp, ← Multiset.coe_add, hrec a (List.mem_cons_self ..),
        ih (idx + 1) (fun c hc => hrec c (List.mem_cons_of_mem _ hc))]
termination_by sizeOf T

/-- Membership in `validPosLabels` characterizes `(p, labelAt T p)`. -/
theorem mem_validPosLabels_iff (T : LabeledTree α) (p : List ℕ) (a : α) :
    (p, a) ∈ T.validPosLabels ↔ ∃ hp : T.IsValidPos p, T.labelAt p hp = a := by
  cases T with
  | node x cs =>
    rw [validPosLabels, List.mem_cons]
    cases p with
    | nil =>
      simp only [Prod.mk.injEq, true_and, isValidPos_nil, labelAt_nil, exists_const,
        eq_comm (a := a)]
      suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
          ∀ q ∈ validPosLabels.validPosLabelsList idx l, q.1 ≠ [] by
        constructor
        · rintro (rfl | hmem)
          · rfl
          · exact absurd rfl (h 0 cs _ hmem)
        · intro heq
          exact Or.inl heq
      intro idx l
      induction l generalizing idx with
      | nil => intro _ hm; simp [validPosLabels.validPosLabelsList] at hm
      | cons c cs' ih =>
        intro q hq
        simp only [validPosLabels.validPosLabelsList, List.mem_append, List.mem_map] at hq
        rcases hq with ⟨_, _, rfl⟩ | htail
        · exact List.cons_ne_nil _ _
        · exact ih (idx + 1) q htail
    | cons i rest =>
      have hne : (i :: rest, a) ≠ ([], x) := fun h => List.cons_ne_nil i rest (Prod.mk.inj h).1
      simp only [hne, false_or]
      suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
          (∀ c ∈ l, ∀ r b, (r, b) ∈ c.validPosLabels ↔
            ∃ hr : c.IsValidPos r, c.labelAt r hr = b) →
          ((i :: rest, a) ∈ validPosLabels.validPosLabelsList idx l ↔
            idx ≤ i ∧ ∃ c, l[i - idx]? = some c ∧
              ∃ hr : c.IsValidPos rest, c.labelAt rest hr = a) by
        rw [h 0 cs fun c _ r b => mem_validPosLabels_iff c r b]
        simp only [Nat.zero_le, Nat.sub_zero, true_and]
        constructor
        · rintro ⟨c, hget, hr, hlbl⟩
          have hp : (LabeledTree.node x cs).IsValidPos (i :: rest) :=
            isValidPos_cons_iff.mpr ⟨c, hget, hr⟩
          exact ⟨hp, (labelAt_cons hget hp hr).trans hlbl⟩
        · rintro ⟨hp, hlbl⟩
          obtain ⟨c, hget, hr⟩ := isValidPos_cons_iff.mp hp
          exact ⟨c, hget, hr, (labelAt_cons hget hp hr).symm.trans hlbl⟩
      intro idx l
      induction l generalizing idx with
      | nil => intro _; simp [validPosLabels.validPosLabelsList]
      | cons c cs' ih =>
        intro hrec
        simp only [validPosLabels.validPosLabelsList, List.mem_append, List.mem_map,
          Prod.mk.injEq, List.cons.injEq]
        rw [ih (idx + 1) (fun d hd => hrec d (List.mem_cons_of_mem _ hd))]
        constructor
        · rintro (⟨⟨r, b⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ | ⟨hge, d, hget, hr, hlbl⟩)
          · exact ⟨le_rfl, c, by simp, (hrec c (List.mem_cons_self ..) r b).mp hmem⟩
          · refine ⟨by omega, d, ?_, hr, hlbl⟩
            have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            exact hget
        · rintro ⟨hge, d, hget, hr, hlbl⟩
          by_cases heq : i = idx
          · subst heq
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            exact Or.inl ⟨(rest, a), (hrec c (List.mem_cons_self ..) rest a).mpr ⟨hr, hlbl⟩,
              ⟨rfl, rfl⟩, rfl⟩
          · right
            have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ] at hget
            exact ⟨by omega, d, hget, hr, hlbl⟩
termination_by sizeOf T

/-- Membership in `validPositions` characterizes `IsValidPos`. -/
theorem mem_validPositions_iff (T : LabeledTree α) (p : List ℕ) :
    p ∈ T.validPositions ↔ T.IsValidPos p := by
  simp only [validPositions, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨q, a, hmem, rfl⟩
    exact ((T.mem_validPosLabels_iff q a).mp hmem).1
  · intro hp
    exact ⟨p, T.labelAt p hp, (T.mem_validPosLabels_iff p _).mpr ⟨hp, rfl⟩, rfl⟩

/-- `validPositions` has no duplicate addresses. -/
theorem nodup_validPositions (T : LabeledTree α) : T.validPositions.Nodup := by
  cases T with
  | node x cs =>
    rw [validPositions, validPosLabels, List.map_cons, List.nodup_cons]
    suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (∀ c ∈ l, c.validPositions.Nodup) →
        (∀ p ∈ (validPosLabels.validPosLabelsList idx l).map Prod.fst,
          ∃ j ≥ idx, ∃ r, p = j :: r) ∧
          ((validPosLabels.validPosLabelsList idx l).map Prod.fst).Nodup by
      have h0 := h 0 cs fun c _ => nodup_validPositions c
      refine ⟨fun hnil => ?_, h0.2⟩
      obtain ⟨j, _, r, heq⟩ := h0.1 [] hnil
      cases heq
    intro idx l
    induction l generalizing idx with
    | nil => intro _; simp [validPosLabels.validPosLabelsList]
    | cons a as ih =>
      intro hrec
      have htail := ih (idx + 1) (fun c hc => hrec c (List.mem_cons_of_mem _ hc))
      simp only [validPosLabels.validPosLabelsList, List.map_append, List.map_map]
      have hmap_eq :
          (List.map (Prod.fst ∘ fun p : List ℕ × α => (idx :: p.1, p.2)) a.validPosLabels) =
          a.validPositions.map (idx :: ·) := by
        simp [validPositions, List.map_map, Function.comp_def]
      rw [hmap_eq]
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_append.mp hp with ha | has
        · rcases List.mem_map.mp ha with ⟨q, _, rfl⟩
          exact ⟨idx, le_rfl, q, rfl⟩
        · obtain ⟨j, hj, r, rfl⟩ := htail.1 p has
          exact ⟨j, by omega, r, rfl⟩
      · rw [List.nodup_append]
        refine ⟨(hrec a (List.mem_cons_self ..)).map (fun _ _ h => (List.cons.inj h).2),
          htail.2, fun p hp q hq heq => ?_⟩
        subst heq
        rcases List.mem_map.mp hp with ⟨r₁, _, rfl⟩
        obtain ⟨j, hj, r₂, heq'⟩ := htail.1 _ hq
        injection heq' with hjeq
        omega
termination_by sizeOf T

/-- Look up the `Fin T.size` vertex index of a valid address `p` in `T`. -/
def posIdx (T : LabeledTree α) (p : List ℕ) (hp : T.IsValidPos p) : Fin T.size :=
  ⟨T.validPositions.idxOf p, by
    rw [← T.length_validPositions]
    exact List.idxOf_lt_length_of_mem ((T.mem_validPositions_iff p).mpr hp)⟩

/-- Address stored at vertex index `i : Fin T.size`. -/
def idxPos (T : LabeledTree α) (i : Fin T.size) : List ℕ :=
  T.validPositions[i.val]'(by rw [T.length_validPositions]; exact i.isLt)

/-- `idxPos` is always a valid address in `T`. -/
theorem isValidPos_idxPos (T : LabeledTree α) (i : Fin T.size) : T.IsValidPos (T.idxPos i) :=
  (T.mem_validPositions_iff _).mp (List.getElem_mem _)

/-- `idxPos` and `posIdx` are mutually inverse. -/
theorem idxPos_posIdx (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p) :
    T.idxPos (T.posIdx p hp) = p := by
  simp [idxPos, posIdx, List.getElem_idxOf]

/-- `posIdx` and `idxPos` are mutually inverse. -/
theorem posIdx_idxPos (T : LabeledTree α) (i : Fin T.size) :
    T.posIdx (T.idxPos i) (T.isValidPos_idxPos i) = i := by
  apply Fin.ext
  simp only [posIdx, idxPos]
  exact List.Nodup.idxOf_getElem T.nodup_validPositions i.val _

/-- Index `0` is always the root address `[]`. -/
theorem idxPos_zero (T : LabeledTree α) : T.idxPos ⟨0, T.size_pos⟩ = [] := by
  cases T with
  | node x cs =>
    simp [idxPos, validPositions, validPosLabels]

/-- `posIdx` of `[]` is index `0`. -/
theorem posIdx_nil (T : LabeledTree α) :
    T.posIdx [] (isValidPos_nil T) = ⟨0, T.size_pos⟩ := by
  have h0 := T.idxPos_zero
  have h1 := T.posIdx_idxPos ⟨0, T.size_pos⟩
  have h2 : T.validPositions.idxOf [] = 0 := by
    have hval := congrArg Fin.val h1
    simpa [posIdx, h0] using hval
  apply Fin.ext
  simpa [posIdx] using h2

/-- Canonical conversion of a `LabeledTree α` into a `FinRootedTree α`, preserving size, root,
parent-child edges, vertex depths, and vertex labels. -/
@[expose] def toFinRootedTree (T : LabeledTree α) : FinRootedTree α where
  size := T.size
  root := ⟨0, T.size_pos⟩
  parent := fun i =>
    if h : T.idxPos i = [] then none
    else some (T.posIdx (T.idxPos i).dropLast
      (isValidPos_of_prefix (List.dropLast_prefix _) (T.isValidPos_idxPos i)))
  label := fun i =>
    (T.validPosLabels[i.val]'(by rw [T.length_validPosLabels]; exact i.isLt)).2
  depth := fun i => (T.idxPos i).length
  parent_root := by simp [T.idxPos_zero]
  parent_isSome_of_ne_root := fun i hi => by
    have hne : T.idxPos i ≠ [] := by
      intro hnil
      apply hi
      have h1 := congrArg Fin.val (T.posIdx_idxPos i)
      have h2 := congrArg Fin.val T.posIdx_nil
      simp only [posIdx, hnil] at h1
      simp only [posIdx] at h2
      apply Fin.ext
      exact h1.symm.trans h2
    simp [hne]
  depth_root := by simp [T.idxPos_zero]
  depth_of_parent := fun i p hp => by
    by_cases hnil : T.idxPos i = []
    · simp [hnil] at hp
    · simp only [hnil, ↓reduceDIte, Option.some.injEq] at hp
      subst hp
      rw [T.idxPos_posIdx, List.length_dropLast]
      have hpos : 0 < (T.idxPos i).length := List.length_pos_of_ne_nil hnil
      omega

/-- Size of `T.toFinRootedTree` equals `T.size`. -/
@[simp]
theorem size_toFinRootedTree (T : LabeledTree α) : T.toFinRootedTree.size = T.size := by
  rfl

/-- The label of vertex `posIdx p` in `T.toFinRootedTree` equals `T.labelAt p`. -/
theorem toFinRootedTree_label_posIdx (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p) :
    T.toFinRootedTree.label (T.posIdx p hp) = T.labelAt p hp := by
  let idx := (T.posIdx p hp).val
  have hlt : idx < T.validPosLabels.length := by
    rw [T.length_validPosLabels]; exact (T.posIdx p hp).isLt
  have hmem : T.validPosLabels[idx]'hlt ∈ T.validPosLabels := List.getElem_mem _
  have hfst : (T.validPosLabels[idx]'hlt).1 = p := by
    have h := T.idxPos_posIdx hp
    simpa [idx, idxPos, validPositions] using h
  have hsnd : (T.validPosLabels[idx]'hlt).2 = T.toFinRootedTree.label (T.posIdx p hp) := rfl
  have hpair : (p, T.toFinRootedTree.label (T.posIdx p hp)) ∈ T.validPosLabels := by
    have hpair' : ((T.validPosLabels[idx]'hlt).1, (T.validPosLabels[idx]'hlt).2) ∈
        T.validPosLabels := hmem
    rwa [hfst, hsnd] at hpair'
  exact ((T.mem_validPosLabels_iff p _).mp hpair).2.symm

/-- The multiset of labels of `T.toFinRootedTree` equals `T.allLabels`. -/
theorem toFinRootedTree_label_multiset (T : LabeledTree α) :
    (Finset.univ : Finset (Fin T.toFinRootedTree.size)).val.map T.toFinRootedTree.label =
      T.allLabels := by
  rw [← T.map_snd_validPosLabels]
  have hfin : (Finset.univ : Finset (Fin T.toFinRootedTree.size)).val.map T.toFinRootedTree.label =
      ((List.finRange T.toFinRootedTree.size).map T.toFinRootedTree.label : Multiset α) := rfl
  rw [hfin]
  congr 1
  refine List.ext_getElem (by simp [T.length_validPosLabels]) fun i hi₁ hi₂ => ?_
  simp [toFinRootedTree]

/-- Parent edge in `T.toFinRootedTree` between consecutive prefixes `p.take k` and
`p.take (k + 1)`. -/
theorem toFinRootedTree_parent_take (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p)
    {k : ℕ} (hk : k < p.length) :
    T.toFinRootedTree.parent
        (T.posIdx (p.take (k + 1)) (isValidPos_of_prefix (List.take_prefix _ _) hp)) =
      some (T.posIdx (p.take k) (isValidPos_of_prefix (List.take_prefix _ _) hp)) := by
  simp only [toFinRootedTree, T.idxPos_posIdx]
  have hne : p.take (k + 1) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hlen
    omega
  simp only [hne, ↓reduceDIte, Option.some.injEq]
  have hdrop : (p.take (k + 1)).dropLast = p.take k := by
    rw [List.dropLast_eq_take, List.length_take, min_eq_left (by omega),
      Nat.add_sub_cancel, List.take_take, min_eq_left (by omega)]
  apply Fin.ext
  simp [posIdx, hdrop]

/-- `pathLabels T p` at index `k ≤ p.length` equals `T.labelAt (p.take k)`. -/
theorem getElem_pathLabels_eq_labelAt (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p)
    {k : ℕ} (hk : k ≤ p.length) :
    (pathLabels T p)[k]'(by rw [length_pathLabels hp]; omega) =
      T.labelAt (p.take k) (isValidPos_of_prefix (List.take_prefix _ _) hp) := by
  induction p generalizing T k with
  | nil =>
    cases T with
    | node x cs =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [pathLabels_nil, LabeledTree.rootLabel_node]
  | cons i rest ih =>
    cases T with
    | node x cs =>
      obtain ⟨c, hget, hcval⟩ := isValidPos_cons_iff.mp hp
      cases k with
      | zero =>
        simp [pathLabels_cons hget, LabeledTree.rootLabel_node]
      | succ k' =>
        have hpath := pathLabels_cons (x := x) (rest := rest) hget
        have hrec := ih c hcval (k := k') (by simp at hk; omega)
        have hlbl_eq : (LabeledTree.node x cs).labelAt ((i :: rest).take (k' + 1))
            (isValidPos_of_prefix (List.take_prefix _ _) hp) =
            c.labelAt (rest.take k') (isValidPos_of_prefix (List.take_prefix _ _) hcval) :=
          labelAt_cons hget _ _
        rw [hlbl_eq, ← hrec]
        simp [hpath]

end LabeledTree

/-! ### Label-Preserving Bijection and Xu et al. Theorem 2 (`main.tex:293-298`) -/

section XuTheorem

variable {α : Type*}

/-- If two finite types carry labelings with identical label multisets, there is a label-preserving
bijection between them. -/
private theorem exists_equiv_of_label_multiset_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (f₁ : ι₁ → α) (f₂ : ι₂ → α)
    (h : (Finset.univ : Finset ι₁).val.map f₁ = (Finset.univ : Finset ι₂).val.map f₂) :
    ∃ e : ι₁ ≃ ι₂, ∀ x, f₂ (e x) = f₁ x := by
  classical
  have hfib : ∀ a : α, Fintype.card {x : ι₁ // f₁ x = a} = Fintype.card {y : ι₂ // f₂ y = a} := by
    intro a
    have hc₁ : Fintype.card {x : ι₁ // f₁ x = a} =
        ((Finset.univ : Finset ι₁).val.map f₁).count a := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp only [Finset.filter_val, Finset.card_def]
      congr 1
      ext x
      simp [eq_comm]
    have hc₂ : Fintype.card {y : ι₂ // f₂ y = a} =
        ((Finset.univ : Finset ι₂).val.map f₂).count a := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp only [Finset.filter_val, Finset.card_def]
      congr 1
      ext y
      simp [eq_comm]
    rw [hc₁, hc₂, h]
  let g : (Σ a : α, {x : ι₁ // f₁ x = a}) ≃ (Σ a : α, {y : ι₂ // f₂ y = a}) :=
    Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (hfib a)
  let e : ι₁ ≃ ι₂ := (Equiv.sigmaFiberEquiv f₁).symm.trans (g.trans (Equiv.sigmaFiberEquiv f₂))
  refine ⟨e, fun x => ?_⟩
  have hsymm : (Equiv.sigmaFiberEquiv f₁).symm x = ⟨f₁ x, ⟨x, rfl⟩⟩ := by
    apply (Equiv.sigmaFiberEquiv f₁).injective
    simp [Equiv.sigmaFiberEquiv]
  simp only [e, Equiv.trans_apply, hsymm, g, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact ((Fintype.equivOfCardEq (hfib (f₁ x))) ⟨x, rfl⟩).2

/-- Helper: mapping `Subtype.val` over `Finset.univ` of `{x // x ∉ S}` recovers `(Sᶜ).val`. -/
private theorem val_map_subtype_compl {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ : Finset {x : Fin n // x ∉ S}).val.map Subtype.val = (Sᶜ).val := by
  have hnd₁ : ((Finset.univ : Finset {x : Fin n // x ∉ S}).val.map Subtype.val).Nodup :=
    Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup
  have hnd₂ : (Sᶜ).val.Nodup := (Sᶜ).nodup
  rw [Multiset.Nodup.ext hnd₁ hnd₂]
  intro x
  simp

/-- Helper: for a nodup list `L`, `L.toFinset.val = (L : Multiset _)`. -/
private theorem toFinset_val_eq_coe_of_nodup {β : Type*} [DecidableEq β]
    {L : List β} (hnd : L.Nodup) : L.toFinset.val = (L : Multiset β) := by
  have hnd₂ : (L : Multiset β).Nodup := Multiset.coe_nodup.mpr hnd
  rw [Multiset.Nodup.ext L.toFinset.nodup hnd₂]
  intro x
  simp

/-- Helper: `S.val + (Sᶜ).val = Finset.univ.val`. -/
private theorem val_add_compl_val {n : ℕ} (S : Finset (Fin n)) :
    S.val + (Sᶜ).val = (Finset.univ : Finset (Fin n)).val := by
  have hnd : (S.val + (Sᶜ).val).Nodup :=
    Multiset.nodup_add.mpr ⟨S.nodup, (Sᶜ).nodup,
      Multiset.disjoint_left.mpr fun hxS hxC =>
        (Finset.mem_compl.mp (Finset.mem_val.mp hxC)) (Finset.mem_val.mp hxS)⟩
  rw [Multiset.Nodup.ext hnd Finset.univ.nodup]
  intro x
  simp [em]

/-- Given two equal-length nodup lists `L₁, L₂ : List (Fin n)` with elementwise equal labels and
equal full label multisets, there exists a bijection `e : Fin n ≃ Fin n` sending `L₁[i] ↦ L₂[i]`
and preserving labels everywhere. -/
private theorem exists_perm_matching_list {n : ℕ}
    (f₁ f₂ : Fin n → α)
    (hfull : (Finset.univ : Finset (Fin n)).val.map f₁ =
      (Finset.univ : Finset (Fin n)).val.map f₂)
    (L₁ L₂ : List (Fin n)) (hlen : L₁.length = L₂.length)
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hlbl : ∀ i (hi : i < L₁.length), f₁ L₁[i] = f₂ (L₂[i]'(hlen ▸ hi))) :
    ∃ e : Fin n ≃ Fin n,
      (∀ x, f₂ (e x) = f₁ x) ∧
      (∀ i (hi : i < L₁.length), e L₁[i] = L₂[i]'(hlen ▸ hi)) := by
  let S₁ : Finset (Fin n) := L₁.toFinset
  let S₂ : Finset (Fin n) := L₂.toFinset
  let eS : {x : Fin n // x ∈ S₁} ≃ {y : Fin n // y ∈ S₂} :=
    { toFun := fun x =>
        ⟨L₂[L₁.idxOf x.1]'(by
          rw [← hlen]
          exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2)),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      invFun := fun y =>
        ⟨L₁[L₂.idxOf y.1]'(by
          rw [hlen]
          exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp y.2)),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hlt : L₁.idxOf x < L₁.length :=
          List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx)
        simp only [List.Nodup.idxOf_getElem hnd₂ _ (hlen ▸ hlt), List.getElem_idxOf]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        have hlt : L₂.idxOf y < L₂.length :=
          List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hy)
        simp only [List.Nodup.idxOf_getElem hnd₁ _ (hlen.symm ▸ hlt), List.getElem_idxOf] }
  have heS_lbl : ∀ x : {x : Fin n // x ∈ S₁}, f₂ (eS x).1 = f₁ x.1 := by
    rintro ⟨x, hx⟩
    have hlt : L₁.idxOf x < L₁.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx)
    have h := hlbl (L₁.idxOf x) hlt
    rw [List.getElem_idxOf] at h
    exact h.symm
  have hS_multiset : S₁.val.map f₁ = S₂.val.map f₂ := by
    rw [toFinset_val_eq_coe_of_nodup hnd₁, toFinset_val_eq_coe_of_nodup hnd₂]
    change (L₁.map f₁ : Multiset α) = (L₂.map f₂ : Multiset α)
    congr 1
    exact List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => by
      simp only [List.getElem_map]
      exact hlbl i (by simpa using hi₁)
  have hcompl_multiset :
      (Finset.univ : Finset {x : Fin n // x ∉ S₁}).val.map (fun x => f₁ x.1) =
      (Finset.univ : Finset {y : Fin n // y ∉ S₂}).val.map (fun y => f₂ y.1) := by
    have hsplit : ∀ (S : Finset (Fin n)) (f : Fin n → α),
        S.val.map f + (Finset.univ : Finset {x : Fin n // x ∉ S}).val.map (fun x => f x.1) =
          (Finset.univ : Finset (Fin n)).val.map f := by
      intro S f
      have h1 : (Finset.univ : Finset {x : Fin n // x ∉ S}).val.map (fun x => f x.1) =
          (Sᶜ).val.map f := by
        rw [← val_map_subtype_compl S, Multiset.map_map]
        rfl
      rw [h1, ← Multiset.map_add, val_add_compl_val S]
    have hEq := (hsplit S₁ f₁).trans (hfull.trans (hsplit S₂ f₂).symm)
    rw [hS_multiset] at hEq
    exact add_left_cancel hEq
  obtain ⟨eC, heC⟩ := exists_equiv_of_label_multiset_eq
    (fun x : {x : Fin n // x ∉ S₁} => f₁ x.1)
    (fun y : {y : Fin n // y ∉ S₂} => f₂ y.1) hcompl_multiset
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨e, fun x => ?_, fun i hi => ?_⟩
  · by_cases hx : x ∈ S₁
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact heS_lbl ⟨x, hx⟩
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact heC ⟨x, hx⟩
  · have hmem : L₁[i] ∈ S₁ := List.mem_toFinset.mpr (List.getElem_mem _)
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, eS, Equiv.coe_fn_mk,
      List.Nodup.idxOf_getElem hnd₁ i hi]

/-- Vertex in `T.toFinRootedTree` corresponding to valid position `p`. -/
private def posVertex (T : LabeledTree α) (p : List ℕ) (hp : T.IsValidPos p) :
    Fin T.toFinRootedTree.size :=
  T.posIdx p hp

private theorem posVertex_nil (T : LabeledTree α) :
    posVertex T [] (LabeledTree.isValidPos_nil T) = T.toFinRootedTree.root :=
  T.posIdx_nil

private theorem toFinRootedTree_label_posVertex (T : LabeledTree α) {p : List ℕ}
    (hp : T.IsValidPos p) :
    T.toFinRootedTree.label (posVertex T p hp) = T.labelAt p hp :=
  T.toFinRootedTree_label_posIdx hp

private theorem toFinRootedTree_parent_take_posVertex (T : LabeledTree α) {p : List ℕ}
    (hp : T.IsValidPos p) {k : ℕ} (hk : k < p.length) :
    T.toFinRootedTree.parent
        (posVertex T (p.take (k + 1))
          (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp)) =
      some (posVertex T (p.take k)
        (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp)) :=
  T.toFinRootedTree_parent_take hp hk

/-- Prefix vertex chain `[posVertex (p.take start), ..., posVertex (p.take (start + len - 1))]` in
`T.toFinRootedTree`. -/
private def prefixChain (T : LabeledTree α) (p : List ℕ) (hp : T.IsValidPos p)
    (start len : ℕ) : List (Fin T.toFinRootedTree.size) :=
  (List.range len).map fun i =>
    posVertex T (p.take (start + i))
      (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp)

/-- `prefixChain` is duplicate-free whenever `start + len ≤ p.length + 1`. -/
private theorem nodup_prefixChain (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p)
    {start len : ℕ} (hlen : start + len ≤ p.length + 1) :
    (prefixChain T p hp start len).Nodup := by
  rw [prefixChain, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  have heq' : T.posIdx (p.take (start + i)) _ = T.posIdx (p.take (start + j)) _ := heq
  have hpos := congrArg T.idxPos heq'
  rw [T.idxPos_posIdx, T.idxPos_posIdx] at hpos
  have hlenEq := congrArg List.length hpos
  simp only [List.length_take] at hlenEq
  omega

/-- Consecutive vertices in `prefixChain` are parent-child linked in `T.toFinRootedTree`. -/
private theorem parent_prefixChain (T : LabeledTree α) {p : List ℕ} (hp : T.IsValidPos p)
    {start len : ℕ} (hlen : start + len ≤ p.length + 1) {i : ℕ}
    (hi : i + 1 < (prefixChain T p hp start len).length) :
    T.toFinRootedTree.parent ((prefixChain T p hp start len)[i + 1]) =
      some ((prefixChain T p hp start len)[i]) := by
  simp only [prefixChain, List.length_map, List.length_range] at hi
  simp only [prefixChain, List.getElem_map, List.getElem_range]
  have hlt : start + i < p.length := by omega
  have hadd : start + (i + 1) = (start + i) + 1 := by omega
  simpa only [hadd] using toFinRootedTree_parent_take_posVertex T hp hlt

/-- Transport a `FinRootedTree` of size `R.size = n` across `finCongr h` into a `FixedTree n α`. -/
private def fixedTreeOfSizeEq {n : ℕ} (R : FinRootedTree α) (h : R.size = n) : FixedTree n α :=
  { root := finCongr h R.root
    parent := fun v => (R.parent ((finCongr h).symm v)).map (finCongr h)
    label := fun v => R.label ((finCongr h).symm v)
    depth := fun v => R.depth ((finCongr h).symm v)
    parent_root := by simp [R.parent_root]
    parent_isSome_of_ne_root := fun v hv => by
      have hne : (finCongr h).symm v ≠ R.root := fun heq =>
        hv (by rw [← heq, Equiv.apply_symm_apply])
      simpa [Option.isSome_map] using R.parent_isSome_of_ne_root _ hne
    depth_root := by simp [R.depth_root]
    depth_of_parent := fun v p hp => by
      simp only [Option.map_eq_some_iff] at hp
      rcases hp with ⟨q, hq, rfl⟩
      simpa using R.depth_of_parent ((finCongr h).symm v) q hq }

private theorem fixedTreeOfSizeEq_toFinRootedTree {n : ℕ} (R : FinRootedTree α) (h : R.size = n) :
    (fixedTreeOfSizeEq R h).toFinRootedTree = R := by
  rcases R with ⟨sz, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  dsimp only at h
  subst h
  refine FinRootedTree.ext_same_size _ _ _ _ _ _ _ _ (by simp [fixedTreeOfSizeEq])
    (by funext v; simp [fixedTreeOfSizeEq]) (by funext v; simp [fixedTreeOfSizeEq])

/-- **Subpath-signature edit distance upper bound** (`main.tex:293-298`, Xu et al. 2022,
Theorem 2, for padded merge-tree subpath signatures): for any two labeled trees `T₁, T₂` and
subpath length `t > 1`, if `subpathMultiset T₁ t = subpathMultiset T₂ t`, then `T₁.size = T₂.size`
and `treeEditDist T₁.toFinRootedTree T₂.toFinRootedTree ≤ T₁.size - min (t - 1) (T₁.height + 1)`. -/
theorem treeEditDist_le_of_subpathMultiset_eq {T₁ T₂ : LabeledTree α} {t : ℕ}
    (ht : 1 < t) (h : subpathMultiset T₁ t = subpathMultiset T₂ t) :
    treeEditDist T₁.toFinRootedTree T₂.toFinRootedTree ≤
      T₁.size - min (t - 1) (T₁.height + 1) := by
  have hsize : T₁.size = T₂.size := size_eq_of_subpathMultiset_eq h
  have hall : T₁.allLabels = T₂.allLabels := allLabels_eq_of_subpathMultiset_eq (by omega) h
  have hrootLbl : T₁.rootLabel = T₂.rootLabel := rootLabel_eq_of_subpathMultiset_eq (by omega) h
  obtain ⟨p₁, hp₁_leaf, hp₁_len⟩ := T₁.exists_leafPos_length_eq_height
  have hp₁ : T₁.IsValidPos p₁ := hp₁_leaf.isValidPos
  have hsp_mem : subpathAtPos T₁ t p₁ ∈ subpathMultiset T₂ t :=
    h ▸ subpathAtPos_mem_subpathMultiset t hp₁
  obtain ⟨p₂, hp₂, hsp_eq⟩ := exists_validPos_of_mem_subpathMultiset hsp_mem
  let n := T₁.toFinRootedTree.size
  have hsz₂ : T₂.toFinRootedTree.size = n := hsize.symm
  let cast₂ : Fin T₂.toFinRootedTree.size ≃ Fin n := finCongr hsz₂
  let F₁ : FixedTree n α :=
    ⟨T₁.toFinRootedTree.root, T₁.toFinRootedTree.parent, T₁.toFinRootedTree.label,
      T₁.toFinRootedTree.depth, T₁.toFinRootedTree.parent_root,
      T₁.toFinRootedTree.parent_isSome_of_ne_root, T₁.toFinRootedTree.depth_root,
      T₁.toFinRootedTree.depth_of_parent⟩
  let F₂ : FixedTree n α := fixedTreeOfSizeEq T₂.toFinRootedTree hsz₂
  have hF₂_eq : F₂.toFinRootedTree = T₂.toFinRootedTree :=
    fixedTreeOfSizeEq_toFinRootedTree T₂.toFinRootedTree hsz₂
  have hfull : (Finset.univ : Finset (Fin n)).val.map F₁.label =
      (Finset.univ : Finset (Fin n)).val.map F₂.label := by
    have h1 : (Finset.univ : Finset (Fin n)).val.map F₁.label = T₁.allLabels :=
      T₁.toFinRootedTree_label_multiset
    have h2 : (Finset.univ : Finset (Fin n)).val.map F₂.label = T₂.allLabels := by
      rw [← T₂.toFinRootedTree_label_multiset]
      have hmap : (Finset.univ : Finset (Fin n)).val.map cast₂.symm =
          (Finset.univ : Finset (Fin T₂.toFinRootedTree.size)).val := by
        have hnd₁ : ((Finset.univ : Finset (Fin n)).val.map cast₂.symm).Nodup :=
          Multiset.Nodup.map cast₂.symm.injective Finset.univ.nodup
        rw [Multiset.Nodup.ext hnd₁ Finset.univ.nodup]
        intro y
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, iff_true]
        exact ⟨cast₂ y, Equiv.symm_apply_apply cast₂ y⟩
      have hcomp : (Finset.univ : Finset (Fin n)).val.map F₂.label =
          ((Finset.univ : Finset (Fin n)).val.map cast₂.symm).map T₂.toFinRootedTree.label := by
        rw [Multiset.map_map]
        rfl
      rw [hcomp, hmap]
    rw [h1, h2, hall]
  have hfilter : (pathLabels T₁ p₁).drop (p₁.length + 1 - t) =
      (pathLabels T₂ p₂).drop (p₂.length + 1 - t) := by
    have hf := congrArg filterReal hsp_eq
    rwa [filterReal_subpathAtPos T₁ hp₁ (by omega), filterReal_subpathAtPos T₂ hp₂ (by omega)] at hf
  have hfilter_len : min t (p₁.length + 1) = min t (p₂.length + 1) := by
    have hlen := congrArg List.length hfilter
    simp only [List.length_drop, length_pathLabels hp₁, length_pathLabels hp₂] at hlen
    omega
  have hfinish : ∀ (m : ℕ) (u₁ u₂ : List (Fin n)) (L₁ L₂ : List (Fin n))
      (hu₁len : u₁.length = m) (hu₂len : u₂.length = m), 1 ≤ m →
      u₁.Nodup → u₂.Nodup →
      (∀ i (hi : i + 1 < u₁.length), F₁.parent u₁[i + 1] = some u₁[i]) →
      (∀ i (hi : i + 1 < u₂.length), F₂.parent u₂[i + 1] = some u₂[i]) →
      ∀ (hLlen : L₁.length = L₂.length), L₁.Nodup → L₂.Nodup →
      (∀ i (hi : i < L₁.length), F₁.label L₁[i] = F₂.label (L₂[i]'(by omega))) →
      (∃ i₀, ∃ hi₀ : i₀ < L₁.length, L₁[i₀] = F₁.root ∧ L₂[i₀]'(by omega) = F₂.root) →
      (∀ j (hj : j < u₁.length), ∃ idx, ∃ hidx : idx < L₁.length,
        L₁[idx] = u₁[j] ∧ L₂[idx]'(by omega) = u₂[j]'(by omega)) →
      treeEditDist T₁.toFinRootedTree T₂.toFinRootedTree ≤ n - m := by
    intro m u₁ u₂ L₁ L₂ hu₁len hu₂len hm1 hnd₁ hnd₂ hpar₁ hpar₂ hLlen hLnd₁ hLnd₂ hLlbl
      ⟨i₀, hi₀, hrL₁, hrL₂⟩ hsubL
    obtain ⟨e, he_lbl, he_L⟩ := exists_perm_matching_list F₁.label F₂.label hfull L₁ L₂ hLlen
      hLnd₁ hLnd₂ hLlbl
    have he_root : e F₁.root = F₂.root := by
      have h := he_L i₀ hi₀
      rwa [hrL₁, hrL₂] at h
    have he_u : ∀ j (hj : j < u₁.length), e u₁[j] = u₂[j]'(by omega) := by
      intro j hj
      obtain ⟨idx, hidx, h1, h2⟩ := hsubL j hj
      have h := he_L idx hidx
      rwa [h1, h2] at h
    let F₁' : FixedTree n α :=
      let R := F₁.toFinRootedTree.reindex e
      ⟨R.root, R.parent, R.label, R.depth, R.parent_root, R.parent_isSome_of_ne_root,
        R.depth_root, R.depth_of_parent⟩
    have hF₁'_root : F₁'.root = F₂.root := he_root
    have hF₁'_lbl : F₁'.label = F₂.label := by
      funext w
      have hlabel : F₁'.label w = F₁.label (e.symm w) :=
        F₁.toFinRootedTree.reindex_label e w
      rw [hlabel]
      have h := he_lbl (e.symm w)
      simpa using h.symm
    have hchain : ∀ i (hi : i + 1 < u₂.length),
        F₁'.parent u₂[i + 1] = some u₂[i] ∧ F₂.parent u₂[i + 1] = some u₂[i] := by
      intro i hi
      refine ⟨?_, hpar₂ i hi⟩
      have hi₁ : i + 1 < u₁.length := by omega
      have h1 : e.symm u₂[i + 1] = u₁[i + 1] := by
        rw [← he_u (i + 1) hi₁, Equiv.symm_apply_apply]
      have h0 : e u₁[i] = u₂[i] := he_u i (by omega)
      have hpar_eq : F₁'.parent u₂[i + 1] = (F₁.parent (e.symm u₂[i + 1])).map e :=
        F₁.toFinRootedTree.reindex_parent e u₂[i + 1]
      rw [hpar_eq, h1, hpar₁ i hi₁, Option.map_some, h0]
    obtain ⟨c, hc, hreach⟩ := fixedTree_reach_of_shared_chain F₁' F₂ hF₁'_root hF₁'_lbl
      u₂ (by intro hnil; simp [hnil] at hu₂len; omega) hnd₂ hchain
    have hiso : TreeEditReach T₁.toFinRootedTree F₁'.toFinRootedTree 0 :=
      TreeEditReach.iso T₁.toFinRootedTree e
    have htot : TreeEditReach T₁.toFinRootedTree T₂.toFinRootedTree (0 + c) := by
      rw [← hF₂_eq]
      exact TreeEditReach.trans hiso hreach
    have hdist := treeEditDist_le_of_reach htot
    omega
  by_cases hcase : T₁.height + 1 < t
  · have hmin : min (t - 1) (T₁.height + 1) = T₁.height + 1 := min_eq_right (by omega)
    rw [hmin]
    have hp₂_len : p₂.length = T₁.height := by omega
    have hpath_eq : pathLabels T₁ p₁ = pathLabels T₂ p₂ := by
      have h1 : p₁.length + 1 - t = 0 := by omega
      have h2 : p₂.length + 1 - t = 0 := by omega
      rwa [h1, h2, List.drop_zero, List.drop_zero] at hfilter
    let m := T₁.height + 1
    let u₁ := prefixChain T₁ p₁ hp₁ 0 m
    let u₂ := (prefixChain T₂ p₂ hp₂ 0 m).map cast₂
    refine hfinish m u₁ u₂ u₁ u₂ (by simp [u₁, prefixChain]) (by simp [u₂, prefixChain])
      (by omega) (nodup_prefixChain T₁ hp₁ (by omega))
      ((nodup_prefixChain T₂ hp₂ (by omega)).map cast₂.injective)
      (fun i hi => parent_prefixChain T₁ hp₁ (by omega) hi)
      (fun i hi => by
        simp only [u₂, List.length_map] at hi
        simp only [u₂, List.getElem_map, F₂, fixedTreeOfSizeEq, cast₂, Equiv.symm_apply_apply]
        rw [parent_prefixChain T₂ hp₂ (by omega) hi]
        rfl)
      (by simp [u₁, u₂, prefixChain]) (nodup_prefixChain T₁ hp₁ (by omega))
      ((nodup_prefixChain T₂ hp₂ (by omega)).map cast₂.injective)
      (fun i hi => by
        simp only [u₁, prefixChain, List.length_map, List.length_range] at hi
        have h1 : F₁.label u₁[i] =
            T₁.labelAt (p₁.take i)
              (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp₁) := by
          simpa [F₁, u₁, prefixChain] using
            toFinRootedTree_label_posVertex T₁
              (LabeledTree.isValidPos_of_prefix (List.take_prefix i p₁) hp₁)
        have h2 : F₂.label (u₂[i]'(by simp [u₂, prefixChain]; omega)) =
            T₂.labelAt (p₂.take i)
              (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp₂) := by
          simpa [F₂, fixedTreeOfSizeEq, u₂, prefixChain, cast₂] using
            toFinRootedTree_label_posVertex T₂
              (LabeledTree.isValidPos_of_prefix (List.take_prefix i p₂) hp₂)
        rw [h1, h2, ← T₁.getElem_pathLabels_eq_labelAt hp₁ (k := i) (by omega),
          ← T₂.getElem_pathLabels_eq_labelAt hp₂ (k := i) (by omega)]
        simp [hpath_eq])
      ⟨0, by simp [u₁, prefixChain, m], ?_, ?_⟩
      (fun j hj => ⟨j, hj, rfl, rfl⟩)
    · simp only [u₁, prefixChain, List.getElem_map, List.getElem_range, Nat.zero_add,
        List.take_zero, posVertex_nil]
      rfl
    · simp only [u₂, prefixChain, List.getElem_map, List.getElem_range, Nat.zero_add,
        List.take_zero, posVertex_nil]
      rfl
  · have hge : t ≤ T₁.height + 1 := Nat.le_of_not_lt hcase
    have hmin : min (t - 1) (T₁.height + 1) = t - 1 := min_eq_left (by omega)
    rw [hmin]
    have hp₂_ge : t ≤ p₂.length + 1 := by omega
    let s₁ := p₁.length + 1 - t
    let s₂ := p₂.length + 1 - t
    let m := t - 1
    let u₁ := prefixChain T₁ p₁ hp₁ (s₁ + 1) m
    let u₂ := (prefixChain T₂ p₂ hp₂ (s₂ + 1) m).map cast₂
    have hr₁_not : F₁.root ∉ u₁ := by
      intro hmem
      simp only [u₁, prefixChain, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨i, hi, heq⟩
      have heq' : T₁.posIdx (p₁.take (s₁ + 1 + i)) _ = T₁.toFinRootedTree.root := heq
      have hpos := congrArg T₁.idxPos heq'
      rw [T₁.idxPos_posIdx] at hpos
      have h0 : T₁.idxPos T₁.toFinRootedTree.root = [] := T₁.idxPos_zero
      rw [h0] at hpos
      have hlen := congrArg List.length hpos
      simp only [List.length_take, List.length_nil] at hlen
      omega
    have hr₂_not : F₂.root ∉ u₂ := by
      intro hmem
      simp only [u₂, prefixChain, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨_, ⟨i, hi, rfl⟩, heq⟩
      have heq' : T₂.posIdx (p₂.take (s₂ + 1 + i)) _ = T₂.toFinRootedTree.root :=
        cast₂.injective heq
      have hpos := congrArg T₂.idxPos heq'
      rw [T₂.idxPos_posIdx] at hpos
      have h0 : T₂.idxPos T₂.toFinRootedTree.root = [] := T₂.idxPos_zero
      rw [h0] at hpos
      have hlen := congrArg List.length hpos
      simp only [List.length_take, List.length_nil] at hlen
      omega
    have hnd_u₁ : u₁.Nodup := nodup_prefixChain T₁ hp₁ (by omega)
    have hnd_u₂ : u₂.Nodup := (nodup_prefixChain T₂ hp₂ (by omega)).map cast₂.injective
    refine hfinish m u₁ u₂ (F₁.root :: u₁) (F₂.root :: u₂)
      (by simp [u₁, prefixChain]) (by simp [u₂, prefixChain]) (by omega) hnd_u₁ hnd_u₂
      (fun i hi => parent_prefixChain T₁ hp₁ (by omega) hi)
      (fun i hi => by
        simp only [u₂, List.length_map] at hi
        simp only [u₂, List.getElem_map, F₂, fixedTreeOfSizeEq, cast₂, Equiv.symm_apply_apply]
        rw [parent_prefixChain T₂ hp₂ (by omega) hi]
        rfl)
      (by simp [u₁, u₂, prefixChain]) (List.nodup_cons.mpr ⟨hr₁_not, hnd_u₁⟩)
      (List.nodup_cons.mpr ⟨hr₂_not, hnd_u₂⟩)
      (fun i hi => by
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          have h1 : F₁.label F₁.root = T₁.rootLabel := by
            have := toFinRootedTree_label_posVertex T₁ (LabeledTree.isValidPos_nil T₁)
            rwa [posVertex_nil, LabeledTree.labelAt_nil] at this
          have h2 : F₂.label F₂.root = T₂.rootLabel := by
            have := toFinRootedTree_label_posVertex T₂ (LabeledTree.isValidPos_nil T₂)
            rw [posVertex_nil, LabeledTree.labelAt_nil] at this
            simpa [F₂, fixedTreeOfSizeEq] using this
          rw [h1, h2, hrootLbl]
        | succ i' =>
          simp only [List.length_cons, u₁, prefixChain, List.length_map, List.length_range] at hi
          have h1 : F₁.label (F₁.root :: u₁)[i' + 1] =
              T₁.labelAt (p₁.take (s₁ + 1 + i'))
                (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp₁) := by
            simpa [F₁, u₁, prefixChain] using
              toFinRootedTree_label_posVertex T₁
                (LabeledTree.isValidPos_of_prefix (List.take_prefix (s₁ + 1 + i') p₁) hp₁)
          have h2 : F₂.label ((F₂.root :: u₂)[i' + 1]'(by simp [u₂, prefixChain]; omega)) =
              T₂.labelAt (p₂.take (s₂ + 1 + i'))
                (LabeledTree.isValidPos_of_prefix (List.take_prefix _ _) hp₂) := by
            simpa [F₂, fixedTreeOfSizeEq, u₂, prefixChain, cast₂] using
              toFinRootedTree_label_posVertex T₂
                (LabeledTree.isValidPos_of_prefix (List.take_prefix (s₂ + 1 + i') p₂) hp₂)
          rw [h1, h2, ← T₁.getElem_pathLabels_eq_labelAt hp₁ (k := s₁ + 1 + i') (by omega),
            ← T₂.getElem_pathLabels_eq_labelAt hp₂ (k := s₂ + 1 + i') (by omega)]
          have heq_elem := congrArg (fun l => l[1 + i']?) hfilter
          have hlt₁ : s₁ + (1 + i') < (pathLabels T₁ p₁).length := by
            rw [length_pathLabels hp₁]; omega
          have hlt₂ : s₂ + (1 + i') < (pathLabels T₂ p₂).length := by
            rw [length_pathLabels hp₂]; omega
          rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_eq_getElem hlt₁,
            List.getElem?_eq_getElem hlt₂] at heq_elem
          injection heq_elem with heq_val
          have hadd₁ : s₁ + 1 + i' = s₁ + (1 + i') := by omega
          have hadd₂ : s₂ + 1 + i' = s₂ + (1 + i') := by omega
          simpa only [hadd₁, hadd₂] using heq_val)
      ⟨0, by simp, rfl, rfl⟩
      (fun j hj => ⟨j + 1, by simp [u₁] at hj ⊢; omega, rfl, rfl⟩)

/-- Concrete non-degenerate witness for `treeEditDist_le_of_subpathMultiset_eq`: two distinct
4-node trees of height `2` sharing the exact same length-2 subpath multiset satisfy
`treeEditDist ≤ 4 - min (2 - 1) (2 + 1) = 3`. -/
theorem treeEditBound_nonvacuity_witness :
    let T₁ : LabeledTree ℕ := .node 0 [.node 1 [.node 2 []], .node 1 []]
    let T₂ : LabeledTree ℕ := .node 0 [.node 1 [], .node 1 [.node 2 []]]
    T₁.size = 4 ∧
      T₁.height = 2 ∧
      subpathMultiset T₁ 2 = subpathMultiset T₂ 2 ∧
      treeEditDist T₁.toFinRootedTree T₂.toFinRootedTree ≤ 4 - min (2 - 1) (2 + 1) := by
  intro T₁ T₂
  have hsz : T₁.size = 4 := by simp [T₁, LabeledTree.size_node]
  have hht : T₁.height = 2 := by simp [T₁, LabeledTree.height_node_cons]
  have hsp : subpathMultiset T₁ 2 = subpathMultiset T₂ 2 :=
    subpathMultiset_node_perm 2 0 (List.Perm.swap _ _ [])
  have hbd := treeEditDist_le_of_subpathMultiset_eq (T₁ := T₁) (T₂ := T₂) (t := 2) (by omega) hsp
  rw [hsz, hht] at hbd
  exact ⟨hsz, hht, hsp, hbd⟩

end XuTheorem

end Papers.arxiv_2409_08519
