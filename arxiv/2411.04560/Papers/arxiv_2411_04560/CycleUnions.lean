module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Degree Forcing, Disjoint Unions of Cycles, and Characterization of Class C

This module formalizes degree/unique-in-neighbor forcing lemmas, cyclic orientations of finite
2-regular simple graphs (`IsDisjointUnionOfCycles`), and Section 1's cycle-in-every-component
characterization of class $\mathcal{C}$ from Blázsik and Nagy (`arXiv:2411.04560v1`).

## Main declarations

- `Papers.arxiv_2411_04560.isOrientationOf_outDegree_add_inDegree`,
  `Papers.arxiv_2411_04560.IsTotalDominatingSet.mem_of_inNeighborSet_eq_singleton`,
  `Papers.arxiv_2411_04560.totalDominationNumber_eq_card_of_inDegree_outDegree_eq_one`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.inDegree_and_outDegree_eq_one`
- `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.exists_cyclic_orientation`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.exists_cyclic_orientation_adj`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.inClassC`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.upperOrientableTotalDomNumber_eq_card`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles.lowerOrientableTotalDomNumber_eq_card`
- `Papers.arxiv_2411_04560.inClassC_iff_forall_component_not_isAcyclic`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 1 (p. 2): characterization of $\mathcal{C}$ via cycles in every connected component,
    and $\DOM_t(H) = \dom_t(H) = |V(H)|$ for disjoint unions of cycles.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Degree Identities and Unique-In-Neighbor Forcing -/

section DegreeAndForcing

variable {V : Type*} [Fintype V]

/-- At every vertex of an orientation `D` of `G`,
`D.outDegree v + D.inDegree v = vertexDegree G v`. -/
theorem isOrientationOf_outDegree_add_inDegree {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (v : V) :
    D.outDegree v + D.inDegree v = vertexDegree G v := by
  classical
  rw [vertexDegree_eq_degree, hD.outDegree_add_inDegree v]

/-- In a valid orientation of `G`, every vertex has undirected degree at least `1`. -/
theorem IsValidOrientation.one_le_vertexDegree {G : SimpleGraph V} {D : Digraph V}
    (hD : IsValidOrientation G D) (v : V) : 1 ≤ vertexDegree G v := by
  rw [isValidOrientation_iff] at hD
  have hsum := isOrientationOf_outDegree_add_inDegree hD.1 v
  have hin := hD.2 v
  omega

/-- Every graph in `InClassC` is isolate-free (`1 ≤ vertexDegree G v`). -/
theorem InClassC.one_le_vertexDegree {G : SimpleGraph V} (hG : InClassC G) (v : V) :
    1 ≤ vertexDegree G v := by
  rw [inClassC_iff] at hG
  obtain ⟨D, hD⟩ := hG
  exact hD.one_le_vertexDegree v

omit [Fintype V] in
/-- If `v` has a unique in-neighbor `u` in `D`, then `u` belongs to every total dominating set of
`D`. -/
theorem IsTotalDominatingSet.mem_of_inNeighborSet_eq_singleton {D : Digraph V} {S : Finset V}
    (hS : IsTotalDominatingSet D S) {v u : V} (huniq : D.inNeighborSet v = {u}) :
    u ∈ S := by
  rw [isTotalDominatingSet_iff] at hS
  obtain ⟨w, hwS, hwv⟩ := hS v
  have hw_mem : w ∈ D.inNeighborSet v := hwv
  rw [huniq, Set.mem_singleton_iff] at hw_mem
  rwa [← hw_mem]

/-- A vertex `v` has `D.inDegree v = 1` iff its in-neighborhood is a singleton `{u}`. -/
theorem inDegree_eq_one_iff_exists_unique_inNeighbor {D : Digraph V} {v : V} :
    D.inDegree v = 1 ↔ ∃ u : V, D.inNeighborSet v = {u} := by
  rw [D.inDegree_def, Set.ncard_eq_one]

/-- A vertex `v` has `D.outDegree v = 1` iff its out-neighborhood is a singleton `{u}`. -/
theorem outDegree_eq_one_iff_exists_unique_outNeighbor {D : Digraph V} {v : V} :
    D.outDegree v = 1 ↔ ∃ u : V, D.outNeighborSet v = {u} := by
  rw [D.outDegree_def, Set.ncard_eq_one]

/-- If `D.inDegree v = 1` and `D.Adj u v`, then `D.inNeighborSet v = {u}`. -/
theorem inNeighborSet_eq_singleton_of_inDegree_eq_one {D : Digraph V} {u v : V}
    (hdeg : D.inDegree v = 1) (hadj : D.Adj u v) : D.inNeighborSet v = {u} := by
  obtain ⟨w, hw⟩ := inDegree_eq_one_iff_exists_unique_inNeighbor.mp hdeg
  have hu : u ∈ D.inNeighborSet v := hadj
  rw [hw, Set.mem_singleton_iff] at hu
  subst hu
  exact hw

/-- If `D.outDegree u = 1` and `D.Adj u v`, then `D.outNeighborSet u = {v}`. -/
theorem outNeighborSet_eq_singleton_of_outDegree_eq_one {D : Digraph V} {u v : V}
    (hdeg : D.outDegree u = 1) (hadj : D.Adj u v) : D.outNeighborSet u = {v} := by
  obtain ⟨w, hw⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp hdeg
  have hv : v ∈ D.outNeighborSet u := hadj
  rw [hw, Set.mem_singleton_iff] at hv
  subst hv
  exact hw

/-- Any digraph on a finite vertex type where every vertex has `inDegree = 1` and `outDegree = 1`
has `totalDominationNumber D = Fintype.card V`. -/
theorem totalDominationNumber_eq_card_of_inDegree_outDegree_eq_one {D : Digraph V}
    (hin : ∀ v : V, D.inDegree v = 1) (hout : ∀ v : V, D.outDegree v = 1) :
    totalDominationNumber D = Fintype.card V := by
  apply le_antisymm (totalDominationNumber_le_card D)
  have hex : ∃ S : Finset V, IsTotalDominatingSet D S :=
    ⟨Finset.univ, isTotalDominatingSet_univ_iff.mpr fun v ↦ by rw [hin v]⟩
  rw [le_totalDominationNumber_iff hex]
  intro S hS
  have huniv : Finset.univ ⊆ S := by
    intro u _
    obtain ⟨v, hv⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hout u)
    have huv : D.Adj u v := by
      have : v ∈ D.outNeighborSet u := by rw [hv]; exact Set.mem_singleton v
      exact this
    exact hS.mem_of_inNeighborSet_eq_singleton
      (inNeighborSet_eq_singleton_of_inDegree_eq_one (hin v) huv)
  simpa using Finset.card_le_card huniv

/-- In any valid orientation `D` of a finite 2-regular graph `H`, every vertex necessarily has
`D.inDegree v = 1` and `D.outDegree v = 1`. -/
theorem IsDisjointUnionOfCycles.inDegree_and_outDegree_eq_one {H : SimpleGraph V}
    {D : Digraph V} (hH : IsDisjointUnionOfCycles H) (hD : IsValidOrientation H D) (v : V) :
    D.inDegree v = 1 ∧ D.outDegree v = 1 := by
  classical
  rw [isValidOrientation_iff] at hD
  have hsum_in_out : ∑ u : V, (D.outDegree u + D.inDegree u) = ∑ u : V, 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [isOrientationOf_outDegree_add_inDegree hD.1 u]
    exact isDisjointUnionOfCycles_iff.mp hH u
  have hsum_eq := D.sum_outDegree_eq_sum_inDegree
  rw [Finset.sum_add_distrib, hsum_eq] at hsum_in_out
  have hsum_in : ∑ u : V, D.inDegree u = ∑ u : V, 1 := by
    have htwo : ∑ u : V, (2 : ℕ) = 2 * ∑ u : V, 1 := by simp; omega
    omega
  have hin_all := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun u _ ↦ hD.2 u)).mp hsum_in.symm
  have hin_v : D.inDegree v = 1 := (hin_all v (Finset.mem_univ v)).symm
  have hdeg_v := isOrientationOf_outDegree_add_inDegree hD.1 v
  rw [isDisjointUnionOfCycles_iff.mp hH v, hin_v] at hdeg_v
  exact ⟨hin_v, by omega⟩

end DegreeAndForcing

/-! ### 2. 2-Regular Graphs and Cyclic Orientations -/

section CycleUnions

/-- Every finite 2-regular simple graph (`IsDisjointUnionOfCycles H`) admits an orientation `D` in
which every vertex has indegree `1` and outdegree `1`. -/
theorem IsDisjointUnionOfCycles.exists_cyclic_orientation :
    ∀ {U : Type*} [Fintype U] {H : SimpleGraph U}, IsDisjointUnionOfCycles H →
      ∃ D : Digraph U, D.IsOrientationOf H ∧ ∀ u : U, D.inDegree u = 1 ∧ D.outDegree u = 1 := by
  intro U _ H hH
  classical
  induction hcard : Fintype.card U using Nat.strong_induction_on generalizing U H with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨⊥, ⟨fun u ↦ isEmptyElim u, ?_⟩, fun u ↦ isEmptyElim u⟩
      ext u
      exact isEmptyElim u
    have hH_deg : ∀ u : U, (H.neighborSet u).ncard = 2 := fun u ↦ by
      rw [← vertexDegree_def]
      exact isDisjointUnionOfCycles_iff.mp hH u
    have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u₀⟩ := hne
    have hdeg0 : (H.neighborSet u₀).ncard = 2 := hH_deg u₀
    have hne0 : (H.neighborSet u₀).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let u₁ : U := hne0.some
    have hu₁ : H.Adj u₀ u₁ := hne0.some_mem
    have hex_next : ∀ a b : U, H.Adj a b → ∃ c : U, H.Adj b c ∧ c ≠ a := by
      intro a b hab
      have hdegb : (H.neighborSet b).ncard = 2 := hH_deg b
      have hsub : ({a} : Set U) ⊆ H.neighborSet b := Set.singleton_subset_iff.mpr hab.symm
      have hdiff_pos : 0 < (H.neighborSet b \ {a}).ncard := by
        rw [Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_singleton, hdegb]
        omega
      have hdiff_ne : (H.neighborSet b \ {a}).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      refine ⟨hdiff_ne.some, hdiff_ne.some_mem.1, ?_⟩
      simpa using hdiff_ne.some_mem.2
    let step : U × U → U × U := fun p ↦
      if h : H.Adj p.1 p.2 then (p.2, (hex_next p.1 p.2 h).choose) else (p.2, p.1)
    have hstep_of_adj : ∀ a b : U, (hab : H.Adj a b) →
        step (a, b) = (b, (hex_next a b hab).choose) := by
      intro a b hab
      simp only [step, hab, ↓reduceDIte]
    let seq : ℕ → U × U := fun m ↦ step^[m] (u₀, u₁)
    have seq_inv : ∀ m : ℕ, H.Adj (seq m).1 (seq m).2 ∧
        (seq (m + 1)).1 = (seq m).2 ∧ (seq (m + 1)).2 ≠ (seq m).1 := by
      intro m
      induction m with
      | zero =>
        have h0 : seq 0 = (u₀, u₁) := rfl
        have h1 : seq 1 = step (u₀, u₁) := rfl
        rw [h0, h1, hstep_of_adj u₀ u₁ hu₁]
        exact ⟨hu₁, rfl, (hex_next u₀ u₁ hu₁).choose_spec.2⟩
      | succ m ihm =>
        have hstep : seq (m + 1) = step (seq m) := Function.iterate_succ_apply' step m (u₀, u₁)
        have hadj1 : H.Adj (seq (m + 1)).1 (seq (m + 1)).2 := by
          rw [hstep, hstep_of_adj _ _ ihm.1]
          exact (hex_next _ _ ihm.1).choose_spec.1
        have hstep2 : seq (m + 2) = step (seq (m + 1)) :=
          Function.iterate_succ_apply' step (m + 1) (u₀, u₁)
        rw [hstep2, hstep_of_adj _ _ hadj1]
        exact ⟨hadj1, rfl, (hex_next _ _ hadj1).choose_spec.2⟩
    let v : ℕ → U := fun m ↦ (seq m).1
    have hv_adj : ∀ m : ℕ, H.Adj (v m) (v (m + 1)) := fun m ↦ by
      have h := seq_inv m
      dsimp only [v]
      rw [h.2.1]
      exact h.1
    have hv_ne2 : ∀ m : ℕ, v (m + 2) ≠ v m := fun m ↦ by
      have h1 := seq_inv m
      have h2 := seq_inv (m + 1)
      dsimp only [v]
      rw [h2.2.1]
      exact h1.2.2
    have hnotinj : ¬ Function.Injective v := by
      intro hinj
      have hle := Fintype.card_le_of_injective
        (fun k : Fin (Fintype.card U + 1) ↦ v k.1) (hinj.comp Fin.val_injective)
      simp at hle
    have hex_rep : ∃ j : ℕ, ∃ i < j, v i = v j := by
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, heq, hne_ab⟩ := hnotinj
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact ⟨b, a, hlt, heq⟩
      · exact ⟨a, b, hgt, heq.symm⟩
    set j := Nat.find hex_rep
    have hj_spec : ∃ i < j, v i = v j := Nat.find_spec hex_rep
    obtain ⟨i, hij, hv_ij⟩ := hj_spec
    have hj_min : ∀ m < j, ∀ k < m, v k ≠ v m := fun m hm k hk heq ↦
      Nat.find_min hex_rep hm ⟨k, hk, heq⟩
    have hij2 : i + 2 ≤ j := by
      by_contra hlt
      have hj1 : j = i + 1 := by omega
      have hv_eq : v i = v (i + 1) := hj1 ▸ hv_ij
      exact H.irrefl (hv_eq ▸ hv_adj i)
    have hi_zero : i = 0 := by
      by_contra hi_pos
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi_pos
      let a := v (i - 1)
      let b := v (i + 1)
      let c := v (j - 1)
      have hab : a ≠ b := hj_min (i + 1) (by omega) (i - 1) (by omega)
      have hac : a ≠ c := hj_min (j - 1) (by omega) (i - 1) (by omega)
      have hbc : b ≠ c := by
        by_cases heq_idx : i + 1 = j - 1
        · have hj_eq : j = i + 2 := by omega
          intro _
          exact hv_ne2 i (hj_eq ▸ hv_ij.symm)
        · exact hj_min (j - 1) (by omega) (i + 1) (by omega)
      have ha_mem : a ∈ H.neighborSet (v i) := by
        have hstep_a : i - 1 + 1 = i := by omega
        exact (hstep_a ▸ hv_adj (i - 1)).symm
      have hb_mem : b ∈ H.neighborSet (v i) := hv_adj i
      have hc_mem : c ∈ H.neighborSet (v i) := by
        have hstep_c : j - 1 + 1 = j := by omega
        have hadj_c := hv_adj (j - 1)
        rw [hstep_c, ← hv_ij] at hadj_c
        exact hadj_c.symm
      have hsub3 : ({a, b, c} : Set U) ⊆ H.neighborSet (v i) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, c} : Set U).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
        · simpa using hbc
        · simp [hab, hac]
      have hle2 := Set.ncard_le_ncard hsub3 (Set.toFinite _)
      have hdeg_vi : (H.neighborSet (v i)).ncard = 2 := hH_deg (v i)
      omega
    subst hi_zero
    have hj_ge_three : 3 ≤ j := by
      by_cases hj2 : j = 2
      · have hv2 : v 2 = v 0 := hj2 ▸ hv_ij.symm
        exact False.elim (hv_ne2 0 hv2)
      · omega
    have hv_inj : ∀ a < j, ∀ b < j, v a = v b → a = b := by
      intro a ha b hb heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hj_min b hb a hlt heq)
      · rfl
      · exact False.elim (hj_min a ha b hgt heq.symm)
    let C : Finset U := (Finset.range j).image v
    have hmem_C : ∀ x : U, x ∈ C ↔ ∃ m < j, v m = x := by
      intro x
      simp [C]
    have hcycle_adj : ∀ m < j, H.Adj (v m) (v ((m + 1) % j)) := by
      intro m hm
      by_cases hm1 : m + 1 < j
      · rw [Nat.mod_eq_of_lt hm1]; exact hv_adj m
      · have hm_eq : m + 1 = j := by omega
        have hadj := hv_adj m
        rw [hm_eq, Nat.mod_self, hv_ij]
        exact hm_eq ▸ hadj
    have hcycle_neighbors : ∀ m < j,
        H.neighborSet (v m) = {v ((m + j - 1) % j), v ((m + 1) % j)} := by
      intro m hm
      have hprev_lt : (m + j - 1) % j < j := Nat.mod_lt _ (by omega)
      have hnext_lt : (m + 1) % j < j := Nat.mod_lt _ (by omega)
      have hprev_step : ((m + j - 1) % j + 1) % j = m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : m + j - 1 + 1 = m + j := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      have hadj_prev : H.Adj (v m) (v ((m + j - 1) % j)) := by
        have h := hcycle_adj ((m + j - 1) % j) hprev_lt
        rw [hprev_step] at h
        exact h.symm
      have hadj_next : H.Adj (v m) (v ((m + 1) % j)) := hcycle_adj m hm
      have hne_pn : v ((m + j - 1) % j) ≠ v ((m + 1) % j) := by
        intro heq
        have hmod_eq := hv_inj _ hprev_lt _ hnext_lt heq
        have hstep_eq : ((m + j - 1) % j + 1) % j = ((m + 1) % j + 1) % j := by rw [hmod_eq]
        rw [hprev_step, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hstep_eq
        by_cases hm2 : m + 2 < j
        · rw [Nat.mod_eq_of_lt hm2] at hstep_eq; omega
        · have hsub2 : (m + 2) % j = m + 2 - j := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub2] at hstep_eq; omega
      have hsub : ({v ((m + j - 1) % j), v ((m + 1) % j)} : Set U) ⊆ H.neighborSet (v m) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
      rw [Set.ncard_insert_of_notMem (by simpa using hne_pn), Set.ncard_singleton]
      have hdeg_vm : (H.neighborSet (v m)).ncard = 2 := hH_deg (v m)
      omega
    have hC_closed : ∀ x ∈ C, ∀ y : U, H.Adj x y → y ∈ C := by
      intro x hx y hxy
      obtain ⟨m, hm, rfl⟩ := (hmem_C x).mp hx
      have hym : y ∈ H.neighborSet (v m) := hxy
      rw [hcycle_neighbors m hm, Set.mem_insert_iff, Set.mem_singleton_iff] at hym
      rcases hym with rfl | rfl
      · exact (hmem_C _).mpr ⟨(m + j - 1) % j, Nat.mod_lt _ (by omega), rfl⟩
      · exact (hmem_C _).mpr ⟨(m + 1) % j, Nat.mod_lt _ (by omega), rfl⟩
    let U' : Set U := {x : U | x ∉ C}
    have hH'_reg : IsDisjointUnionOfCycles (H.induce U') := by
      rw [isDisjointUnionOfCycles_iff]
      intro x
      have hbij : H.neighborSet x.1 ≃ (H.induce U').neighborSet x :=
        { toFun := fun y ↦ ⟨⟨y.1, fun hyC ↦ x.2 (hC_closed y.1 hyC x.1 y.2.symm)⟩, y.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [vertexDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_coe_set_eq]
      exact hH_deg x.1
    have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v 0, (hmem_C _).mpr ⟨0, by omega, rfl⟩⟩
    have hC_le : C.card ≤ Fintype.card U := C.card_le_univ
    have hU'_card : Fintype.card U' = Fintype.card U - C.card := by
      have heq : Fintype.card U' = (Finset.univ \ C).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C),
        Finset.card_univ]
    have hU'_lt : Fintype.card U' < n := by omega
    obtain ⟨D', hD'_or, hD'_deg⟩ := ih (Fintype.card U') hU'_lt hH'_reg rfl
    have hj_pos : 0 < j := by omega
    let D : Digraph U :=
      { Adj := fun x y ↦
          (∃ m < j, v m = x ∧ v ((m + 1) % j) = y) ∨
          (∃ (hx : x ∉ C) (hy : y ∉ C), D'.Adj ⟨x, hx⟩ ⟨y, hy⟩) }
    have hD_or : D.IsOrientationOf H := by
      refine ⟨?_, ?_⟩
      · intro x y hxy hrev
        rcases hxy with ⟨m₁, hm₁, rfl, rfl⟩ | ⟨hx, hy, hxy'⟩
        · rcases hrev with ⟨m₂, hm₂, hm₂_eq, hm₂_next⟩ | ⟨hxC, _, _⟩
          · have hmod := hv_inj _ hm₂ _ (Nat.mod_lt _ hj_pos) hm₂_eq
            subst hmod
            have hmod2 := hv_inj _ (Nat.mod_lt _ hj_pos) _ hm₁ hm₂_next
            by_cases hm1_1 : m₁ + 1 < j
            · rw [Nat.mod_eq_of_lt hm1_1] at hmod2
              by_cases hm1_2 : m₁ + 2 < j
              · rw [Nat.mod_eq_of_lt hm1_2] at hmod2; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod2; omega
            · have hm1_eq : m₁ + 1 = j := by omega
              rw [hm1_eq, Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : 1 < j)] at hmod2
              omega
          · exact hxC ((hmem_C _).mpr ⟨(m₁ + 1) % j, Nat.mod_lt _ hj_pos, rfl⟩)
        · rcases hrev with ⟨m₂, hm₂, hm₂_eq, _⟩ | ⟨_, _, hyx'⟩
          · exact hy ((hmem_C _).mpr ⟨m₂, hm₂, hm₂_eq⟩)
          · exact hD'_or.1 hxy' hyx'
      · ext x y
        simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
        refine ⟨fun ⟨hne, hor⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
        · rcases hor with
            (⟨m, hm, rfl, rfl⟩ | ⟨hx, hy, hxy'⟩) | (⟨m, hm, rfl, rfl⟩ | ⟨hy, hx, hyx'⟩)
          · exact hcycle_adj m hm
          · exact hD'_or.adj_of_adj hxy'
          · exact (hcycle_adj m hm).symm
          · exact (hD'_or.adj_of_adj hyx').symm
        · by_cases hxC : x ∈ C
          · obtain ⟨m, hm, rfl⟩ := (hmem_C x).mp hxC
            have hym : y ∈ H.neighborSet (v m) := hxy
            rw [hcycle_neighbors m hm, Set.mem_insert_iff, Set.mem_singleton_iff] at hym
            rcases hym with rfl | rfl
            · right; left
              refine ⟨(m + j - 1) % j, Nat.mod_lt _ hj_pos, rfl, ?_⟩
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : m + j - 1 + 1 = m + j := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
            · left; exact Or.inl ⟨m, hm, rfl, rfl⟩
          · have hyC : y ∉ C := fun hyC ↦ hxC (hC_closed y hyC x hxy.symm)
            rcases hD'_or.adj_or_adj_of_adj (show (H.induce U').Adj ⟨x, hxC⟩ ⟨y, hyC⟩ from hxy)
              with h1 | h2
            · left; right; exact ⟨hxC, hyC, h1⟩
            · right; right; exact ⟨hyC, hxC, h2⟩
    refine ⟨D, hD_or, fun x ↦ ?_⟩
    by_cases hxC : x ∈ C
    · obtain ⟨m, hm, rfl⟩ := (hmem_C x).mp hxC
      have hin_set : D.inNeighborSet (v m) = {v ((m + j - 1) % j)} := by
        ext z
        simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, D]
        refine ⟨?_, ?_⟩
        · rintro (⟨m', hm', rfl, hm'_next⟩ | ⟨_, hxC', _⟩)
          · have hmod := hv_inj _ (Nat.mod_lt _ hj_pos) _ hm hm'_next
            congr 1
            by_cases hm'1 : m' + 1 < j
            · rw [Nat.mod_eq_of_lt hm'1] at hmod
              have hstep : m + j - 1 = m' + j := by omega
              rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hm']
            · have hm'_eq : m' + 1 = j := by omega
              rw [hm'_eq, Nat.mod_self] at hmod
              subst hmod
              have hstep : 0 + j - 1 = m' := by omega
              rw [hstep, Nat.mod_eq_of_lt hm']
          · exact False.elim (hxC' ((hmem_C _).mpr ⟨m, hm, rfl⟩))
        · rintro rfl
          left
          refine ⟨(m + j - 1) % j, Nat.mod_lt _ hj_pos, rfl, ?_⟩
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : m + j - 1 + 1 = m + j := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      have hout_set : D.outNeighborSet (v m) = {v ((m + 1) % j)} := by
        ext z
        simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, D]
        refine ⟨?_, ?_⟩
        · rintro (⟨m', hm', hm'_eq, rfl⟩ | ⟨hxC', _, _⟩)
          · have hmod := hv_inj _ hm' _ hm hm'_eq
            subst hmod; rfl
          · exact False.elim (hxC' ((hmem_C _).mpr ⟨m, hm, rfl⟩))
        · rintro rfl
          left; exact ⟨m, hm, rfl, rfl⟩
      rw [D.inDegree_def, hin_set, Set.ncard_singleton,
        D.outDegree_def, hout_set, Set.ncard_singleton]
      exact ⟨rfl, rfl⟩
    · have hin_bij : D'.inNeighborSet ⟨x, hxC⟩ ≃ D.inNeighborSet x :=
        { toFun := fun z ↦ ⟨z.1.1, Or.inr ⟨z.1.2, hxC, z.2⟩⟩
          invFun := fun z ↦
            ⟨⟨z.1, fun hzC ↦ by
              rcases z.2 with ⟨m, hm, _, hm_next⟩ | ⟨hz', _, _⟩
              · exact hxC ((hmem_C _).mpr ⟨(m + 1) % j, Nat.mod_lt _ hj_pos, hm_next⟩)
              · exact hz' hzC⟩, by
              rcases z.2 with ⟨m, hm, _, hm_next⟩ | ⟨_, _, hz'⟩
              · exact False.elim
                  (hxC ((hmem_C _).mpr ⟨(m + 1) % j, Nat.mod_lt _ hj_pos, hm_next⟩))
              · exact hz'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hout_bij : D'.outNeighborSet ⟨x, hxC⟩ ≃ D.outNeighborSet x :=
        { toFun := fun z ↦ ⟨z.1.1, Or.inr ⟨hxC, z.1.2, z.2⟩⟩
          invFun := fun z ↦
            ⟨⟨z.1, fun hzC ↦ by
              rcases z.2 with ⟨m, hm, hm_eq, _⟩ | ⟨_, hz', _⟩
              · exact hxC ((hmem_C _).mpr ⟨m, hm, hm_eq⟩)
              · exact hz' hzC⟩, by
              rcases z.2 with ⟨m, hm, hm_eq, _⟩ | ⟨_, _, hz'⟩
              · exact False.elim (hxC ((hmem_C _).mpr ⟨m, hm, hm_eq⟩))
              · exact hz'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [D.inDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hin_bij,
        Nat.card_coe_set_eq, ← D'.inDegree_def,
        D.outDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hout_bij,
        Nat.card_coe_set_eq, ← D'.outDegree_def]
      exact hD'_deg ⟨x, hxC⟩

/-- Given a finite 2-regular simple graph `H` and an edge `H.Adj u v`, there exists a cyclic
orientation `D` of `H` (`∀ x, D.inDegree x = 1 ∧ D.outDegree x = 1`) containing the arc
`D.Adj u v`. -/
theorem IsDisjointUnionOfCycles.exists_cyclic_orientation_adj {U : Type*} [Fintype U]
    {H : SimpleGraph U} (hH : IsDisjointUnionOfCycles H) {u v : U} (huv : H.Adj u v) :
    ∃ D : Digraph U, D.IsOrientationOf H ∧
      (∀ x : U, D.inDegree x = 1 ∧ D.outDegree x = 1) ∧ D.Adj u v := by
  obtain ⟨D, hDor, hdeg⟩ := hH.exists_cyclic_orientation
  rcases hDor.adj_or_adj_of_adj huv with hadj | hadj
  · exact ⟨D, hDor, hdeg, hadj⟩
  · refine ⟨D.reverse, ?_, fun x ↦ ?_, hadj⟩
    · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse] at hDor ⊢
      rw [Digraph.reverse_reverse, inf_comm, sup_comm]
      exact hDor
    · rw [D.inDegree_reverse, D.outDegree_reverse]
      exact ⟨(hdeg x).2, (hdeg x).1⟩

/-- Every finite 2-regular simple graph belongs to `InClassC`. -/
theorem IsDisjointUnionOfCycles.inClassC {U : Type*} [Fintype U] {H : SimpleGraph U}
    (hH : IsDisjointUnionOfCycles H) : InClassC H := by
  obtain ⟨D, hDor, hdeg⟩ := hH.exists_cyclic_orientation
  exact inClassC_iff.mpr ⟨D, isValidOrientation_iff.mpr ⟨hDor, fun u ↦ by rw [(hdeg u).1]⟩⟩

/-- For a finite 2-regular simple graph `H`, $\DOM_t(H) = |V(H)|$. -/
theorem IsDisjointUnionOfCycles.upperOrientableTotalDomNumber_eq_card {U : Type*} [Fintype U]
    {H : SimpleGraph U} (hH : IsDisjointUnionOfCycles H) :
    upperOrientableTotalDomNumber H = Fintype.card U := by
  apply le_antisymm (upperOrientableTotalDomNumber_le_card H)
  obtain ⟨D, hDor, hdeg⟩ := hH.exists_cyclic_orientation
  have hval : IsValidOrientation H D :=
    isValidOrientation_iff.mpr ⟨hDor, fun u ↦ by rw [(hdeg u).1]⟩
  calc
    Fintype.card U = totalDominationNumber D :=
      (totalDominationNumber_eq_card_of_inDegree_outDegree_eq_one
        (fun u ↦ (hdeg u).1) (fun u ↦ (hdeg u).2)).symm
    _ ≤ upperOrientableTotalDomNumber H :=
      totalDominationNumber_le_upperOrientableTotalDomNumber hval

/-- For a finite 2-regular simple graph `H`, $\dom_t(H) = |V(H)|$ (every valid orientation of `H`
is cyclic and has total domination number `|V(H)|`; Section 1, p. 2). -/
theorem IsDisjointUnionOfCycles.lowerOrientableTotalDomNumber_eq_card {U : Type*} [Fintype U]
    {H : SimpleGraph U} (hH : IsDisjointUnionOfCycles H) :
    lowerOrientableTotalDomNumber H = Fintype.card U := by
  apply le_antisymm
  · exact hH.inClassC.lowerOrientableTotalDomNumber_le_upper.trans
      (le_of_eq hH.upperOrientableTotalDomNumber_eq_card)
  · rw [le_lowerOrientableTotalDomNumber_iff hH.inClassC]
    intro D hD
    have hdeg := hH.inDegree_and_outDegree_eq_one hD
    rw [totalDominationNumber_eq_card_of_inDegree_outDegree_eq_one
      (fun u ↦ (hdeg u).1) (fun u ↦ (hdeg u).2)]

end CycleUnions

/-! ### 3. Characterization of Class C -/

section ClassCCharacterization

/-- **Characterization of Class $\mathcal{C}$** (Section 1, p. 2):
a finite simple graph $G$ belongs to $\mathcal{C}$ if and only if every connected component of $G$
contains at least one cycle (i.e., `¬ c.toSimpleGraph.IsAcyclic`). -/
theorem inClassC_iff_forall_component_not_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    InClassC G ↔ ∀ c : G.ConnectedComponent, ¬ c.toSimpleGraph.IsAcyclic := by
  classical
  refine ⟨fun hG c hacyc ↦ ?_, fun hnocyc ↦ ?_⟩
  · obtain ⟨D, hD⟩ := inClassC_iff.mp hG
    rw [isValidOrientation_iff] at hD
    let H := c.toSimpleGraph
    let D' : Digraph c := { Adj := fun x y ↦ D.Adj x.1 y.1 }
    have hD'or : D'.IsOrientationOf H := by
      refine ⟨fun x y hxy hyx ↦ hD.1.1 hxy hyx, ?_⟩
      ext x y
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D']
      refine ⟨fun ⟨_, hor⟩ ↦ (c.toSimpleGraph_adj x.2 y.2).mpr
          (hor.elim hD.1.adj_of_adj fun h ↦ (hD.1.adj_of_adj h).symm),
        fun hxy ↦ ⟨hxy.ne, hD.1.adj_or_adj_of_adj ((c.toSimpleGraph_adj x.2 y.2).mp hxy)⟩⟩
    have hD'in : ∀ x : c, 1 ≤ D'.inDegree x := by
      intro x
      have hx_pos : 0 < D.inDegree x.1 := by have := hD.2 x.1; omega
      obtain ⟨u, hux⟩ := D.inDegree_pos_iff.mp hx_pos
      have hadj : G.Adj u x.1 := hD.1.adj_of_adj hux
      have huc : u ∈ c := (ConnectedComponent.sound hadj.reachable).trans x.2
      exact D'.inDegree_pos_iff.mpr ⟨⟨u, huc⟩, hux⟩
    have harc := hD'or.arcCount_eq_card_edgeFinset
    rw [← D'.sum_inDegree_eq_arcCount] at harc
    have hsum_ge : Fintype.card c ≤ #H.edgeFinset := by
      rw [← harc]
      simpa using Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hD'in x
    have htree : H.IsTree := ⟨c.connected_toSimpleGraph, hacyc⟩
    have htree_edges := htree.card_edgeFinset
    omega
  · have hcomp_or : ∀ c : G.ConnectedComponent,
        ∃ Dc : Digraph c, IsValidOrientation c.toSimpleGraph Dc := by
      intro c
      let H := c.toSimpleGraph
      have hconn : H.Connected := c.connected_toSimpleGraph
      obtain ⟨u₀, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp (hnocyc c)
      let C : Set c := {x | x ∈ p.support}
      have hex_dist : ∀ x : c,
          {m : ℕ | ∃ z ∈ C, ∃ q : H.Walk x z, q.length = m}.Nonempty := by
        intro x
        obtain ⟨q⟩ := hconn x u₀
        exact ⟨q.length, u₀, p.start_mem_support, q, rfl⟩
      let dist : c → ℕ := fun x ↦
        sInf {m : ℕ | ∃ z ∈ C, ∃ q : H.Walk x z, q.length = m}
      have hdist_spec : ∀ x : c,
          ∃ z ∈ C, ∃ q : H.Walk x z, q.length = dist x :=
        fun x ↦ Nat.sInf_mem (hex_dist x)
      let isCycleArc : c → c → Prop := fun x y ↦
        ∃ i < p.length, p.getVert i = x ∧ p.getVert (i + 1) = y
      have hget_edge : ∀ {a b : c} (q : H.Walk a b) (m : ℕ) (hm : m < q.length),
          q.edges[m]'(by simpa using hm) = s(q.getVert m, q.getVert (m + 1)) := by
        intro a b q
        induction q with
        | nil => intro m hm; simp at hm
        | cons hadj q' ih =>
          intro m hm
          cases m with
          | zero => simp
          | succ m' => simpa using ih m' (by simpa using hm)
      have hcycle_edge_unique : ∀ x y : c, isCycleArc x y → ¬ isCycleArc y x := by
        rintro x y ⟨i, hi, hi1, hi2⟩ ⟨j, hj, hj1, hj2⟩
        have hnodup := hp.isTrail.edges_nodup
        have heq_edge : p.edges[i]'(by simpa using hi) = p.edges[j]'(by simpa using hj) := by
          rw [hget_edge p i hi, hget_edge p j hj, hi1, hi2, hj1, hj2, Sym2.eq_swap]
        have hij_eq : i = j := (List.Nodup.getElem_inj_iff hnodup).mp heq_edge
        subst hij_eq
        have hxy_eq : x = y := hi1.symm.trans hj1
        subst hxy_eq
        have hadj := p.adj_getVert_succ hi
        rw [hi1, hi2] at hadj
        exact H.irrefl hadj
      let Dc : Digraph c :=
        { Adj := fun x y ↦
            H.Adj x y ∧
            (isCycleArc x y ∨
              (¬ isCycleArc x y ∧ ¬ isCycleArc y x ∧
                ((dist x ≠ dist y ∧ dist x < dist y) ∨
                  (dist x = dist y ∧ WellOrderingRel x y)))) }
      have hDc_or : Dc.IsOrientationOf H := by
        refine ⟨?_, ?_⟩
        · intro x y ⟨_, hxy⟩ ⟨_, hyx⟩
          rcases hxy with hc1 | ⟨_, hnc2, hd1⟩
          · rcases hyx with hc2 | ⟨_, hnc2', _⟩
            · exact hcycle_edge_unique x y hc1 hc2
            · exact hnc2' hc1
          · rcases hyx with hc2 | ⟨_, _, hd2⟩
            · exact hnc2 hc2
            · rcases hd1 with ⟨hne, hlt1⟩ | ⟨heq, hwo1⟩
              · rcases hd2 with ⟨_, hlt2⟩ | ⟨heq2, _⟩
                · omega
                · exact hne heq2.symm
              · rcases hd2 with ⟨hne2, _⟩ | ⟨_, hwo2⟩
                · exact hne2 heq.symm
                · exact asymm hwo1 hwo2
        · ext x y
          simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, Dc]
          refine ⟨fun ⟨hne, hor⟩ ↦ hor.elim And.left fun h ↦ h.1.symm, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
          by_cases hc1 : isCycleArc x y
          · exact Or.inl ⟨hxy, Or.inl hc1⟩
          by_cases hc2 : isCycleArc y x
          · exact Or.inr ⟨hxy.symm, Or.inl hc2⟩
          by_cases hd : dist x = dist y
          · rcases trichotomous_of WellOrderingRel x y with hwo | rfl | hwo
            · exact Or.inl ⟨hxy, Or.inr ⟨hc1, hc2, Or.inr ⟨hd, hwo⟩⟩⟩
            · exact False.elim (H.irrefl hxy)
            · exact Or.inr ⟨hxy.symm, Or.inr ⟨hc2, hc1, Or.inr ⟨hd.symm, hwo⟩⟩⟩
          · rcases lt_or_gt_of_ne hd with hlt | hgt
            · exact Or.inl ⟨hxy, Or.inr ⟨hc1, hc2, Or.inl ⟨hd, hlt⟩⟩⟩
            · exact Or.inr ⟨hxy.symm, Or.inr ⟨hc2, hc1, Or.inl ⟨Ne.symm hd, hgt⟩⟩⟩
      refine ⟨Dc, isValidOrientation_iff.mpr ⟨hDc_or, fun x ↦ ?_⟩⟩
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Dc.inDegree_pos_iff]
      by_cases hxC : x ∈ C
      · obtain ⟨k, hkx, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hxC
        by_cases hk0 : k = 0
        · subst hk0
          rw [Walk.getVert_zero] at hkx
          subst hkx
          have hlen_pos : 0 < p.length := by have := hp.three_le_length; omega
          refine ⟨p.getVert (p.length - 1), ?_, Or.inl ⟨p.length - 1, by omega, rfl, ?_⟩⟩
          · have hstep : p.length - 1 + 1 = p.length := by omega
            have hadj := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
            rwa [hstep, p.getVert_length] at hadj
          · have hstep : p.length - 1 + 1 = p.length := by omega
            rw [hstep, p.getVert_length]
        · refine ⟨p.getVert (k - 1), ?_, Or.inl ⟨k - 1, by omega, rfl, ?_⟩⟩
          · have hstep : k - 1 + 1 = k := by omega
            have hadj := p.adj_getVert_succ (show k - 1 < p.length by omega)
            rwa [hstep, hkx] at hadj
          · have hstep : k - 1 + 1 = k := by omega
            rw [hstep, hkx]
      · obtain ⟨z, hzC, q, hq⟩ := hdist_spec x
        cases q with
        | nil => exact False.elim (hxC hzC)
        | @cons _ y _ hxy q' =>
          have hdist_y_le : dist y ≤ q'.length :=
            Nat.sInf_le ⟨z, hzC, q', rfl⟩
          have hdist_lt : dist y < dist x := by
            simp only [Walk.length_cons] at hq
            omega
          have hnc1 : ¬ isCycleArc y x := by
            rintro ⟨i, hi, _, rfl⟩
            exact hxC (p.getVert_mem_support _)
          have hnc2 : ¬ isCycleArc x y := by
            rintro ⟨i, hi, rfl, _⟩
            exact hxC (p.getVert_mem_support _)
          exact ⟨y, hxy.symm, Or.inr ⟨hnc1, hnc2, Or.inl ⟨by omega, hdist_lt⟩⟩⟩
    choose Dc hDc using hcomp_or
    have hDc' : ∀ c, (Dc c).IsOrientationOf c.toSimpleGraph ∧ ∀ x : c, 1 ≤ (Dc c).inDegree x :=
      fun c ↦ isValidOrientation_iff.mp (hDc c)
    let D : Digraph V :=
      { Adj := fun u v ↦ ∃ (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
          (Dc c).Adj ⟨u, hu⟩ ⟨v, hv⟩ }
    refine inClassC_iff.mpr ⟨D, isValidOrientation_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro u v ⟨c₁, hu₁, hv₁, huv⟩ ⟨c₂, hv₂, hu₂, hvu⟩
      have hc_eq : c₁ = c₂ := hu₁.symm.trans hu₂
      subst hc_eq
      exact (hDc' c₁).1.1 huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
      refine ⟨fun ⟨hne, hor⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
      · rcases hor with ⟨c, hu, hv, huv⟩ | ⟨c, hv, hu, hvu⟩
        · exact (c.toSimpleGraph_adj hu hv).mp ((hDc' c).1.adj_of_adj huv)
        · exact ((c.toSimpleGraph_adj hv hu).mp ((hDc' c).1.adj_of_adj hvu)).symm
      · let c := G.connectedComponentMk u
        have hu : u ∈ c := rfl
        have hv : v ∈ c := (ConnectedComponent.sound huv.reachable).symm
        have huv' : c.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := (c.toSimpleGraph_adj hu hv).mpr huv
        rcases (hDc' c).1.adj_or_adj_of_adj huv' with h1 | h2
        · exact Or.inl ⟨c, hu, hv, h1⟩
        · exact Or.inr ⟨c, hv, hu, h2⟩
    · intro v
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, D.inDegree_pos_iff]
      let c := G.connectedComponentMk v
      have hv : v ∈ c := rfl
      have hv_pos : 0 < (Dc c).inDegree ⟨v, hv⟩ := by have := (hDc' c).2 ⟨v, hv⟩; omega
      obtain ⟨u, huv⟩ := (Dc c).inDegree_pos_iff.mp hv_pos
      exact ⟨u.1, c, u.2, hv, huv⟩

end ClassCCharacterization

end Papers.arxiv_2411_04560
