module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.Defs
public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forest Structure of Feasible and Optimal $n_d$-UFT Solutions (Proposition 3)

Formalizes Proposition 3 (`\label{prop:forest}`, `template.tex:264--269`), flow-conservation cut
identities, the Master Program tail-activation valid inequality Eq. (12) (`\eqref{eq:mp-6}`), and
the arc-node count identity Eq. (13) (`\eqref{eq:mp-forest-nodes-arcs}`) of Sarah Powell, Ann
Melissa Campbell, and Mojtaba Hosseini, *Underground Freight Transportation for Package Delivery
in Urban Environments* (`arXiv:2405.04618`).

## Main declarations

- `Papers.arxiv_2405_04618.UFTInstance.sum_flow_net_in_subset`: net flow of commodity $v$
  entering any subset $S \subseteq \mathcal{M}$ of microhubs equals $y_v$ if $v \in S$ and $0$
  otherwise.
- `Papers.arxiv_2405_04618.UFTInstance.sum_depot_outflow_eq_y`: total flow of commodity $v$
  departing all depots equals $y_v$.
- `Papers.arxiv_2405_04618.UFTInstance.y_eq_one_of_x_eq_one`,
  `Papers.arxiv_2405_04618.UFTInstance.eq_of_x_eq_one_of_snd_eq`,
  `Papers.arxiv_2405_04618.UFTInstance.f_eq_one_of_x_eq_one`,
  `Papers.arxiv_2405_04618.UFTInstance.x_le_y_tail`: head-node activation, uniqueness of
  incoming selected arc at each microhub, unit commodity flow along selected arcs, and the Master
  Program tail-activation inequality $x_{ij} \le y_i$ for $i \in \mathcal{M}$ (\eqref{eq:mp-6}).
- `Papers.arxiv_2405_04618.UFTInstance.sum_arcs_eq_sum_nodes_sub_numDepots`: Master Program
  arc-node count identity $\sum_{(i,j) \in \mathcal{A}'} x_{ij} = \sum_{j \in \mathcal{M} \cup
  \mathcal{H}} y_j - n_d$ (\eqref{eq:mp-forest-nodes-arcs}).
- `Papers.arxiv_2405_04618.UFTInstance.no_directed_cycle_of_isFeasible`: absence of directed
  cycles in the selected network of any feasible solution.
- `Papers.arxiv_2405_04618.UFTInstance.isOutForest_of_isFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.isAcyclic_toSimpleGraph_of_isFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.proposition_three_optimal_is_forest`: Proposition 3,
  proving that every feasible (and in particular every optimal) $n_d$-UFT solution induces both a
  directed out-forest and an undirected forest.

## Source correspondence

- `template.tex` Proposition 3 (`\label{prop:forest}`,
  `template.tex:264--269`) and Section 3.1 Master Program equations \eqref{eq:mp-6} and
  \eqref{eq:mp-forest-nodes-arcs} (`template.tex:283--290`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset

namespace UFTInstance

section Helpers

private lemma flow_conservation_node {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {s : UFTSolution M H} (hs : I.IsFeasible s) (v i : M) :
    by classical exact
    (∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) -
      (∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e) =
      if i = v then s.y (Node.microhub v) else 0 := by
  classical
  rw [isFeasible_def, flowConservationAtTarget_def, flowConservationAtOther_def] at hs
  obtain ⟨h_tgt, h_oth, _⟩ := hs
  by_cases hiv : i = v
  · subst hiv
    simp [h_tgt i]
  · simp [hiv, h_oth i v hiv]

private lemma exists_closed_subset_of_transGen {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (u v : α) (h : Relation.TransGen R u v) :
    ∃ S : Finset α, v ∈ S ∧ ∀ w ∈ S, ∃ z ∈ insert u S, R z w := by
  induction h with
  | @single b huv =>
    refine ⟨{b}, mem_singleton_self b, fun w hw ↦ ?_⟩
    rw [mem_singleton.mp hw]
    exact ⟨u, mem_insert_self u {b}, huv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨S₀, hbS₀, hclosed⟩ := ih
    refine ⟨insert c S₀, mem_insert_self c S₀, fun w hw ↦ ?_⟩
    rcases mem_insert.mp hw with rfl | hwS₀
    · exact ⟨b, mem_insert_of_mem (mem_insert_of_mem hbS₀), hbc⟩
    · obtain ⟨z, hz, hzw⟩ := hclosed w hwS₀
      rcases mem_insert.mp hz with hzu | hzS₀
      · rw [hzu] at hzw
        exact ⟨u, mem_insert_self u _, hzw⟩
      · exact ⟨z, mem_insert_of_mem (mem_insert_of_mem hzS₀), hzw⟩

private lemma ite_sum_eq_sum_ite {α : Type*} (P : Prop) [Decidable P] (t : Finset α)
    (g : α → ℝ) :
    (if P then ∑ x ∈ t, g x else 0) = ∑ x ∈ t, if P then g x else 0 := by
  split_ifs <;> simp

end Helpers

section FlowAndDegreeIdentities

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H} {s : UFTSolution M H}

/-- Flow-conservation cut telescoping across any subset `S` of microhub nodes: for any feasible
solution `s` and commodity `v : M`, the net flow of commodity `v` entering `S` equals
`s.y (Node.microhub v)` if `Node.microhub v ∈ S`, and `0` otherwise (\eqref{mcf4}--\eqref{mcf5}). -/
theorem sum_flow_net_in_subset (hs : I.IsFeasible s)
    (S : Finset (Node M H)) (hS : ∀ x ∈ S, ∃ i : M, x = Node.microhub i) (v : M) :
    by classical exact
    (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f v e) -
      (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f v e) =
      if Node.microhub v ∈ S then s.y (Node.microhub v) else 0 := by
  classical
  let MS : Finset M := univ.filter (fun i : M ↦ Node.microhub i ∈ S)
  have h_sum_nodes :
      (∑ i ∈ MS, ((∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) -
        (∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e))) =
        if Node.microhub v ∈ S then s.y (Node.microhub v) else 0 := by
    calc
      (∑ i ∈ MS, ((∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) -
          (∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e)))
        = ∑ i ∈ MS, (if i = v then s.y (Node.microhub v) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ flow_conservation_node hs v i
      _ = if v ∈ MS then s.y (Node.microhub v) else 0 :=
            Finset.sum_ite_eq' MS v _
      _ = if Node.microhub v ∈ S then s.y (Node.microhub v) else 0 := by
            simp [MS]
  have h_in_sum :
      (∑ i ∈ MS, ∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) =
        ∑ e ∈ I.arcs with e.2 ∈ S, s.f v e := by
    simp only [MS, Finset.sum_filter, ite_sum_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      have hne : e.2 ≠ Node.microhub i :=
        fun h ↦ hij (Sum.inl.inj (hj.symm.trans h)).symm
      simp [hne]
    · intro hjn
      exact absurd (Finset.mem_univ j) hjn
  have h_out_sum :
      (∑ i ∈ MS, ∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e) =
        ∑ e ∈ I.arcs with e.1 ∈ S, s.f v e := by
    simp only [MS, Finset.sum_filter, ite_sum_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    cases h1 : e.1 with
    | inl j =>
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : (Node.microhub j : Node M H) ≠ Node.microhub i :=
          fun h ↦ hij (Sum.inl.inj h).symm
        simp [hne]
      · intro hjn
        exact absurd (Finset.mem_univ j) hjn
    | inr h =>
      have hnotS : (Node.depot h : Node M H) ∉ S := by
        intro hmem
        obtain ⟨i, hi⟩ := hS (Node.depot h) hmem
        exact Sum.inr_ne_inl hi
      simp [hnotS]
  have h_in_split :
      (∑ e ∈ I.arcs with e.2 ∈ S, s.f v e) =
        (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∈ S, s.f v e) +
          (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f v e) := by
    have hpart :=
      Finset.sum_filter_add_sum_filter_not (I.arcs.filter (fun e ↦ e.2 ∈ S))
        (fun e ↦ e.1 ∈ S) (fun e ↦ s.f v e)
    simp only [Finset.filter_filter] at hpart
    have h1 :
        (I.arcs.filter fun e ↦ e.2 ∈ S ∧ e.1 ∈ S) =
          (I.arcs.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S) := by
      ext e
      simp [and_comm]
    have h2 :
        (I.arcs.filter fun e ↦ e.2 ∈ S ∧ e.1 ∉ S) =
          (I.arcs.filter fun e ↦ e.1 ∉ S ∧ e.2 ∈ S) := by
      ext e
      simp [and_comm]
    rw [h1, h2] at hpart
    exact hpart.symm
  have h_out_split :
      (∑ e ∈ I.arcs with e.1 ∈ S, s.f v e) =
        (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∈ S, s.f v e) +
          (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f v e) := by
    have hpart :=
      Finset.sum_filter_add_sum_filter_not (I.arcs.filter (fun e ↦ e.1 ∈ S))
        (fun e ↦ e.2 ∈ S) (fun e ↦ s.f v e)
    simp only [Finset.filter_filter] at hpart
    exact hpart.symm
  rw [Finset.sum_sub_distrib, h_in_sum, h_out_sum, h_in_split, h_out_split] at h_sum_nodes
  linarith

/-- Total depot outflow of commodity `v`: for any feasible solution `s` and commodity `v : M`,
the total flow of commodity `v` leaving all candidate depots equals `s.y (Node.microhub v)`. -/
theorem sum_depot_outflow_eq_y (hs : I.IsFeasible s) (v : M) :
    by classical exact
    (∑ h : H, ∑ e ∈ I.arcs with e.1 = Node.depot h, s.f v e) = s.y (Node.microhub v) := by
  classical
  let S : Finset (Node M H) := univ.image Node.microhub
  have hS : ∀ x ∈ S, ∃ i : M, x = Node.microhub i := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, rfl⟩
  have hvS : Node.microhub v ∈ S := mem_image.mpr ⟨v, mem_univ v, rfl⟩
  have hcut := sum_flow_net_in_subset hs S hS v
  simp only [hvS, ↓reduceIte] at hcut
  have h_out_zero : (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f v e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    obtain ⟨j, hj⟩ := (I.arcs_valid e he.1).2
    have he2S : e.2 ∈ S := mem_image.mpr ⟨j, mem_univ j, hj.symm⟩
    exact absurd he2S he.2.2
  have h_in_depots :
      (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f v e) =
        ∑ h : H, ∑ e ∈ I.arcs with e.1 = Node.depot h, s.f v e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
    have he2S : e.2 ∈ S := mem_image.mpr ⟨j, mem_univ j, hj.symm⟩
    cases h1 : e.1 with
    | inl i =>
      have he1S : (Node.microhub i : Node M H) ∈ S :=
        mem_image.mpr ⟨i, mem_univ i, rfl⟩
      have hne_all : ∀ h : H, (Node.microhub i : Node M H) ≠ Node.depot h :=
        fun _ ↦ Sum.inl_ne_inr
      simp [he1S, hne_all]
    | inr h₀ =>
      have he1_notS : (Node.depot h₀ : Node M H) ∉ S := by
        intro hmem
        obtain ⟨i, hi⟩ := hS (Node.depot h₀) hmem
        exact Sum.inr_ne_inl hi
      simp only [he1_notS, not_false_eq_true, he2S, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single h₀]
      · simp
      · intro h _ hh₀
        have hne : (Node.depot h₀ : Node M H) ≠ Node.depot h :=
          fun h' ↦ hh₀ (Sum.inr.inj h').symm
        simp [hne]
      · intro hh₀n
        exact absurd (Finset.mem_univ h₀) hh₀n
  rw [h_out_zero, h_in_depots] at hcut
  linarith

/-- If a candidate arc `e ∈ I.arcs` is selected (`s.x e = 1`), its head microhub is active
(`s.y e.2 = 1`). -/
theorem y_eq_one_of_x_eq_one (hs : I.IsFeasible s) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) (hx : s.x e = 1) : s.y e.2 = 1 := by
  classical
  obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
  rw [hj]
  have h_deg : (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.x e') = s.y (Node.microhub j) := by
    rw [isFeasible_def, microhubInDegree_def] at hs
    exact hs.2.2.2.2.2.1 j
  have h_le : s.x e ≤ ∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.x e' :=
    Finset.single_le_sum (fun e' he' ↦ hs.x_nonneg (Finset.mem_filter.mp he').1)
      (Finset.mem_filter.mpr ⟨he, hj⟩)
  have hy_le : s.y (Node.microhub j) ≤ 1 := hs.y_le_one (Node.microhub j)
  linarith

/-- In any feasible solution, at most one selected arc (`s.x e = 1`) enters any given node. -/
theorem eq_of_x_eq_one_of_snd_eq (hs : I.IsFeasible s) {e₁ e₂ : Node M H × Node M H}
    (he₁ : e₁ ∈ I.arcs) (he₂ : e₂ ∈ I.arcs)
    (hx₁ : s.x e₁ = 1) (hx₂ : s.x e₂ = 1) (hsnd : e₁.2 = e₂.2) : e₁ = e₂ := by
  classical
  by_contra hne
  obtain ⟨j, hj₁⟩ := (I.arcs_valid e₁ he₁).2
  have hj₂ : e₂.2 = Node.microhub j := hsnd.symm.trans hj₁
  have h_deg : (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.x e') = s.y (Node.microhub j) := by
    rw [isFeasible_def, microhubInDegree_def] at hs
    exact hs.2.2.2.2.2.1 j
  have h_pair_le :
      s.x e₁ + s.x e₂ ≤ ∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.x e' := by
    have hsub : ({e₁, e₂} : Finset (Node M H × Node M H)) ⊆
        I.arcs.filter (fun e' ↦ e'.2 = Node.microhub j) := by
      intro e' he'
      simp only [mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₁, hj₁⟩
      · exact Finset.mem_filter.mpr ⟨he₂, hj₂⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e' he' _ ↦ hs.x_nonneg (Finset.mem_filter.mp he').1)
    rw [Finset.sum_pair hne] at hsum
    exact hsum
  have hy_le : s.y (Node.microhub j) ≤ 1 := hs.y_le_one (Node.microhub j)
  linarith

/-- If a candidate arc `e ∈ I.arcs` entering `Node.microhub j` is selected (`s.x e = 1`), then
the flow of commodity `j` along `e` equals `1`. -/
theorem f_eq_one_of_x_eq_one (hs : I.IsFeasible s) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) (hx : s.x e = 1) {j : M} (hj : e.2 = Node.microhub j) :
    s.f j e = 1 := by
  classical
  have hy1 : s.y (Node.microhub j) = 1 := by
    rw [← hj]
    exact y_eq_one_of_x_eq_one hs he hx
  have h_cons :
      (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.f j e') -
        (∑ e' ∈ I.arcs with e'.1 = Node.microhub j, s.f j e') =
        s.y (Node.microhub j) := by
    rw [isFeasible_def, flowConservationAtTarget_def] at hs
    exact hs.1 j
  have h_out_nonneg : 0 ≤ ∑ e' ∈ I.arcs with e'.1 = Node.microhub j, s.f j e' :=
    Finset.sum_nonneg fun e' he' ↦ hs.f_nonneg (Finset.mem_filter.mp he').1 j
  have h_in_single :
      (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, s.f j e') = s.f j e := by
    refine Finset.sum_eq_single e (fun e' he' hne ↦ ?_) (fun hen ↦ ?_)
    · rw [Finset.mem_filter] at he'
      have hx0 : s.x e' = 0 := by
        rcases hs.x_mem_zero_one he'.1 with h0 | h1
        · exact h0
        · have heq := eq_of_x_eq_one_of_snd_eq hs he'.1 he h1 hx (he'.2.trans hj.symm)
          exact absurd heq hne
      have hf0 := hs.f_nonneg he'.1 j
      have hfx := hs.f_le_x he'.1 j
      linarith
    · exact absurd (Finset.mem_filter.mpr ⟨he, hj⟩) hen
  have hf_le : s.f j e ≤ 1 := by
    have := hs.f_le_x he j
    linarith
  linarith

/-- **Master Program tail-activation valid inequality Eq. (12) (`\eqref{eq:mp-6}`)**: for any
feasible solution `s` and candidate arc `e ∈ I.arcs` with microhub tail `e.1 = Node.microhub u`,
selecting `e` forces `e.1` to be open (`s.x e ≤ s.y e.1`). -/
theorem x_le_y_tail (hs : I.IsFeasible s) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) {u : M} (hu : e.1 = Node.microhub u) :
    s.x e ≤ s.y e.1 := by
  classical
  rcases hs.x_mem_zero_one he with hx0 | hx1
  · rw [hx0]
    exact hs.y_nonneg e.1
  · obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
    have hne_nodes : e.1 ≠ e.2 := (I.arcs_valid e he).1
    have huj : u ≠ j := by
      intro heq
      apply hne_nodes
      rw [hu, hj, heq]
    have hf1 : s.f j e = 1 := f_eq_one_of_x_eq_one hs he hx1 hj
    have h_cons :
        (∑ e' ∈ I.arcs with e'.2 = Node.microhub u, s.f j e') -
          (∑ e' ∈ I.arcs with e'.1 = Node.microhub u, s.f j e') = 0 := by
      rw [isFeasible_def, flowConservationAtOther_def] at hs
      exact hs.2.1 u j huj
    have h_le_out : s.f j e ≤ ∑ e' ∈ I.arcs with e'.1 = Node.microhub u, s.f j e' :=
      Finset.single_le_sum (fun e' he' ↦ hs.f_nonneg (Finset.mem_filter.mp he').1 j)
        (Finset.mem_filter.mpr ⟨he, hu⟩)
    have h_in_le_deg :
        (∑ e' ∈ I.arcs with e'.2 = Node.microhub u, s.f j e') ≤
          ∑ e' ∈ I.arcs with e'.2 = Node.microhub u, s.x e' :=
      Finset.sum_le_sum fun e' he' ↦ hs.f_le_x (Finset.mem_filter.mp he').1 j
    have h_deg : (∑ e' ∈ I.arcs with e'.2 = Node.microhub u, s.x e') = s.y (Node.microhub u) := by
      rw [isFeasible_def, microhubInDegree_def] at hs
      exact hs.2.2.2.2.2.1 u
    rw [hu]
    linarith

/-- **Master Program arc-node count identity Eq. (13) (`\eqref{eq:mp-forest-nodes-arcs}`)**:
for any feasible solution `s`, the total number of selected arcs equals the total number of
selected nodes minus $n_d$. -/
theorem sum_arcs_eq_sum_nodes_sub_numDepots (hs : I.IsFeasible s) :
    (∑ e ∈ I.arcs, s.x e) = (∑ i : Node M H, s.y i) - (I.numDepots : ℝ) := by
  classical
  have h_arcs_eq :
      (∑ e ∈ I.arcs, s.x e) = ∑ j : M, ∑ e ∈ I.arcs with e.2 = Node.microhub j, s.x e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      have hne : e.2 ≠ Node.microhub i :=
        fun h ↦ hij (Sum.inl.inj (hj.symm.trans h)).symm
      simp [hne]
    · intro hjn
      exact absurd (Finset.mem_univ j) hjn
  have h_deg :
      (∑ j : M, ∑ e ∈ I.arcs with e.2 = Node.microhub j, s.x e) =
        ∑ j : M, s.y (Node.microhub j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isFeasible_def, microhubInDegree_def] at hs
    exact hs.2.2.2.2.2.1 j
  have h_nodes :
      (∑ i : Node M H, s.y i) =
        (∑ j : M, s.y (Node.microhub j)) + (∑ h : H, s.y (Node.depot h)) :=
    Fintype.sum_sum_type s.y
  have h_depots : (∑ h : H, s.y (Node.depot h)) = (I.numDepots : ℝ) := by
    rw [isFeasible_def, exactDepotCount_def] at hs
    exact hs.2.2.2.2.1
  linarith

end FlowAndDegreeIdentities

section ForestStructure

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H} {s : UFTSolution M H}

/-- Every feasible $n_d$-UFT solution induces a directed graph with no directed cycles. -/
theorem no_directed_cycle_of_isFeasible (hs : I.IsFeasible s) :
    ∀ u : Node M H, ¬ Relation.TransGen (I.toDigraph s).Adj u u := by
  classical
  intro u₀ hcyc
  obtain ⟨S, hu₀S, hclosed⟩ := exists_closed_subset_of_transGen u₀ u₀ hcyc
  have hclosed' : ∀ w ∈ S, ∃ z ∈ S, (I.toDigraph s).Adj z w := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hclosed w hw
    rw [Finset.insert_eq_of_mem hu₀S] at hz
    exact ⟨z, hz, hzw⟩
  have hS : ∀ w ∈ S, ∃ j : M, w = Node.microhub j := by
    intro w hw
    obtain ⟨z, _, hzw⟩ := hclosed' w hw
    rw [toDigraph_adj] at hzw
    exact (I.arcs_valid (z, w) hzw.1).2
  obtain ⟨v₀, hv₀⟩ := hS u₀ hu₀S
  have hy_u₀ : s.y u₀ = 1 := by
    obtain ⟨z, _, hzu₀⟩ := hclosed' u₀ hu₀S
    rw [toDigraph_adj] at hzu₀
    exact y_eq_one_of_x_eq_one hs hzu₀.1 hzu₀.2
  have h_in_zero : (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f v₀ e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    have hx0 : s.x e = 0 := by
      rcases hs.x_mem_zero_one he.1 with h0 | h1
      · exact h0
      · obtain ⟨z, hzS, hze2⟩ := hclosed' e.2 he.2.2
        rw [toDigraph_adj] at hze2
        have heq : e = (z, e.2) :=
          eq_of_x_eq_one_of_snd_eq hs he.1 hze2.1 h1 hze2.2 rfl
        have he1S : e.1 ∈ S := by
          rw [heq]
          exact hzS
        exact absurd he1S he.2.1
    have hf0 := hs.f_nonneg he.1 v₀
    have hfx := hs.f_le_x he.1 v₀
    linarith
  have h_out_nonneg : 0 ≤ ∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f v₀ e :=
    Finset.sum_nonneg fun e he ↦ hs.f_nonneg (Finset.mem_filter.mp he).1 v₀
  have hcut := sum_flow_net_in_subset hs S hS v₀
  simp only [← hv₀, hu₀S, ↓reduceIte, hy_u₀, h_in_zero] at hcut
  linarith

/-- Every feasible $n_d$-UFT solution induces a directed out-forest (`Digraph.IsOutForest
(I.toDigraph s)`): its selected arcs form an acyclic digraph in which every vertex has at most
one incoming arc. -/
theorem isOutForest_of_isFeasible (hs : I.IsFeasible s) :
    Digraph.IsOutForest (I.toDigraph s) := by
  refine ⟨no_directed_cycle_of_isFeasible hs, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  rw [toDigraph_adj] at h₁ h₂
  have heq : (u₁, v) = (u₂, v) :=
    eq_of_x_eq_one_of_snd_eq hs h₁.1 h₂.1 h₁.2 h₂.2 rfl
  exact congrArg Prod.fst heq

/-- Every feasible $n_d$-UFT solution induces an acyclic underlying undirected simple graph
(`(I.toSimpleGraph s).IsAcyclic`). -/
theorem isAcyclic_toSimpleGraph_of_isFeasible (hs : I.IsFeasible s) :
    (I.toSimpleGraph s).IsAcyclic := by
  have h_eq : I.toSimpleGraph s = (I.toDigraph s).toSimpleGraphInclusive := by
    ext u v
    simp only [toSimpleGraph_adj, toDigraph_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
  rw [h_eq]
  exact (isOutForest_of_isFeasible hs).isAcyclic_toSimpleGraphInclusive

/-- **Proposition 3 (`\label{prop:forest}`, `template.tex:264--269`)**: every optimal solution
of the $n_d$-UFT network design problem induces both an undirected forest
(`(I.toSimpleGraph s).IsAcyclic`) and a directed out-forest
(`Digraph.IsOutForest (I.toDigraph s)`). -/
theorem proposition_three_optimal_is_forest (hs : I.IsOptimal s) :
    (I.toSimpleGraph s).IsAcyclic ∧ Digraph.IsOutForest (I.toDigraph s) := by
  rw [isOptimal_def] at hs
  exact ⟨isAcyclic_toSimpleGraph_of_isFeasible hs.1, isOutForest_of_isFeasible hs.1⟩

end ForestStructure

end UFTInstance

/-- Concrete forest verification on `twoDepotBenchmarkUFT`: there exists an optimal benchmark
solution inducing both an undirected forest and a directed out-forest. -/
theorem twoDepotBenchmarkUFT_exists_optimal_forest :
    ∃ s : UFTSolution (Fin 3) (Fin 2),
      twoDepotBenchmarkUFT.IsOptimal s ∧
        (twoDepotBenchmarkUFT.toSimpleGraph s).IsAcyclic ∧
        Digraph.IsOutForest (twoDepotBenchmarkUFT.toDigraph s) := by
  obtain ⟨s, hs, _⟩ := twoDepotBenchmarkUFT_exists_isOptimal
  exact ⟨s, hs, UFTInstance.proposition_three_optimal_is_forest hs⟩

end Papers.arxiv_2405_04618
