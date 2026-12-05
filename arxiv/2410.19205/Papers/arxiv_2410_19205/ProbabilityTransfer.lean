module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability Transfer, Critical-Node Observation, and Marginal Linearity (arXiv:2410.19205)

This module formalizes the sound structural lemmas of Sections 3.1–3.2:
* Probability Transfer identities Eq. (6) and Eq. (7) (`main.tex:395-403`).
* The critical-node half-edge Observation (`main.tex:427`): deleting at most `⌊d_H(v)/2⌋` live
  incident edges of a critical node `v ∈ S'` (with `|S'| ≥ 2`, `v ∉ I`, `v ≠ t`) produces a
  subgraph in which `S' \ {v}` is a minimum critical subset, together with a concrete witness
  showing the boundary guard `v ≠ t` is necessary.
* Lemma `lem:lin_marginal` (`main.tex:485-487`, proof `main.tex:842-849`):
  `P(D(A|B) = 1) = P(X(A ∪ B) = 1) - P(X(B) = 1)`.
* Pointwise submodularity-slack inequality Eq. (12)–(13) (`main.tex:504-528`).

## Main results

* `bernWeight_transfer_eq`, `bernWeight_transfer_subset_eq`, `liveEdgeProb_transfer_subset_eq`:
  Probability Transfer Eq. (6)–(7).
* `exists_half_incident_edges_remove_critical`: Critical-node half-edge Observation
  (`main.tex:427`).
* `observation_fails_at_target`: sharpness witness for `v ≠ t`.
* `prob_marginalBlock_eq_sub`, `expected_utility_marginalBlock_eq`: Lemma `lem:lin_marginal`.
* `marginalBlock_le_slack_add_sum`: pointwise slack inequality Eq. (12).
-/

public section

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

/-! ## Section 3.1: Probability Transfer Technique (Eq. (6)–(7)) -/

section ProbabilityTransfer

/-- **Probability Transfer Technique (Eq. (6), `main.tex:397-399`)**:
for independent Bernoulli events on a finite universe `U` and subsets `U₁, U₂ ⊆ U`,
`P(U₂) = P(U₁) · (∏_{e ∈ U₂ \ U₁} p_e / (1 - p_e)) / (∏_{e ∈ U₁ \ U₂} p_e / (1 - p_e))`. -/
theorem bernWeight_transfer_eq {α : Type*} [DecidableEq α] (p : α → ℝ)
    {U U₁ U₂ : Finset α} (h₁ : U₁ ⊆ U) (h₂ : U₂ ⊆ U)
    (hp₁ : ∀ e ∈ U₁ \ U₂, p e ≠ 0 ∧ 1 - p e ≠ 0)
    (hp₂ : ∀ e ∈ U₂ \ U₁, 1 - p e ≠ 0) :
    bernWeight p U U₂ =
      bernWeight p U U₁ *
        ((∏ e ∈ U₂ \ U₁, p e / (1 - p e)) / (∏ e ∈ U₁ \ U₂, p e / (1 - p e))) := by
  have hden : ∏ e ∈ U₁ \ U₂, p e / (1 - p e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he ↦ div_ne_zero (hp₁ e he).1 (hp₁ e he).2
  have hden2 : ∏ e ∈ U₂ \ U₁, (1 - p e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he ↦ hp₂ e he
  have hden1 : ∏ e ∈ U₁ \ U₂, (1 - p e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he ↦ (hp₁ e he).2
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hsub : (U₁ \ U₂) ∪ (U₂ \ U₁) ⊆ U :=
    Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset h₁)
      (Finset.Subset.trans Finset.sdiff_subset h₂)
  have hdisj : Disjoint (U₁ \ U₂) (U₂ \ U₁) := disjoint_sdiff_sdiff
  have hW1 : bernWeight p U U₁ =
      (∏ e ∈ U \ ((U₁ \ U₂) ∪ (U₂ \ U₁)), if e ∈ U₁ then p e else 1 - p e) *
        ((∏ e ∈ U₁ \ U₂, p e) * (∏ e ∈ U₂ \ U₁, (1 - p e))) := by
    rw [bernWeight_eq_prod, ← Finset.prod_sdiff hsub, Finset.prod_union hdisj]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).1]
    · refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
  have hW2 : bernWeight p U U₂ =
      (∏ e ∈ U \ ((U₁ \ U₂) ∪ (U₂ \ U₁)), if e ∈ U₂ then p e else 1 - p e) *
        ((∏ e ∈ U₁ \ U₂, (1 - p e)) * (∏ e ∈ U₂ \ U₁, p e)) := by
    rw [bernWeight_eq_prod, ← Finset.prod_sdiff hsub, Finset.prod_union hdisj]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
    · refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).1]
  have hcomm :
      (∏ e ∈ U \ ((U₁ \ U₂) ∪ (U₂ \ U₁)), if e ∈ U₂ then p e else 1 - p e) =
      (∏ e ∈ U \ ((U₁ \ U₂) ∪ (U₂ \ U₁)), if e ∈ U₁ then p e else 1 - p e) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hnot := (Finset.mem_sdiff.mp he).2
    have h12 : e ∈ U₁ ↔ e ∈ U₂ := by
      constructor
      · intro h; by_contra h'; exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
      · intro h; by_contra h'; exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    simp [h12]
  rw [hW1, hW2, hcomm]
  have hnum1 : ∏ e ∈ U₁ \ U₂, p e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he ↦ (hp₁ e he).1
  field_simp [hden1, hden2, hnum1]

/-- **Probability Transfer Technique, subset case (Eq. (7), `main.tex:400-403`)**:
if `U₂ ⊆ U₁ ⊆ U` and `p e ≠ 0` on `U₁ \ U₂`, then
`P(U₂) = P(U₁) · ∏_{e ∈ U₁ \ U₂} (1 - p_e) / p_e`. -/
theorem bernWeight_transfer_subset_eq {α : Type*} [DecidableEq α] (p : α → ℝ)
    {U U₁ U₂ : Finset α} (hsub : U₂ ⊆ U₁) (h₁ : U₁ ⊆ U)
    (hp : ∀ e ∈ U₁ \ U₂, p e ≠ 0) :
    bernWeight p U U₂ = bernWeight p U U₁ * ∏ e ∈ U₁ \ U₂, (1 - p e) / p e := by
  have hsdiff : U₁ \ U₂ ⊆ U := Finset.Subset.trans Finset.sdiff_subset h₁
  have hW1 : bernWeight p U U₁ =
      (∏ e ∈ U \ (U₁ \ U₂), if e ∈ U₁ then p e else 1 - p e) * (∏ e ∈ U₁ \ U₂, p e) := by
    rw [bernWeight_eq_prod, ← Finset.prod_sdiff hsdiff]
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).1]
  have hW2 : bernWeight p U U₂ =
      (∏ e ∈ U \ (U₁ \ U₂), if e ∈ U₂ then p e else 1 - p e) * (∏ e ∈ U₁ \ U₂, (1 - p e)) := by
    rw [bernWeight_eq_prod, ← Finset.prod_sdiff hsdiff]
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
  have hcomm :
      (∏ e ∈ U \ (U₁ \ U₂), if e ∈ U₂ then p e else 1 - p e) =
      (∏ e ∈ U \ (U₁ \ U₂), if e ∈ U₁ then p e else 1 - p e) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hnot := (Finset.mem_sdiff.mp he).2
    have h12 : e ∈ U₁ ↔ e ∈ U₂ := by
      constructor
      · intro h; by_contra h'; exact hnot (Finset.mem_sdiff.mpr ⟨h, h'⟩)
      · intro h; exact hsub h
    simp [h12]
  have hden : ∏ e ∈ U₁ \ U₂, p e ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  rw [hW1, hW2, hcomm, Finset.prod_div_distrib]
  field_simp [hden]

/-- Live-edge graph instantiation of **Probability Transfer (Eq. (7), `main.tex:400-403, 438`)**:
if `H₂ ≤ H₁` and every deleted edge `e ∈ toEdgeFinset H₁ \ toEdgeFinset H₂` has `IC.edgeProb e ≠ 0`,
then `P(H₂) = P(H₁) · ∏_{e ∈ E(H₁) \ E(H₂)} (1 - p_e) / p_e`. -/
theorem liveEdgeProb_transfer_subset_eq {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {H₁ H₂ : Digraph V} (hle : H₂ ≤ H₁)
    (hp : ∀ e ∈ toEdgeFinset H₁ \ toEdgeFinset H₂, IC.edgeProb e.1 e.2 ≠ 0) :
    liveEdgeProb IC H₂ =
      liveEdgeProb IC H₁ *
        ∏ e ∈ toEdgeFinset H₁ \ toEdgeFinset H₂,
          (1 - IC.edgeProb e.1 e.2) / IC.edgeProb e.1 e.2 := by
  rw [liveEdgeProb_eq_bernWeight_toEdgeFinset IC H₂,
    liveEdgeProb_eq_bernWeight_toEdgeFinset IC H₁]
  have hsub : toEdgeFinset H₂ ⊆ toEdgeFinset H₁ := by
    intro e he
    exact mem_toEdgeFinset.mpr (hle (mem_toEdgeFinset.mp he))
  exact bernWeight_transfer_subset_eq (fun e : V × V ↦ IC.edgeProb e.1 e.2)
    hsub (Finset.subset_univ _) hp

end ProbabilityTransfer

/-! ## Section 3.1: Critical-Node Half-Edge Observation (`main.tex:427`) -/

section CriticalObservation

/-- Spanning subgraph obtained by deleting a finite set of directed edges `E` from `H`. -/
@[expose] def removeEdges {V : Type*} (H : Digraph V) (E : Finset (V × V)) : Digraph V where
  Adj u v := H.Adj u v ∧ (u, v) ∉ E

private lemma exists_edge_entering_of_not_avoid {V : Type*} [DecidableEq V]
    {H : Digraph V} {A : Finset V} {v : V} {a b : V}
    (hav : a ≠ v)
    (hp : Relation.ReflTransGen (removeNodes H A).Adj a b)
    (hfail : b = v ∨ ¬ Relation.ReflTransGen (removeNodes H (insert v A)).Adj a b) :
    ∃ u : V, Relation.ReflTransGen (removeNodes H (insert v A)).Adj a u ∧
      (removeNodes H A).Adj u v := by
  induction hp with
  | refl =>
    rcases hfail with rfl | hnot
    · exact False.elim (hav rfl)
    · exact False.elim (hnot .refl)
  | @tail c d _ hcd ih =>
    by_cases hc : Relation.ReflTransGen (removeNodes H (insert v A)).Adj a c
    · by_cases hdv : d = v
      · subst hdv
        exact ⟨c, hc, hcd⟩
      · have hcv : c ≠ v := by
          intro h; subst h
          cases hc with
          | refl => exact hav rfl
          | tail _ hstep => exact hstep.2.2 (Finset.mem_insert_self _ A)
        have hcd' : (removeNodes H (insert v A)).Adj c d :=
          ⟨hcd.1, by simp [hcv, hcd.2.1], by simp [hdv, hcd.2.2]⟩
        rcases hfail with rfl | hnot
        · exact False.elim (hdv rfl)
        · exact False.elim (hnot (hc.tail hcd'))
    · exact ih (Or.inr hc)

private lemma exists_edge_leaving_of_not_avoid {V : Type*} [DecidableEq V]
    {H : Digraph V} {A : Finset V} {v : V} {a b : V}
    (hbv : b ≠ v)
    (hp : Relation.ReflTransGen (removeNodes H A).Adj a b)
    (hfail : a = v ∨ ¬ Relation.ReflTransGen (removeNodes H (insert v A)).Adj a b) :
    ∃ w : V, (removeNodes H A).Adj v w ∧
      Relation.ReflTransGen (removeNodes H (insert v A)).Adj w b := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hfail with rfl | hnot
    · exact False.elim (hbv rfl)
    · exact False.elim (hnot .refl)
  | @head c d hcd _ ih =>
    by_cases hd : Relation.ReflTransGen (removeNodes H (insert v A)).Adj d b
    · by_cases hcv : c = v
      · subst hcv
        exact ⟨d, hcd, hd⟩
      · have hdv : d ≠ v := by
          intro h; subst h
          cases hd using Relation.ReflTransGen.head_induction_on with
          | refl => exact hbv rfl
          | head hstep _ => exact hstep.2.1 (Finset.mem_insert_self _ A)
        have hcd' : (removeNodes H (insert v A)).Adj c d :=
          ⟨hcd.1, by simp [hcv, hcd.2.1], by simp [hdv, hcd.2.2]⟩
        rcases hfail with rfl | hnot
        · exact False.elim (hcv rfl)
        · exact False.elim (hnot (.head hcd' hd))
    · exact ih (Or.inr hd)

/-- **Observation (`main.tex:427`)**: if `S'` is a minimum critical subset of size at least `2`
and `v ∈ S'` with `v ∉ I` and `v ≠ t`, then there exists a nonempty subset `E` of at most
`⌊d_H(v) / 2⌋` live edges incident to `v` whose removal produces a subgraph `H₁ = removeEdges H E`
in which `S'.erase v` is a minimum critical subset (of size `|S'| - 1`). -/
theorem exists_half_incident_edges_remove_critical {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t v : V} {S_star S_i S' : Finset V}
    (hc : IsCriticalSubset H I t S_star S_i S')
    (hcard : 2 ≤ S'.card) (hv : v ∈ S') (hvI : v ∉ I) (hvt : v ≠ t) :
    ∃ E : Finset (V × V), E.Nonempty ∧ E ⊆ incidentEdges H v ∧ E.card ≤ totalDegree H v / 2 ∧
      IsCriticalSubset (removeEdges H E) I t S_star S_i (S'.erase v) := by
  classical
  set A : Finset V := S_i ∪ S'.erase v
  have hA_ins : insert v A = S_i ∪ S' := by
    ext x
    simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (rfl | hx | ⟨_, hx⟩)
      · exact Or.inr hv
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inr (Or.inl hx)
      · by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr (Or.inr ⟨hxv, hx⟩)
  -- `S'.erase v` does not block `t` in `H` by minimality of `S'`.
  have hnotA : ¬ blocksTarget H I t A := by
    intro hblk
    have hle := hc.min_card (S'.erase v) (Finset.Subset.trans (Finset.erase_subset v S') hc.subset)
      hblk
    have hlt : (S'.erase v).card < S'.card := Finset.card_erase_lt_of_mem hv
    omega
  have hreach_t : t ∈ liveReachable H I := (mem_savedNodes.mp hc.blocked).1
  have hsurvA : t ∈ survivingNodes H I A := by
    by_contra hns
    exact hnotA (mem_savedNodes.mpr ⟨hreach_t, hns⟩)
  have hnotsurv_full : t ∉ survivingNodes H I (S_i ∪ S') := (mem_savedNodes.mp hc.blocked).2
  -- Define `R_I` (reachable from `I` avoiding `S_i ∪ S'`) and `R_t` (reaching `t`).
  let R_I : Finset V := survivingNodes H I (S_i ∪ S')
  let R_t : Finset V :=
    Finset.univ.filter fun w : V ↦ Relation.ReflTransGen (removeNodes H (S_i ∪ S')).Adj w t
  let E_I : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ H.Adj e.1 e.2 ∧ e.2 = v ∧ e.1 ∈ R_I
  let E_t : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ H.Adj e.1 e.2 ∧ e.1 = v ∧ e.2 ∈ R_t
  have hvRI : v ∉ R_I := notMem_survivingNodes_of_mem (Finset.mem_union_right S_i hv)
  have hEI_sub : E_I ⊆ incidentEdges H v := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hadj, hev, _⟩
    exact mem_incidentEdges.mpr ⟨hadj, Or.inr hev⟩
  have hEt_sub : E_t ⊆ incidentEdges H v := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hadj, hev, _⟩
    exact mem_incidentEdges.mpr ⟨hadj, Or.inl hev⟩
  have hdisj_E : Disjoint E_I E_t := by
    rw [Finset.disjoint_left]
    intro e heI heT
    rcases (Finset.mem_filter.mp heI).2 with ⟨_, _, he1RI⟩
    rcases (Finset.mem_filter.mp heT).2 with ⟨_, he1v, _⟩
    rw [he1v] at he1RI
    exact hvRI he1RI
  -- Both `E_I` and `E_t` are nonempty by examining a surviving path in `removeNodes H A`.
  rcases mem_survivingNodes.mp hsurvA with ⟨s, hsA, hpath_st⟩
  have hsI : s ∈ I := (Finset.mem_sdiff.mp hsA).1
  have hsv : s ≠ v := fun h ↦ hvI (h ▸ hsI)
  have hs_full : s ∈ I \ (S_i ∪ S') := by
    refine Finset.mem_sdiff.mpr ⟨hsI, ?_⟩
    rw [← hA_ins]
    simp [hsv, (Finset.mem_sdiff.mp hsA).2]
  have hfail_st : ¬ Relation.ReflTransGen (removeNodes H (insert v A)).Adj s t := by
    intro h
    rw [hA_ins] at h
    exact hnotsurv_full (mem_survivingNodes.mpr ⟨s, hs_full, h⟩)
  have hEI_ne : E_I.Nonempty := by
    obtain ⟨u, hsu, huv⟩ := exists_edge_entering_of_not_avoid hsv hpath_st (Or.inr hfail_st)
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.1, rfl, ?_⟩⟩
    rw [hA_ins] at hsu
    exact mem_survivingNodes.mpr ⟨s, hs_full, hsu⟩
  have hEt_ne : E_t.Nonempty := by
    obtain ⟨w, hvw, hwt⟩ := exists_edge_leaving_of_not_avoid hvt.symm hpath_st (Or.inr hfail_st)
    refine ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.1, rfl, ?_⟩⟩
    rw [hA_ins] at hwt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩
  -- Choose the smaller of `E_I` and `E_t`.
  let E : Finset (V × V) := if E_I.card ≤ E_t.card then E_I else E_t
  have hE_ne : E.Nonempty := by unfold E; split_ifs <;> assumption
  have hE_sub : E ⊆ incidentEdges H v := by unfold E; split_ifs <;> assumption
  have hE_card : E.card ≤ totalDegree H v / 2 := by
    have hsum : E_I.card + E_t.card ≤ totalDegree H v := by
      rw [totalDegree_eq_card, ← Finset.card_union_of_disjoint hdisj_E]
      exact Finset.card_le_card (Finset.union_subset hEI_sub hEt_sub)
    unfold E
    split_ifs with hle <;> omega
  -- Helper: any path avoiding `v` in `H` also exists in `removeEdges H E`.
  have hpath_avoid_v : ∀ {B : Finset V} {a b : V}, v ∈ B →
      Relation.ReflTransGen (removeNodes H B).Adj a b →
      Relation.ReflTransGen (removeNodes (removeEdges H E) B).Adj a b := by
    intro B a b hvB hp
    induction hp with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      refine ih.tail ⟨⟨hxy.1, ?_⟩, hxy.2.1, hxy.2.2⟩
      intro hmem
      rcases (mem_incidentEdges.mp (hE_sub hmem)).2 with hxv | hyv
      · dsimp only at hxv; exact hxy.2.1 (hxv ▸ hvB)
      · dsimp only at hyv; exact hxy.2.2 (hyv ▸ hvB)
  -- Because `|S'| ≥ 2`, pick another node `v₂ ∈ S'.erase v`; a path avoiding `S_i ∪ S'.erase v₂`
  -- avoids `v` and therefore survives in `removeEdges H E` avoiding `S_i`.
  have hex_v2 : (S'.erase v).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hv]; omega)
  rcases hex_v2 with ⟨v₂, hv₂_er⟩
  have hv₂_S' : v₂ ∈ S' := Finset.mem_of_mem_erase hv₂_er
  have hv₂_ne : v₂ ≠ v := Finset.ne_of_mem_erase hv₂_er
  have hnot_v2 : ¬ blocksTarget H I t (S_i ∪ S'.erase v₂) := by
    intro hblk
    have hle := hc.min_card (S'.erase v₂)
      (Finset.Subset.trans (Finset.erase_subset v₂ S') hc.subset) hblk
    have hlt : (S'.erase v₂).card < S'.card := Finset.card_erase_lt_of_mem hv₂_S'
    omega
  have hsurv_v2 : t ∈ survivingNodes H I (S_i ∪ S'.erase v₂) := by
    by_contra hns
    exact hnot_v2 (mem_savedNodes.mpr ⟨hreach_t, hns⟩)
  have hv_in_v2 : v ∈ S_i ∪ S'.erase v₂ :=
    Finset.mem_union_right S_i (Finset.mem_erase.mpr ⟨hv₂_ne.symm, hv⟩)
  have hsurv_E_v2 : t ∈ survivingNodes (removeEdges H E) I (S_i ∪ S'.erase v₂) := by
    rcases mem_survivingNodes.mp hsurv_v2 with ⟨s₂, hs₂, hp₂⟩
    exact mem_survivingNodes.mpr ⟨s₂, hs₂, hpath_avoid_v hv_in_v2 hp₂⟩
  have hsurv_E_Si : t ∈ survivingNodes (removeEdges H E) I S_i :=
    survivingNodes_anti (removeEdges H E) I Finset.subset_union_left hsurv_E_v2
  have hreach_E_t : t ∈ liveReachable (removeEdges H E) I :=
    survivingNodes_subset_liveReachable (removeEdges H E) I S_i hsurv_E_Si
  -- Removing `E` makes `A = S_i ∪ S'.erase v` block `t` in `removeEdges H E`.
  have hnotsurv_E_A : t ∉ survivingNodes (removeEdges H E) I A := by
    intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s₀, hs₀A, hp₀⟩
    have hs₀I : s₀ ∈ I := (Finset.mem_sdiff.mp hs₀A).1
    have hs₀v : s₀ ≠ v := fun h ↦ hvI (h ▸ hs₀I)
    have hs₀_full : s₀ ∈ I \ (S_i ∪ S') := by
      refine Finset.mem_sdiff.mpr ⟨hs₀I, ?_⟩
      rw [← hA_ins]
      simp [hs₀v, (Finset.mem_sdiff.mp hs₀A).2]
    have hlift : ∀ {B : Finset V} {x y : V},
        Relation.ReflTransGen (removeNodes (removeEdges H E) B).Adj x y →
        Relation.ReflTransGen (removeNodes H B).Adj x y := by
      intro B x y hp
      induction hp with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail ⟨hadj.1.1, hadj.2.1, hadj.2.2⟩
    have hfail₀ :
        ¬ Relation.ReflTransGen (removeNodes (removeEdges H E) (insert v A)).Adj s₀ t := by
      intro h
      have hH : Relation.ReflTransGen (removeNodes H (S_i ∪ S')).Adj s₀ t := hA_ins ▸ hlift h
      exact hnotsurv_full (mem_survivingNodes.mpr ⟨s₀, hs₀_full, hH⟩)
    by_cases hle : E_I.card ≤ E_t.card
    · have hEeq : E = E_I := by unfold E; simp [hle]
      obtain ⟨u, hsu, huv⟩ := exists_edge_entering_of_not_avoid hs₀v hp₀ (Or.inr hfail₀)
      have hsuH : Relation.ReflTransGen (removeNodes H (S_i ∪ S')).Adj s₀ u := hA_ins ▸ hlift hsu
      have huRI : u ∈ R_I := mem_survivingNodes.mpr ⟨s₀, hs₀_full, hsuH⟩
      have hmem : (u, v) ∈ E_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.1.1, rfl, huRI⟩
      exact huv.1.2 (hEeq ▸ hmem)
    · have hEeq : E = E_t := by unfold E; simp [hle]
      obtain ⟨w, hvw, hwt⟩ := exists_edge_leaving_of_not_avoid hvt.symm hp₀ (Or.inr hfail₀)
      have hwtH : Relation.ReflTransGen (removeNodes H (S_i ∪ S')).Adj w t := hA_ins ▸ hlift hwt
      have hwRt : w ∈ R_t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwtH⟩
      have hmem : (v, w) ∈ E_t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.1.1, rfl, hwRt⟩
      exact hvw.1.2 (hEeq ▸ hmem)
  -- Assemble `IsCriticalSubset (removeEdges H E) I t S_star S_i (S'.erase v)`.
  refine ⟨E, hE_ne, hE_sub, hE_card, ⟨Finset.Subset.trans (Finset.erase_subset v S') hc.subset,
    fun hblk ↦ (mem_savedNodes.mp hblk).2 hsurv_E_Si,
    mem_savedNodes.mpr ⟨hreach_E_t, hnotsurv_E_A⟩, ?_⟩⟩
  intro T hTsub hTblk
  have hTins : blocksTarget H I t (S_i ∪ insert v T) := by
    refine mem_savedNodes.mpr ⟨hreach_t, fun hsurv ↦ ?_⟩
    rcases mem_survivingNodes.mp hsurv with ⟨s₀, hs₀, hp₀⟩
    have hv_mem : v ∈ S_i ∪ insert v T := Finset.mem_union_right S_i (Finset.mem_insert_self v T)
    have hpE : Relation.ReflTransGen (removeNodes (removeEdges H E) (S_i ∪ insert v T)).Adj s₀ t :=
      hpath_avoid_v hv_mem hp₀
    have hsurvE_ins : t ∈ survivingNodes (removeEdges H E) I (S_i ∪ insert v T) :=
      mem_survivingNodes.mpr ⟨s₀, hs₀, hpE⟩
    have hsurvE_T : t ∈ survivingNodes (removeEdges H E) I (S_i ∪ T) :=
      survivingNodes_anti (removeEdges H E) I
        (Finset.union_subset_union_right (Finset.subset_insert v T)) hsurvE_ins
    exact (mem_savedNodes.mp hTblk).2 hsurvE_T
  have hmin := hc.min_card (insert v T) (Finset.insert_subset (hc.subset hv) hTsub) hTins
  have hcard_ins : (insert v T).card ≤ T.card + 1 := Finset.card_insert_le v T
  rw [Finset.card_erase_of_mem hv]
  omega

/-- Sharpness witness for the boundary condition `v ≠ t` in the critical-node Observation
(`main.tex:427`): on the 3-vertex graph `0 → 2`, `1 → 2` with `I = {0, 1}`, `t = 2`,
`S* = {2}`, `S_i = ∅`, node `t = 2` has degree `d = 2`, yet removing any subset of at most
`d / 2 = 1` incident edges still leaves `t = 2` reachable from `I`. -/
theorem observation_fails_at_target :
    let H : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
    totalDegree H 2 = 2 ∧
    IsCriticalSubset H {0, 1} 2 {2} ∅ {2} ∧
    ∀ E : Finset (Fin 3 × Fin 3), E.card ≤ totalDegree H 2 / 2 →
      (2 : Fin 3) ∈ survivingNodes (removeEdges H E) {0, 1} ∅ := by
  intro H
  have hinc : incidentEdges H 2 = {(0, 2), (1, 2)} := by
    ext ⟨u, v⟩
    simp only [mem_incidentEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, H]
    fin_cases u <;> fin_cases v <;> simp
  have hdeg : totalDegree H 2 = 2 := by
    rw [totalDegree_eq_card, hinc]
    decide
  refine ⟨hdeg, ?_, ?_⟩
  · have hreach : (2 : Fin 3) ∈ liveReachable H {0, 1} :=
      mem_liveReachable.mpr ⟨0, by simp, Relation.ReflTransGen.single ⟨Or.inl rfl, rfl⟩⟩
    have hnotsurv : (2 : Fin 3) ∉ survivingNodes H {0, 1} (∅ ∪ {2}) :=
      notMem_survivingNodes_of_mem (by simp)
    refine ⟨Finset.Subset.rfl, by simp [blocksTarget_iff, savedNodes_empty],
      mem_savedNodes.mpr ⟨hreach, hnotsurv⟩, ?_⟩
    intro T _ hTblk
    by_contra hlt
    rw [Finset.card_singleton] at hlt
    have hemp : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.union_empty] at hTblk
    simp [blocksTarget_iff, savedNodes_empty] at hTblk
  · intro E hEcard
    rw [hdeg] at hEcard
    by_cases h02 : (0, 2) ∈ E
    · have h12 : (1, 2) ∉ E := by
        intro h12
        have hsub : ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) ⊆ E := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle : ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)).card ≤ E.card :=
          Finset.card_le_card hsub
        have h2 : ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)).card = 2 := by decide
        omega
      exact mem_survivingNodes.mpr ⟨1, by simp,
        Relation.ReflTransGen.single ⟨⟨⟨Or.inr rfl, rfl⟩, h12⟩, by simp, by simp⟩⟩
    · exact mem_survivingNodes.mpr ⟨0, by simp,
        Relation.ReflTransGen.single ⟨⟨⟨Or.inl rfl, rfl⟩, h02⟩, by simp, by simp⟩⟩

end CriticalObservation

/-! ## Section 3.2: Marginal Linearity (`lem:lin_marginal`) and Pointwise Slack (Eq. (12)) -/

section MarginalLinearity

/-- **Lemma `lem:lin_marginal`** (`main.tex:485-487`, proof `main.tex:842-849`):
`P(D(A|B) = 1) = P(X(A ∪ B) = 1) - P(X(B) = 1)`. -/
theorem prob_marginalBlock_eq_sub {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (I : Finset V) (t : V) (A B : Finset V) :
    liveProb IC (fun H ↦ marginalBlock H I t A B) =
      liveProb IC (fun H ↦ blocksTarget H I t (A ∪ B)) -
        liveProb IC (fun H ↦ blocksTarget H I t B) := by
  have hdecom : liveProb IC (fun H ↦ blocksTarget H I t (A ∪ B)) =
      liveProb IC (fun H ↦ marginalBlock H I t A B ∨ blocksTarget H I t B) := by
    refine liveProb_congr IC fun H ↦ ?_
    constructor
    · intro hAB
      by_cases hB : blocksTarget H I t B
      · exact Or.inr hB
      · exact Or.inl ⟨hAB, hB⟩
    · rintro (⟨hAB, _⟩ | hB)
      · exact hAB
      · exact blocksTarget_mono Finset.subset_union_right hB
  rw [hdecom, liveProb_or_of_disjoint]
  · ring
  · intro H ⟨⟨_, hnotB⟩, hB⟩
    exact hnotB hB

/-- Singleton specialization of **Lemma `lem:lin_marginal`** (`main.tex:486`):
`P(D({v}|S) = 1) = P(X(insert v S) = 1) - P(X(S) = 1)`. -/
theorem prob_marginalBlock_singleton_eq_sub {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (I : Finset V) (t v : V) (S : Finset V) :
    liveProb IC (fun H ↦ marginalBlock H I t {v} S) =
      liveProb IC (fun H ↦ blocksTarget H I t (insert v S)) -
        liveProb IC (fun H ↦ blocksTarget H I t S) := by
  simpa [Finset.singleton_union] using prob_marginalBlock_eq_sub IC I t {v} S

/-- Expected utility marginal identity (`main.tex:524-528`):
`∑_t a_t · P(D(A|B) = 1) = π(A ∪ B) - π(B)`. -/
theorem expected_utility_marginalBlock_eq {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ) (I A B : Finset V) :
    ∑ t : V, a t * liveProb IC (fun H ↦ marginalBlock H I t A B) =
      immunizationObj IC a I (A ∪ B) - immunizationObj IC a I B := by
  rw [immunizationObj_eq_sum_savedProb, immunizationObj_eq_sum_savedProb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [prob_marginalBlock_eq_sub, mul_sub]

/-- **Pointwise submodularity-slack inequality (Eq. (12), `main.tex:508`)**:
for every live-edge graph `H`, target `t`, and sets `S*, S_i`,
`D(S*|S_i) ≤ 1_{|S'| ≥ 2} + ∑_{v ∈ S*} D({v}|S_i)`. -/
theorem marginalBlock_le_slack_add_sum {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) (t : V) (S_star S_i : Finset V) :
    by classical
       exact (if marginalBlock H I t S_star S_i then (1 : ℝ) else 0) ≤
         (if 2 ≤ minCriticalSize H I t S_star S_i then 1 else 0) +
           ∑ v ∈ S_star, (if marginalBlock H I t {v} S_i then 1 else 0) := by
  classical
  by_cases hm : marginalBlock H I t S_star S_i
  · simp only [hm, ↓reduceIte]
    have hge1 : 1 ≤ minCriticalSize H I t S_star S_i := one_le_minCriticalSize_iff.mpr hm
    by_cases hge2 : 2 ≤ minCriticalSize H I t S_star S_i
    · simp only [hge2, ↓reduceIte]
      have hsum_nn : 0 ≤ ∑ v ∈ S_star, (if marginalBlock H I t {v} S_i then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun v _ ↦ by split_ifs <;> linarith
      linarith
    · simp only [hge2, ↓reduceIte, zero_add]
      have heq1 : minCriticalSize H I t S_star S_i = 1 := by omega
      rcases exists_isCriticalSubset_of_marginalBlock hm with ⟨S', hc, hcard⟩
      rw [heq1] at hcard
      rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
      have hv_mem : v ∈ S_star := hc.subset (Finset.mem_singleton_self v)
      have hv_marg : marginalBlock H I t {v} S_i := by
        refine ⟨?_, hc.not_blocked⟩
        rw [Finset.union_comm]
        exact hc.blocked
      calc (1 : ℝ) = (if marginalBlock H I t {v} S_i then 1 else 0) := by simp [hv_marg]
        _ ≤ ∑ u ∈ S_star, (if marginalBlock H I t {u} S_i then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun u ↦ if marginalBlock H I t {u} S_i then (1 : ℝ) else 0)
              (fun u _ ↦ by split_ifs <;> linarith) hv_mem
  · simp only [hm, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ if 2 ≤ minCriticalSize H I t S_star S_i then 1 else 0 := by
      split_ifs <;> linarith
    have h2 : 0 ≤ ∑ v ∈ S_star, (if marginalBlock H I t {v} S_i then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun v _ ↦ by split_ifs <;> linarith
    linarith

end MarginalLinearity

end Papers.arxiv_2410_19205
