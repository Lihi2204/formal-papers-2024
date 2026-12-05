module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Grzesik, Vojtěch Rödl, and Jan Volec, "Subgraphs with a positive minimum semidegree in
digraphs with large outdegree", arXiv:2408.06015v2, https://arxiv.org/abs/2408.06015v2 (DOI:
10.5802/igt.14). Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.06015/README.md. -/

public import PaperLib.Combinatorics.Digraph.Subgraph
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Greedy Semidegree Theorem for Loopless Digraphs

Formalization of the spanning `d`-out-regular reduction, greedy vertex-removal and double-counting
semidegree lower bound, qualitative positive-outdegree and `√(2n)` threshold corollaries, and
linear-outdegree `α^2 / 2` specialization from Andrzej Grzesik, Vojtěch Rödl, and Jan Volec,
*Subgraphs with a positive minimum semidegree in digraphs with large outdegree*
(`ordeg.tex`, `arXiv:2408.06015`):

1. **Spanning `d`-out-regular reduction**: `exists_le_isLoopless_outDegree_eq` passes from
   a finite loopless digraph `D` with `d ≤ D.minOutDegree` to a loopless spanning subdigraph `G ≤ D`
   in which every vertex has outdegree exactly `d`.
2. **Greedy vertex-removal procedure**: `exists_subgraph_minSemidegree_ge_div`
   constructs the reversed-removal vertex ordering `v_1 < ... < v_n` by repeatedly deleting a
   vertex attaining the current induced minimum semidegree (breaking ties in favor of smallest
   indegree), splits into the two regimes `|V^+| ≥ d` and `|V^+| < d`, and applies double counting
   to extract a nonempty subdigraph `H : D.Subgraph` with
   `d * (d + 1) / (2 * |V|) ≤ H.minSemidegree`.
3. **Real-threshold, `√(2n)`, qualitative, and dense-regime corollaries**:
   `exists_subgraph_minSemidegree_ge_div_of_real`,
   `exists_subgraph_one_le_minSemidegree_of_minOutDegree_pos`,
   `exists_subgraph_two_le_minSemidegree_of_sqrt_two_mul_card_le`, and
   `exists_subgraph_minSemidegree_ge_half_sq_of_real_le`.
4. **Non-vacuity witnesses**: explicit verification of joint hypotheses and bounds on
   `Digraph.cycTournamentFinThree` (`Fin 3`) and on a non-regular, non-symmetric loopless digraph
   on `Fin 4` whose ambient minimum semidegree is `0`.

## Main declarations

- `exists_le_isLoopless_outDegree_eq`
- `exists_subgraph_minSemidegree_ge_div`
- `exists_subgraph_minSemidegree_ge_div_of_real`
- `exists_subgraph_one_le_minSemidegree_of_minOutDegree_pos`
- `exists_subgraph_two_le_minSemidegree_of_sqrt_two_mul_card_le`
- `exists_subgraph_minSemidegree_ge_half_sq_of_real_le`
- `greedySemidegree_witness`

## Source correspondence

- `ordeg.tex`:
  - Section 1.2 (`lines 110, 123`):
    `exists_subgraph_one_le_minSemidegree_of_minOutDegree_pos`,
    `exists_subgraph_two_le_minSemidegree_of_sqrt_two_mul_card_le`.
  - Theorem 1 (`\label{thm:main}`) and Section 2 (`lines 124–226`):
    `exists_le_isLoopless_outDegree_eq`, `exists_subgraph_minSemidegree_ge_div`,
    and `exists_subgraph_minSemidegree_ge_div_of_real`.
  - Section 4 (`line 289`): `exists_subgraph_minSemidegree_ge_half_sq_of_real_le`.

-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2408_06015

open Digraph

section OutRegularReduction

/-- Every finite loopless digraph `D` with `d ≤ D.minOutDegree` contains a loopless spanning
subdigraph `G ≤ D` in which every vertex has outdegree `d`. -/
theorem exists_le_isLoopless_outDegree_eq {V : Type*} [Fintype V]
    (D : Digraph V) (hD : D.IsLoopless) {d : ℕ} (hd : d ≤ D.minOutDegree) :
    ∃ G : Digraph V, G ≤ D ∧ G.IsLoopless ∧ ∀ v : V, G.outDegree v = d := by
  classical
  have hS : ∀ v : V, ∃ S : Finset V, S ⊆ Finset.univ.filter (D.Adj v) ∧ #S = d := by
    intro v
    have hcard : d ≤ #(Finset.univ.filter (D.Adj v)) := by
      rw [← D.outDegree_eq_card_filter v]
      exact hd.trans (D.minOutDegree_le v)
    exact Finset.exists_subset_card_eq hcard
  choose S hS_sub hS_card using hS
  let G : Digraph V := ⟨fun v w ↦ w ∈ S v⟩
  have hGD : G ≤ D := fun v w hvw ↦ (mem_filter.mp (hS_sub v hvw)).2
  refine ⟨G, hGD, hD.anti hGD, fun v ↦ ?_⟩
  rw [G.outDegree_eq_card_filter v]
  have hfilt : Finset.univ.filter (G.Adj v) = S v := by
    ext w; simp [G]
  rw [hfilt, hS_card v]

end OutRegularReduction

section GreedyProcedure

private noncomputable def pickMinSemiVertex {V : Type*} (G : Digraph V) (S : Finset V)
    (hne : S.Nonempty) : V := by
  classical
  let H : G.Subgraph := G.induceSubgraph (S : Set V)
  have hneH : H.verts.Nonempty := by simpa [H] using hne
  exact if (H.minInDegree ≤ H.minOutDegree) then
    Classical.choose (Nat.sInf_mem (hneH.image H.inDegree))
  else
    Classical.choose (Nat.sInf_mem (hneH.image H.outDegree))

private lemma pickMinSemiVertex_mem_and_deg {V : Type*} (G : Digraph V) (S : Finset V)
    (hne : S.Nonempty) :
    let v := pickMinSemiVertex G S hne
    let H := G.induceSubgraph (S : Set V)
    v ∈ S ∧ (H.inDegree v = H.minSemidegree ∨ H.outDegree v = H.minSemidegree) := by
  classical
  let H : G.Subgraph := G.induceSubgraph (S : Set V)
  have hneH : H.verts.Nonempty := by simpa [H] using hne
  dsimp only [pickMinSemiVertex]
  split_ifs with hle
  · have hspec := Classical.choose_spec (Nat.sInf_mem (hneH.image H.inDegree))
    rcases hspec with ⟨hv_mem, hvin⟩
    have hvS : Classical.choose (Nat.sInf_mem (hneH.image H.inDegree)) ∈ S := by
      simpa [H] using hv_mem
    refine ⟨hvS, Or.inl ?_⟩
    rw [H.minSemidegree_def, min_eq_right hle, H.minInDegree_def]
    exact hvin
  · have hspec := Classical.choose_spec (Nat.sInf_mem (hneH.image H.outDegree))
    rcases hspec with ⟨hv_mem, hvout⟩
    have hvS : Classical.choose (Nat.sInf_mem (hneH.image H.outDegree)) ∈ S := by
      simpa [H] using hv_mem
    refine ⟨hvS, Or.inr ?_⟩
    have hlt : H.minOutDegree ≤ H.minInDegree := le_of_not_ge hle
    rw [H.minSemidegree_def, min_eq_left hlt, H.minOutDegree_def]
    exact hvout

private lemma pickMinSemiVertex_mem {V : Type*} (G : Digraph V) (S : Finset V)
    (hne : S.Nonempty) : pickMinSemiVertex G S hne ∈ S :=
  (pickMinSemiVertex_mem_and_deg G S hne).1

private noncomputable def greedyList {V : Type*} [DecidableEq V] (G : Digraph V)
    (S : Finset V) : List V :=
  if h : S.Nonempty then
    let v := pickMinSemiVertex G S h
    greedyList G (S.erase v) ++ [v]
  else []
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (pickMinSemiVertex_mem G S h)

private lemma greedyList_spec {V : Type*} [DecidableEq V] (G : Digraph V) (S : Finset V) :
    (greedyList G S).Nodup ∧
    (∀ u : V, u ∈ greedyList G S ↔ u ∈ S) ∧
    (∀ (k : ℕ) (hk : k < (greedyList G S).length),
      let pref : Finset V := ((greedyList G S).take (k + 1)).toFinset
      let H := G.induceSubgraph (pref : Set V)
      let v := (greedyList G S)[k]'hk
      H.inDegree v = H.minSemidegree ∨ H.outDegree v = H.minSemidegree) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    unfold greedyList
    split_ifs with hne
    · set v := pickMinSemiVertex G S hne
      have hv_spec := pickMinSemiVertex_mem_and_deg G S hne
      have hvS : v ∈ S := hv_spec.1
      have hlt : (S.erase v).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
      obtain ⟨ih_nodup, ih_mem, ih_deg⟩ := ih (S.erase v).card hlt (S.erase v) rfl
      have hv_not : v ∉ greedyList G (S.erase v) := by
        rw [ih_mem]; exact Finset.notMem_erase v S
      have hnodup : (greedyList G (S.erase v) ++ [v]).Nodup :=
        List.nodup_append.mpr ⟨ih_nodup, List.nodup_singleton v,
          fun a ha b hb ↦ by
            rw [List.mem_singleton] at hb; subst hb
            exact fun heq ↦ hv_not (heq ▸ ha)⟩
      have hmem : ∀ u : V, u ∈ greedyList G (S.erase v) ++ [v] ↔ u ∈ S := by
        intro u
        rw [List.mem_append, List.mem_singleton, ih_mem, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2 ▸ hvS),
          fun hu ↦ if huv : u = v then Or.inr huv else Or.inl ⟨huv, hu⟩⟩
      refine ⟨hnodup, hmem, fun k hk ↦ ?_⟩
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hk_eq
      · have htake : (greedyList G (S.erase v) ++ [v]).take (k + 1) =
            (greedyList G (S.erase v)).take (k + 1) :=
          List.take_append_of_le_length hk_lt
        have hget : (greedyList G (S.erase v) ++ [v])[k]'(by
            rw [List.length_append, List.length_singleton]; omega) =
            (greedyList G (S.erase v))[k]'hk_lt :=
          List.getElem_append_left hk_lt
        dsimp only
        rw [htake, hget]
        exact ih_deg k hk_lt
      · subst hk_eq
        have htake : (greedyList G (S.erase v) ++ [v]).take
            ((greedyList G (S.erase v)).length + 1) = greedyList G (S.erase v) ++ [v] :=
          List.take_of_length_le (by simp)
        have hget : (greedyList G (S.erase v) ++ [v])[(greedyList G (S.erase v)).length]'(by
            rw [List.length_append, List.length_singleton]; omega) = v := by
          simp [List.getElem_append_right le_rfl]
        have hfin : (greedyList G (S.erase v) ++ [v]).toFinset = S := by
          ext u; rw [List.mem_toFinset]; exact hmem u
        dsimp only
        rw [htake, hget, hfin]
        exact hv_spec.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨List.nodup_nil, fun u ↦ by simp, fun k hk ↦ by simp at hk⟩

private lemma exists_greedy_ordering {V : Type*} [Fintype V] (G : Digraph V) :
    ∃ ord : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        let S : Finset V := (Finset.Iic i).map ord.toEmbedding
        let H := G.induceSubgraph (S : Set V)
        H.inDegree (ord i) = H.minSemidegree ∨ H.outDegree (ord i) = H.minSemidegree := by
  classical
  let L := greedyList G (Finset.univ : Finset V)
  obtain ⟨hL_nodup, hL_mem, hL_deg⟩ := greedyList_spec G (Finset.univ : Finset V)
  have hL_toFinset : L.toFinset = Finset.univ := by
    ext u
    rw [List.mem_toFinset]
    exact ⟨fun _ ↦ Finset.mem_univ u, fun hu ↦ (hL_mem u).mpr hu⟩
  have hL_len : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hL_nodup, hL_toFinset, Finset.card_univ]
  have hlt : ∀ j : Fin (Fintype.card V), j.val < L.length := fun j ↦
    Nat.lt_of_lt_of_eq j.isLt hL_len.symm
  let f : Fin (Fintype.card V) → V := fun i ↦ L[i.val]'(hlt i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hL_nodup.getElem_inj_iff.mp hij)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, Fintype.card_fin (Fintype.card V)⟩
  let ord : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  refine ⟨ord, fun i ↦ ?_⟩
  have hord_eq : ∀ j : Fin (Fintype.card V), ord j = L[j.val]'(hlt j) := fun _ ↦ rfl
  have hpref : (Finset.Iic i).map ord.toEmbedding = (L.take (i.val + 1)).toFinset := by
    ext u
    simp only [Finset.mem_map, Finset.mem_Iic, Equiv.coe_toEmbedding, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hord_eq j, List.mem_iff_getElem]
      refine ⟨j.val, ?_, ?_⟩
      · rw [List.length_take, min_eq_left (by rw [hL_len]; exact Nat.succ_le_of_lt i.isLt)]
        exact Nat.lt_succ_of_le hj
      · simp
    · intro hu
      rw [List.mem_iff_getElem] at hu
      obtain ⟨k, hk_len, hku⟩ := hu
      rw [List.length_take, min_eq_left (by rw [hL_len]; exact Nat.succ_le_of_lt i.isLt)] at hk_len
      refine ⟨⟨k, lt_of_lt_of_le hk_len (Nat.succ_le_of_lt i.isLt)⟩,
        Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hk_len), ?_⟩
      simpa [hord_eq] using hku
  rw [hpref, hord_eq i]
  exact hL_deg i.val (hlt i)

private noncomputable def leftOut {V : Type*} {n : ℕ} (G : Digraph V) (ord : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.Adj (ord i) (ord j)

private noncomputable def rightOut {V : Type*} {n : ℕ} (G : Digraph V) (ord : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (ord i) (ord j)

private noncomputable def leftIn {V : Type*} {n : ℕ} (G : Digraph V) (ord : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.Adj (ord j) (ord i)

private lemma mem_leftOut_iff {V : Type*} {n : ℕ} {G : Digraph V} {ord : Fin n ≃ V}
    {i j : Fin n} : j ∈ leftOut G ord i ↔ j < i ∧ G.Adj (ord i) (ord j) := by
  classical simp [leftOut]

private lemma mem_rightOut_iff {V : Type*} {n : ℕ} {G : Digraph V} {ord : Fin n ≃ V}
    {i j : Fin n} : j ∈ rightOut G ord i ↔ i < j ∧ G.Adj (ord i) (ord j) := by
  classical simp [rightOut]

private lemma mem_leftIn_iff {V : Type*} {n : ℕ} {G : Digraph V} {ord : Fin n ≃ V}
    {i j : Fin n} : j ∈ leftIn G ord i ↔ j < i ∧ G.Adj (ord j) (ord i) := by
  classical simp [leftIn]

private lemma card_leftOut_add_card_rightOut {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} (hG : G.IsLoopless) (ord : Fin n ≃ V) (i : Fin n) :
    #(leftOut G ord i) + #(rightOut G ord i) = G.outDegree (ord i) := by
  classical
  have hdisj : Disjoint (leftOut G ord i) (rightOut G ord i) := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    rw [mem_leftOut_iff] at hjL
    rw [mem_rightOut_iff] at hjR
    exact lt_asymm hjL.1 hjR.1
  rw [← Finset.card_union_of_disjoint hdisj, G.outDegree_eq_card_filter (ord i)]
  refine Finset.card_bij (fun j _ ↦ ord j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ ord.injective h) (fun w hw ↦ ?_)
  · simp only [Finset.mem_union, mem_leftOut_iff, mem_rightOut_iff] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj.elim (fun h ↦ h.2) (fun h ↦ h.2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨ord.symm w, ?_, ord.apply_symm_apply w⟩
    simp only [Finset.mem_union, mem_leftOut_iff, mem_rightOut_iff, Equiv.apply_symm_apply]
    rcases lt_trichotomy (ord.symm w) i with hlt | heq | hgt
    · exact Or.inl ⟨hlt, hw⟩
    · exfalso; apply hG (ord i)
      have hw' : w = ord i := ord.symm_apply_eq.mp heq
      exact hw' ▸ hw
    · exact Or.inr ⟨hgt, hw⟩

private lemma induce_outDegree_eq_card_leftOut {V : Type*} {n : ℕ} {G : Digraph V}
    (hG : G.IsLoopless) (ord : Fin n ≃ V) (i : Fin n) :
    (G.induceSubgraph (((Finset.Iic i).map ord.toEmbedding : Finset V) : Set V)).outDegree
      (ord i) = #(leftOut G ord i) := by
  classical
  rw [Subgraph.outDegree_def, ← Set.ncard_coe_finset (leftOut G ord i),
    ← Set.ncard_image_of_injective (leftOut G ord i : Set (Fin n)) ord.injective]
  congr 1; ext w
  rw [Set.mem_image, Subgraph.mem_outNeighborSet_iff, Digraph.induceSubgraph_adj]
  simp only [Finset.mem_coe, mem_leftOut_iff, Finset.mem_map, Finset.mem_Iic,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hadj⟩
    have hne : j ≠ i := fun h ↦ hG (ord i) (h ▸ hadj)
    exact ⟨j, ⟨lt_of_le_of_ne hj hne, hadj⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hadj⟩, rfl⟩
    exact ⟨⟨i, le_rfl, rfl⟩, ⟨j, hj.le, rfl⟩, hadj⟩

private lemma induce_inDegree_eq_card_leftIn {V : Type*} {n : ℕ} {G : Digraph V}
    (hG : G.IsLoopless) (ord : Fin n ≃ V) (i : Fin n) :
    (G.induceSubgraph (((Finset.Iic i).map ord.toEmbedding : Finset V) : Set V)).inDegree
      (ord i) = #(leftIn G ord i) := by
  classical
  rw [Subgraph.inDegree_def, ← Set.ncard_coe_finset (leftIn G ord i),
    ← Set.ncard_image_of_injective (leftIn G ord i : Set (Fin n)) ord.injective]
  congr 1; ext u
  rw [Set.mem_image, Subgraph.mem_inNeighborSet_iff, Digraph.induceSubgraph_adj]
  simp only [Finset.mem_coe, mem_leftIn_iff, Finset.mem_map, Finset.mem_Iic,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, _, hadj⟩
    have hne : j ≠ i := fun h ↦ hG (ord i) (h ▸ hadj)
    exact ⟨j, ⟨lt_of_le_of_ne hj hne, hadj⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hadj⟩, rfl⟩
    exact ⟨⟨j, hj.le, rfl⟩, ⟨i, le_rfl, rfl⟩, hadj⟩

private lemma sum_card_rightOut_inter_eq_sum_card_leftIn_inter {V : Type*} {n : ℕ}
    (G : Digraph V) (ord : Fin n ≃ V) (A B : Finset (Fin n)) :
    ∑ x ∈ A, #(rightOut G ord x ∩ B) = ∑ w ∈ B, #(leftIn G ord w ∩ A) := by
  classical
  have hL : ∀ x : Fin n, #(rightOut G ord x ∩ B) =
      ∑ w ∈ B, if x < w ∧ G.Adj (ord x) (ord w) then 1 else 0 := fun x ↦ by
    rw [← Finset.card_filter]
    exact congrArg Finset.card (by ext w; simp [mem_rightOut_iff, and_comm])
  have hR : ∀ w : Fin n, #(leftIn G ord w ∩ A) =
      ∑ x ∈ A, if x < w ∧ G.Adj (ord x) (ord w) then 1 else 0 := fun w ↦ by
    rw [← Finset.card_filter]
    exact congrArg Finset.card (by ext x; simp [mem_leftIn_iff, and_comm])
  simp_rw [hL, hR]
  exact Finset.sum_comm

private lemma two_mul_card_lt_pairs_le {n : ℕ} (Y : Finset (Fin n)) :
    2 * #((Y ×ˢ Y).filter fun p : Fin n × Fin n ↦ p.1 < p.2) ≤ #Y * (#Y - 1) := by
  classical
  let P₁ := (Y ×ˢ Y).filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let P₂ := (Y ×ˢ Y).filter fun p : Fin n × Fin n ↦ p.2 < p.1
  have hswap : #P₁ = #P₂ :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
          Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ by
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨p.swap, ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.swap_swap p⟩)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P₁, Finset.mem_filter] at hp₁
    simp only [P₂, Finset.mem_filter] at hp₂
    exact lt_asymm hp₁.2 hp₂.2
  have hsub : P₁ ∪ P₂ ⊆ Y.offDiag := by
    intro p hp
    simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩
    · exact ⟨h1, h2, hlt.ne⟩
    · exact ⟨h1, h2, hlt.ne'⟩
  calc 2 * #P₁ = #P₁ + #P₂ := by rw [two_mul, hswap]
    _ = #(P₁ ∪ P₂) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #Y.offDiag := Finset.card_le_card hsub
    _ = #Y * #Y - #Y := Finset.offDiag_card Y
    _ = #Y * (#Y - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]

private lemma exists_prefix_filter_card_eq {n : ℕ} (A : Finset (Fin n)) {k : ℕ} (hk : k ≤ #A) :
    ∃ Y ⊆ A, #Y = k ∧ ∀ y ∈ Y, ∀ w ∈ A, w < y → w ∈ Y := by
  have hex : ∀ t : ℕ, t ≤ n →
      ∀ m : ℕ, m ≤ #(A.filter fun w : Fin n ↦ w.val < t) →
        ∃ s ≤ t, #(A.filter fun w : Fin n ↦ w.val < s) = m := by
    intro t ht
    induction t with
    | zero =>
      intro m hm
      have h0 : A.filter (fun w : Fin n ↦ w.val < 0) = ∅ := by
        ext w; simp
      rw [h0, Finset.card_empty] at hm
      exact ⟨0, le_rfl, by simp [Nat.eq_zero_of_le_zero hm]⟩
    | succ t ih =>
      intro m hm
      have hstep : #(A.filter fun w : Fin n ↦ w.val < t + 1) ≤
          #(A.filter fun w : Fin n ↦ w.val < t) + 1 := by
        have hsub : (A.filter fun w : Fin n ↦ w.val < t + 1) ⊆
            (A.filter fun w : Fin n ↦ w.val < t) ∪ {⟨t, ht⟩} := by
          intro w hw
          simp only [Finset.mem_filter] at hw
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw.2) with hlt | heq
          · exact Or.inl ⟨hw.1, hlt⟩
          · exact Or.inr (Fin.ext heq)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by simp))
      rcases le_or_gt m #(A.filter fun w : Fin n ↦ w.val < t) with hm_le | hm_gt
      · obtain ⟨s, hs_le, hsm⟩ := ih (Nat.le_of_succ_le ht) m hm_le
        exact ⟨s, hs_le.trans (Nat.le_succ t), hsm⟩
      · have hm_eq : m = #(A.filter fun w : Fin n ↦ w.val < t + 1) := by omega
        exact ⟨t + 1, le_rfl, hm_eq.symm⟩
  have hfull : A.filter (fun w : Fin n ↦ w.val < n) = A := by
    ext w; simp
  obtain ⟨s, _, hs_card⟩ := hex n le_rfl k (by simpa [hfull] using hk)
  refine ⟨A.filter (fun w : Fin n ↦ w.val < s), Finset.filter_subset _ _, hs_card,
    fun y hy w hw hwy ↦ ?_⟩
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hw, lt_trans hwy hy.2⟩

private lemma exists_suffix_filter_card_eq {n : ℕ} (A : Finset (Fin n)) {k : ℕ} (hk : k ≤ #A) :
    ∃ X ⊆ A, #X = k ∧ ∀ x ∈ X, ∀ w ∈ A, x < w → w ∈ X := by
  let A' := A.image Fin.rev
  have hA'_card : #A' = #A := Finset.card_image_of_injective A Fin.rev_injective
  obtain ⟨Y, hYA', hY_card, hY_down⟩ := exists_prefix_filter_card_eq A' (hA'_card.symm ▸ hk)
  refine ⟨Y.image Fin.rev, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp (hYA' hy)
    rw [← hay, Fin.rev_rev]; exact ha
  · rw [Finset.card_image_of_injective Y Fin.rev_injective, hY_card]
  · intro x hx w hw hxw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hwA' : Fin.rev w ∈ A' := Finset.mem_image_of_mem _ hw
    have hrev_lt : Fin.rev w < y := by
      have h1 : Fin.rev y < w := hxw
      simpa [Fin.rev_lt_iff] using h1
    have hwY : Fin.rev w ∈ Y := hY_down y hy (Fin.rev w) hwA' hrev_lt
    simpa [Fin.rev_rev] using Finset.mem_image_of_mem Fin.rev hwY

private lemma greedy_nat_ineq_caseA {V : Type*} [Fintype V] {n d c : ℕ}
    (G : Digraph V) (hG : G.IsLoopless) (ord : Fin n ≃ V)
    (hd_pos : 1 ≤ d) (hd_le_n : d ≤ n) (hdeg : ∀ v : V, G.outDegree v = d)
    (Vplus Vminus : Finset (Fin n)) (hpart : Vminus = Finset.univ \ Vplus)
    (hplus_le : ∀ i ∈ Vplus, #(leftOut G ord i) ≤ c)
    (hminus_le : ∀ i ∈ Vminus, #(leftIn G ord i) ≤ c)
    (hcase : d ≤ #Vplus) :
    d * (d + 1) ≤ 2 * n * c := by
  classical
  obtain ⟨X, hXV, hXcard, hXup⟩ := exists_suffix_filter_card_eq Vplus hcase
  have hVminus_card : #Vminus ≤ n - d := by
    have hsub : Vminus ⊆ Finset.univ \ X := by
      rw [hpart]
      exact Finset.sdiff_subset_sdiff Subset.rfl hXV
    calc #Vminus ≤ #(Finset.univ \ X) := Finset.card_le_card hsub
      _ = #(Finset.univ : Finset (Fin n)) - #X := Finset.card_sdiff_of_subset (Finset.subset_univ X)
      _ = n - d := by rw [Finset.card_univ, Fintype.card_fin, hXcard]
  have hleft : ∑ x ∈ X, #(leftOut G ord x) ≤ d * c := by
    calc ∑ x ∈ X, #(leftOut G ord x) ≤ ∑ _x ∈ X, c :=
          Finset.sum_le_sum fun x hx ↦ hplus_le x (hXV hx)
      _ = #X * c := by rw [Finset.sum_const, smul_eq_mul]
      _ = d * c := by rw [hXcard]
  have hinside : 2 * ∑ x ∈ X, #(rightOut G ord x ∩ X) ≤ d * (d - 1) := by
    have hsum_le : ∑ x ∈ X, #(rightOut G ord x ∩ X) ≤
        #((X ×ˢ X).filter fun p : Fin n × Fin n ↦ p.1 < p.2) := by
      have hcongr : ∑ x ∈ X, #(rightOut G ord x ∩ X) =
          ∑ x ∈ X, #(X.filter fun w ↦ x < w ∧ G.Adj (ord x) (ord w)) := by
        refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
        ext w; simp [mem_rightOut_iff, and_comm]
      rw [hcongr, ← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, p.2))
        (fun p hp ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩)
        (fun p₁ _ p₂ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
    calc 2 * ∑ x ∈ X, #(rightOut G ord x ∩ X)
        ≤ 2 * #((X ×ˢ X).filter fun p : Fin n × Fin n ↦ p.1 < p.2) :=
          Nat.mul_le_mul_left 2 hsum_le
      _ ≤ #X * (#X - 1) := two_mul_card_lt_pairs_le X
      _ = d * (d - 1) := by rw [hXcard]
  have hbetween : ∑ x ∈ X, #(rightOut G ord x \ X) ≤ (n - d) * c := by
    have hsplit : ∑ x ∈ X, #(rightOut G ord x \ X) =
        ∑ x ∈ X, #(rightOut G ord x ∩ Vminus) := by
      refine Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card ?_
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_inter, mem_rightOut_iff, hpart, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hw, hwX⟩ ↦ ⟨hw, fun hwP ↦ hwX (hXup x hx w hwP hw.1)⟩,
        fun ⟨hw, hwP⟩ ↦ ⟨hw, fun hwX ↦ hwP (hXV hwX)⟩⟩
    rw [hsplit, sum_card_rightOut_inter_eq_sum_card_leftIn_inter]
    calc ∑ w ∈ Vminus, #(leftIn G ord w ∩ X)
        ≤ ∑ w ∈ Vminus, #(leftIn G ord w) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left
      _ ≤ ∑ _w ∈ Vminus, c := Finset.sum_le_sum fun w hw ↦ hminus_le w hw
      _ = #Vminus * c := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n - d) * c := Nat.mul_le_mul_right c hVminus_card
  have hdeg_sum : d * d = ∑ x ∈ X, #(leftOut G ord x) +
      ∑ x ∈ X, #(rightOut G ord x ∩ X) + ∑ x ∈ X, #(rightOut G ord x \ X) := by
    have hX_sum : ∑ x ∈ X, (#(leftOut G ord x) +
        (#(rightOut G ord x ∩ X) + #(rightOut G ord x \ X))) = d * d := by
      calc ∑ x ∈ X, (#(leftOut G ord x) +
            (#(rightOut G ord x ∩ X) + #(rightOut G ord x \ X)))
          = ∑ x ∈ X, (#(leftOut G ord x) + #(rightOut G ord x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_inter_add_card_sdiff]
        _ = ∑ x ∈ X, G.outDegree (ord x) :=
            Finset.sum_congr rfl fun x _ ↦ card_leftOut_add_card_rightOut hG ord x
        _ = ∑ _x ∈ X, d := Finset.sum_congr rfl fun x _ ↦ hdeg (ord x)
        _ = #X * d := by rw [Finset.sum_const, smul_eq_mul]
        _ = d * d := by rw [hXcard]
    rw [← hX_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  have hmain : 2 * (d * d) ≤ d * (d - 1) + 2 * n * c := by
    calc 2 * (d * d)
        = 2 * ∑ x ∈ X, #(leftOut G ord x) + 2 * ∑ x ∈ X, #(rightOut G ord x ∩ X) +
            2 * ∑ x ∈ X, #(rightOut G ord x \ X) := by rw [hdeg_sum]; ring
      _ ≤ 2 * (d * c) + d * (d - 1) + 2 * ((n - d) * c) := by linarith
      _ = d * (d - 1) + 2 * (d + (n - d)) * c := by ring
      _ = d * (d - 1) + 2 * n * c := by rw [Nat.add_sub_cancel' hd_le_n]
  have hdecomp : 2 * (d * d) = d * (d + 1) + d * (d - 1) := by
    rcases d with _ | k
    · omega
    · simp only [Nat.succ_sub_one]; ring
  omega

private lemma greedy_nat_ineq_caseB_inside {V : Type*} {n d : ℕ} (G : Digraph V)
    (ord : Fin n ≃ V) (Vplus Yminus : Finset (Fin n)) (hdisj_YV : Disjoint Yminus Vplus)
    (hYcard : #(Yminus ∪ Vplus) = d)
    (hleft_mem : ∀ y ∈ Yminus, ∀ w : Fin n, w < y → w ∈ Yminus ∪ Vplus) :
    2 * (∑ y ∈ Yminus, #(leftOut G ord y) +
      ∑ y ∈ Yminus ∪ Vplus, #(rightOut G ord y ∩ Vplus)) ≤ d * (d - 1) := by
  classical
  let Y : Finset (Fin n) := Yminus ∪ Vplus
  let P₁ := (Y ×ˢ Y).filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ p.2 ∈ Yminus ∧ G.Adj (ord p.2) (ord p.1)
  let P₂ := (Y ×ˢ Y).filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ p.2 ∈ Vplus ∧ G.Adj (ord p.1) (ord p.2)
  have hP₁ : ∑ y ∈ Yminus, #(leftOut G ord y) = #P₁ := by
    have hterm : ∀ y ∈ Yminus, #(leftOut G ord y) =
        ∑ x ∈ Y, if x < y ∧ y ∈ Yminus ∧ G.Adj (ord y) (ord x) then 1 else 0 := by
      intro y hy
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by
        ext x; simp only [mem_leftOut_iff, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hleft_mem y hy x h.1, h.1, hy, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2.2⟩⟩)
    calc ∑ y ∈ Yminus, #(leftOut G ord y)
        = ∑ y ∈ Yminus, ∑ x ∈ Y,
            if x < y ∧ y ∈ Yminus ∧ G.Adj (ord y) (ord x) then 1 else 0 :=
          Finset.sum_congr rfl hterm
      _ = ∑ y ∈ Y, ∑ x ∈ Y,
            if x < y ∧ y ∈ Yminus ∧ G.Adj (ord y) (ord x) then 1 else 0 := by
          refine Finset.sum_subset (Finset.subset_union_left) fun y _ hy ↦ ?_
          simp [hy]
      _ = ∑ x ∈ Y, ∑ y ∈ Y,
            if x < y ∧ y ∈ Yminus ∧ G.Adj (ord y) (ord x) then 1 else 0 := Finset.sum_comm
      _ = #P₁ := by rw [← Finset.sum_product', ← Finset.card_filter]
  have hP₂ : ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus) = #P₂ := by
    have hterm : ∀ y ∈ Y, #(rightOut G ord y ∩ Vplus) =
        ∑ w ∈ Y, if y < w ∧ w ∈ Vplus ∧ G.Adj (ord y) (ord w) then 1 else 0 := by
      intro y _
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by
        ext w; simp only [Finset.mem_inter, mem_rightOut_iff, Finset.mem_filter]
        exact ⟨fun ⟨⟨hlt, hadj⟩, hwP⟩ ↦ ⟨Finset.mem_union_right _ hwP, hlt, hwP, hadj⟩,
          fun ⟨_, hlt, hwP, hadj⟩ ↦ ⟨⟨hlt, hadj⟩, hwP⟩⟩)
    calc ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus)
        = ∑ y ∈ Y, ∑ w ∈ Y,
            if y < w ∧ w ∈ Vplus ∧ G.Adj (ord y) (ord w) then 1 else 0 :=
          Finset.sum_congr rfl hterm
      _ = #P₂ := by rw [← Finset.sum_product', ← Finset.card_filter]
  have hdisj_P : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P₁, Finset.mem_filter] at hp₁
    simp only [P₂, Finset.mem_filter] at hp₂
    exact Finset.disjoint_left.mp hdisj_YV hp₁.2.2.1 hp₂.2.2.1
  have hsub_P : P₁ ∪ P₂ ⊆ (Y ×ˢ Y).filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    intro p hp
    simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hmem, hlt, _⟩ | ⟨hmem, hlt, _⟩ <;> exact ⟨hmem, hlt⟩
  calc 2 * (∑ y ∈ Yminus, #(leftOut G ord y) + ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus))
      = 2 * (#P₁ + #P₂) := by rw [hP₁, hP₂]
    _ = 2 * #(P₁ ∪ P₂) := by rw [Finset.card_union_of_disjoint hdisj_P]
    _ ≤ 2 * #((Y ×ˢ Y).filter fun p : Fin n × Fin n ↦ p.1 < p.2) :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_P)
    _ ≤ #Y * (#Y - 1) := two_mul_card_lt_pairs_le Y
    _ = d * (d - 1) := by rw [hYcard]

private lemma greedy_nat_ineq_caseB {V : Type*} [Fintype V] {n d c : ℕ}
    (G : Digraph V) (hG : G.IsLoopless) (ord : Fin n ≃ V)
    (hd_pos : 1 ≤ d) (hd_le_n : d ≤ n) (hdeg : ∀ v : V, G.outDegree v = d)
    (Vplus Vminus : Finset (Fin n)) (hpart : Vminus = Finset.univ \ Vplus)
    (hplus_le : ∀ i ∈ Vplus, #(leftOut G ord i) ≤ c)
    (hminus_le : ∀ i ∈ Vminus, #(leftIn G ord i) ≤ c)
    (hcase : #Vplus < d) :
    d * (d + 1) ≤ 2 * n * c := by
  classical
  have hVsum : #Vplus + #Vminus = n := by
    rw [hpart, Finset.card_sdiff_of_subset (Finset.subset_univ Vplus),
      Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_cancel' ((Finset.card_le_univ Vplus).trans_eq (Fintype.card_fin n))
  have hk_le : d - #Vplus ≤ #Vminus := by omega
  obtain ⟨Yminus, hYm_sub, hYm_card, hYm_down⟩ := exists_prefix_filter_card_eq Vminus hk_le
  let Y : Finset (Fin n) := Yminus ∪ Vplus
  have hdisj_YV : Disjoint Yminus Vplus := by
    rw [Finset.disjoint_left]
    intro y hy hyP
    have hyM : y ∈ Vminus := hYm_sub hy
    rw [hpart, Finset.mem_sdiff] at hyM
    exact hyM.2 hyP
  have hYcard : #Y = d := by
    rw [Finset.card_union_of_disjoint hdisj_YV, hYm_card]
    exact Nat.sub_add_cancel hcase.le
  have hleft_mem : ∀ y ∈ Yminus, ∀ w : Fin n, w < y → w ∈ Y := by
    intro y hy w hwy
    by_cases hwP : w ∈ Vplus
    · exact Finset.mem_union_right _ hwP
    · have hwM : w ∈ Vminus := by rw [hpart, Finset.mem_sdiff]; exact ⟨Finset.mem_univ w, hwP⟩
      exact Finset.mem_union_left _ (hYm_down y hy w hwM hwy)
  have hinside : 2 * (∑ y ∈ Yminus, #(leftOut G ord y) +
      ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus)) ≤ d * (d - 1) :=
    greedy_nat_ineq_caseB_inside G ord Vplus Yminus hdisj_YV hYcard hleft_mem
  have hmid : ∑ y ∈ Vplus, #(leftOut G ord y) +
      ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus) ≤ d * c := by
    have h1 : ∑ y ∈ Vplus, #(leftOut G ord y) ≤ #Vplus * c := by
      calc ∑ y ∈ Vplus, #(leftOut G ord y) ≤ ∑ _y ∈ Vplus, c := Finset.sum_le_sum hplus_le
        _ = #Vplus * c := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus) ≤ #Yminus * c := by
      rw [sum_card_rightOut_inter_eq_sum_card_leftIn_inter]
      calc ∑ w ∈ Yminus, #(leftIn G ord w ∩ Y)
          ≤ ∑ w ∈ Yminus, #(leftIn G ord w) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left
        _ ≤ ∑ _w ∈ Yminus, c := Finset.sum_le_sum fun w hw ↦ hminus_le w (hYm_sub hw)
        _ = #Yminus * c := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ y ∈ Vplus, #(leftOut G ord y) + ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus)
        ≤ #Vplus * c + #Yminus * c := Nat.add_le_add h1 h2
      _ = (#Vplus + #Yminus) * c := by rw [add_mul]
      _ = d * c := by rw [hYm_card, Nat.add_sub_cancel' hcase.le]
  have hbetween : ∑ y ∈ Y, #(rightOut G ord y \ Y) ≤ (n - d) * c := by
    have hsplit : ∑ y ∈ Y, #(rightOut G ord y \ Y) =
        ∑ y ∈ Y, #(rightOut G ord y ∩ (Finset.univ \ Y)) := by
      refine Finset.sum_congr rfl fun y _ ↦ congrArg Finset.card ?_
      ext w; simp
    rw [hsplit, sum_card_rightOut_inter_eq_sum_card_leftIn_inter]
    have hsubM : Finset.univ \ Y ⊆ Vminus := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      rw [hpart, Finset.mem_sdiff]
      exact ⟨hw.1, fun hwP ↦ hw.2 (Finset.mem_union_right _ hwP)⟩
    have hcard_compl : #(Finset.univ \ Y) = n - d := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, Fintype.card_fin,
        hYcard]
    calc ∑ w ∈ Finset.univ \ Y, #(leftIn G ord w ∩ Y)
        ≤ ∑ w ∈ Finset.univ \ Y, #(leftIn G ord w) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left
      _ ≤ ∑ _w ∈ Finset.univ \ Y, c := Finset.sum_le_sum fun w hw ↦ hminus_le w (hsubM hw)
      _ = #(Finset.univ \ Y) * c := by rw [Finset.sum_const, smul_eq_mul]
      _ = (n - d) * c := by rw [hcard_compl]
  have hright_split : ∀ y : Fin n, #(rightOut G ord y) =
      #(rightOut G ord y ∩ Vplus) + #(rightOut G ord y ∩ Yminus) + #(rightOut G ord y \ Y) := by
    intro y
    have hdisj_int : Disjoint (rightOut G ord y ∩ Yminus) (rightOut G ord y ∩ Vplus) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_YV
    have hunion : rightOut G ord y ∩ Y =
        (rightOut G ord y ∩ Yminus) ∪ (rightOut G ord y ∩ Vplus) := by
      ext w; simp [Y, and_or_left]
    have hsplit_Y := Finset.card_inter_add_card_sdiff (rightOut G ord y) Y
    rw [hunion, Finset.card_union_of_disjoint hdisj_int] at hsplit_Y
    omega
  have hdeg_sum : d * d = (∑ y ∈ Yminus, #(leftOut G ord y) +
      ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus)) +
      (∑ y ∈ Vplus, #(leftOut G ord y) + ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus)) +
      ∑ y ∈ Y, #(rightOut G ord y \ Y) := by
    have h1 : ∑ y ∈ Y, #(leftOut G ord y) =
        ∑ y ∈ Yminus, #(leftOut G ord y) + ∑ y ∈ Vplus, #(leftOut G ord y) :=
      Finset.sum_union hdisj_YV
    have h2 : ∑ y ∈ Y, #(rightOut G ord y) = ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus) +
        ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus) + ∑ y ∈ Y, #(rightOut G ord y \ Y) := by
      simp_rw [hright_split, Finset.sum_add_distrib]
    have h3 : ∑ y ∈ Y, (#(leftOut G ord y) + #(rightOut G ord y)) = d * d := by
      calc ∑ y ∈ Y, (#(leftOut G ord y) + #(rightOut G ord y))
          = ∑ y ∈ Y, G.outDegree (ord y) :=
            Finset.sum_congr rfl fun y _ ↦ card_leftOut_add_card_rightOut hG ord y
        _ = ∑ _y ∈ Y, d := Finset.sum_congr rfl fun y _ ↦ hdeg (ord y)
        _ = #Y * d := by rw [Finset.sum_const, smul_eq_mul]
        _ = d * d := by rw [hYcard]
    rw [Finset.sum_add_distrib, h1, h2] at h3
    linarith
  have hmain : 2 * (d * d) ≤ d * (d - 1) + 2 * n * c := by
    calc 2 * (d * d)
        = 2 * (∑ y ∈ Yminus, #(leftOut G ord y) + ∑ y ∈ Y, #(rightOut G ord y ∩ Vplus)) +
            2 * (∑ y ∈ Vplus, #(leftOut G ord y) + ∑ y ∈ Y, #(rightOut G ord y ∩ Yminus)) +
            2 * ∑ y ∈ Y, #(rightOut G ord y \ Y) := by rw [hdeg_sum]; ring
      _ ≤ d * (d - 1) + 2 * (d * c) + 2 * ((n - d) * c) := by linarith
      _ = d * (d - 1) + 2 * (d + (n - d)) * c := by ring
      _ = d * (d - 1) + 2 * n * c := by rw [Nat.add_sub_cancel' hd_le_n]
  have hdecomp : 2 * (d * d) = d * (d + 1) + d * (d - 1) := by
    rcases d with _ | k
    · omega
    · simp only [Nat.succ_sub_one]; ring
  omega

private lemma induce_toSubgraph_eq_degrees {V : Type*} {G D : Digraph V} (hGD : G ≤ D)
    (S : Set V) :
    ((toSubgraph hGD).induce S).verts = S ∧
      ((toSubgraph hGD).induce S).minSemidegree = (G.induceSubgraph S).minSemidegree := by
  let H₁ : D.Subgraph := (toSubgraph hGD).induce S
  let H₂ : G.Subgraph := G.induceSubgraph S
  have hverts : H₁.verts = S := by simp [H₁]
  have hout : ∀ v : V, H₁.outDegree v = H₂.outDegree v := fun _ ↦ rfl
  have hin : ∀ v : V, H₁.inDegree v = H₂.inDegree v := fun _ ↦ rfl
  have hminOut : H₁.minOutDegree = H₂.minOutDegree := by
    rw [Subgraph.minOutDegree_def, Subgraph.minOutDegree_def, hverts,
      show H₂.verts = S by simp [H₂], show H₁.outDegree = H₂.outDegree from funext hout]
  have hminIn : H₁.minInDegree = H₂.minInDegree := by
    rw [Subgraph.minInDegree_def, Subgraph.minInDegree_def, hverts,
      show H₂.verts = S by simp [H₂], show H₁.inDegree = H₂.inDegree from funext hin]
  refine ⟨hverts, ?_⟩
  rw [Subgraph.minSemidegree_def, Subgraph.minSemidegree_def, hminOut, hminIn]

end GreedyProcedure

section MainTheorems

/-- Greedy vertex-removal and double-counting bound: every nonempty finite loopless digraph `D`
with minimum outdegree at least `d` contains a nonempty subdigraph `H : D.Subgraph` with
minimum semidegree at least `d * (d + 1) / (2 * |V|)`. -/
theorem exists_subgraph_minSemidegree_ge_div {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hD : D.IsLoopless) {d : ℕ} (hd : d ≤ D.minOutDegree) :
    ∃ H : D.Subgraph, H.verts.Nonempty ∧
      ((d : ℝ) * ((d : ℝ) + 1)) / (2 * (Fintype.card V : ℝ)) ≤ (H.minSemidegree : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨⊤, Set.univ_nonempty, ?_⟩
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg _
  · obtain ⟨G, hGD, hG_loop, hG_deg⟩ := exists_le_isLoopless_outDegree_eq D hD hd
    obtain ⟨ord, hord⟩ := exists_greedy_ordering G
    let n : ℕ := Fintype.card V
    let pref : Fin n → Finset V := fun i ↦ (Finset.Iic i).map ord.toEmbedding
    let Hsub : Fin n → G.Subgraph := fun i ↦ G.induceSubgraph (pref i : Set V)
    let Vminus : Finset (Fin n) :=
      Finset.univ.filter fun i ↦ (Hsub i).inDegree (ord i) = (Hsub i).minSemidegree
    let Vplus : Finset (Fin n) := Finset.univ \ Vminus
    have hpart : Vminus = Finset.univ \ Vplus := by
      ext i; simp [Vplus]
    let f : Fin n → ℕ := fun i ↦ (Hsub i).minSemidegree
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ f
    let c : ℕ := Finset.univ.sup f
    have hc_le : ∀ i : Fin n, (Hsub i).minSemidegree ≤ c := fun i ↦
      Finset.le_sup (f := f) (Finset.mem_univ i)
    have hplus_le : ∀ i ∈ Vplus, #(leftOut G ord i) ≤ c := by
      intro i hi
      have hne : (Hsub i).inDegree (ord i) ≠ (Hsub i).minSemidegree := by
        simpa [Vplus, Vminus] using hi
      have hout_eq : (Hsub i).outDegree (ord i) = (Hsub i).minSemidegree :=
        (hord i).resolve_left hne
      rw [← induce_outDegree_eq_card_leftOut hG_loop ord i]
      exact (hout_eq ▸ hc_le i)
    have hminus_le : ∀ i ∈ Vminus, #(leftIn G ord i) ≤ c := by
      intro i hi
      have hin_eq : (Hsub i).inDegree (ord i) = (Hsub i).minSemidegree :=
        (Finset.mem_filter.mp hi).2
      rw [← induce_inDegree_eq_card_leftIn hG_loop ord i]
      exact (hin_eq ▸ hc_le i)
    have hd_le_n : d ≤ n := by
      have hi_arb : Fin n := ⟨0, Fintype.card_pos⟩
      rw [← hG_deg (ord hi_arb), G.outDegree_eq_card_filter (ord hi_arb)]
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ])
    have hnat : d * (d + 1) ≤ 2 * n * c := by
      rcases le_or_gt d #Vplus with hcaseA | hcaseB
      · exact greedy_nat_ineq_caseA G hG_loop ord hd_pos hd_le_n hG_deg Vplus Vminus hpart
          hplus_le hminus_le hcaseA
      · exact greedy_nat_ineq_caseB G hG_loop ord hd_pos hd_le_n hG_deg Vplus Vminus hpart
          hplus_le hminus_le hcaseB
    let H : D.Subgraph := (toSubgraph hGD).induce (pref i₀ : Set V)
    obtain ⟨hH_verts, hH_semi⟩ := induce_toSubgraph_eq_degrees hGD (pref i₀ : Set V)
    have hH_ne : H.verts.Nonempty := by
      rw [hH_verts]
      exact ⟨ord i₀, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_Iic.mpr le_rfl))⟩
    have hH_eq_c : H.minSemidegree = c := hH_semi.trans hi₀.symm
    refine ⟨H, hH_ne, ?_⟩
    rw [hH_eq_c]
    have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (c : ℝ) * (2 * (Fintype.card V : ℝ)) := by
      have hcast : ((d * (d + 1) : ℕ) : ℝ) ≤ ((2 * n * c : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    exact (div_le_iff₀ (by positivity)).mpr hreal

/-- Real-threshold variant of `exists_subgraph_minSemidegree_ge_div`: for `0 ≤ d : ℝ` with
`d ≤ D.minOutDegree`, there exists a nonempty subdigraph `H : D.Subgraph` with
`d * (d + 1) / (2 * |V|) ≤ H.minSemidegree`. -/
theorem exists_subgraph_minSemidegree_ge_div_of_real {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hD : D.IsLoopless) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ (D.minOutDegree : ℝ)) :
    ∃ H : D.Subgraph, H.verts.Nonempty ∧
      (d * (d + 1)) / (2 * (Fintype.card V : ℝ)) ≤ (H.minSemidegree : ℝ) := by
  have hd_nat : Nat.ceil d ≤ D.minOutDegree := Nat.ceil_le.mpr hd
  obtain ⟨H, hne, hbound⟩ := exists_subgraph_minSemidegree_ge_div D hD hd_nat
  have hle_ceil : d ≤ (Nat.ceil d : ℝ) := Nat.le_ceil d
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hmul : d * (d + 1) ≤ (Nat.ceil d : ℝ) * ((Nat.ceil d : ℝ) + 1) :=
    mul_le_mul hle_ceil (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hdiv : (d * (d + 1)) / (2 * (Fintype.card V : ℝ)) ≤
      ((Nat.ceil d : ℝ) * ((Nat.ceil d : ℝ) + 1)) / (2 * (Fintype.card V : ℝ)) :=
    div_le_div_of_nonneg_right hmul (by positivity)
  exact ⟨H, hne, hdiv.trans hbound⟩

/-- Every nonempty finite digraph `D` with positive minimum outdegree contains a nonempty
subdigraph `H : D.Subgraph` with `1 ≤ H.minSemidegree`. -/
theorem exists_subgraph_one_le_minSemidegree_of_minOutDegree_pos {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) (hd : 0 < D.minOutDegree) :
    ∃ H : D.Subgraph, H.verts.Nonempty ∧ 1 ≤ H.minSemidegree := by
  by_cases hD : D.IsLoopless
  · obtain ⟨H, hne, hbound⟩ := exists_subgraph_minSemidegree_ge_div D hD (Nat.succ_le_of_lt hd)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hpos_real : (0 : ℝ) < (H.minSemidegree : ℝ) := by
      have hdiv_pos : (0 : ℝ) <
          ((1 : ℝ) * ((1 : ℝ) + 1)) / (2 * (Fintype.card V : ℝ)) := by positivity
      exact lt_of_lt_of_le hdiv_pos (by simpa using hbound)
    have hpos_nat : 0 < H.minSemidegree := Nat.cast_pos.mp hpos_real
    exact ⟨H, hne, Nat.succ_le_of_lt hpos_nat⟩
  · rw [isLoopless_iff] at hD
    push Not at hD
    obtain ⟨v, hvv⟩ := hD
    let H : D.Subgraph := D.induceSubgraph ({v} : Set V)
    have hne : H.verts.Nonempty := ⟨v, by simp [H]⟩
    have hdeg_ge : 1 ≤ H.minSemidegree := by
      rw [H.le_minSemidegree_iff hne]
      intro w hw
      have hwv : w = v := by simpa [H] using hw
      subst hwv
      have hout : H.outNeighborSet w = {w} := by
        ext u; simp only [H, Subgraph.mem_outNeighborSet_iff, Digraph.induceSubgraph_adj,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨trivial, h, h ▸ hvv⟩⟩
      have hin : H.inNeighborSet w = {w} := by
        ext u; simp only [H, Subgraph.mem_inNeighborSet_iff, Digraph.induceSubgraph_adj,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial, h ▸ hvv⟩⟩
      rw [H.outDegree_def, H.inDegree_def, hout, hin, Set.ncard_singleton]
      exact ⟨le_rfl, le_rfl⟩
    exact ⟨H, hne, hdeg_ge⟩

/-- If a nonempty finite loopless digraph `D` satisfies
`Real.sqrt (2 * Fintype.card V) ≤ D.minOutDegree`, then `D` contains a nonempty subdigraph
`H : D.Subgraph` with `2 ≤ H.minSemidegree`. -/
theorem exists_subgraph_two_le_minSemidegree_of_sqrt_two_mul_card_le {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) (hD : D.IsLoopless)
    (hdeg : Real.sqrt (2 * (Fintype.card V : ℝ)) ≤ (D.minOutDegree : ℝ)) :
    ∃ H : D.Subgraph, H.verts.Nonempty ∧ 2 ≤ H.minSemidegree := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let d : ℝ := Real.sqrt (2 * (Fintype.card V : ℝ))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = 2 * (Fintype.card V : ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨H, hne, hbound⟩ := exists_subgraph_minSemidegree_ge_div_of_real D hD hd_pos.le hdeg
  have h1_lt : (1 : ℝ) < (H.minSemidegree : ℝ) := by
    have hgt : 2 * (Fintype.card V : ℝ) < d * (d + 1) := by
      have : d * (d + 1) = d ^ 2 + d := by ring
      linarith
    have h1_lt_div : (1 : ℝ) < (d * (d + 1)) / (2 * (Fintype.card V : ℝ)) :=
      (one_lt_div (by positivity)).mpr hgt
    exact h1_lt_div.trans_le hbound
  have h1_lt_nat : 1 < H.minSemidegree := by exact_mod_cast h1_lt
  exact ⟨H, hne, Nat.succ_le_of_lt h1_lt_nat⟩

/-- Linear-outdegree specialization: if a nonempty finite loopless digraph `D` satisfies
`α * Fintype.card V ≤ D.minOutDegree` with `0 < α`, then `D` contains a nonempty subdigraph
`H : D.Subgraph` with `α ^ 2 / 2 ≤ H.minSemidegree / Fintype.card V`. -/
theorem exists_subgraph_minSemidegree_ge_half_sq_of_real_le {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hD : D.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) :
    ∃ H : D.Subgraph, H.verts.Nonempty ∧
      α ^ 2 / 2 ≤ (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  obtain ⟨H, hne, hbound⟩ :=
    exists_subgraph_minSemidegree_ge_div_of_real D hD (mul_nonneg hα.le hn_pos.le) hdeg
  refine ⟨H, hne, (le_div_iff₀ hn_pos).mpr ?_⟩
  have hsq : (α ^ 2 / 2) * (Fintype.card V : ℝ) ≤
      ((α * (Fintype.card V : ℝ)) * (α * (Fintype.card V : ℝ) + 1)) /
        (2 * (Fintype.card V : ℝ)) := by
    have heq : (α ^ 2 / 2) * (Fintype.card V : ℝ) =
        ((α * (Fintype.card V : ℝ)) * (α * (Fintype.card V : ℝ))) /
          (2 * (Fintype.card V : ℝ)) := by
      field_simp
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hα.le hn_pos.le)
  exact hsq.trans hbound

end MainTheorems

section Witnesses

private def finFourWitness : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v)

private instance instDecidableRelFinFourWitnessAdj : DecidableRel finFourWitness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v)))

private lemma finFourWitness_isLoopless : finFourWitness.IsLoopless := by
  intro v hv
  fin_cases v <;> simp [finFourWitness] at hv

private lemma finFourWitness_not_isSymmetric : ¬ finFourWitness.IsSymmetric := by
  intro hsymm
  have h01 : finFourWitness.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
  have h10 : finFourWitness.Adj 1 0 := hsymm h01
  simp [finFourWitness] at h10

private lemma finFourWitness_minOutDegree : finFourWitness.minOutDegree = 2 := by
  have hout1 : finFourWitness.outDegree 1 = 2 := by
    rw [finFourWitness.outDegree_eq_card_filter 1]; decide
  refine le_antisymm ((finFourWitness.minOutDegree_le 1).trans_eq hout1) ?_
  rw [le_minOutDegree_iff]
  intro v
  rw [finFourWitness.outDegree_eq_card_filter v]
  fin_cases v <;> decide

private lemma finFourWitness_minSemidegree : finFourWitness.minSemidegree = 0 := by
  have hin0 : finFourWitness.inDegree 0 = 0 := by
    rw [finFourWitness.inDegree_eq_card_filter 0]; decide
  exact Nat.eq_zero_of_le_zero ((finFourWitness.minSemidegree_le_inDegree 0).trans_eq hin0)

private lemma cycTournamentFinThree_minOutDegree : cycTournamentFinThree.minOutDegree = 1 := by
  have hout : ∀ v : Fin 3, cycTournamentFinThree.outDegree v = 1 := fun v ↦ by
    rw [cycTournamentFinThree.outDegree_eq_card_filter v]
    fin_cases v <;> decide
  exact le_antisymm ((cycTournamentFinThree.minOutDegree_le 0).trans_eq (hout 0))
    (le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)

private lemma cycTournamentFinThree_minSemidegree : cycTournamentFinThree.minSemidegree = 1 := by
  have hin : ∀ v : Fin 3, cycTournamentFinThree.inDegree v = 1 := fun v ↦ by
    rw [cycTournamentFinThree.inDegree_eq_card_filter v]
    fin_cases v <;> decide
  have hminIn : cycTournamentFinThree.minInDegree = 1 :=
    le_antisymm ((cycTournamentFinThree.minInDegree_le 0).trans_eq (hin 0))
      (le_minInDegree_iff.mpr fun v ↦ (hin v).ge)
  rw [minSemidegree_def, cycTournamentFinThree_minOutDegree, hminIn, min_self]

/-- Non-vacuity and non-degeneracy witnesses on `Fin 3` (`cycTournamentFinThree`) and on a
non-regular, non-symmetric loopless digraph `D` on `Fin 4` with `D.minOutDegree = 2` and
`D.minSemidegree = 0`: verifies joint theorem hypotheses, nontrivial `2`-out-regular reduction,
strict necessity of passing to a proper subdigraph `H < ⊤`, and exact numeric bounds. -/
theorem greedySemidegree_witness :
    (cycTournamentFinThree.IsLoopless ∧ ¬ cycTournamentFinThree.IsSymmetric ∧
      cycTournamentFinThree.minOutDegree = 1 ∧
      ∃ H : cycTournamentFinThree.Subgraph, H.verts.Nonempty ∧
        ((1 : ℝ) * ((1 : ℝ) + 1)) / (2 * (Fintype.card (Fin 3) : ℝ)) ≤ (H.minSemidegree : ℝ)) ∧
    (∃ D : Digraph (Fin 4), D.IsLoopless ∧ ¬ D.IsSymmetric ∧
      D.minOutDegree = 2 ∧ D.minSemidegree = 0 ∧
      (⊤ : D.Subgraph).minSemidegree = 0 ∧
      (∃ G : Digraph (Fin 4), G ≤ D ∧ G.IsLoopless ∧ ∀ v : Fin 4, G.outDegree v = 2) ∧
      (∃ H : D.Subgraph, H.verts.Nonempty ∧
        ((2 : ℝ) * ((2 : ℝ) + 1)) / (2 * (Fintype.card (Fin 4) : ℝ)) ≤ (H.minSemidegree : ℝ) ∧
        1 ≤ H.minSemidegree ∧
        (1 / 2 : ℝ) ^ 2 / 2 ≤ (H.minSemidegree : ℝ) / (Fintype.card (Fin 4) : ℝ))) := by
  have hcyc_loop : cycTournamentFinThree.IsLoopless :=
    isTournament_cycTournamentFinThree.isOriented.isLoopless
  have hcyc_nsym : ¬ cycTournamentFinThree.IsSymmetric := fun hsymm ↦ by
    have h01 : cycTournamentFinThree.Adj 0 1 := by decide
    have h10 : cycTournamentFinThree.Adj 1 0 := hsymm h01
    revert h10; decide
  refine ⟨⟨hcyc_loop, hcyc_nsym, cycTournamentFinThree_minOutDegree, ⊤, Set.univ_nonempty, ?_⟩,
    finFourWitness, finFourWitness_isLoopless, finFourWitness_not_isSymmetric,
    finFourWitness_minOutDegree, finFourWitness_minSemidegree, ?_, ?_, ?_⟩
  · rw [Subgraph.top_minSemidegree, cycTournamentFinThree_minSemidegree, Fintype.card_fin]
    norm_num
  · rw [Subgraph.top_minSemidegree, finFourWitness_minSemidegree]
  · exact exists_le_isLoopless_outDegree_eq finFourWitness finFourWitness_isLoopless
      finFourWitness_minOutDegree.ge
  · let H : finFourWitness.Subgraph := finFourWitness.induceSubgraph ({1, 2, 3} : Set (Fin 4))
    have hne : H.verts.Nonempty := ⟨1, by simp [H]⟩
    have hdeg_pair : ∀ v ∈ H.verts, H.outDegree v = 2 ∧ H.inDegree v = 2 := by
      intro v hv
      have hout_eq : H.outDegree v =
          #{w : Fin 4 | v ∈ ({1, 2, 3} : Set (Fin 4)) ∧
            w ∈ ({1, 2, 3} : Set (Fin 4)) ∧ finFourWitness.Adj v w} := by
        rw [H.outDegree_def, ← Set.ncard_coe_finset]
        congr 1; ext w; simp [H]
      have hin_eq : H.inDegree v =
          #{u : Fin 4 | u ∈ ({1, 2, 3} : Set (Fin 4)) ∧
            v ∈ ({1, 2, 3} : Set (Fin 4)) ∧ finFourWitness.Adj u v} := by
        rw [H.inDegree_def, ← Set.ncard_coe_finset]
        congr 1; ext u; simp [H]
      have hmem : v = 1 ∨ v = 2 ∨ v = 3 := by simpa [H] using hv
      rw [hout_eq, hin_eq]
      rcases hmem with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have hmin_eq : H.minSemidegree = 2 := by
      refine le_antisymm ((H.minSemidegree_le_outDegree (by simp [H])).trans_eq
        (hdeg_pair 1 (by simp [H])).1) ?_
      rw [H.le_minSemidegree_iff hne]
      intro w hw
      exact ⟨(hdeg_pair w hw).1.ge, (hdeg_pair w hw).2.ge⟩
    refine ⟨H, hne, ?_, ?_, ?_⟩
    · rw [hmin_eq, Fintype.card_fin]; norm_num
    · omega
    · rw [hmin_eq, Fintype.card_fin]; norm_num

end Witnesses

end Papers.arxiv_2408_06015
