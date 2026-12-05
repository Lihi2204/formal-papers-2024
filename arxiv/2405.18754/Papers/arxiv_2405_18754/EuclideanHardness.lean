module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.EuclideanAPX
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# APX-Hardness of Euclidean Linear Max-Min Diversification (Theorem 4.5)

This module proves the **APX-hardness** half of **Theorem 4.5** (`thm:hardness_euclidean_metrics`)
of Fahrbach et al. (`arXiv:2405.18754`): reducing from `satToDegThreeMIS` (**Lemma 4.3**),
`degThreeToEuclidean` embeds any simple max-degree-3 graph into `{0, 1}^{|E| + 8 |V|} ⊆ ℝ^d` so
that non-adjacent vertices lie at exact Euclidean distance `4` and adjacent vertices lie at
distance `√14 ≤ 15/4`. Setting uniform weights `1`, `λ = k`, and `target = 5 k` transfers the
inapproximability gap `epsEuclideanMDMS = epsDegThreeMIS / 5 > 0`.

## Main definitions

* `Papers.arxiv_2405_18754.GapEuclideanLinearMDMS`: gap promise problem for Euclidean linear MDMS.
* `Papers.arxiv_2405_18754.degThreeToEuclidean`, `Papers.arxiv_2405_18754.satToEuclideanMDMS`,
  `Papers.arxiv_2405_18754.epsEuclideanMDMS`.

## Main results

* `Papers.arxiv_2405_18754.GapEuclideanLinearMDMS_npHard`: **Theorem 4.5** (gap form).
* `Papers.arxiv_2405_18754.P_eq_NP_of_euclideanLinearMDMS_approx`: **Theorem 4.5** (no PTAS
  unless `P = NP`).
* `Papers.arxiv_2405_18754.euclideanLinearMDMS_hardness_nonvacuous`: concrete YES/NO witnesses.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem list_eq_map_finRange {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i ↦ l[i.1]) = l :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

/-! ### APX-hardness: `{0, 1}` 8-padded Euclidean embedding from max-degree-3 MIS -/

/-- Gap promise problem for Euclidean Linear MDMS at ratio `r`. -/
noncomputable def GapEuclideanLinearMDMS (r : ℝ) : PromiseProblem EuclideanLinearMDMSInstance where
  yes := { inst | inst.IsValid ∧ (inst.target : ℝ) ≤ inst.opt }
  no := { inst | inst.IsValid ∧ inst.opt ≤ r * (inst.target : ℝ) ∧
    r * (inst.target : ℝ) < (inst.target : ℝ) }
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦
    lt_irrefl _ ((hyes.2.trans hno.2.1).trans_lt hno.2.2)

theorem mem_yes_GapEuclideanLinearMDMS {r : ℝ} {inst : EuclideanLinearMDMSInstance} :
    inst ∈ (GapEuclideanLinearMDMS r).yes ↔ inst.IsValid ∧ (inst.target : ℝ) ≤ inst.opt :=
  Iff.rfl

theorem mem_no_GapEuclideanLinearMDMS {r : ℝ} {inst : EuclideanLinearMDMSInstance} :
    inst ∈ (GapEuclideanLinearMDMS r).no ↔
      inst.IsValid ∧ inst.opt ≤ r * (inst.target : ℝ) ∧
        r * (inst.target : ℝ) < (inst.target : ℝ) :=
  Iff.rfl

/-- Number of edges in `G.edges` incident to vertex `v`. -/
def incidentEdgeCount (G : BoundedGraph) (v : ℕ) : ℕ :=
  G.edges.countP fun e ↦ e.1 == v || e.2 == v

/-- Coordinate vector of vertex `v` in the 8-padded `{0, 1}` Euclidean embedding of `G`:
`1` on each incident edge coordinate (`deg v ≤ 3` ones) and `1` on `8 - deg v` private padding
coordinates, giving exact squared `ℓ₂`-norm `8`. -/
def embedVertexRow (G : BoundedGraph) (v : ℕ) : List ℕ :=
  let deg := incidentEdgeCount G v
  (G.edges.map fun e ↦ if e.1 == v || e.2 == v then 1 else 0) ++
  ((List.range G.numVertices).flatMap fun w ↦
    (List.range 8).map fun s ↦ if decide (w = v) && decide (s < 8 - deg) then 1 else 0)

/-- Polynomial-time reduction from `DegThreeMISInstance` to `EuclideanLinearMDMSInstance`:
every vertex embeds as an 8-sparse `{0, 1}` vector, uniform weights `1`, `λ = k`, `target = 5 k`. -/
def degThreeToEuclidean (inst : DegThreeMISInstance) : EuclideanLinearMDMSInstance where
  dim := inst.graph.edges.length + 8 * inst.graph.numVertices
  coords := (List.range inst.graph.numVertices).map (embedVertexRow inst.graph)
  weights := List.replicate inst.graph.numVertices 1
  lam := inst.target
  k := inst.target
  target := 5 * inst.target

/-- Universal positive APX-hardness gap `epsDegThreeMIS / 5` for Euclidean linear MDMS. -/
noncomputable def epsEuclideanMDMS : ℝ :=
  epsDegThreeMIS / 5

theorem epsEuclideanMDMS_pos : 0 < epsEuclideanMDMS := by
  unfold epsEuclideanMDMS; linarith [epsDegThreeMIS_pos]

theorem epsEuclideanMDMS_lt_one : epsEuclideanMDMS < 1 := by
  unfold epsEuclideanMDMS; linarith [epsDegThreeMIS_lt_one]

/-- End-to-end polynomial-time reduction from `SAT` to
`GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)`. -/
noncomputable def satToEuclideanMDMS (φ : CNF ℕ) : EuclideanLinearMDMSInstance :=
  degThreeToEuclidean (satToDegThreeMIS φ)

private theorem incidentEdgeCount_eq_degree {G : BoundedGraph} (hwf : G.IsWellFormed)
    (hsimp : G.IsSimpleEdgeList) (v : Fin G.numVertices) :
    incidentEdgeCount G v.1 = G.toSimpleGraph.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold incidentEdgeCount
  have hcount : G.edges.countP (fun e ↦ e.1 == v.1 || e.2 == v.1) =
      ((Finset.univ : Finset (Fin G.edges.length)).filter fun i ↦
        G.edges[i.1].1 = v.1 ∨ G.edges[i.1].2 = v.1).card := by
    have hfin := list_eq_map_finRange G.edges
    conv_lhs => rw [← hfin, List.countP_map, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.edges.length).filter _)]
    congr 1; ext i
    simp [Function.comp_apply, Bool.or_eq_true, beq_iff_eq]
  rw [hcount]
  refine Finset.card_bij
    (fun i hi ↦
      let e := G.edges[i.1]
      if h1 : e.1 = v.1 then ⟨e.2, (hwf e (List.getElem_mem i.2)).2.1⟩
      else ⟨e.1, (hwf e (List.getElem_mem i.2)).1⟩)
    ?_ ?_ ?_
  · intro i hi
    have hor := (Finset.mem_filter.1 hi).2
    have hmem : G.edges[i.1] ∈ G.edges := List.getElem_mem i.2
    obtain ⟨hb1, hb2, hne⟩ := hwf _ hmem
    rw [SimpleGraph.mem_neighborFinset, BoundedGraph.toSimpleGraph_adj_iff]
    dsimp only
    split_ifs with h1
    · refine ⟨fun heq ↦ hne (h1.trans (congrArg Fin.val heq)), Or.inl ?_⟩
      dsimp; rw [← h1]; exact hmem
    · have h2 : G.edges[i.1].2 = v.1 := hor.resolve_left h1
      refine ⟨fun heq ↦ hne ((congrArg Fin.val heq).symm.trans h2.symm), Or.inr ?_⟩
      dsimp; rw [← h2]; exact hmem
  · intro i hi j hj heq
    have hi_or := (Finset.mem_filter.1 hi).2
    have hj_or := (Finset.mem_filter.1 hj).2
    by_contra hne_ij
    have hsimp_ij := hsimp i.1 j.1 i.2 j.2 (fun h ↦ hne_ij (Fin.ext h))
    have hval := congrArg Fin.val heq
    dsimp only at hval
    by_cases h1 : G.edges[i.1].1 = v.1 <;> by_cases h2 : G.edges[j.1].1 = v.1 <;>
      simp only [h1, h2, ↓reduceDIte] at hval
    · exact hsimp_ij.1 (Prod.ext (h1.trans h2.symm) hval)
    · have hj2 : G.edges[j.1].2 = v.1 := hj_or.resolve_left h2
      rcases hsimp_ij.2 with hne1 | hne2
      · exact hne1 (h1.trans hj2.symm)
      · exact hne2 hval
    · have hi2 : G.edges[i.1].2 = v.1 := hi_or.resolve_left h1
      rcases hsimp_ij.2 with hne1 | hne2
      · exact hne1 hval
      · exact hne2 (hi2.trans h2.symm)
    · have hi2 : G.edges[i.1].2 = v.1 := hi_or.resolve_left h1
      have hj2 : G.edges[j.1].2 = v.1 := hj_or.resolve_left h2
      exact hsimp_ij.1 (Prod.ext hval (hi2.trans hj2.symm))
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, BoundedGraph.toSimpleGraph_adj_iff] at hw
    rcases hw.2 with hmem | hmem
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by rw [hget])⟩, ?_⟩
      dsimp only
      have h1 : G.edges[i].1 = v.1 := by rw [hget]
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by dsimp only; rw [hget])
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by rw [hget])⟩, ?_⟩
      dsimp only
      have h1 : G.edges[i].1 ≠ v.1 := fun heq ↦ hw.1 (Fin.ext (by rw [hget] at heq; exact heq.symm))
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by dsimp only; rw [hget])

private theorem length_embedVertexRow (G : BoundedGraph) (v : ℕ) :
    (embedVertexRow G v).length = G.edges.length + 8 * G.numVertices := by
  unfold embedVertexRow
  simp only [List.length_append, List.length_map, List.length_flatMap]
  congr 1
  simp [List.sum_replicate, Nat.mul_comm]

private theorem isValid_degThreeToEuclidean {inst : DegThreeMISInstance}
    (hval : inst.IsValid) (hsimp : inst.graph.IsSimpleEdgeList) :
    (degThreeToEuclidean inst).IsValid := by
  refine ⟨by simp [degThreeToEuclidean], ?_, ?_⟩
  · intro row hrow
    simp only [degThreeToEuclidean, List.mem_map, List.mem_range] at hrow
    obtain ⟨v, -, rfl⟩ := hrow
    exact length_embedVertexRow inst.graph v
  · intro u hu v hv huv heq
    have hu' : u < inst.graph.numVertices := by
      simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length] using hu
    have hv' : v < inst.graph.numVertices := by
      simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length] using hv
    have hdeg_u : incidentEdgeCount inst.graph u ≤ 3 := by
      rw [incidentEdgeCount_eq_degree hval.1 hsimp ⟨u, hu'⟩]; exact hval.2 ⟨u, hu'⟩
    have hrow_u : (degThreeToEuclidean inst).coords.getD u [] = embedVertexRow inst.graph u := by
      simp [degThreeToEuclidean, List.getD_eq_getElem?_getD, hu']
    have hrow_v : (degThreeToEuclidean inst).coords.getD v [] = embedVertexRow inst.graph v := by
      simp [degThreeToEuclidean, List.getD_eq_getElem?_getD, hv']
    rw [hrow_u, hrow_v] at heq
    -- Compare coordinate `G.edges.length + 8 * u` (slot 0 of vertex `u`'s padding block).
    let idx := inst.graph.edges.length + 8 * u
    have hget := congrArg (fun l : List ℕ ↦ l.getD idx 0) heq
    have hpad_get : ∀ (x : ℕ),
        (embedVertexRow inst.graph x).getD idx 0 =
          if decide (u = x) && decide (0 < 8 - incidentEdgeCount inst.graph x) then 1 else 0 := by
      intro x
      unfold embedVertexRow
      have hlen_l : (inst.graph.edges.map fun e ↦ if e.1 == x || e.2 == x then 1 else 0).length =
          inst.graph.edges.length := by simp
      have hpad_len : ∀ n : ℕ,
          ((List.range n).flatMap fun w ↦ (List.range 8).map fun s ↦
            if decide (w = x) && decide (s < 8 - incidentEdgeCount inst.graph x) then 1
            else 0).length =
          8 * n := by
        intro n
        simp only [List.length_flatMap, List.length_map]
        simp [List.sum_replicate, Nat.mul_comm]
      have hsub :
          idx - (inst.graph.edges.map fun e ↦ if e.1 == x || e.2 == x then 1 else 0).length =
          8 * u := by rw [hlen_l]; dsimp [idx]; omega
      -- Extract element `8 * u` from the `flatMap` over `List.range G.numVertices`.
      have hsplit : List.range inst.graph.numVertices =
          List.range u ++ u :: (List.range (inst.graph.numVertices - u - 1)).map (· + (u + 1)) := by
        have hlen_eq : inst.graph.numVertices = u + (1 + (inst.graph.numVertices - u - 1)) := by
          omega
        conv_lhs => rw [hlen_eq, List.range_add, List.range_add]
        simp [List.map_map, Function.comp_def, Nat.add_comm, Nat.add_left_comm]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen_l]; dsimp [idx]; omega), hsub, hsplit,
        List.flatMap_append, List.flatMap_cons,
        List.getElem?_append_right (by rw [hpad_len]), hpad_len, Nat.sub_self,
        List.getElem?_append_left (by simp)]
      simp
    rw [hpad_get u, hpad_get v] at hget
    have h1 : (decide (u = u) && decide (0 < 8 - incidentEdgeCount inst.graph u)) = true := by
      simp; omega
    have h2 : (decide (u = v) && decide (0 < 8 - incidentEdgeCount inst.graph v)) = false := by
      simp [huv]
    rw [h1, h2] at hget
    simp at hget

private theorem ptSqDistNat_degThreeToEuclidean {inst : DegThreeMISInstance}
    (hval : inst.IsValid) (hsimp : inst.graph.IsSimpleEdgeList)
    {u v : Fin (degThreeToEuclidean inst).size} (huv : u ≠ v) :
    (degThreeToEuclidean inst).ptSqDistNat u.1 v.1 =
      if inst.graph.toSimpleGraph.Adj
          ⟨u.1, by
            simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length]
              using u.2⟩
          ⟨v.1, by
            simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length]
              using v.2⟩
      then 14 else 16 := by
  have hu : u.1 < inst.graph.numVertices := by
    simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length] using u.2
  have hv : v.1 < inst.graph.numVertices := by
    simpa [degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length] using v.2
  have huv_nat : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
  let G := inst.graph
  let du := incidentEdgeCount G u.1
  let dv := incidentEdgeCount G v.1
  have hdu_le : du ≤ 3 := by
    change incidentEdgeCount G u.1 ≤ 3
    rw [incidentEdgeCount_eq_degree hval.1 hsimp ⟨u.1, hu⟩]; exact hval.2 ⟨u.1, hu⟩
  have hdv_le : dv ≤ 3 := by
    change incidentEdgeCount G v.1 ≤ 3
    rw [incidentEdgeCount_eq_degree hval.1 hsimp ⟨v.1, hv⟩]; exact hval.2 ⟨v.1, hv⟩
  have hrow_u : (degThreeToEuclidean inst).coords.getD u.1 [] = embedVertexRow G u.1 := by
    simp [degThreeToEuclidean, G, List.getD_eq_getElem?_getD, hu]
  have hrow_v : (degThreeToEuclidean inst).coords.getD v.1 [] = embedVertexRow G v.1 := by
    simp [degThreeToEuclidean, G, List.getD_eq_getElem?_getD, hv]
  -- Compute squared difference directly on the concatenated `embedVertexRow` lists.
  have hzip_append : ∀ (a1 b1 a2 b2 : List ℕ), a1.length = a2.length →
      (a1 ++ b1).zip (a2 ++ b2) = a1.zip a2 ++ b1.zip b2 := by
    intro a1 b1 a2 b2 hlen
    exact List.zip_append hlen
  rw [EuclideanLinearMDMSInstance.ptSqDistNat_eq_sqDistNat, hrow_u, hrow_v]
  change EuclideanLinearMDMSInstance.sqDistNat (G.edges.length + 8 * G.numVertices)
    (embedVertexRow G u.1) (embedVertexRow G v.1) = _
  rw [EuclideanLinearMDMSInstance.sqDistNat_eq_sum_zip
    (length_embedVertexRow G u.1) (length_embedVertexRow G v.1)]
  unfold embedVertexRow
  rw [hzip_append _ _ _ _ (by simp), List.map_append, List.sum_append]
  -- Part 1: Edge coordinates contribute `du + dv - 2 * shared`.
  let adjProp := G.toSimpleGraph.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  have hshared : (G.edges.countP fun e ↦
      (e.1 == u.1 || e.2 == u.1) && (e.1 == v.1 || e.2 == v.1)) = if adjProp then 1 else 0 := by
    have hcount : (G.edges.countP fun e ↦
        (e.1 == u.1 || e.2 == u.1) && (e.1 == v.1 || e.2 == v.1)) =
        ((Finset.univ : Finset (Fin G.edges.length)).filter fun i ↦
          (G.edges[i.1].1 = u.1 ∨ G.edges[i.1].2 = u.1) ∧
          (G.edges[i.1].1 = v.1 ∨ G.edges[i.1].2 = v.1)).card := by
      have hfin := list_eq_map_finRange G.edges
      conv_lhs => rw [← hfin, List.countP_map, List.countP_eq_length_filter]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.edges.length).filter _)]
      congr 1; ext i
      simp [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    rw [hcount]
    have hiff_uv : ∀ i : Fin G.edges.length,
        ((G.edges[i.1].1 = u.1 ∨ G.edges[i.1].2 = u.1) ∧
         (G.edges[i.1].1 = v.1 ∨ G.edges[i.1].2 = v.1)) ↔
        (G.edges[i.1] = (u.1, v.1) ∨ G.edges[i.1] = (v.1, u.1)) := by
      intro i
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.symm.trans h2) huv_nat
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h2 h1)
        · exact absurd (h1.symm.trans h2) huv_nat
      · rintro (heq | heq) <;> rw [heq] <;> simp
    have hle1 : ((Finset.univ : Finset (Fin G.edges.length)).filter fun i ↦
        (G.edges[i.1].1 = u.1 ∨ G.edges[i.1].2 = u.1) ∧
        (G.edges[i.1].1 = v.1 ∨ G.edges[i.1].2 = v.1)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi j hj ↦ ?_
      by_contra hne_ij
      have hs := hsimp i.1 j.1 i.2 j.2 (fun h ↦ hne_ij (Fin.ext h))
      have hi' := (hiff_uv i).1 (Finset.mem_filter.1 hi).2
      have hj' := (hiff_uv j).1 (Finset.mem_filter.1 hj).2
      rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
      · exact hs.1 (h1.trans h2.symm)
      · rcases hs.2 with h | h <;> rw [h1, h2] at h <;> exact h rfl
      · rcases hs.2 with h | h <;> rw [h1, h2] at h <;> exact h rfl
      · exact hs.1 (h1.trans h2.symm)
    by_cases hadj : adjProp
    · simp only [hadj, ↓reduceIte]
      have hge1 : 1 ≤ ((Finset.univ : Finset (Fin G.edges.length)).filter fun i ↦
          (G.edges[i.1].1 = u.1 ∨ G.edges[i.1].2 = u.1) ∧
          (G.edges[i.1].1 = v.1 ∨ G.edges[i.1].2 = v.1)).card := by
        rw [Finset.one_le_card]
        rcases hadj.2 with hmem | hmem
        · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
          exact ⟨⟨i, hi⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff_uv ⟨i, hi⟩).2 (Or.inl hget)⟩⟩
        · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
          exact ⟨⟨i, hi⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff_uv ⟨i, hi⟩).2 (Or.inr hget)⟩⟩
      omega
    · simp only [hadj, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hboth
      apply hadj
      refine ⟨fun h ↦ huv_nat (by injection h), ?_⟩
      rcases (hiff_uv i).1 hboth with h1 | h1
      · exact Or.inl (h1 ▸ List.getElem_mem i.2)
      · exact Or.inr (h1 ▸ List.getElem_mem i.2)
  have hedge_sum :
      (((G.edges.map fun e ↦ if e.1 == u.1 || e.2 == u.1 then 1 else 0).zip
        (G.edges.map fun e ↦ if e.1 == v.1 || e.2 == v.1 then 1 else 0)).map fun p ↦
          let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
          diff * diff).sum + 2 * (if adjProp then 1 else 0) = du + dv := by
    rw [← hshared]
    have hgen : ∀ l : List (ℕ × ℕ),
        (((l.map fun e ↦ if e.1 == u.1 || e.2 == u.1 then 1 else 0).zip
          (l.map fun e ↦ if e.1 == v.1 || e.2 == v.1 then 1 else 0)).map fun p ↦
            let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
            diff * diff).sum +
        2 * l.countP (fun e ↦ (e.1 == u.1 || e.2 == u.1) && (e.1 == v.1 || e.2 == v.1)) =
        l.countP (fun e ↦ e.1 == u.1 || e.2 == u.1) +
        l.countP (fun e ↦ e.1 == v.1 || e.2 == v.1) := by
      have hbit : ∀ a b : Bool,
          (let x := if a = true then 1 else 0
           let y := if b = true then 1 else 0
           let d := if x ≤ y then y - x else x - y
           d * d) + 2 * (if (a && b) = true then 1 else 0) =
          (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.countP_cons]
        have hb := hbit (e.1 == u.1 || e.2 == u.1) (e.1 == v.1 || e.2 == v.1)
        dsimp only at hb ih ⊢
        omega
    exact hgen G.edges
  -- Part 2: Padding coordinates contribute `(8 - du) + (8 - dv)`.
  have hpad_sum :
      ((((List.range G.numVertices).flatMap fun w ↦
          (List.range 8).map fun s ↦ if decide (w = u.1) && decide (s < 8 - du) then 1 else 0).zip
        ((List.range G.numVertices).flatMap fun w ↦
          (List.range 8).map fun s ↦ if decide (w = v.1) && decide (s < 8 - dv) then 1 else 0)).map
          fun p ↦
            let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
            diff * diff).sum = (8 - du) + (8 - dv) := by
    have hzip_fm : ∀ (l : List ℕ) (f1 f2 : ℕ → List ℕ),
        (∀ x ∈ l, (f1 x).length = (f2 x).length) →
        (l.flatMap f1).zip (l.flatMap f2) = l.flatMap fun x ↦ (f1 x).zip (f2 x) := by
      intro l f1 f2 hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons]
        rw [List.zip_append (hl x List.mem_cons_self),
          ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
    have hsum_fm : ∀ (l : List ℕ) (f : ℕ → List ℕ),
        (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := fun l f ↦ by
      induction l with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hzip_fm _ _ _ (fun _ _ ↦ by simp), List.map_flatMap, hsum_fm]
    have hblk : ∀ w : ℕ,
        ((((List.range 8).map fun s ↦ if decide (w = u.1) && decide (s < 8 - du) then 1 else 0).zip
          ((List.range 8).map fun s ↦ if decide (w = v.1) && decide (s < 8 - dv) then 1 else 0)).map
            fun p ↦
              let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
              diff * diff).sum =
        (if w = u.1 then 8 - du else 0) + (if w = v.1 then 8 - dv else 0) := by
      intro w
      have hcnt8 : ∀ m ≤ 8, ((List.range 8).map fun s ↦ if s < m then 1 else 0).sum = m := by
        intro m hm
        rw [← List.sum_toFinset _ (List.nodup_range (n := 8))]
        have hEq : (List.range 8).toFinset = Finset.range 8 := by ext x; simp
        rw [hEq, Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.range 8).filter (· < m) = Finset.range m := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
      have hzip_map : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ),
          ((l.map g1).zip (l.map g2)).map (fun p ↦
            let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2; diff * diff) =
          l.map fun s ↦
            let diff := if g1 s ≤ g2 s then g2 s - g1 s else g1 s - g2 s; diff * diff := by
        intro l g1 g2
        induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.zip_cons_cons, ih]
      rw [hzip_map]
      by_cases hwu : w = u.1
      · simp only [hwu, huv_nat, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        have heq1 : ((List.range 8).map fun s ↦
            let diff := if (if decide (s < 8 - du) = true then 1 else 0) ≤ 0 then
              0 - (if decide (s < 8 - du) = true then 1 else 0)
            else (if decide (s < 8 - du) = true then 1 else 0) - 0
            diff * diff) = (List.range 8).map fun s ↦ if s < 8 - du then 1 else 0 := by
          refine List.map_congr_left fun s _ ↦ ?_
          by_cases hs : s < 8 - du <;> simp [hs]
        rw [heq1, hcnt8 (8 - du) (by omega)]
      · by_cases hwv : w = v.1
        · simp only [hwv, huv_nat.symm, decide_true, decide_false, Bool.true_and,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
          have heq2 : ((List.range 8).map fun s ↦
              let diff := if 0 ≤ (if decide (s < 8 - dv) = true then 1 else 0) then
                (if decide (s < 8 - dv) = true then 1 else 0) - 0
              else 0 - (if decide (s < 8 - dv) = true then 1 else 0)
              diff * diff) = (List.range 8).map fun s ↦ if s < 8 - dv then 1 else 0 := by
            refine List.map_congr_left fun s _ ↦ ?_
            by_cases hs : s < 8 - dv <;> simp [hs]
          rw [heq2, hcnt8 (8 - dv) (by omega)]
        · simp [hwu, hwv]
    rw [List.map_congr_left fun w _ ↦ hblk w]
    rw [← List.sum_toFinset _ (List.nodup_range (n := G.numVertices))]
    have hEq : (List.range G.numVertices).toFinset = Finset.range G.numVertices := by ext x; simp
    rw [hEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    dsimp only [G]
    simp only [Finset.mem_range, hu, hv, ↓reduceIte]
  rw [hpad_sum]
  change _ = if adjProp then 14 else 16
  by_cases hadj : adjProp
  · simp only [hadj, ↓reduceIte] at hedge_sum ⊢
    omega
  · simp only [hadj, ↓reduceIte] at hedge_sum ⊢
    omega

private theorem computableInPolyTime_degThreeToEuclidean :
    ComputableInPolyTime degThreeToEuclidean encDegThreeMISInstance
      encEuclideanLinearMDMSInstance := by
  unfold degThreeToEuclidean
  have hinst : ComputableInPolyTime (fun x : DegThreeMISInstance ↦ x)
      encDegThreeMISInstance encDegThreeMISInstance := .id'
  have hG := encDegThreeMISInstance_graph_polyTime hinst
  have hT := encDegThreeMISInstance_target_polyTime hinst
  have hN := hG.trans (encBoundedGraph_numVertices_polyTime
    (ComputableInPolyTime.id' (encIn := encBoundedGraph)))
  have hE := hG.trans (encBoundedGraph_edges_polyTime
    (ComputableInPolyTime.id' (encIn := encBoundedGraph)))
  have hdim : ComputableInPolyTime
      (fun x : DegThreeMISInstance ↦ x.graph.edges.length + 8 * x.graph.numVertices)
      encDegThreeMISInstance encUnary :=
    ComputableInPolyTime.unary_add' (hE.trans (ComputableInPolyTime.length_list _))
      (ComputableInPolyTime.unary_mul' (.const 8) hN)
  have hrow : ComputableInPolyTime
      (fun p : BoundedGraph × ℕ ↦ embedVertexRow p.1 p.2)
      (encPair encBoundedGraph encUnary) (encList encNat) := by
    unfold embedVertexRow
    let encGV := encPair encBoundedGraph encUnary
    have hg1 := ComputableInPolyTime.fst encBoundedGraph encUnary
    have hv1 := ComputableInPolyTime.snd encBoundedGraph encUnary
    have hE1 := hg1.trans (encBoundedGraph_edges_polyTime
      (ComputableInPolyTime.id' (encIn := encBoundedGraph)))
    have hN1 := hg1.trans (encBoundedGraph_numVertices_polyTime
      (ComputableInPolyTime.id' (encIn := encBoundedGraph)))
    have hdeg : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ incidentEdgeCount p.1 p.2)
        encGV encUnary := by
      unfold incidentEdgeCount
      refine ComputableInPolyTime.countPWithInput hE1 ?_
      have hp := ComputableInPolyTime.fst encGV (encPair encUnary encUnary)
      have he := ComputableInPolyTime.snd encGV (encPair encUnary encUnary)
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq he.fst' (hp.trans hv1))
        (ComputableInPolyTime.unary_beq he.snd' (hp.trans hv1))
    have hedge_part : ComputableInPolyTime
        (fun p : BoundedGraph × ℕ ↦
          p.1.edges.map fun e ↦ if e.1 == p.2 || e.2 == p.2 then (1 : ℕ) else 0)
        encGV (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hE1 ?_
      have hp := ComputableInPolyTime.fst encGV (encPair encUnary encUnary)
      have he := ComputableInPolyTime.snd encGV (encPair encUnary encUnary)
      have hcond := ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq he.fst' (hp.trans hv1))
        (ComputableInPolyTime.unary_beq he.snd' (hp.trans hv1))
      exact hcond.ite' (.const (encOut := encNat) 1) (.const (encOut := encNat) 0)
    have hpad_part : ComputableInPolyTime
        (fun p : BoundedGraph × ℕ ↦
          (List.range p.1.numVertices).flatMap fun w ↦
            (List.range 8).map fun s ↦
              if decide (w = p.2) && decide (s < 8 - incidentEdgeCount p.1 p.2) then 1 else 0)
        encGV (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput (hN1.trans ComputableInPolyTime.range) ?_
      let encGVW := encPair encGV encUnary
      refine ComputableInPolyTime.mapWithInput
        (.const (encOut := encList encUnary) (List.range 8)) ?_
      have hq := ComputableInPolyTime.fst encGVW encUnary
      have hs := ComputableInPolyTime.snd encGVW encUnary
      have hp := hq.trans (ComputableInPolyTime.fst encGV encUnary)
      have hw := hq.trans (ComputableInPolyTime.snd encGV encUnary)
      have hcond1 : ComputableInPolyTime
          (fun r : ((BoundedGraph × ℕ) × ℕ) × ℕ ↦ decide (r.1.2 = r.1.1.2))
          (encPair encGVW encUnary) encBool :=
        ComputableInPolyTime.decide_eq' hw (hp.trans hv1)
      have hsub8 := ComputableInPolyTime.unary_sub' (.const 8) (hp.trans hdeg)
      have hcond2 := ComputableInPolyTime.unary_lt' hs hsub8
      exact (ComputableInPolyTime.bool_and' hcond1 hcond2).ite'
        (.const (encOut := encNat) 1) (.const (encOut := encNat) 0)
    exact ComputableInPolyTime.listAppend' hedge_part hpad_part
  have hcoords : ComputableInPolyTime
      (fun x : DegThreeMISInstance ↦
        (List.range x.graph.numVertices).map (embedVertexRow x.graph))
      encDegThreeMISInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (hN.trans ComputableInPolyTime.range) ?_
    have hx := ComputableInPolyTime.fst encDegThreeMISInstance encUnary
    have hv := ComputableInPolyTime.snd encDegThreeMISInstance encUnary
    exact ((hx.trans hG).prod hv).trans hrow
  have hweights : ComputableInPolyTime
      (fun x : DegThreeMISInstance ↦ List.replicate x.graph.numVertices 1)
      encDegThreeMISInstance (encList encNat) := by
    have heq : (fun x : DegThreeMISInstance ↦ List.replicate x.graph.numVertices (1 : ℕ)) =
        fun x ↦ (List.range x.graph.numVertices).map fun _ ↦ 1 := by
      funext x
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [heq]
    exact ComputableInPolyTime.mapWithInput (hN.trans ComputableInPolyTime.range)
      (.const (encOut := encNat) 1)
  have hTbin := hT.trans ComputableInPolyTime.unary_to_binary
  have htar := ComputableInPolyTime.binary_mul' (.const (encOut := encNat) 5) hTbin
  exact encEuclideanLinearMDMSInstance_mk_polyTime hdim hcoords hweights hTbin hT htar

theorem computableInPolyTime_satToEuclideanMDMS :
    ComputableInPolyTime satToEuclideanMDMS encCNF encEuclideanLinearMDMSInstance :=
  computableInPolyTime_satToDegThreeMIS.trans computableInPolyTime_degThreeToEuclidean

theorem mem_yes_satToEuclideanMDMS {φ : CNF ℕ} (hφ : φ.Satisfiable) :
    satToEuclideanMDMS φ ∈ (GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)).yes := by
  rw [mem_yes_GapEuclideanLinearMDMS]
  have hyes := mem_yes_GapDegThreeMIS.1 (mem_yes_satToDegThreeMIS hφ)
  have hsimp := isSimpleEdgeList_satToDegThreeMIS φ
  have hval := isValid_degThreeToEuclidean hyes.1 hsimp
  refine ⟨hval, ?_⟩
  let mInst := satToDegThreeMIS φ
  let eInst := degThreeToEuclidean mInst
  have hsz : eInst.size = mInst.graph.numVertices := by
    simp [eInst, degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length]
  obtain ⟨S0, hS0ind, hS0card⟩ := mInst.graph.exists_isIndepSet_card_eq_indepNum
  have hkle : mInst.target ≤ S0.card := hS0card.symm ▸ hyes.2
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hkle
  have hSind : mInst.graph.IsIndepSet S := fun u hu v hv huv hadj ↦
    hS0ind (hSsub hu) (hSsub hv) huv hadj
  let S' : Finset (Fin eInst.size) := S.image fun v ↦ ⟨v.1, hsz.symm ▸ v.2⟩
  have hS'card : S'.card = mInst.target := by
    dsimp only [S']
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by injection h)), hScard]
  have hk2 : 2 ≤ mInst.target := two_le_target_satToDegThreeMIS φ
  have hobj_ge : (eInst.target : ℝ) ≤ eInst.obj S' := by
    rw [eInst.obj_eq_add, eInst.utility_image_eq hval]
    have hutil : ∑ i ∈ S', (eInst.weights.getD i.1 0 : ℝ) = (mInst.target : ℝ) := by
      have heach : ∀ i ∈ S', (eInst.weights.getD i.1 0 : ℝ) = 1 := by
        intro i _
        have hi : i.1 < mInst.graph.numVertices := hsz ▸ i.2
        simp [eInst, degThreeToEuclidean, List.getD_eq_getElem?_getD, hi]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one, hS'card]
    have hdiv : 4 ≤ diversity eInst.groundSet (S'.image eInst.pointReal) := by
      refine le_diversity_of_card_ge_two ?_ fun a ha b hb hab ↦ ?_
      · rw [Finset.card_image_of_injective _ (eInst.pointReal_injective hval), hS'card]
        exact hk2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        have hij : i ≠ j := fun h ↦ hab (congrArg eInst.pointReal h)
        rw [← eInst.sqrt_ptSqDistNat_eq_dist i j, ptSqDistNat_degThreeToEuclidean hyes.1 hsimp hij]
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.1 hj
        have huv : u ≠ v := fun h ↦ hij (by subst h; rfl)
        have hnot : ¬ (satToDegThreeMIS φ).graph.toSimpleGraph.Adj u v := hSind huS hvS huv
        split_ifs with hAdj
        · exact absurd hAdj hnot
        · rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hutil]
    change ((5 * mInst.target : ℕ) : ℝ) ≤
      (mInst.target : ℝ) + (mInst.target : ℝ) * diversity eInst.groundSet (S'.image eInst.pointReal)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) mInst.target]
  exact hobj_ge.trans (eInst.obj_le_opt hval (by change S'.card ≤ mInst.target; omega))

theorem mem_no_satToEuclideanMDMS {φ : CNF ℕ} (hφ : ¬ φ.Satisfiable) :
    satToEuclideanMDMS φ ∈ (GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)).no := by
  rw [mem_no_GapEuclideanLinearMDMS]
  have hno := mem_no_GapDegThreeMIS.1 (mem_no_satToDegThreeMIS hφ)
  have hsimp := isSimpleEdgeList_satToDegThreeMIS φ
  have hval := isValid_degThreeToEuclidean hno.1 hsimp
  let mInst := satToDegThreeMIS φ
  let eInst := degThreeToEuclidean mInst
  have hsz : eInst.size = mInst.graph.numVertices := by
    simp [eInst, degThreeToEuclidean, EuclideanLinearMDMSInstance.size_eq_weights_length]
  have hk_pos : (0 : ℝ) < (mInst.target : ℝ) :=
    Nat.cast_pos.2 (target_pos_satToDegThreeMIS φ)
  refine ⟨hval, ?_, ?_⟩
  · obtain ⟨S', hS'card, hS'opt⟩ := eInst.exists_opt_subset hval
    change eInst.opt ≤ (1 - epsEuclideanMDMS) * (eInst.target : ℝ)
    rw [← hS'opt, eInst.obj_eq_add, eInst.utility_image_eq hval]
    have hutil : ∑ i ∈ S', (eInst.weights.getD i.1 0 : ℝ) = (S'.card : ℝ) := by
      have heach : ∀ i ∈ S', (eInst.weights.getD i.1 0 : ℝ) = 1 := by
        intro i _
        have hi : i.1 < mInst.graph.numVertices := hsz ▸ i.2
        simp [eInst, degThreeToEuclidean, List.getD_eq_getElem?_getD, hi]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hutil]
    have hdiam_le : diameter eInst.groundSet ≤ 4 := by
      by_cases hne : eInst.groundSet.Nonempty
      · refine (diameter_le_iff hne).2 fun a ha b hb ↦ ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        by_cases hij : i = j
        · subst hij; simp
        · rw [← eInst.sqrt_ptSqDistNat_eq_dist i j,
            ptSqDistNat_degThreeToEuclidean hno.1 hsimp hij]
          split_ifs
          · have h14 : Real.sqrt 14 ≤ 4 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact_mod_cast h14
          · rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · simp only [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, diameter_empty]; norm_num
    let S : Finset (Fin mInst.graph.numVertices) := S'.image fun i ↦ ⟨i.1, hsz ▸ i.2⟩
    have hScard_eq : S.card = S'.card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (by injection h)
    change (S'.card : ℝ) + (mInst.target : ℝ) *
        diversity eInst.groundSet (S'.image eInst.pointReal) ≤
      (1 - epsEuclideanMDMS) * ((5 * mInst.target : ℕ) : ℝ)
    push_cast
    by_cases hSind : mInst.graph.IsIndepSet S
    · have hSle : (S'.card : ℝ) ≤ (1 - epsDegThreeMIS) * (mInst.target : ℝ) := by
        rw [← hScard_eq]
        exact (Nat.cast_le.2 (BoundedGraph.card_le_indepNum hSind)).trans hno.2.1
      have hdiv_le : diversity eInst.groundSet (S'.image eInst.pointReal) ≤ 4 :=
        (diversity_le_diameter (Finset.image_subset_image (Finset.subset_univ _))).trans hdiam_le
      unfold epsEuclideanMDMS
      nlinarith
    · have hex : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ mInst.graph.toSimpleGraph.Adj u v := by
        by_contra hall
        apply hSind
        intro u hu v hv huv hadj
        exact hall ⟨u, hu, v, hv, huv, hadj⟩
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hex
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
      have hdiv_le : diversity eInst.groundSet (S'.image eInst.pointReal) ≤ 15 / 4 := by
        calc diversity eInst.groundSet (S'.image eInst.pointReal)
            ≤ dist (eInst.pointReal i) (eInst.pointReal j) :=
              diversity_le_dist (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj)
                (fun h ↦ hij (eInst.pointReal_injective hval h))
          _ = Real.sqrt (eInst.ptSqDistNat i.1 j.1 : ℝ) :=
              (eInst.sqrt_ptSqDistNat_eq_dist i j).symm
          _ = Real.sqrt 14 := by
              rw [ptSqDistNat_degThreeToEuclidean hno.1 hsimp hij]
              split_ifs with hAdj
              · norm_num
              · exact absurd hadj hAdj
          _ ≤ 15 / 4 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hcard_le : (S'.card : ℝ) ≤ (mInst.target : ℝ) := by
        exact_mod_cast (hS'card : S'.card ≤ mInst.target)
      have heps_le : epsDegThreeMIS ≤ 1 / 4 := epsDegThreeMIS_le_quarter
      unfold epsEuclideanMDMS
      nlinarith
  · change (1 - epsEuclideanMDMS) * ((5 * mInst.target : ℕ) : ℝ) < ((5 * mInst.target : ℕ) : ℝ)
    push_cast
    nlinarith [epsEuclideanMDMS_pos]

/-- **Theorem 4.5 (`thm:hardness_euclidean_metrics`, gap NP-hardness)**: Distinguishing
`OPT ≥ target` from `OPT ≤ (1 - epsEuclideanMDMS) · target` for Euclidean linear MDMS is NP-hard.
-/
theorem GapEuclideanLinearMDMS_npHard :
    PromiseProblem.NPHard encEuclideanLinearMDMSInstance
      (GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)) := by
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT ?_
  refine ⟨satToEuclideanMDMS, computableInPolyTime_satToEuclideanMDMS, ?_, ?_⟩
  · intro φ hφ
    exact mem_yes_satToEuclideanMDMS ((mem_SAT).1 hφ)
  · intro φ hφ
    exact mem_no_satToEuclideanMDMS hφ

/-- **Theorem 4.5 (`thm:hardness_euclidean_metrics`, no PTAS)**: For any `ε < epsEuclideanMDMS`,
a polynomial-time `(1 - ε)`-approximation algorithm for Euclidean linear MDMS implies `P = NP`. -/
theorem P_eq_NP_of_euclideanLinearMDMS_approx {ε : ℝ} (hε : ε < epsEuclideanMDMS)
    {alg : EuclideanLinearMDMSInstance → List ℕ}
    (halg_poly : ComputableInPolyTime alg encEuclideanLinearMDMSInstance (encList encUnary))
    (halg_card : ∀ inst : EuclideanLinearMDMSInstance, inst.IsValid →
      (inst.toFinset (alg inst)).card ≤ inst.k)
    (halg_approx : ∀ inst : EuclideanLinearMDMSInstance, inst.IsValid →
      (1 - ε) * inst.opt ≤ inst.obj (inst.toFinset (alg inst)))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨q, hq_pos, hq_lt⟩ : ∃ q : ℕ, 0 < q ∧ (1 : ℝ) / q < epsEuclideanMDMS - ε := by
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.2 hε)
    exact ⟨q + 1, Nat.succ_pos q, by simpa using hq⟩
  let p : ℕ := ⌈(1 - epsEuclideanMDMS) * (q : ℝ)⌉₊
  have hp_ge : (1 - epsEuclideanMDMS) * (q : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_lt : (p : ℝ) < (1 - ε) * (q : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have h0 : 0 ≤ (1 - epsEuclideanMDMS) * (q : ℝ) :=
      mul_nonneg (by linarith [epsEuclideanMDMS_lt_one]) hqR.le
    have hceil : (p : ℝ) < (1 - epsEuclideanMDMS) * (q : ℝ) + 1 := Nat.ceil_lt_add_one h0
    have h1 : (1 : ℝ) < (epsEuclideanMDMS - ε) * (q : ℝ) := by
      rwa [div_lt_iff₀ hqR] at hq_lt
    linarith
  -- Exact integer test equivalent to `p * target < q * (w + lam * √d)`.
  let decider (inst : EuclideanLinearMDMSInstance) : Bool :=
    let S := alg inst
    let w := inst.weightSumNat S
    let d := inst.divSqNat S
    decide (inst.target ≤ 0) ||
    decide (p * inst.target < q * w) ||
    decide ((p * inst.target - q * w) * (p * inst.target - q * w) <
      q * q * inst.lam * inst.lam * d)
  refine GapEuclideanLinearMDMS_npHard.P_eq_NP_of_mem_PromiseP ?_ enc
  rw [mem_PromiseP_iff]
  refine ⟨decider, ?_, ?_, ?_⟩
  · unfold decider
    have hinst : ComputableInPolyTime (fun x : EuclideanLinearMDMSInstance ↦ x)
        encEuclideanLinearMDMSInstance encEuclideanLinearMDMSInstance := .id'
    have hT := encEuclideanLinearMDMSInstance_target_polyTime hinst
    have hL := encEuclideanLinearMDMSInstance_lam_polyTime hinst
    have hw := (hinst.prod halg_poly).trans
      EuclideanLinearMDMSInstance.computableInPolyTime_weightSumNat
    have hd := (hinst.prod halg_poly).trans
      EuclideanLinearMDMSInstance.computableInPolyTime_divSqNat
    have hpT := ComputableInPolyTime.binary_mul' (.const (encOut := encNat) p) hT
    have hqW := ComputableInPolyTime.binary_mul' (.const (encOut := encNat) q) hw
    have hdiff := ComputableInPolyTime.binary_sub' hpT hqW
    have hrhs := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (.const (encOut := encNat) (q * q)) hL) hL) hd
    have hc1 := ComputableInPolyTime.binary_le' hT (.const (encOut := encNat) 0)
    have hc2 := ComputableInPolyTime.binary_lt' hpT hqW
    have hc3 := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' hdiff hdiff) hrhs
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hc1 hc2) hc3
  · intro inst hyes
    rw [mem_yes_GapEuclideanLinearMDMS] at hyes
    obtain ⟨hval, hge⟩ := hyes
    dsimp only [decider]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos inst.target with h0 | hposN
    · exact Or.inl (Or.inl (Nat.le_zero.2 h0))
    · by_cases hltW : p * inst.target < q * inst.weightSumNat (alg inst)
      · exact Or.inl (Or.inr hltW)
      · right
        have hleW : q * inst.weightSumNat (alg inst) ≤ p * inst.target := Nat.le_of_not_lt hltW
        have htR : (0 : ℝ) < (inst.target : ℝ) := Nat.cast_pos.2 hposN
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
        have h1me : 0 ≤ 1 - ε := by linarith [epsEuclideanMDMS_lt_one]
        have hobj_ge : (1 - ε) * (inst.target : ℝ) ≤ inst.obj (inst.toFinset (alg inst)) :=
          (mul_le_mul_of_nonneg_left hge h1me).trans (halg_approx inst hval)
        rw [inst.obj_toFinset_eq hval] at hobj_ge
        have hstrict : (p : ℝ) * (inst.target : ℝ) <
            (q : ℝ) * ((inst.weightSumNat (alg inst) : ℝ) +
              (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) := by
          calc (p : ℝ) * (inst.target : ℝ)
              < ((1 - ε) * (q : ℝ)) * (inst.target : ℝ) := mul_lt_mul_of_pos_right hp_lt htR
            _ = (q : ℝ) * ((1 - ε) * (inst.target : ℝ)) := by ring
            _ ≤ (q : ℝ) * ((inst.weightSumNat (alg inst) : ℝ) +
                  (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) :=
                mul_le_mul_of_nonneg_left hobj_ge hqR.le
        have hsub_lt : ((p * inst.target - q * inst.weightSumNat (alg inst) : ℕ) : ℝ) <
            (q : ℝ) * (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ) := by
          rw [Nat.cast_sub hleW]; push_cast; linarith
        have hsq_lt : (((p * inst.target - q * inst.weightSumNat (alg inst)) *
            (p * inst.target - q * inst.weightSumNat (alg inst)) : ℕ) : ℝ) <
            ((q * q * inst.lam * inst.lam * inst.divSqNat (alg inst) : ℕ) : ℝ) := by
          have h1 : (((p * inst.target - q * inst.weightSumNat (alg inst) : ℕ) : ℝ)) ^ 2 <
              ((q : ℝ) * (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) ^ 2 := by
            have hnn : (0 : ℝ) ≤ ((p * inst.target - q * inst.weightSumNat (alg inst) : ℕ) : ℝ) :=
              Nat.cast_nonneg _
            nlinarith
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
          push_cast
          linarith
        exact_mod_cast hsq_lt
  · intro inst hno
    rw [mem_no_GapEuclideanLinearMDMS] at hno
    obtain ⟨hval, hle, hlt⟩ := hno
    dsimp only [decider]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    have htne : inst.target ≠ 0 := by intro h0; simp [h0] at hlt
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have htR : (0 : ℝ) ≤ (inst.target : ℝ) := Nat.cast_nonneg _
    have hobj_le : inst.obj (inst.toFinset (alg inst)) ≤
        (1 - epsEuclideanMDMS) * (inst.target : ℝ) :=
      (inst.obj_le_opt hval (halg_card inst hval)).trans hle
    rw [inst.obj_toFinset_eq hval] at hobj_le
    have hbound : (q : ℝ) * ((inst.weightSumNat (alg inst) : ℝ) +
        (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) ≤
        (p : ℝ) * (inst.target : ℝ) := by
      calc (q : ℝ) * ((inst.weightSumNat (alg inst) : ℝ) +
            (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ))
          ≤ (q : ℝ) * ((1 - epsEuclideanMDMS) * (inst.target : ℝ)) :=
            mul_le_mul_of_nonneg_left hobj_le hqR.le
        _ = ((1 - epsEuclideanMDMS) * (q : ℝ)) * (inst.target : ℝ) := by ring
        _ ≤ (p : ℝ) * (inst.target : ℝ) := mul_le_mul_of_nonneg_right hp_ge htR
    have hleW_R : (q : ℝ) * (inst.weightSumNat (alg inst) : ℝ) ≤ (p : ℝ) * (inst.target : ℝ) := by
      have hnn : 0 ≤ (q : ℝ) * ((inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) := by
        positivity
      linarith
    have hleW : q * inst.weightSumNat (alg inst) ≤ p * inst.target := by exact_mod_cast hleW_R
    refine ⟨⟨by omega, hleW⟩, ?_⟩
    have hsub_ge : (q : ℝ) * (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ) ≤
        ((p * inst.target - q * inst.weightSumNat (alg inst) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hleW]; push_cast; linarith
    have hsq_le : ((q * q * inst.lam * inst.lam * inst.divSqNat (alg inst) : ℕ) : ℝ) ≤
        (((p * inst.target - q * inst.weightSumNat (alg inst)) *
          (p * inst.target - q * inst.weightSumNat (alg inst)) : ℕ) : ℝ) := by
      have h1 : ((q : ℝ) * (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ)) ^ 2 ≤
          (((p * inst.target - q * inst.weightSumNat (alg inst) : ℕ) : ℝ)) ^ 2 := by
        have hnn : 0 ≤ (q : ℝ) * (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (alg inst) : ℝ) := by
          positivity
        nlinarith
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
      push_cast
      linarith
    exact_mod_cast hsq_le

/-- Joint non-vacuity witness for Euclidean linear MDMS: concrete 3-point instances in `ℝ²`
witnessing both YES and NO cases of `GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)`. -/
theorem euclideanLinearMDMS_hardness_nonvacuous :
    ∃ instYes instNo : EuclideanLinearMDMSInstance,
      instYes.IsValid ∧ instYes.dim = 2 ∧ instYes.size = 3 ∧
        instYes ∈ (GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)).yes ∧
      instNo.IsValid ∧ instNo.dim = 2 ∧ instNo.size = 3 ∧
        instNo ∈ (GapEuclideanLinearMDMS (1 - epsEuclideanMDMS)).no := by
  let yInst : EuclideanLinearMDMSInstance :=
    ⟨2, [[0, 0], [3, 0], [0, 4]], [1, 1, 1], 1, 2, 7⟩
  let nInst : EuclideanLinearMDMSInstance :=
    ⟨2, [[0, 0], [1, 0], [0, 1]], [1, 1, 1], 1, 2, 10⟩
  have hY_val : yInst.IsValid := by
    refine ⟨rfl, ?_, ?_⟩
    · intro r hr; simp only [yInst, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · intro i hi j hj hij
      change i < 3 at hi; change j < 3 at hj
      interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  have hN_val : nInst.IsValid := by
    refine ⟨rfl, ?_, ?_⟩
    · intro r hr; simp only [nInst, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · intro i hi j hj hij
      change i < 3 at hi; change j < 3 at hj
      interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  refine ⟨yInst, nInst, hY_val, rfl, rfl, mem_yes_GapEuclideanLinearMDMS.2 ⟨hY_val, ?_⟩,
    hN_val, rfl, rfl, mem_no_GapEuclideanLinearMDMS.2 ⟨hN_val, ?_, ?_⟩⟩
  · -- Pick points 1 = (3,0) and 2 = (0,4): distance 5, weights 1 + 1 = 2, total = 7.
    have hcard : (yInst.toFinset [1, 2]).card ≤ yInst.k := by
      calc (yInst.toFinset [1, 2]).card
          ≤ ([1, 2] : List ℕ).toFinset.card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun i hi ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
        _ ≤ 2 := List.toFinset_card_le _
    have hge := yInst.obj_le_opt hY_val hcard
    rw [yInst.obj_toFinset_eq hY_val] at hge
    have hw : yInst.weightSumNat [1, 2] = 2 := by decide
    have hd : yInst.divSqNat [1, 2] = 25 := by decide
    rw [hw, hd] at hge
    change (7 : ℝ) ≤ yInst.opt
    have hsq : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlam : (yInst.lam : ℝ) = 1 := by simp [yInst]
    rw [hlam] at hge
    norm_num at hge
    rw [hsq] at hge
    linarith
  · -- In nInst, max squared distance is 2, max weight sum is 2, so OPT ≤ 2 + √2 < 4 ≤ (1 - ε)·10.
    obtain ⟨S, hScard, hSopt⟩ := nInst.exists_opt_subset hN_val
    rw [← hSopt, nInst.obj_eq_add, nInst.utility_image_eq hN_val]
    have hutil : ∑ i ∈ S, (nInst.weights.getD i.1 0 : ℝ) ≤ 2 := by
      have heach : ∀ i ∈ S, (nInst.weights.getD i.1 0 : ℝ) = 1 := fun i _ ↦ by
        fin_cases i <;> norm_num [nInst]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (hScard : S.card ≤ 2)
    have hdiam : nInst.diamSqNat = 2 := by decide
    have hdiv : diversity nInst.groundSet (S.image nInst.pointReal) ≤ 2 := by
      calc diversity nInst.groundSet (S.image nInst.pointReal)
          ≤ diameter nInst.groundSet :=
            diversity_le_diameter (Finset.image_subset_image (Finset.subset_univ _))
        _ = Real.sqrt (nInst.diamSqNat : ℝ) := (nInst.sqrt_diamSqNat_eq_diameter).symm
        _ = Real.sqrt 2 := by rw [hdiam]; norm_num
        _ ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have heps : epsEuclideanMDMS ≤ 1 / 5 := by
      unfold epsEuclideanMDMS; linarith [epsDegThreeMIS_lt_one]
    have hlam : (nInst.lam : ℝ) = 1 := by simp [nInst]
    change ∑ i ∈ S, (nInst.weights.getD i.1 0 : ℝ) +
      (nInst.lam : ℝ) * diversity nInst.groundSet (S.image nInst.pointReal) ≤
      (1 - epsEuclideanMDMS) * (10 : ℝ)
    rw [hlam]
    linarith
  · change (1 - epsEuclideanMDMS) * (10 : ℝ) < (10 : ℝ)
    linarith [epsEuclideanMDMS_pos]

end Papers.arxiv_2405_18754
