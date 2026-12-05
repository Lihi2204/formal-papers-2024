module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.EdgePrep
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Reduction Rules `EED1`–`EED4` and Fixpoint Iteration for `UCED` (`arXiv:2404.10023`, §5.1)
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 5.1: Reduction Rules `EED1`–`EED5` and `≤ 6k` Vertex Kernel for `UCED` -/

/-- Safety of Reduction Rule `EED1`: if `HasUCEDSolutionOfSize G k (d + 1)`, then
`d ≤ G.degree v ≤ d + k` for every vertex `v`. -/
theorem eed1_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEDSolutionOfSize G k (d + 1)) (v : V) :
    d ≤ G.degree v ∧ G.degree v ≤ d + k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  have hb := degree_deleteEdges_bounds G F v
  omega

/-- Safety of Reduction Rule `EED2`: if `HasUCEDSolutionOfSize G k (d + 1)`, then at most `2k`
vertices have degree different from `d`. -/
theorem eed2_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEDSolutionOfSize G k (d + 1)) :
    (Finset.univ.filter fun v : V => G.degree v ≠ d).card ≤ 2 * k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≠ d) ⊆ touchedVertices F := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnt
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
    rw [degree_deleteEdges_eq_of_notMem_touched G F hnt] at hdeg
    exact hv (by omega)
  exact (Finset.card_le_card hsub).trans ((card_touchedVertices_le F).trans (by omega))

/-- Lemma (`\ref{lemEED3}`): Reduction Rule `EED3` is safe. Every degree-`d` vertex `u` in a
yes-instance for target clique size `d + 1` must have its closed neighborhood `N[u]` form a clique
and no incident edge of `u` can be deleted. -/
theorem eed3_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEDSolutionOfSize G k (d + 1)) {u : V}
    (hdu : G.degree u = d) :
    G.IsClique (insert u (G.neighborFinset u) : Set V) := by
  obtain ⟨F, _, _, hU⟩ := h
  classical
  have hcl := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).1
  have hdu' := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 u
  have hnbEq : (G.deleteEdges (F : Set (Sym2 V))).neighborFinset u = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw ⊢
      exact hw.1
    · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      omega
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
  rcases hx with rfl | hxu <;> rcases hy with rfl | hyu
  · exact absurd rfl hxy
  · exact hyu
  · exact hxu.symm
  · have hxu' : (G.deleteEdges (F : Set (Sym2 V))).Adj u x := by
      have : x ∈ (G.deleteEdges (F : Set (Sym2 V))).neighborFinset u := by
        rw [hnbEq, SimpleGraph.mem_neighborFinset]; exact hxu
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
    have hyu' : (G.deleteEdges (F : Set (Sym2 V))).Adj u y := by
      have : y ∈ (G.deleteEdges (F : Set (Sym2 V))).neighborFinset u := by
        rw [hnbEq, SimpleGraph.mem_neighborFinset]; exact hyu
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
    have hxy' : (G.deleteEdges (F : Set (Sym2 V))).Adj x y :=
      isClusterGraph_iff_adj_trans.mp hcl x u y hxy hxu'.symm hyu'
    exact (SimpleGraph.deleteEdges_adj.mp hxy').1

/-- Safety of Reduction Rule `EED4`: if `G.degree u = d` and `N[u]` is a clique, then every
solution `F` for target clique size `d + 1` must delete all cut edges `W` between `N[u]` and
`V \ N[u]`, and deleting `W` reduces the budget by `|W|`. -/
theorem eed4_safe {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} {u : V} (hdu : G.degree u = d)
    (hclU : G.IsClique (insert u (G.neighborFinset u) : Set V)) :
    let C : Finset V := insert u (G.neighborFinset u)
    let W : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e => ∃ a ∈ C, ∃ b ∉ C, e = s(a, b)
    (HasUCEDSolutionOfSize G k (d + 1) ↔
      W.card ≤ k ∧ HasUCEDSolutionOfSize (G.deleteEdges (W : Set (Sym2 V))) (k - W.card) (d + 1))
    := by
  intro C W
  classical
  have hWsub : (W : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simp only [Finset.mem_coe, W, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  constructor
  · rintro ⟨F, hFsub, hFcard, hU⟩
    have hWsubF : W ⊆ F := by
      intro e he
      simp only [W, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨he1, a, haC, b, hbC, rfl⟩ := he
      by_contra hnotF
      have hab' : (G.deleteEdges (F : Set (Sym2 V))).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨he1, hnotF⟩
      have hdu' := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 u
      have hnbEq : (G.deleteEdges (F : Set (Sym2 V))).neighborFinset u = G.neighborFinset u := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw ⊢
          exact hw.1
        · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
          omega
      have ha_eq : a = u ∨ (G.deleteEdges (F : Set (Sym2 V))).Adj u a := by
        simp only [C, Finset.mem_insert] at haC
        rcases haC with rfl | haN
        · exact Or.inl rfl
        · right; rw [← SimpleGraph.mem_neighborFinset, hnbEq]; exact haN
      have hbu' : (G.deleteEdges (F : Set (Sym2 V))).Adj u b := by
        rcases ha_eq with rfl | hua'
        · exact hab'
        · have hub : u ≠ b := fun h => hbC (by rw [← h]; exact Finset.mem_insert_self u _)
          exact isClusterGraph_iff_adj_trans.mp hU.1 u a b hub hua' hab'
      have hbN : b ∈ G.neighborFinset u := by
        rw [← hnbEq, SimpleGraph.mem_neighborFinset]; exact hbu'
      exact hbC (Finset.mem_insert_of_mem hbN)
    refine ⟨(Finset.card_le_card hWsubF).trans hFcard, F \ W, ?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff] at he ⊢
      exact ⟨hFsub he.1, he.2⟩
    · rw [Finset.card_sdiff_of_subset hWsubF]; omega
    · have heq : (G.deleteEdges (W : Set (Sym2 V))).deleteEdges ((F \ W : Finset (Sym2 V)) :
          Set (Sym2 V)) = G.deleteEdges (F : Set (Sym2 V)) := by
        ext x y
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxy, hnW⟩, hnFW⟩
          refine ⟨hxy, fun hF => hnFW ⟨hF, hnW⟩⟩
        · rintro ⟨hxy, hnF⟩
          exact ⟨⟨hxy, fun hW => hnF (hWsubF hW)⟩, fun h => hnF h.1⟩
      rwa [heq]
  · rintro ⟨hWle, F', hF'sub, hF'card, hU⟩
    refine ⟨W ∪ F', ?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_union] at he
      rcases he with hW | hF'
      · exact hWsub hW
      · have h' := hF'sub hF'
        rw [SimpleGraph.edgeSet_deleteEdges] at h'
        exact h'.1
    · exact (Finset.card_union_le W F').trans (by omega)
    · have heq : G.deleteEdges ((W ∪ F' : Finset (Sym2 V)) : Set (Sym2 V)) =
          (G.deleteEdges (W : Set (Sym2 V))).deleteEdges (F' : Set (Sym2 V)) := by
        ext x y
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_union, not_or]
        tauto
      rwa [heq]

/-- Case 1 Lemma (`d ≥ 2k`): if `EED1`–`EED4` are inapplicable and `d ≥ 2k`, then `G` is already a
uniform cluster graph of clique size `d + 1`. -/
theorem uced_case1_uniform {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (hd : 2 * k ≤ d)
    (heed1 : ∀ v : V, d ≤ G.degree v)
    (heed2 : (Finset.univ.filter fun v : V => G.degree v ≠ d).card ≤ 2 * k)
    (heed3 : ∀ u : V, G.degree u = d → G.IsClique (insert u (G.neighborFinset u) : Set V))
    (heed4 : ∀ u : V, G.degree u = d → ∀ v : V, G.Adj u v → G.degree v ≤ d) :
    IsUniformClusterGraphOfSize G (d + 1) := by
  classical
  have hall : ∀ v : V, G.degree v = d := by
    intro v
    by_contra hne
    have hgt : d < G.degree v := lt_of_le_of_ne (heed1 v) (Ne.symm hne)
    have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ.filter fun w : V => G.degree w ≠ d := by
      intro w hw
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | hvw
      · exact hne
      · intro hdw
        have hle := heed4 w hdw v hvw.symm
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  rw [isUniformClusterGraphOfSize_iff_cluster_and_deg]
  refine ⟨?_, fun v => by rw [hall v]⟩
  rw [isClusterGraph_iff_adj_trans]
  intro u v w huw huv hvw
  have hcl := heed3 v (hall v)
  exact hcl (Set.mem_insert_of_mem _ ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm))
    (Set.mem_insert_of_mem _ ((SimpleGraph.mem_neighborFinset G v w).mpr hvw)) huw


/-- One step of `EED1`–`EED4` on a canonical graph state `(G, k', ok)`. -/
@[expose] def ucedStep (d : ℕ) (st : Graph × ℕ × Bool) : Graph × ℕ × Bool :=
  let G := st.1
  let k' := st.2.1
  let ok := st.2.2
  if !ok then (G, k', false)
  else if G.vertices.any fun v => decide (degreeNat G v < d) || decide (d + k' < degreeNat G v) then
    (G, k', false)
  else if decide (2 * k' < nonDegCount G d) then
    (G, k', false)
  else if G.vertices.any fun u =>
      decide (degreeNat G u = d) && !isCliqueList G (u :: neighborsList G u) then
    (G, k', false)
  else
    match G.vertices.find? fun u =>
        decide (degreeNat G u = d) &&
          (neighborsList G u).any fun v => decide (d < degreeNat G v) with
    | none => (G, k', true)
    | some u =>
      let C := u :: neighborsList G u
      let edges' := G.edges.filter fun e =>
        (C.contains e.1 && C.contains e.2) || (!C.contains e.1 && !C.contains e.2)
      let w := G.edges.length - edges'.length
      if decide (k' < w) then (G, k', false)
      else (⟨G.vertices, edges'⟩, k' - w, true)

theorem ucedStep_def (d : ℕ) (st : Graph × ℕ × Bool) :
    ucedStep d st =
      (let G := st.1
       let k' := st.2.1
       let ok := st.2.2
       if !ok then (G, k', false)
       else if G.vertices.any fun v =>
           decide (degreeNat G v < d) || decide (d + k' < degreeNat G v) then
         (G, k', false)
       else if decide (2 * k' < nonDegCount G d) then
         (G, k', false)
       else if G.vertices.any fun u =>
           decide (degreeNat G u = d) && !isCliqueList G (u :: neighborsList G u) then
         (G, k', false)
       else
         match G.vertices.find? fun u =>
             decide (degreeNat G u = d) &&
               (neighborsList G u).any fun v => decide (d < degreeNat G v) with
         | none => (G, k', true)
         | some u =>
           let C := u :: neighborsList G u
           let edges' := G.edges.filter fun e =>
             (C.contains e.1 && C.contains e.2) || (!C.contains e.1 && !C.contains e.2)
           let w := G.edges.length - edges'.length
           if decide (k' < w) then (G, k', false)
           else (⟨G.vertices, edges'⟩, k' - w, true)) := rfl

/-- The raw `≤ 6k` vertex kernelization map for `UCED` (before final `normalizeGraph`). -/
@[expose] def ucedKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph x.1
  let k := x.2
  let n := G₀.vertices.length
  if k == 0 then
    if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
  else if decide (n ≤ 4 * k) then
    (G₀, k)
  else
    match findMajorityVertex G₀ k with
    | none => (graphP3, 0)
    | some v₀ =>
      let d := degreeNat G₀ v₀
      let st := (ucedStep d)^[n + 1] (G₀, k, true)
      let G₁ := st.1
      let k₁ := st.2.1
      let ok := st.2.2
      if !ok then (graphP3, 0)
      else if decide (2 * k₁ ≤ d) then (graphK2, 0)
      else
        let reps := G₁.vertices.filter fun u =>
          decide (degreeNat G₁ u = d) && (neighborsList G₁ u).all fun v => decide (u < v)
        let xcnt := (2 * k₁) / (d + 1) + 1
        let keptReps := reps.take xcnt
        let keptVerts := G₁.vertices.filter fun v =>
          decide (degreeNat G₁ v ≠ d) ||
            keptReps.any fun r => decide (v = r) || G₁.adjBool r v
        (inducedSubgraphList G₁ keptVerts, k₁)

theorem ucedKernelRaw_def (x : Graph × ℕ) :
    ucedKernelRaw x =
      (let G₀ := normalizeGraph x.1
       let k := x.2
       let n := G₀.vertices.length
       if k == 0 then
         if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
       else if decide (n ≤ 4 * k) then
         (G₀, k)
       else
         match findMajorityVertex G₀ k with
         | none => (graphP3, 0)
         | some v₀ =>
           let d := degreeNat G₀ v₀
           let st := (ucedStep d)^[n + 1] (G₀, k, true)
           let G₁ := st.1
           let k₁ := st.2.1
           let ok := st.2.2
           if !ok then (graphP3, 0)
           else if decide (2 * k₁ ≤ d) then (graphK2, 0)
           else
             let reps := G₁.vertices.filter fun u =>
               decide (degreeNat G₁ u = d) &&
                 (neighborsList G₁ u).all fun v => decide (u < v)
             let xcnt := (2 * k₁) / (d + 1) + 1
             let keptReps := reps.take xcnt
             let keptVerts := G₁.vertices.filter fun v =>
               decide (degreeNat G₁ v ≠ d) ||
                 keptReps.any fun r => decide (v = r) || G₁.adjBool r v
             (inducedSubgraphList G₁ keptVerts, k₁)) := rfl

/-- Certified `≤ 6k` vertex kernelization for `UCED` (Theorem `\ref{kernel-UCED}`). -/
@[expose] def ucedKernel (x : Graph × ℕ) : Graph × ℕ :=
  let r := ucedKernelRaw x
  (normalizeGraph r.1, r.2)


theorem ucedStep_preserves {d : ℕ} {G : Graph} {k' : ℕ} {ok : Bool}
    (hG : IsCanonicalGraph G) :
    let st' := ucedStep d (G, k', ok)
    IsCanonicalGraph st'.1 ∧
    st'.1.vertices = G.vertices ∧
    st'.2.1 ≤ k' ∧
    (encPair encGraph (encPair encNat encBool) st').length ≤
      (encPair encGraph (encPair encNat encBool) (G, k', ok)).length ∧
    (ok = true →
      (HasUCEDSolutionOfSize G.induced k' (d + 1) ↔
        st'.2.2 = true ∧ HasUCEDSolutionOfSize st'.1.induced st'.2.1 (d + 1))) := by
  classical
  have henc_le : ∀ (edges' : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (k'' : ℕ) (b : Bool),
      edges' = G.edges.filter p → k'' ≤ k' →
      (encPair encGraph (encPair encNat encBool) (⟨G.vertices, edges'⟩, k'', b)).length ≤
        (encPair encGraph (encPair encNat encBool) (G, k', ok)).length := by
    intro edges' p k'' b hed hkle
    subst hed
    simp only [length_encPair, encGraph_apply]
    have hb_len : (encBool b).length = (encBool ok).length := by cases b <;> cases ok <;> rfl
    have h1 := length_encList_filter_le (encPair encNat encNat) G.edges p
    have h2 : (encNat k'').length ≤ (encNat k').length := by
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hkle
    omega
  have henc_false :
      (encPair encGraph (encPair encNat encBool) (G, k', false)).length ≤
        (encPair encGraph (encPair encNat encBool) (G, k', true)).length := by
    simp only [length_encPair]; rfl
  unfold ucedStep
  by_cases hok : ok = false
  · subst hok
    exact ⟨hG, rfl, le_rfl, le_rfl, fun h => by cases h⟩
  · have hokT : ok = true := Bool.eq_true_of_not_eq_false hok
    subst hokT
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (!true) = true))]
    have hdv := isCanonicalGraph_distinctVertices hG
    by_cases h1 : (G.vertices.any fun v =>
        decide (degreeNat G v < d) || decide (d + k' < degreeNat G v)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      refine ⟨hG, rfl, le_rfl, henc_false, fun _ => ?_⟩
      simp only [Bool.false_eq_true, false_and, iff_false]
      intro hsol
      simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
      obtain ⟨v, hv, hbad⟩ := h1
      have hb := eed1_safe hsol ⟨v, hv⟩
      rw [← degreeNat_eq_degree G ⟨v, hv⟩] at hb
      dsimp only at hb
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : decide (2 * k' < nonDegCount G d) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        refine ⟨hG, rfl, le_rfl, henc_false, fun _ => ?_⟩
        simp only [Bool.false_eq_true, false_and, iff_false]
        intro hsol
        rw [decide_eq_true_eq, nonDegCount_eq_card_filter] at h2
        have hle := eed2_safe hsol
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        by_cases h3 : (G.vertices.any fun u =>
            decide (degreeNat G u = d) && !isCliqueList G (u :: neighborsList G u)) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          refine ⟨hG, rfl, le_rfl, henc_false, fun _ => ?_⟩
          simp only [Bool.false_eq_true, false_and, iff_false]
          intro hsol
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at h3
          obtain ⟨u, hu, hdu, hncl⟩ := h3
          have hcl := eed3_safe hsol (by rw [← degreeNat_eq_degree G ⟨u, hu⟩]; exact hdu)
          have hclList : isCliqueList G (u :: neighborsList G u) = true := by
            rw [isCliqueList_eq_true_iff]
            intro a ha b hb hab
            have ha' : a ∈ G.vertices := by
              rcases List.mem_cons.mp ha with rfl | haN
              · exact hu
              · exact (mem_neighborsList G u a).mp haN |>.1
            have hb' : b ∈ G.vertices := by
              rcases List.mem_cons.mp hb with rfl | hbN
              · exact hu
              · exact (mem_neighborsList G u b).mp hbN |>.1
            have haM : (⟨a, ha'⟩ : {x // x ∈ G.vertices}) ∈
                (insert ⟨u, hu⟩ (G.induced.neighborFinset ⟨u, hu⟩) : Set _) := by
              simp only [Set.mem_insert_iff, Finset.mem_coe,
                SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
              rcases List.mem_cons.mp ha with rfl | haN
              · exact Or.inl rfl
              · exact Or.inr ((mem_neighborsList G u a).mp haN).2
            have hbM : (⟨b, hb'⟩ : {x // x ∈ G.vertices}) ∈
                (insert ⟨u, hu⟩ (G.induced.neighborFinset ⟨u, hu⟩) : Set _) := by
              simp only [Set.mem_insert_iff, Finset.mem_coe,
                SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
              rcases List.mem_cons.mp hb with rfl | hbN
              · exact Or.inl rfl
              · exact Or.inr ((mem_neighborsList G u b).mp hbN).2
            exact hcl haM hbM (fun heq => hab (congrArg Subtype.val heq))
          exact absurd hclList (by rw [hncl]; decide)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          cases hfind : G.vertices.find? fun u =>
              decide (degreeNat G u = d) &&
                (neighborsList G u).any fun v => decide (d < degreeNat G v) with
          | none =>
            exact ⟨hG, rfl, le_rfl, le_rfl, fun _ => by simp⟩
          | some u =>
            have hu_mem := List.mem_of_find?_eq_some hfind
            have hu_pred := List.find?_some hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_pred
            have hdu : G.induced.degree ⟨u, hu_mem⟩ = d := by
              rw [← degreeNat_eq_degree G ⟨u, hu_mem⟩]; exact hu_pred.1
            have hclList : isCliqueList G (u :: neighborsList G u) = true := by
              by_contra hncl
              have hncl' : isCliqueList G (u :: neighborsList G u) = false :=
                Bool.eq_false_iff.mpr hncl
              apply h3
              rw [List.any_eq_true]
              exact ⟨u, hu_mem, by simp [hu_pred.1, hncl']⟩
            have hclU : G.induced.IsClique
                (insert ⟨u, hu_mem⟩ (G.induced.neighborFinset ⟨u, hu_mem⟩) : Set _) := by
              intro a ha b hb hab
              simp only [Set.mem_insert_iff, Finset.mem_coe,
                SimpleGraph.mem_neighborFinset] at ha hb
              have haL : a.1 ∈ u :: neighborsList G u := by
                rcases ha with rfl | haN
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem u ((mem_neighborsList G u a.1).mpr ⟨a.2, haN⟩)
              have hbL : b.1 ∈ u :: neighborsList G u := by
                rcases hb with rfl | hbN
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem u ((mem_neighborsList G u b.1).mpr ⟨b.2, hbN⟩)
              exact (isCliqueList_eq_true_iff G _).mp hclList a.1 haL b.1 hbL
                (fun heq => hab (Subtype.ext heq))
            set Clist := u :: neighborsList G u
            set p : ℕ × ℕ → Bool := fun e =>
              (Clist.contains e.1 && Clist.contains e.2) ||
                (!Clist.contains e.1 && !Clist.contains e.2)
            set edges' := G.edges.filter p
            set G' : Graph := ⟨G.vertices, edges'⟩
            have hG' : IsCanonicalGraph G' := isCanonicalGraph_filter_edges hG p
            set C : Finset {x // x ∈ G.vertices} :=
              insert ⟨u, hu_mem⟩ (G.induced.neighborFinset ⟨u, hu_mem⟩)
            set W : Finset (Sym2 {x // x ∈ G.vertices}) :=
              G.induced.edgeFinset.filter fun e => ∃ a ∈ C, ∃ b ∉ C, e = s(a, b)
            have hCmem : ∀ x : {v // v ∈ G.vertices}, Clist.contains x.1 = true ↔ x ∈ C := by
              intro x
              simp only [List.contains_eq_mem, decide_eq_true_eq, Clist, List.mem_cons,
                mem_neighborsList, C, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro (h | ⟨_, hadj⟩)
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr hadj
              · rintro (rfl | hadj)
                · exact Or.inl rfl
                · exact Or.inr ⟨x.2, hadj⟩
            have hG'eq : G'.induced = G.induced.deleteEdges (W : Set _) := by
              ext a b
              simp only [Graph.induced_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe, W,
                Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              constructor
              · intro hab
                rw [Graph.toSimpleGraph_adj] at hab
                have habG : G.induced.Adj a b := by
                  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
                  refine ⟨hab.1, ?_⟩
                  rcases hab.2 with h1' | h2'
                  · exact Or.inl (List.mem_of_mem_filter h1')
                  · exact Or.inr (List.mem_of_mem_filter h2')
                have hpab : p (a.1, b.1) = true := by
                  rcases hab.2 with h1' | h2'
                  · exact (List.mem_filter.mp h1').2
                  · have h2p := (List.mem_filter.mp h2').2
                    simp only [p, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2p ⊢
                    tauto
                refine ⟨habG, ?_⟩
                rintro ⟨_, x, hxC, y, hyC, heq⟩
                simp only [p, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hpab
                have hcases : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
                  simpa [Sym2.eq, Sym2.rel_iff'] using heq
                rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases hpab with ⟨ha1, hb1⟩ | ⟨ha0, hb0⟩
                · exact hyC ((hCmem b).mp hb1)
                · exact absurd ((hCmem a).mpr hxC) (by rw [ha0]; decide)
                · exact hyC ((hCmem a).mp ha1)
                · exact absurd ((hCmem b).mpr hxC) (by rw [hb0]; decide)
              · rintro ⟨habG, hnotW⟩
                have hpab : p (a.1, b.1) = true := by
                  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
                  · simp only [p, (hCmem a).mpr ha, (hCmem b).mpr hb, Bool.and_self, Bool.true_or]
                  · exact absurd ⟨habG, a, ha, b, hb, rfl⟩ hnotW
                  · exact absurd ⟨habG, b, hb, a, ha, Sym2.eq_swap⟩ hnotW
                  · have ha0 : Clist.contains a.1 = false :=
                      Bool.eq_false_iff.mpr fun h => ha ((hCmem a).mp h)
                    have hb0 : Clist.contains b.1 = false :=
                      Bool.eq_false_iff.mpr fun h => hb ((hCmem b).mp h)
                    simp only [p, ha0, hb0, Bool.not_false, Bool.and_self, Bool.or_true]
                have hpba : p (b.1, a.1) = true := by
                  simp only [p, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hpab ⊢
                  tauto
                rw [Graph.toSimpleGraph_adj] at habG
                rw [Graph.toSimpleGraph_adj]
                refine ⟨habG.1, ?_⟩
                rcases habG.2 with h1' | h2'
                · exact Or.inl (List.mem_filter.mpr ⟨h1', hpab⟩)
                · exact Or.inr (List.mem_filter.mpr ⟨h2', hpba⟩)
            have hWcard : W.card = G.edges.length - edges'.length := by
              have hsubW : W ⊆ G.induced.edgeFinset := Finset.filter_subset _ _
              have hdiff : (G.induced.edgeFinset \ W) = G'.induced.edgeFinset := by
                ext e
                induction e using Sym2.ind with
                | _ a b =>
                  simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                    hG'eq, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
                  rfl
              have h1 := isCanonicalGraph_edgeFinset_card hG
              have h2 : G'.induced.edgeFinset.card = edges'.length :=
                isCanonicalGraph_edgeFinset_card hG'
              have h3 : G'.induced.edgeFinset.card = G.induced.edgeFinset.card - W.card := by
                rw [← hdiff, Finset.card_sdiff_of_subset hsubW]
              have hle : W.card ≤ G.induced.edgeFinset.card := Finset.card_le_card hsubW
              omega
            have hsafe := eed4_safe (k := k') hdu hclU
            dsimp only at hsafe
            dsimp only
            let P : Graph × ℕ × Bool → Prop := fun r =>
              IsCanonicalGraph r.1 ∧ r.1.vertices = G.vertices ∧ r.2.1 ≤ k' ∧
                (encPair encGraph (encPair encNat encBool) r).length ≤
                  (encPair encGraph (encPair encNat encBool) (G, k', true)).length ∧
                (true = true → (HasUCEDSolutionOfSize G.induced k' (d + 1) ↔
                  r.2.2 = true ∧ HasUCEDSolutionOfSize r.1.induced r.2.1 (d + 1)))
            change P (if decide (k' < G.edges.length - edges'.length) = true then (G, k', false)
              else (G', k' - (G.edges.length - edges'.length), true))
            by_cases hkw : decide (k' < G.edges.length - edges'.length) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hkw)]
              refine ⟨hG, rfl, le_rfl, henc_false, fun _ => ?_⟩
              simp only [Bool.false_eq_true, false_and, iff_false]
              rw [decide_eq_true_eq, ← hWcard] at hkw
              intro hsol
              have hWle : W.card ≤ k' := (hsafe.mp hsol).1
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hkw)]
              rw [decide_eq_true_eq, not_lt, ← hWcard] at hkw
              refine ⟨hG', rfl, Nat.sub_le _ _, henc_le edges' p (k' - _) true rfl (Nat.sub_le _ _),
                fun _ => ?_⟩
              simp only [true_and, hG'eq, ← hWcard]
              exact ⟨fun hsol => (hsafe.mp hsol).2, fun hsol => hsafe.mpr ⟨hkw, hsol⟩⟩

/-- Count of vertices in `G` belonging to an isolated `(d+1)`-clique (degree `d`, closed
neighborhood a clique, all neighbors of degree `d`). -/
private def isoDegDCount (G : Graph) (d : ℕ) : ℕ :=
  (G.vertices.filter fun u =>
    decide (degreeNat G u = d) && isCliqueList G (u :: neighborsList G u) &&
      (neighborsList G u).all fun v => decide (degreeNat G v = d)).length

/-- Fixpoint invariant satisfied by `(G, k')` when no UCED reduction rule applies for target degree
`d`. -/
@[expose] def ucedAtFixpoint (d : ℕ) (G : Graph) (k' : ℕ) : Prop :=
  (∀ v : {x // x ∈ G.vertices}, d ≤ G.induced.degree v ∧ G.induced.degree v ≤ d + k') ∧
  (Finset.univ.filter fun v : {x // x ∈ G.vertices} => G.induced.degree v ≠ d).card ≤ 2 * k' ∧
  (∀ u : {x // x ∈ G.vertices}, G.induced.degree u = d →
    G.induced.IsClique (insert u (G.induced.neighborFinset u) : Set _)) ∧
  (∀ u : {x // x ∈ G.vertices}, G.induced.degree u = d →
    ∀ v : {x // x ∈ G.vertices}, G.induced.Adj u v → G.induced.degree v ≤ d)

private theorem ucedStep_progress {d : ℕ} {G : Graph} {k' : ℕ} (hG : IsCanonicalGraph G) :
    let st' := ucedStep d (G, k', true)
    st'.2.2 = false ∨
    (st' = (G, k', true) ∧ ucedAtFixpoint d G k') ∨
    isoDegDCount G d < isoDegDCount st'.1 d := by
  classical
  unfold ucedStep
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (!true) = true))]
  by_cases h1 : (G.vertices.any fun v =>
      decide (degreeNat G v < d) || decide (d + k' < degreeNat G v)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact Or.inl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : decide (2 * k' < nonDegCount G d) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact Or.inl rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      by_cases h3 : (G.vertices.any fun u =>
          decide (degreeNat G u = d) && !isCliqueList G (u :: neighborsList G u)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact Or.inl rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        have h1' : ∀ v ∈ G.vertices, d ≤ degreeNat G v ∧ degreeNat G v ≤ d + k' := by
          intro v hv
          by_contra hbad
          apply h1
          rw [List.any_eq_true]
          exact ⟨v, hv, by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega⟩
        have h2' : (Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
            G.induced.degree v ≠ d).card ≤ 2 * k' := by
          rw [← nonDegCount_eq_card_filter]
          simpa using h2
        have h3' : ∀ u ∈ G.vertices, degreeNat G u = d →
            isCliqueList G (u :: neighborsList G u) = true := by
          intro u hu hdu
          by_contra hncl
          apply h3
          rw [List.any_eq_true]
          exact ⟨u, hu, by simp [hdu, Bool.eq_false_iff.mpr hncl]⟩
        cases hfind : G.vertices.find? fun u =>
            decide (degreeNat G u = d) &&
              (neighborsList G u).any fun v => decide (d < degreeNat G v) with
        | none =>
          right; left
          refine ⟨rfl, ?_, h2', ?_, ?_⟩
          · intro v
            rw [← degreeNat_eq_degree G v]
            exact h1' v.1 v.2
          · intro u hdu a ha b hb hab
            have hcl := h3' u.1 u.2 (by rw [degreeNat_eq_degree G u]; exact hdu)
            simp only [Set.mem_insert_iff, Finset.mem_coe,
              SimpleGraph.mem_neighborFinset] at ha hb
            have haL : a.1 ∈ u.1 :: neighborsList G u.1 := by
              rcases ha with rfl | h
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((mem_neighborsList G u.1 a.1).mpr ⟨a.2, h⟩)
            have hbL : b.1 ∈ u.1 :: neighborsList G u.1 := by
              rcases hb with rfl | h
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((mem_neighborsList G u.1 b.1).mpr ⟨b.2, h⟩)
            exact (isCliqueList_eq_true_iff G _).mp hcl a.1 haL b.1 hbL
              (fun heq => hab (Subtype.ext heq))
          · intro u hdu v huv
            have hnone := List.find?_eq_none.mp hfind u.1 u.2
            rw [← degreeNat_eq_degree G u] at hdu
            rw [← degreeNat_eq_degree G v]
            by_contra hgt
            push Not at hgt
            apply hnone
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
            exact ⟨hdu, v.1, (mem_neighborsList G u.1 v.1).mpr ⟨v.2, huv⟩, hgt⟩
        | some u =>
          dsimp only
          set C := u :: neighborsList G u
          set p : ℕ × ℕ → Bool := fun e =>
            (C.contains e.1 && C.contains e.2) || (!C.contains e.1 && !C.contains e.2)
          set edges' := G.edges.filter p
          set G' : Graph := ⟨G.vertices, edges'⟩
          by_cases hkw : decide (k' < G.edges.length - edges'.length) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hkw)]; exact Or.inl rfl
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hkw)]
            right; right
            have hu_mem := List.mem_of_find?_eq_some hfind
            have hu_pred := List.find?_some hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hu_pred
            have hclU := h3' u hu_mem hu_pred.1
            have hG' : IsCanonicalGraph G' := isCanonicalGraph_filter_edges hG p
            have hdv := isCanonicalGraph_distinctVertices hG
            have hdv' := isCanonicalGraph_distinctVertices hG'
            have hadj' : ∀ a b : ℕ, G'.toSimpleGraph.Adj a b ↔
                G.toSimpleGraph.Adj a b ∧ ((a ∈ C ∧ b ∈ C) ∨ (a ∉ C ∧ b ∉ C)) := by
              intro a b
              simp only [Graph.toSimpleGraph_adj, G', edges', List.mem_filter, p, Bool.or_eq_true,
                Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
                decide_eq_false_iff_not]
              constructor
              · rintro ⟨hne, ⟨h1', hC⟩ | ⟨h2', hC⟩⟩
                · exact ⟨⟨hne, Or.inl h1'⟩, hC⟩
                · exact ⟨⟨hne, Or.inr h2'⟩, by tauto⟩
              · rintro ⟨⟨hne, h1' | h2'⟩, hC⟩
                · exact ⟨hne, Or.inl ⟨h1', hC⟩⟩
                · exact ⟨hne, Or.inr ⟨h2', by tauto⟩⟩
            have hndC : C.Nodup := by
              refine List.nodup_cons.mpr ⟨?_, nodup_neighborsList G u⟩
              intro huN
              exact G.toSimpleGraph.loopless.irrefl u ((mem_neighborsList G u u).mp huN).2
            have hCsubV : ∀ y ∈ C, y ∈ G.vertices := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hyN
              · exact hu_mem
              · exact ((mem_neighborsList G u y).mp hyN).1
            have hCcard : C.length = d + 1 := by
              simp only [C, List.length_cons]
              have := hu_pred.1
              simp_rw [degreeNat_def] at this
              omega
            have hclList := (isCliqueList_eq_true_iff G C).mp hclU
            have hnb_C_mem : ∀ x ∈ C, ∀ y : ℕ,
                y ∈ neighborsList G' x ↔ y ∈ C ∧ y ≠ x := by
              intro x hxC y
              rw [mem_neighborsList, hadj']
              constructor
              · rintro ⟨_, hadj, ⟨_, hyC⟩ | ⟨hxNot, _⟩⟩
                · exact ⟨hyC, (G.toSimpleGraph.ne_of_adj hadj).symm⟩
                · exact absurd hxC hxNot
              · rintro ⟨hyC, hyx⟩
                exact ⟨hCsubV y hyC, hclList x hxC y hyC (Ne.symm hyx), Or.inl ⟨hxC, hyC⟩⟩
            have hdeg_C : ∀ x ∈ C, degreeNat G' x = d := by
              intro x hxC
              simp_rw [degreeNat_def]
              have h1 : (neighborsList G' x).length = (neighborsList G' x).toFinset.card :=
                (List.toFinset_card_of_nodup (nodup_neighborsList G' x)).symm
              have h2 : (neighborsList G' x).toFinset = C.toFinset.erase x := by
                ext y
                simp only [List.mem_toFinset, Finset.mem_erase, hnb_C_mem x hxC y]
                tauto
              rw [h1, h2, Finset.card_erase_of_mem (List.mem_toFinset.mpr hxC),
                List.toFinset_card_of_nodup hndC, hCcard]
              omega
            have hG_nb_C : ∀ x ∈ C, degreeNat G x = d → ∀ y : ℕ,
                y ∈ neighborsList G x ↔ y ∈ C ∧ y ≠ x := by
              intro x hxC hdx
              have hsub : C.toFinset.erase x ⊆ (neighborsList G x).toFinset := by
                intro y hy
                simp only [Finset.mem_erase, List.mem_toFinset] at hy ⊢
                rw [mem_neighborsList]
                exact ⟨hCsubV y hy.2, hclList x hxC y hy.2 (Ne.symm hy.1)⟩
              have hcardEq : (C.toFinset.erase x).card = (neighborsList G x).toFinset.card := by
                rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hxC),
                  List.toFinset_card_of_nodup hndC, hCcard,
                  List.toFinset_card_of_nodup (nodup_neighborsList G x)]
                simp_rw [degreeNat_def] at hdx
                omega
              have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardEq.symm)
              intro y
              have := congrArg (fun s => y ∈ s) heq
              simpa only [Finset.mem_erase, List.mem_toFinset, and_comm] using
                iff_of_eq this.symm
            let pred := fun (H : Graph) (x : ℕ) =>
              decide (degreeNat H x = d) && isCliqueList H (x :: neighborsList H x) &&
                (neighborsList H x).all fun v => decide (degreeNat H v = d)
            have hsub_iso : (G.vertices.filter (pred G)).toFinset ⊂
                (G'.vertices.filter (pred G')).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [List.mem_toFinset, List.mem_filter, pred, Bool.and_eq_true,
                  decide_eq_true_eq, List.all_eq_true] at hx ⊢
                obtain ⟨hxV, ⟨hdx, hclx⟩, hnbd⟩ := hx
                have hxNotC : x ∉ C := by
                  intro hxC
                  obtain ⟨v, hvN, hdv⟩ := hu_pred.2
                  have hvC : v ∈ C := List.mem_cons_of_mem u hvN
                  have hvx : v ≠ x := fun h => by subst h; omega
                  have hvNx : v ∈ neighborsList G x := (hG_nb_C x hxC hdx v).mpr ⟨hvC, hvx⟩
                  have := hnbd v hvNx
                  omega
                have hNxNotC : ∀ y ∈ neighborsList G x, y ∉ C := by
                  intro y hyN hyC
                  have hdy := hnbd y hyN
                  have hxy : x ≠ y := G.toSimpleGraph.ne_of_adj ((mem_neighborsList G x y).mp hyN).2
                  have hxNy : x ∈ neighborsList G y :=
                    (mem_neighborsList G y x).mpr ⟨hxV, ((mem_neighborsList G x y).mp hyN).2.symm⟩
                  exact hxNotC ((hG_nb_C y hyC hdy x).mp hxNy).1
                have hclxList := (isCliqueList_eq_true_iff G _).mp hclx
                have hsame_nb : ∀ z ∈ x :: neighborsList G x,
                    neighborsList G' z = neighborsList G z := by
                  intro z hz
                  have hzNotC : z ∉ C := by
                    rcases List.mem_cons.mp hz with rfl | hzN
                    · exact hxNotC
                    · exact hNxNotC z hzN
                  have hNzNotC : ∀ w ∈ neighborsList G z, w ∉ C := by
                    intro w hwN
                    rcases List.mem_cons.mp hz with rfl | hzN
                    · exact hNxNotC w hwN
                    · have hdz := hnbd z hzN
                      have hndX : (x :: neighborsList G x).Nodup := by
                        refine List.nodup_cons.mpr ⟨?_, nodup_neighborsList G x⟩
                        intro hxx
                        exact G.toSimpleGraph.loopless.irrefl x
                          ((mem_neighborsList G x x).mp hxx).2
                      have hsubZ : (x :: neighborsList G x).toFinset.erase z ⊆
                          (neighborsList G z).toFinset := by
                        intro y hy
                        simp only [Finset.mem_erase, List.mem_toFinset] at hy ⊢
                        rw [mem_neighborsList]
                        have hyV : y ∈ G.vertices := by
                          rcases List.mem_cons.mp hy.2 with rfl | hyNx
                          · exact hxV
                          · exact ((mem_neighborsList G x y).mp hyNx).1
                        exact ⟨hyV, hclxList z hz y hy.2 (Ne.symm hy.1)⟩
                      have hcardZ : ((x :: neighborsList G x).toFinset.erase z).card =
                          (neighborsList G z).toFinset.card := by
                        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hz),
                          List.toFinset_card_of_nodup hndX, List.length_cons,
                          List.toFinset_card_of_nodup (nodup_neighborsList G z)]
                        simp_rw [degreeNat_def] at hdx hdz
                        omega
                      have heqZ := Finset.eq_of_subset_of_card_le hsubZ (le_of_eq hcardZ.symm)
                      have hwMem : w ∈ (x :: neighborsList G x).toFinset.erase z := by
                        rw [heqZ, List.mem_toFinset]; exact hwN
                      have hwX := List.mem_toFinset.mp (Finset.mem_of_mem_erase hwMem)
                      rcases List.mem_cons.mp hwX with rfl | hwNx
                      · exact hxNotC
                      · exact hNxNotC w hwNx
                  simp_rw [neighborsList_def]
                  rw [hdv', hdv]
                  change G.vertices.filter (fun v => G'.adjBool z v) =
                    G.vertices.filter (fun v => G.adjBool z v)
                  refine List.filter_congr fun w hwV => ?_
                  rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff, hadj']
                  constructor
                  · exact And.left
                  · intro hzw
                    have hwN : w ∈ neighborsList G z := (mem_neighborsList G z w).mpr ⟨hwV, hzw⟩
                    exact ⟨hzw, Or.inr ⟨hzNotC, hNzNotC w hwN⟩⟩
                have hnbxEq := hsame_nb x List.mem_cons_self
                refine ⟨hxV, ⟨?_, ?_⟩, ?_⟩
                · simp_rw [degreeNat_def]; rw [hnbxEq]; exact hdx
                · rw [hnbxEq, isCliqueList_eq_true_iff]
                  intro a ha b hb hab
                  rw [hadj']
                  have haNotC : a ∉ C := by
                    rcases List.mem_cons.mp ha with rfl | haN
                    · exact hxNotC
                    · exact hNxNotC a haN
                  have hbNotC : b ∉ C := by
                    rcases List.mem_cons.mp hb with rfl | hbN
                    · exact hxNotC
                    · exact hNxNotC b hbN
                  exact ⟨hclxList a ha b hb hab, Or.inr ⟨haNotC, hbNotC⟩⟩
                · intro y hy
                  rw [hnbxEq] at hy
                  have hnbyEq := hsame_nb y (List.mem_cons_of_mem x hy)
                  simp_rw [degreeNat_def]; rw [hnbyEq]; exact hnbd y hy
              · intro heq
                have huIn : u ∈ (G'.vertices.filter (pred G')).toFinset := by
                  simp only [List.mem_toFinset, List.mem_filter, pred, Bool.and_eq_true,
                    decide_eq_true_eq, List.all_eq_true]
                  refine ⟨hu_mem, ⟨hdeg_C u List.mem_cons_self, ?_⟩, ?_⟩
                  · rw [isCliqueList_eq_true_iff]
                    intro a ha b hb hab
                    have haC : a ∈ C := by
                      rcases List.mem_cons.mp ha with rfl | haN
                      · exact List.mem_cons_self
                      · exact ((hnb_C_mem u List.mem_cons_self a).mp haN).1
                    have hbC : b ∈ C := by
                      rcases List.mem_cons.mp hb with rfl | hbN
                      · exact List.mem_cons_self
                      · exact ((hnb_C_mem u List.mem_cons_self b).mp hbN).1
                    rw [hadj']
                    exact ⟨hclList a haC b hbC hab, Or.inl ⟨haC, hbC⟩⟩
                  · intro v hv
                    exact hdeg_C v ((hnb_C_mem u List.mem_cons_self v).mp hv).1
                rw [← heq] at huIn
                simp only [List.mem_toFinset, List.mem_filter, pred, Bool.and_eq_true,
                  decide_eq_true_eq, List.all_eq_true] at huIn
                obtain ⟨v, hvN, hdv⟩ := hu_pred.2
                have := huIn.2.2 v hvN
                omega
            have hlt := Finset.card_lt_card hsub_iso
            have hndG : (G.vertices.filter (pred G)).Nodup := by
              have : G.vertices.Nodup := by rw [hG.1]; exact List.nodup_range
              exact this.filter _
            have hndG' : (G'.vertices.filter (pred G')).Nodup := by
              have : G'.vertices.Nodup := by rw [hG'.1]; exact List.nodup_range
              exact this.filter _
            rw [List.toFinset_card_of_nodup hndG, List.toFinset_card_of_nodup hndG'] at hlt
            exact hlt

theorem uced_iter_spec (d : ℕ) {G₀ : Graph} (hG₀ : IsCanonicalGraph G₀) (k : ℕ) :
    let st := (ucedStep d)^[G₀.vertices.length + 1] (G₀, k, true)
    IsCanonicalGraph st.1 ∧
    st.1.vertices = G₀.vertices ∧
    st.2.1 ≤ k ∧
    (HasUCEDSolutionOfSize G₀.induced k (d + 1) ↔
      st.2.2 = true ∧ HasUCEDSolutionOfSize st.1.induced st.2.1 (d + 1)) ∧
    (st.2.2 = true → ucedAtFixpoint d st.1 st.2.1) := by
  have hinv : ∀ t : ℕ,
      let st := (ucedStep d)^[t] (G₀, k, true)
      IsCanonicalGraph st.1 ∧
      st.1.vertices = G₀.vertices ∧
      st.2.1 ≤ k ∧
      (HasUCEDSolutionOfSize G₀.induced k (d + 1) ↔
        st.2.2 = true ∧ HasUCEDSolutionOfSize st.1.induced st.2.1 (d + 1)) ∧
      (st.2.2 = true → ucedAtFixpoint d st.1 st.2.1 ∨ t ≤ isoDegDCount st.1 d) := by
    intro t
    induction t with
    | zero =>
      dsimp only
      rw [Function.iterate_zero, id_eq]
      exact ⟨hG₀, rfl, le_rfl, ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩, fun _ => Or.inr (Nat.zero_le _)⟩
    | succ t ih =>
      rcases ih with ⟨hGt, hvt, hkt, hiff, hprog⟩
      set st := (ucedStep d)^[t] (G₀, k, true)
      have hpres := ucedStep_preserves (d := d) (G := st.1) (k' := st.2.1) (ok := st.2.2) hGt
      rw [Function.iterate_succ_apply']
      refine ⟨hpres.1, hpres.2.1.trans hvt, hpres.2.2.1.trans hkt, ?_, ?_⟩
      · constructor
        · intro hsol
          obtain ⟨hok, hsolt⟩ := hiff.mp hsol
          exact (hpres.2.2.2.2 hok).mp hsolt
        · rintro ⟨hok', hsol'⟩
          have hok : st.2.2 = true := by
            cases hb : st.2.2
            · have hstf : st = (st.1, st.2.1, false) := by
                rcases st with ⟨g, k0, b⟩; cases hb; rfl
              change (ucedStep d st).2.2 = true at hok'
              rw [hstf] at hok'
              simp only [ucedStep, Bool.not_false, ↓reduceIte] at hok'
              exact Bool.noConfusion hok'
            · rfl
          exact hiff.mpr ⟨hok, (hpres.2.2.2.2 hok).mpr ⟨hok', hsol'⟩⟩
      · intro hok'
        have hok : st.2.2 = true := by
          cases hb : st.2.2
          · have hstf : st = (st.1, st.2.1, false) := by
              rcases st with ⟨g, k0, b⟩; cases hb; rfl
            change (ucedStep d st).2.2 = true at hok'
            rw [hstf] at hok'
            simp only [ucedStep, Bool.not_false, ↓reduceIte] at hok'
            exact Bool.noConfusion hok'
          · rfl
        have hst_eq : st = (st.1, st.2.1, true) := by
          rcases st with ⟨a, b, c⟩; cases hok; rfl
        have hstep := ucedStep_progress (d := d) (k' := st.2.1) hGt
        rw [← hst_eq] at hstep
        rcases hstep with hfalse | ⟨hfix, hat⟩ | hinc
        · exact absurd hok' (by rw [hfalse]; decide)
        · left; rw [hfix]; exact hat
        · rcases hprog hok with hat | hle
          · have hfix_st : ucedStep d (st.1, st.2.1, true) = (st.1, st.2.1, true) := by
              unfold ucedStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have h1f : (st.1.vertices.any fun v =>
                  decide (degreeNat st.1 v < d) ||
                    decide (d + st.2.1 < degreeNat st.1 v)) = false := by
                rw [List.any_eq_false]
                intro v hv
                have hb := hat.1 ⟨v, hv⟩
                rw [← degreeNat_eq_degree st.1 ⟨v, hv⟩] at hb
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
                exact ⟨Nat.not_lt.mpr hb.1, Nat.not_lt.mpr hb.2⟩
              have h2f : decide (2 * st.2.1 < nonDegCount st.1 d) = false := by
                rw [decide_eq_false_iff_not, nonDegCount_eq_card_filter]; have := hat.2.1; omega
              have h3f : (st.1.vertices.any fun u =>
                  decide (degreeNat st.1 u = d) &&
                    !isCliqueList st.1 (u :: neighborsList st.1 u)) = false := by
                rw [List.any_eq_false]
                intro u hu
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and]
                intro hdu
                have hcl := hat.2.2.1 ⟨u, hu⟩
                  (by rw [← degreeNat_eq_degree st.1 ⟨u, hu⟩]; exact hdu)
                have hclT : isCliqueList st.1 (u :: neighborsList st.1 u) = true := by
                  rw [isCliqueList_eq_true_iff]
                  intro a ha b hb hab
                  have haV : a ∈ st.1.vertices := by
                    rcases List.mem_cons.mp ha with rfl | h
                    · exact hu
                    · exact ((mem_neighborsList st.1 u a).mp h).1
                  have hbV : b ∈ st.1.vertices := by
                    rcases List.mem_cons.mp hb with rfl | h
                    · exact hu
                    · exact ((mem_neighborsList st.1 u b).mp h).1
                  have haM : (⟨a, haV⟩ : {x // x ∈ st.1.vertices}) ∈
                      (insert ⟨u, hu⟩ (st.1.induced.neighborFinset ⟨u, hu⟩) : Set _) := by
                    simp only [Set.mem_insert_iff, Finset.mem_coe,
                      SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
                    rcases List.mem_cons.mp ha with rfl | h
                    · exact Or.inl rfl
                    · exact Or.inr ((mem_neighborsList st.1 u a).mp h).2
                  have hbM : (⟨b, hbV⟩ : {x // x ∈ st.1.vertices}) ∈
                      (insert ⟨u, hu⟩ (st.1.induced.neighborFinset ⟨u, hu⟩) : Set _) := by
                    simp only [Set.mem_insert_iff, Finset.mem_coe,
                      SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
                    rcases List.mem_cons.mp hb with rfl | h
                    · exact Or.inl rfl
                    · exact Or.inr ((mem_neighborsList st.1 u b).mp h).2
                  exact hcl haM hbM (fun h => hab (congrArg Subtype.val h))
                rw [hclT]; decide
              have h4n : (st.1.vertices.find? fun u =>
                  decide (degreeNat st.1 u = d) &&
                    (neighborsList st.1 u).any fun v => decide (d < degreeNat st.1 v)) = none := by
                rw [List.find?_eq_none]
                intro u hu
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, not_and,
                  not_exists]
                intro hdu v hvN
                have hvV := ((mem_neighborsList st.1 u v).mp hvN).1
                have huv := ((mem_neighborsList st.1 u v).mp hvN).2
                have hle := hat.2.2.2 ⟨u, hu⟩
                  (by rw [← degreeNat_eq_degree st.1 ⟨u, hu⟩]; exact hdu) ⟨v, hvV⟩ huv
                rw [← degreeNat_eq_degree st.1 ⟨v, hvV⟩] at hle
                exact Nat.not_lt.mpr hle
              simp only [h1f, h2f, h3f, h4n, Bool.false_eq_true, ↓reduceIte]
            rw [← hst_eq] at hfix_st
            rw [hfix_st] at hinc
            exact absurd hinc (Nat.lt_irrefl _)
          · exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hinc))
  rcases hinv (G₀.vertices.length + 1) with ⟨hG1, hv1, hk1, hiff1, hprog1⟩
  refine ⟨hG1, hv1, hk1, hiff1, fun hok => ?_⟩
  rcases hprog1 hok with hat | hle
  · exact hat
  · have hbound : isoDegDCount ((ucedStep d)^[G₀.vertices.length + 1] (G₀, k, true)).1 d ≤
        G₀.vertices.length := by
      unfold isoDegDCount
      rw [hv1]
      exact List.length_filter_le _ _
    omega

end Papers.arxiv_2404_10023
