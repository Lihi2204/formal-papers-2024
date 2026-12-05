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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Greedy Maximal Vertex-Disjoint Induced `P_3` Packing (`arXiv:2404.10023`)

Shared by Section 2.1 (`UCVD` cubic kernel) and Section 4 (`UCEE` quadratic kernel). Given a graph
`G`, `greedyMaximalP3 G` computes a maximal packing of vertex-disjoint induced `P_3`s as a list of
triples `List (ℕ × ℕ × ℕ)`, and `p3Vertices` flattens the triples to the vertex modulator `S`:

- `G - S` is a cluster graph (`IsClusterGraph`).
- Every `UCVD` solution of size `≤ k` implies `|P| ≤ k` and `|S| ≤ 3k`.
- Every `UCEE` solution of size `≤ k` implies `|P| ≤ k` and `|S| ≤ 3k`.
- `greedyMaximalP3` and `p3Vertices` are `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Flatten a list of vertex triples `(u, v, w)` to its list of vertices. -/
@[expose] def p3Vertices (P : List (ℕ × ℕ × ℕ)) : List ℕ :=
  P.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- Find the first induced `P_3` triple `(u, v, w)` in `G.distinctVertices` disjoint from `used`. -/
@[expose] def findInducedP3 (G : Graph) (used : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  let rem := G.distinctVertices.filter fun x => !used.contains x
  let allTriples := rem.flatMap fun u =>
    rem.flatMap fun v =>
      (rem.filter fun w =>
        decide (u ≠ w) && G.adjBool u v && G.adjBool v w && !G.adjBool u w).map fun w =>
          (u, v, w)
  allTriples.head?

/-- One greedy step: if an induced `P_3` exists outside `p3Vertices P`, append it to `P`. -/
@[expose] def greedyP3Step (G : Graph) (P : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  match findInducedP3 G (p3Vertices P) with
  | none => P
  | some t => t :: P

/-- Maximal packing of vertex-disjoint induced `P_3`s in `G`, computed by `|V|` greedy steps. -/
@[expose] def greedyMaximalP3 (G : Graph) : List (ℕ × ℕ × ℕ) :=
  (greedyP3Step G)^[G.distinctVertices.length] []

/-- A packing `P` of vertex-disjoint induced `P_3`s in `G`. -/
@[expose] def IsValidP3Packing (G : Graph) (P : List (ℕ × ℕ × ℕ)) : Prop :=
  (p3Vertices P).Nodup ∧
  (∀ x ∈ p3Vertices P, x ∈ G.vertices) ∧
  ∀ t ∈ P, t.1 ≠ t.2.2 ∧
    G.toSimpleGraph.Adj t.1 t.2.1 ∧
    G.toSimpleGraph.Adj t.2.1 t.2.2 ∧
    ¬ G.toSimpleGraph.Adj t.1 t.2.2

theorem p3Vertices_length (P : List (ℕ × ℕ × ℕ)) :
    (p3Vertices P).length = 3 * P.length := by
  induction P with
  | nil => simp [p3Vertices]
  | cons t tl ih =>
    simp only [p3Vertices, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem findInducedP3_some {G : Graph} {used : List ℕ} {t : ℕ × ℕ × ℕ}
    (h : findInducedP3 G used = some t) :
    t.1 ∈ G.vertices ∧ t.2.1 ∈ G.vertices ∧ t.2.2 ∈ G.vertices ∧
    t.1 ∉ used ∧ t.2.1 ∉ used ∧ t.2.2 ∉ used ∧
    t.1 ≠ t.2.2 ∧ G.toSimpleGraph.Adj t.1 t.2.1 ∧
    G.toSimpleGraph.Adj t.2.1 t.2.2 ∧ ¬ G.toSimpleGraph.Adj t.1 t.2.2 := by
  unfold findInducedP3 at h
  have hmem := List.mem_of_head? h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Graph.mem_distinctVertices,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff] at hmem
  obtain ⟨u, ⟨huV, huU⟩, v, ⟨hvV, hvU⟩, w, ⟨⟨hwV, hwU⟩, ⟨⟨huw, huv⟩, hvw⟩, hnuw⟩, rfl⟩ := hmem
  exact ⟨huV, hvV, hwV, huU, hvU, hwU, huw, huv, hvw, hnuw⟩

private theorem findInducedP3_none {G : Graph} {used : List ℕ}
    (h : findInducedP3 G used = none) :
    ∀ u v w : ℕ, u ∈ G.vertices → v ∈ G.vertices → w ∈ G.vertices →
      u ∉ used → v ∉ used → w ∉ used →
      u ≠ w → G.toSimpleGraph.Adj u v → G.toSimpleGraph.Adj v w → G.toSimpleGraph.Adj u w := by
  intro u v w huV hvV hwV huU hvU hwU huw huv hvw
  by_contra hnuw
  unfold findInducedP3 at h
  have hnil := List.head?_eq_none_iff.mp h
  have hmem : (u, v, w) ∈ (G.distinctVertices.filter fun x => !used.contains x).flatMap fun a =>
      (G.distinctVertices.filter fun x => !used.contains x).flatMap fun b =>
        ((G.distinctVertices.filter fun x => !used.contains x).filter fun c =>
          decide (a ≠ c) && G.adjBool a b && G.adjBool b c && !G.adjBool a c).map fun c =>
            (a, b, c) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Graph.mem_distinctVertices,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff]
    exact ⟨u, ⟨huV, huU⟩, v, ⟨hvV, hvU⟩, w, ⟨⟨hwV, hwU⟩, ⟨⟨huw, huv⟩, hvw⟩, hnuw⟩, rfl⟩
  rw [hnil] at hmem
  cases hmem

private theorem greedyP3Step_valid (G : Graph) {P : List (ℕ × ℕ × ℕ)}
    (hP : IsValidP3Packing G P) :
    IsValidP3Packing G (greedyP3Step G P) := by
  unfold greedyP3Step
  cases h : findInducedP3 G (p3Vertices P) with
  | none => exact hP
  | some t =>
    obtain ⟨h1V, h2V, h3V, h1U, h2U, h3U, h13, h12, h23, hn13⟩ := findInducedP3_some h
    have h12ne : t.1 ≠ t.2.1 := G.toSimpleGraph.ne_of_adj h12
    have h23ne : t.2.1 ≠ t.2.2 := G.toSimpleGraph.ne_of_adj h23
    refine ⟨?_, ?_, ?_⟩
    · simp only [p3Vertices, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or]
      exact ⟨⟨h12ne, h13, h1U⟩, ⟨h23ne, h2U⟩, h3U, hP.1⟩
    · intro x hx
      simp only [p3Vertices, List.flatMap_cons, List.cons_append, List.nil_append,
        List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hxP
      · exact h1V
      · exact h2V
      · exact h3V
      · exact hP.2.1 x hxP
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hsP
      · exact ⟨h13, h12, h23, hn13⟩
      · exact hP.2.2 s hsP

theorem greedyMaximalP3_valid (G : Graph) :
    IsValidP3Packing G (greedyMaximalP3 G) := by
  unfold greedyMaximalP3
  suffices ∀ n, IsValidP3Packing G ((greedyP3Step G)^[n] []) from this _
  intro n
  induction n with
  | zero =>
    unfold IsValidP3Packing
    exact ⟨List.nodup_nil, fun _ h => (by simp [p3Vertices] at h), fun _ h => (by cases h)⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact greedyP3Step_valid G ih

theorem greedyMaximalP3_maximality (G : Graph) :
    findInducedP3 G (p3Vertices (greedyMaximalP3 G)) = none := by
  have hinv : ∀ t : ℕ,
      findInducedP3 G (p3Vertices ((greedyP3Step G)^[t] [])) = none ∨
        t ≤ ((greedyP3Step G)^[t] []).length := by
    intro t
    induction t with
    | zero => right; simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set P := (greedyP3Step G)^[t] []
      rcases ih with hnone | hlen
      · left; simp [greedyP3Step, hnone]
      · cases h : findInducedP3 G (p3Vertices P) with
        | none => left; simp [greedyP3Step, h]
        | some s =>
          right
          simp only [greedyP3Step, h, List.length_cons]
          omega
  rcases hinv G.distinctVertices.length with hnone | hlen
  · exact hnone
  · have hval := greedyMaximalP3_valid G
    have hsub : (p3Vertices (greedyMaximalP3 G)).toFinset ⊆ G.distinctVertices.toFinset := by
      intro x hx
      rw [List.mem_toFinset, Graph.mem_distinctVertices]
      exact hval.2.1 x (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hval.1, List.toFinset_card_of_nodup G.nodup_distinctVertices,
      p3Vertices_length] at hcard
    cases h0 : G.distinctVertices.length with
    | zero =>
      have hnil : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero h0
      unfold findInducedP3
      simp [hnil]
    | succ m =>
      exfalso
      change G.distinctVertices.length ≤ (greedyMaximalP3 G).length at hlen
      rw [h0] at hlen hcard
      omega

/-- Deleting `p3Vertices (greedyMaximalP3 G)` from `G.induced` leaves a cluster graph. -/
theorem greedyMaximalP3_compl_isCluster (G : Graph) :
    IsClusterGraph (G.induced.induce {v : {x // x ∈ G.vertices} |
      v.1 ∉ p3Vertices (greedyMaximalP3 G)}) := by
  rw [isClusterGraph_iff_adj_trans]
  intro ⟨⟨u, huV⟩, huS⟩ ⟨⟨v, hvV⟩, hvS⟩ ⟨⟨w, hwV⟩, hwS⟩ huw huv hvw
  have hne : u ≠ w := fun h => huw (Subtype.ext (Subtype.ext h))
  exact findInducedP3_none (greedyMaximalP3_maximality G) u v w huV hvV hwV huS hvS hwS hne huv hvw

private lemma nodup_of_p3Vertices_nodup (Q : List (ℕ × ℕ × ℕ)) (hnd : (p3Vertices Q).Nodup) :
    Q.Nodup := by
  induction Q with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [p3Vertices, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2.2.2⟩
    intro ha
    apply hnd.1
    simp only [List.mem_cons, List.mem_flatMap]
    right; right; exact ⟨a, ha, by simp⟩

/-- Every `UCVD` solution of size `≤ k` implies `(greedyMaximalP3 G).length ≤ k` and
`(p3Vertices (greedyMaximalP3 G)).length ≤ 3 * k`. -/
theorem greedyMaximalP3_le_of_ucvd {G : Graph} {k : ℕ} (h : (G, k) ∈ UCVD) :
    (greedyMaximalP3 G).length ≤ k ∧ (p3Vertices (greedyMaximalP3 G)).length ≤ 3 * k := by
  obtain ⟨S, hScard, _, hcl, _⟩ := h
  have hval := greedyMaximalP3_valid G
  -- Each triple in P must contain at least one vertex of S!
  have hhit : ∀ t ∈ greedyMaximalP3 G, ∃ v ∈ S, v.1 ∈ [t.1, t.2.1, t.2.2] := by
    intro t ht
    obtain ⟨h13, h12, h23, hn13⟩ := hval.2.2 t ht
    have h1V : t.1 ∈ G.vertices := hval.2.1 t.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    have h2V : t.2.1 ∈ G.vertices := hval.2.1 t.2.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    have h3V : t.2.2 ∈ G.vertices := hval.2.1 t.2.2 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    by_contra hno
    push Not at hno
    have h1nS : (⟨t.1, h1V⟩ : {x // x ∈ G.vertices}) ∉ S := fun hm => hno _ hm (by simp)
    have h2nS : (⟨t.2.1, h2V⟩ : {x // x ∈ G.vertices}) ∉ S := fun hm => hno _ hm (by simp)
    have h3nS : (⟨t.2.2, h3V⟩ : {x // x ∈ G.vertices}) ∉ S := fun hm => hno _ hm (by simp)
    have hadj := isClusterGraph_iff_adj_trans.mp hcl
      ⟨⟨t.1, h1V⟩, h1nS⟩ ⟨⟨t.2.1, h2V⟩, h2nS⟩ ⟨⟨t.2.2, h3V⟩, h3nS⟩
      (fun heq => h13 (congrArg (fun z => z.1.1) heq)) h12 h23
    exact hn13 hadj
  -- Map each triple t ∈ P to its chosen witness in S; distinct triples have disjoint vertices!
  classical
  have hndP : (greedyMaximalP3 G).Nodup := nodup_of_p3Vertices_nodup _ hval.1
  have hle : (greedyMaximalP3 G).toFinset.card ≤ S.card := by
    cases hP : greedyMaximalP3 G with
    | nil => simp
    | cons t₀ _ =>
      have ht₀ : t₀ ∈ greedyMaximalP3 G := by rw [hP]; exact List.mem_cons_self
      obtain ⟨v₀, _, _⟩ := hhit t₀ ht₀
      rw [← hP]
      refine Finset.card_le_card_of_injOn
        (fun t => if h : t ∈ greedyMaximalP3 G then Classical.choose (hhit t h) else v₀) ?_ ?_
      · intro t ht
        have ht' := List.mem_toFinset.mp (Finset.mem_coe.mp ht)
        simp only [Finset.mem_coe, ht', ↓reduceDIte]
        exact (Classical.choose_spec (hhit t ht')).1
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := List.mem_toFinset.mp (Finset.mem_coe.mp ht₁)
        have ht₂' := List.mem_toFinset.mp (Finset.mem_coe.mp ht₂)
        simp only [ht₁', ht₂', ↓reduceDIte] at heq
        set v := Classical.choose (hhit t₁ ht₁')
        have hv1 : v.1 ∈ [t₁.1, t₁.2.1, t₁.2.2] := (Classical.choose_spec (hhit t₁ ht₁')).2
        have hv2 : v.1 ∈ [t₂.1, t₂.2.1, t₂.2.2] := by
          rw [heq]; exact (Classical.choose_spec (hhit t₂ ht₂')).2
        by_contra hne
        have hpw := (List.nodup_flatMap.mp hval.1).2
        have hdisj : List.Disjoint [t₁.1, t₁.2.1, t₁.2.2] [t₂.1, t₂.2.1, t₂.2.2] := by
          have hget := List.pairwise_iff_getElem.mp hpw
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂'
          rcases Nat.lt_or_gt_of_ne (a := i) (b := j) (fun hij => hne (by subst hij; rfl)) with
            hlt | hgt
          · exact hget i j hi hj hlt
          · exact (hget j i hj hi hgt).symm
        exact hdisj hv1 hv2
  rw [List.toFinset_card_of_nodup hndP] at hle
  rw [p3Vertices_length]
  omega

/-- Every `UCEE` solution of size `≤ k` implies `(greedyMaximalP3 G).length ≤ k` and
`(p3Vertices (greedyMaximalP3 G)).length ≤ 3 * k`. -/
theorem greedyMaximalP3_le_of_ucee {G : Graph} {k : ℕ} (h : (G, k) ∈ UCEE) :
    (greedyMaximalP3 G).length ≤ k ∧ (p3Vertices (greedyMaximalP3 G)).length ≤ 3 * k := by
  obtain ⟨F, _, hFcard, _, hcl, _⟩ := h
  have hval := greedyMaximalP3_valid G
  -- Each triple t ∈ P has at least one pair inside {t.1, t.2.1, t.2.2} belonging to F!
  have hhit : ∀ t ∈ greedyMaximalP3 G, ∃ e ∈ F,
      ∀ v : {x // x ∈ G.vertices}, v ∈ e → v.1 ∈ [t.1, t.2.1, t.2.2] := by
    intro t ht
    obtain ⟨h13, h12, h23, hn13⟩ := hval.2.2 t ht
    have h1V : t.1 ∈ G.vertices := hval.2.1 t.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    have h2V : t.2.1 ∈ G.vertices := hval.2.1 t.2.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    have h3V : t.2.2 ∈ G.vertices := hval.2.1 t.2.2 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    let a : {x // x ∈ G.vertices} := ⟨t.1, h1V⟩
    let b : {x // x ∈ G.vertices} := ⟨t.2.1, h2V⟩
    let c : {x // x ∈ G.vertices} := ⟨t.2.2, h3V⟩
    by_cases h1 : s(a, b) ∈ F
    · refine ⟨s(a, b), h1, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [a, b]
    · by_cases h2 : s(b, c) ∈ F
      · refine ⟨s(b, c), h2, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [b, c]
      · by_cases h3 : s(a, c) ∈ F
        · refine ⟨s(a, c), h3, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [a, c]
        · exfalso
          have hab' :
              (SimpleGraph.fromEdgeSet (symmDiff G.induced.edgeSet (F : Set _))).Adj a b := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inl ⟨h12, h1⟩, G.induced.ne_of_adj h12⟩
          have hbc' :
              (SimpleGraph.fromEdgeSet (symmDiff G.induced.edgeSet (F : Set _))).Adj b c := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inl ⟨h23, h2⟩, G.induced.ne_of_adj h23⟩
          have hac' := isClusterGraph_iff_adj_trans.mp hcl a b c
            (fun heq => h13 (congrArg Subtype.val heq)) hab' hbc'
          rw [SimpleGraph.fromEdgeSet_adj] at hac'
          rcases hac'.1 with ⟨hG, _⟩ | ⟨hF, _⟩
          · exact hn13 hG
          · exact h3 hF
  classical
  have hndP : (greedyMaximalP3 G).Nodup := nodup_of_p3Vertices_nodup _ hval.1
  have hle : (greedyMaximalP3 G).toFinset.card ≤ F.card := by
    cases hP : greedyMaximalP3 G with
    | nil => simp
    | cons t₀ _ =>
      have ht₀ : t₀ ∈ greedyMaximalP3 G := by rw [hP]; exact List.mem_cons_self
      obtain ⟨e₀, _, _⟩ := hhit t₀ ht₀
      rw [← hP]
      refine Finset.card_le_card_of_injOn
        (fun t => if h : t ∈ greedyMaximalP3 G then Classical.choose (hhit t h) else e₀) ?_ ?_
      · intro t ht
        have ht' := List.mem_toFinset.mp (Finset.mem_coe.mp ht)
        simp only [Finset.mem_coe, ht', ↓reduceDIte]
        exact (Classical.choose_spec (hhit t ht')).1
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := List.mem_toFinset.mp (Finset.mem_coe.mp ht₁)
        have ht₂' := List.mem_toFinset.mp (Finset.mem_coe.mp ht₂)
        simp only [ht₁', ht₂', ↓reduceDIte] at heq
        set e := Classical.choose (hhit t₁ ht₁')
        obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
          induction e using Sym2.ind with
          | _ x _ => exact ⟨x, by simp⟩
        have hv1 := (Classical.choose_spec (hhit t₁ ht₁')).2 v hv
        have hv2 := (Classical.choose_spec (hhit t₂ ht₂')).2 v (by rw [← heq]; exact hv)
        by_contra hne
        have hpw := (List.nodup_flatMap.mp hval.1).2
        have hdisj : List.Disjoint [t₁.1, t₁.2.1, t₁.2.2] [t₂.1, t₂.2.1, t₂.2.2] := by
          have hget := List.pairwise_iff_getElem.mp hpw
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂'
          rcases Nat.lt_or_gt_of_ne (a := i) (b := j) (fun hij => hne (by subst hij; rfl)) with
            hlt | hgt
          · exact hget i j hi hj hlt
          · exact (hget j i hj hi hgt).symm
        exact hdisj hv1 hv2
  rw [List.toFinset_card_of_nodup hndP] at hle
  rw [p3Vertices_length]
  omega

/-! ### Polynomial-Time Certificates for `greedyMaximalP3` and `p3Vertices` -/

/-- Encoding of vertex triples `(u, v, w) : ℕ × ℕ × ℕ` as bitstrings. -/
abbrev encTriple : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

private lemma list_head?_eq_find?_true {α : Type*} (L : List α) :
    L.head? = L.find? (fun _ => true) := by
  cases L <;> rfl

@[fun_prop]
theorem computableInPolyTime_p3Vertices :
    ComputableInPolyTime p3Vertices (encList encTriple) (encList encNat) := by
  unfold p3Vertices
  refine ComputableInPolyTime.flatMapWithInput (id' (encIn := encList encTriple)) ?_
  have h1 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encList encTriple) encTriple) encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encList encTriple) encTriple) encNat := by fun_prop
  have h3 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encList encTriple) encTriple) encNat := by fun_prop
  exact (ComputableInPolyTime.cons encNat).comp
    (h1.prod ((ComputableInPolyTime.cons encNat).comp
      (h2.prod ((ComputableInPolyTime.cons encNat).comp (h3.prod (const []))))))

@[fun_prop]
theorem computableInPolyTime_findInducedP3 :
    ComputableInPolyTime (fun p : Graph × List ℕ => findInducedP3 p.1 p.2)
      (encPair encGraph (encList encNat)) (encOption encTriple) := by
  unfold findInducedP3
  let encP := encPair encGraph (encList encNat)
  have hrem : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.1.distinctVertices.filter fun x => !p.2.contains x)
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph (encList encNat))) ?_
    have hc : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2.contains q.2)
        (encPair encP encNat) encBool := by polytime
    exact bool_not.comp hc
  have htriples : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        let rem := p.1.distinctVertices.filter fun x => !p.2.contains x
        rem.flatMap fun u =>
          rem.flatMap fun v =>
            (rem.filter fun w =>
              decide (u ≠ w) && p.1.adjBool u v && p.1.adjBool v w && !p.1.adjBool u w).map
              fun w => (u, v, w))
      encP (encList encTriple) := by
    refine ComputableInPolyTime.flatMapWithInput hrem ?_
    refine ComputableInPolyTime.flatMapWithInput (hrem.comp (fst encP encNat)) ?_
    have hfilt : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
          (r.1.1.1.distinctVertices.filter fun x => !r.1.1.2.contains x).filter fun w =>
            decide (r.1.2 ≠ w) && r.1.1.1.adjBool r.1.2 r.2 &&
              r.1.1.1.adjBool r.2 w && !r.1.1.1.adjBool r.1.2 w)
        (encPair (encPair encP encNat) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (hrem.comp ((fst encP encNat).comp (fst (encPair encP encNat) encNat))) ?_
      have hG : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1)
          (encPair (encPair (encPair encP encNat) encNat) encNat) encGraph := by fun_prop
      have hu : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2)
          (encPair (encPair (encPair encP encNat) encNat) encNat) encNat := by fun_prop
      have hv : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
          (encPair (encPair (encPair encP encNat) encNat) encNat) encNat := by fun_prop
      have hw : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
          (encPair (encPair (encPair encP encNat) encNat) encNat) encNat := by fun_prop
      have hne : ComputableInPolyTime
          (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => decide (s.1.1.2 ≠ s.2))
          (encPair (encPair (encPair encP encNat) encNat) encNat) encBool := by polytime
      have h1 := Graph.computableInPolyTime_adjBool_comp hG hu hv
      have h2 := Graph.computableInPolyTime_adjBool_comp hG hv hw
      have h3 := Graph.computableInPolyTime_adjBool_comp hG hu hw
      exact bool_and.comp ((bool_and.comp ((bool_and.comp (hne.prod h1)).prod h2)).prod
        (bool_not.comp h3))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    fun_prop
  have hfindTrue : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (let rem := p.1.distinctVertices.filter fun x => !p.2.contains x
         rem.flatMap fun u =>
           rem.flatMap fun v =>
             (rem.filter fun w =>
               decide (u ≠ w) && p.1.adjBool u v && p.1.adjBool v w && !p.1.adjBool u w).map
               fun w => (u, v, w)).find? fun _ => true)
      encP (encOption encTriple) :=
    ComputableInPolyTime.findWithInput htriples (const true)
  exact hfindTrue.of_enc_eq fun p => congrArg (encOption encTriple) (list_head?_eq_find?_true _)

@[fun_prop]
theorem computableInPolyTime_greedyP3Step :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ × ℕ) => greedyP3Step p.1 p.2)
      (encPair encGraph (encList encTriple)) (encList encTriple) := by
  unfold greedyP3Step
  have hpair : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ × ℕ) => (p.1, p3Vertices p.2))
      (encPair encGraph (encList encTriple)) (encPair encGraph (encList encNat)) :=
    (fst encGraph (encList encTriple)).prod
      (computableInPolyTime_p3Vertices.comp (snd encGraph (encList encTriple)))
  have hfind : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ × ℕ) => findInducedP3 p.1 (p3Vertices p.2))
      (encPair encGraph (encList encTriple)) (encOption encTriple) :=
    (computableInPolyTime_findInducedP3.comp hpair).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun a : Graph × List (ℕ × ℕ × ℕ) =>
        (findInducedP3 a.1 (p3Vertices a.2)).elim a.2 (fun t => t :: a.2))
      (encPair encGraph (encList encTriple)) (encList encTriple) :=
    ComputableInPolyTime.optionElimWithInput hfind (snd encGraph (encList encTriple))
      (ComputableInPolyTime.cons' (snd (encPair encGraph (encList encTriple)) encTriple)
        ((snd encGraph (encList encTriple)).comp
          (fst (encPair encGraph (encList encTriple)) encTriple)))
  exact hstep.of_enc_eq fun p => by
    generalize findInducedP3 p.1 (p3Vertices p.2) = o
    cases o <;> rfl

private theorem length_encList_encTriple_le_of_valid {G : Graph} {P : List (ℕ × ℕ × ℕ)}
    (hval : IsValidP3Packing G P) :
    (encList encTriple P).length ≤ 6 * (encList encNat G.distinctVertices).length + 6 := by
  have hsub : (p3Vertices P).toFinset ⊆ G.distinctVertices.toFinset := by
    intro x hx
    rw [List.mem_toFinset, Graph.mem_distinctVertices]
    exact hval.2.1 x (List.mem_toFinset.mp hx)
  have hsum_v : ((p3Vertices P).map (fun a => 2 * (encNat a).length + 1)).sum ≤
      (encList encNat G.distinctVertices).length := by
    rw [length_encList]
    have h1 : ((p3Vertices P).map (fun a => 2 * (encNat a).length + 1)).sum =
        ∑ a ∈ (p3Vertices P).toFinset, (2 * (encNat a).length + 1) := by
      rw [← List.sum_toFinset _ hval.1]
    have h2 : (G.distinctVertices.map (fun a => 2 * (encNat a).length + 1)).sum =
        ∑ a ∈ G.distinctVertices.toFinset, (2 * (encNat a).length + 1) := by
      rw [← List.sum_toFinset _ G.nodup_distinctVertices]
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset hsub
  have hboundP : ∀ Q : List (ℕ × ℕ × ℕ),
      (encList encTriple Q).length ≤
        4 * ((p3Vertices Q).map (fun a => 2 * (encNat a).length + 1)).sum := by
    intro Q
    induction Q with
    | nil => simp
    | cons t tl ih =>
      simp only [length_encList, List.map_cons, List.sum_cons, p3Vertices, List.flatMap_cons,
        List.cons_append, List.nil_append] at ih ⊢
      have ht : (encTriple t).length =
          2 * (encNat t.1).length + 1 + (2 * (encNat t.2.1).length + 1 +
            (encNat t.2.2).length) := by
        simp [encTriple]
      omega
  have := hboundP P
  omega

@[fun_prop]
theorem computableInPolyTime_greedyMaximalP3 :
    ComputableInPolyTime greedyMaximalP3 encGraph (encList encTriple) := by
  unfold greedyMaximalP3
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp Graph.computableInPolyTime_distinctVertices
  have hsize : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => 6 * (encList encNat G.distinctVertices).length + 6) :=
    ((PolyBounded.const 6).mul Graph.computableInPolyTime_distinctVertices.polyBounded_length).add
      (PolyBounded.const 6)
  refine (ComputableInPolyTime.iterateWith_spec id' hcount (const [])
    computableInPolyTime_greedyP3Step
    (fun G _ P => IsValidP3Packing G P)
    (fun _ => ⟨List.nodup_nil, fun _ h => (by simp [p3Vertices] at h), fun _ h => (by cases h)⟩)
    (fun G _ _ _ hP => greedyP3Step_valid G hP)
    hsize
    (fun _ _ _ _ hP => length_encList_encTriple_le_of_valid hP)).1

end Papers.arxiv_2404_10023
