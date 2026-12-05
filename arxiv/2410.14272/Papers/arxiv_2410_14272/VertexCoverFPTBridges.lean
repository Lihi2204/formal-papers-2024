module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.VertexCoverFPTRuntime
public import Papers.arxiv_2410_14272.StructuralEF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Vertex-Cover ILP Bridges and Block-Partition Selection Identities

Helper bridges used by `Papers.arxiv_2410_14272.VertexCoverFPT` to establish the exact
equivalence between envy-free orientations of a graphical instance and feasibility of
`buildVCILPFrom`:

* `ValidCover`, `edgeEquiv`, `agentUtil_eq_sum_fin`, `agentMaxVal_eq_maxVal`,
  `typeMaxSelf_eq_maxVal`.
* Unified orientation utility decompositions `agentUtil_indep_eq_typeSelfUtil` and
  `agentUtil_cover_eq_sum_inS_add_cross`.
* Block-partition selection lemmas `selectStep_fold_mem`, `sum_selectStep_range`,
  `selectMaskForRank_eq_padded`, and `rank_bij_indep`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset Cslib Cslib.Complexity
open scoped BigOperators

section Bridges

/-- Valid deduplicated vertex cover `S` of `I.toCslibGraph` within `{0, …, I.numAgents - 1}`. -/
@[expose] def ValidCover (I : EncodedGraphicalInstance) (S : List ℕ) : Prop :=
  S.Nodup ∧ (∀ s ∈ S, s < I.numAgents) ∧ VertexCover.isCover I.toCslibGraph S = true

theorem validCover_findMinVertexCover (I : EncodedGraphicalInstance) :
    ValidCover I (findMinVertexCover I) :=
  let h := findMinVertexCover_spec I
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem validCover_edge_mem {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S) {e : WeightedEdge} (he : e ∈ I.edges) :
    e.u ∈ S ∨ e.v ∈ S := by
  have hu_lt : e.u < I.numAgents := (hwf.1 e he).1
  have hv_lt : e.v < I.numAgents := (hwf.1 e he).2.1
  have hne : e.u ≠ e.v := (hwf.1 e he).2.2
  have hcov := VertexCover.isCover_eq_true_iff.1 hS.2.2
  refine hcov e.u ?_ e.v ?_ ?_
  · simp [EncodedGraphicalInstance.toCslibGraph_vertices, hu_lt]
  · simp [EncodedGraphicalInstance.toCslibGraph_vertices, hv_lt]
  · rw [Graph.toSimpleGraph_adj]
    exact ⟨hne, Or.inl (List.mem_map.2 ⟨e, he, rfl⟩)⟩

theorem edge_unique_of_wellFormed {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {e₁ e₂ : WeightedEdge} (h₁ : e₁ ∈ I.edges) (h₂ : e₂ ∈ I.edges)
    (hsym : s(e₁.u, e₁.v) = s(e₂.u, e₂.v)) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hnd := List.nodup_iff_injective_getElem.1 hwf.2
  have hfin : (⟨i, by simpa using hi⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
      ⟨j, by simpa using hj⟩ := hnd (by simpa using hsym)
  have hij : i = j := congrArg Fin.val hfin
  subst hij
  rfl

private theorem find?_edge_of_mem {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {e : WeightedEdge} (he : e ∈ I.edges) {a b : ℕ} (hsym : s(e.u, e.v) = s(a, b)) :
    (I.edges.find? fun e' =>
      (decide (e'.u = a) && decide (e'.v = b)) ||
        (decide (e'.u = b) && decide (e'.v = a))) = some e := by
  let pred : WeightedEdge → Bool := fun e' =>
    (decide (e'.u = a) && decide (e'.v = b)) || (decide (e'.u = b) && decide (e'.v = a))
  have hpred_iff : ∀ e' : WeightedEdge, pred e' = true ↔ s(e'.u, e'.v) = s(a, b) := fun e' => by
    simp [pred]
  have hsome : (I.edges.find? pred).isSome :=
    List.find?_isSome.2 ⟨e, he, (hpred_iff e).2 hsym⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hsome
  have hmem' := List.mem_of_find?_eq_some he'
  have hsym' := (hpred_iff e').1 (List.find?_some he')
  have heq := edge_unique_of_wellFormed hwf hmem' he (hsym'.trans hsym.symm)
  simpa [heq] using he'

theorem edgeValBetween_of_mem {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {e : WeightedEdge} (he : e ∈ I.edges) :
    edgeValBetween I e.u e.v = some (e.valU, e.valV) ∧
    edgeValBetween I e.v e.u = some (e.valV, e.valU) := by
  have hne : e.u ≠ e.v := (hwf.1 e he).2.2
  constructor
  · rw [edgeValBetween_eq]
    rw [find?_edge_of_mem hwf he rfl]
    simp
  · rw [edgeValBetween_eq]
    rw [find?_edge_of_mem hwf he (Sym2.eq_swap)]
    simp [hne]

theorem edgeValBetween_eq_some_iff {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {a b valA valB : ℕ} :
    edgeValBetween I a b = some (valA, valB) ↔
      ∃ e ∈ I.edges,
        (e.u = a ∧ e.v = b ∧ e.valU = valA ∧ e.valV = valB) ∨
        (e.u = b ∧ e.v = a ∧ e.valV = valA ∧ e.valU = valB) := by
  constructor
  · intro h
    rw [edgeValBetween_eq] at h
    cases hfind : I.edges.find? _ with
    | none => rw [hfind] at h; cases h
    | some e =>
      rw [hfind] at h
      have he := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpred
      by_cases hua : e.u = a
      · simp only [hua, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        have hvb : e.v = b := by
          rcases hpred with ⟨_, hv⟩ | ⟨hub, hva⟩
          · exact hv
          · exfalso; exact (hwf.1 e he).2.2 (hua.trans hva.symm)
        exact ⟨e, he, Or.inl ⟨hua, hvb, h.1, h.2⟩⟩
      · simp only [hua, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rcases hpred with ⟨hu, _⟩ | ⟨hub, hva⟩
        · exact absurd hu hua
        · exact ⟨e, he, Or.inr ⟨hub, hva, h.1, h.2⟩⟩
  · rintro ⟨e, he, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact (edgeValBetween_of_mem hwf he).1
    · exact (edgeValBetween_of_mem hwf he).2

/-- Bijection between indices of `I.edges` and the edge set of `I.toGraphicalInstance.graph`. -/
@[expose] noncomputable def edgeEquiv {I : EncodedGraphicalInstance} (hwf : I.WellFormed) :
    Fin I.edges.length ≃ I.toGraphicalInstance.graph.edgeSet :=
  Equiv.ofBijective
    (fun idx =>
      let e := I.edges[idx.val]
      let h := hwf.1 e (List.getElem_mem idx.isLt)
      ⟨s(⟨e.u, h.1⟩, ⟨e.v, h.2.1⟩),
        (I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)).1⟩)
    ⟨by
      intro i j hij
      have hsym :
          s(I.edges[i.val].u, I.edges[i.val].v) = s(I.edges[j.val].u, I.edges[j.val].v) := by
        have hval := congrArg (fun p : I.toGraphicalInstance.graph.edgeSet => p.1.map Fin.val) hij
        simpa using hval
      have hnd := List.nodup_iff_injective_getElem.1 hwf.2
      have hfin : (⟨i.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
          ⟨j.val, by simp⟩ := hnd (by simpa using hsym)
      exact Fin.ext (by simpa using congrArg Fin.val hfin),
    by
      rintro ⟨p, hp⟩
      refine Sym2.ind (fun a b hab => ?_) p hp
      obtain ⟨_, e, he, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      change s((⟨I.edges[i].u, _⟩ : Fin I.numAgents), ⟨I.edges[i].v, _⟩) = s(a, b)
      rw [Sym2.eq_iff] at hsym ⊢
      rcases hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Fin.ext hu, Fin.ext hv⟩
      · exact Or.inr ⟨Fin.ext hu, Fin.ext hv⟩⟩

theorem val_edgeEquiv {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (idx : Fin I.edges.length) (i : Fin I.numAgents) :
    I.toGraphicalInstance.val i (edgeEquiv hwf idx).1 =
      if I.edges[idx.val].u = i.val then I.edges[idx.val].valU
      else if I.edges[idx.val].v = i.val then I.edges[idx.val].valV
      else 0 := by
  have he := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
  change I.toGraphicalInstance.val i s(⟨I.edges[idx.val].u, _⟩, ⟨I.edges[idx.val].v, _⟩) = _
  by_cases hu : I.edges[idx.val].u = i.val
  · have hfi : i = ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩ :=
      Fin.ext hu.symm
    rw [ite_eq_left hu, hfi]
    exact he.2.1
  · by_cases hv : I.edges[idx.val].v = i.val
    · have hfi : i = ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩ :=
        Fin.ext hv.symm
      rw [ite_eq_right hu, ite_eq_left hv, hfi]
      exact he.2.2
    · rw [ite_eq_right hu, ite_eq_right hv]
      refine I.toGraphicalInstance.val_eq_zero_of_notMem i _ ?_
      intro hmem
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact hu (congrArg Fin.val h1).symm
      · exact hv (congrArg Fin.val h2).symm

theorem agentUtil_eq_sum_fin {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (φ : I.toGraphicalInstance.Allocation) (i : Fin I.numAgents) :
    I.toGraphicalInstance.agentUtil φ i =
      ∑ idx : Fin I.edges.length,
        if φ (edgeEquiv hwf idx) = i then
          (if I.edges[idx.val].u = i.val then I.edges[idx.val].valU
           else if I.edges[idx.val].v = i.val then I.edges[idx.val].valV
           else 0)
        else 0 := by
  rw [I.toGraphicalInstance.agentUtil_eq, I.toGraphicalInstance.bundleUtil_eq_sum]
  have hsub : I.toGraphicalInstance.bundle φ i = Finset.univ.filter (fun e => φ e = i) := by
    ext e
    simp [GraphicalInstance.mem_bundle]
  rw [hsub, Finset.sum_filter]
  rw [← Equiv.sum_comp (edgeEquiv hwf)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [val_edgeEquiv hwf idx i]

theorem list_sum_map_eq_sum_fin {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ j : Fin l.length, f l[j.val] := by
  have heq : l.map f = List.ofFn fun j : Fin l.length => f l[j.val] := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [heq, List.sum_ofFn]

theorem typeSelfUtil_eq_sum_fin (I : EncodedGraphicalInstance) (S : List ℕ) (v mask : ℕ) :
    typeSelfUtil (agentType I S v) mask =
      ∑ j : Fin S.length,
        if mask.testBit j.val then
          match edgeValBetween I v S[j.val] with | none => 0 | some p => p.1
        else 0 := by
  rw [typeSelfUtil_eq]
  rw [list_sum_map_eq_sum_fin]
  have hlen : (agentType I S v).zipIdx.length = S.length := by simp [agentType_eq]
  refine Finset.sum_bij (fun j _ => ⟨j.val, hlen ▸ j.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun j _ => ?_
  have hj : j.val < S.length := hlen ▸ j.isLt
  have hget : (agentType I S v).zipIdx[j.val] = (edgeValBetween I v S[j.val], j.val) := by
    simp [agentType_eq]
  rw [hget]
  cases edgeValBetween I v S[j.val] <;> simp

private theorem agentMaxVal_fold_spec (l : List WeightedEdge) (a init : ℕ) :
    let res := l.foldl (fun acc e =>
      if decide (e.u = a) then (if decide (acc ≤ e.valU) then e.valU else acc)
      else if decide (e.v = a) then (if decide (acc ≤ e.valV) then e.valV else acc)
      else acc) init
    init ≤ res ∧
    (∀ e ∈ l, (e.u = a → e.valU ≤ res) ∧ (e.u ≠ a → e.v = a → e.valV ≤ res)) ∧
    (res = init ∨ ∃ e ∈ l, (e.u = a ∧ res = e.valU) ∨ (e.u ≠ a ∧ e.v = a ∧ res = e.valV)) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons e es ih =>
    let init' :=
      if decide (e.u = a) then (if decide (init ≤ e.valU) then e.valU else init)
      else if decide (e.v = a) then (if decide (init ≤ e.valV) then e.valV else init)
      else init
    obtain ⟨h1, h2, h3⟩ := ih init'
    have hinit_le : init ≤ init' := by
      dsimp only [init']; simp only [decide_eq_true_eq]; split_ifs <;> omega
    refine ⟨hinit_le.trans h1, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he''
      · refine ⟨fun hu => ?_, fun hnu hv => ?_⟩
        · have hle : e'.valU ≤ init' := by
            dsimp only [init']; simp only [hu, decide_true, ↓reduceIte, decide_eq_true_eq]
            split_ifs <;> omega
          exact hle.trans h1
        · have hle : e'.valV ≤ init' := by
            dsimp only [init']
            simp only [hnu, hv, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte,
              decide_eq_true_eq]
            split_ifs <;> omega
          exact hle.trans h1
      · exact h2 e' he''
    · rcases h3 with hres | ⟨e', he', hex⟩
      · by_cases hu : e.u = a
        · by_cases hle : init ≤ e.valU
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨hu, by simpa [init', hu, hle] using hres⟩⟩
          · exact Or.inl (by simpa [init', hu, hle] using hres)
        · by_cases hv : e.v = a
          · by_cases hle : init ≤ e.valV
            · exact Or.inr ⟨e, List.mem_cons_self,
                Or.inr ⟨hu, hv, by simpa [init', hu, hv, hle] using hres⟩⟩
            · exact Or.inl (by simpa [init', hu, hv, hle] using hres)
          · exact Or.inl (by simpa [init', hu, hv] using hres)
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hex⟩

theorem agentMaxVal_eq_maxVal {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {a : ℕ} (ha : a < I.numAgents) :
    agentMaxVal I a = I.toGraphicalInstance.maxVal ⟨a, ha⟩ := by
  obtain ⟨_, hge, hach⟩ := agentMaxVal_fold_spec I.edges a 0
  apply le_antisymm
  · rcases hach with h0 | ⟨e, he, ⟨hu, hval⟩ | ⟨_, hv, hval⟩⟩
    · rw [agentMaxVal_eq, h0]; exact Nat.zero_le _
    · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
      have hle := I.toGraphicalInstance.val_le_maxVal ⟨a, ha⟩ (edgeEquiv hwf ⟨idx, hi⟩)
      rw [val_edgeEquiv hwf ⟨idx, hi⟩ ⟨a, ha⟩, ite_eq_left hu] at hle
      rw [agentMaxVal_eq, hval]
      exact hle
    · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
      have hne : I.edges[idx].u ≠ a := by
        have := (hwf.1 _ (List.getElem_mem hi)).2.2; omega
      have hle := I.toGraphicalInstance.val_le_maxVal ⟨a, ha⟩ (edgeEquiv hwf ⟨idx, hi⟩)
      rw [val_edgeEquiv hwf ⟨idx, hi⟩ ⟨a, ha⟩, ite_eq_right hne, ite_eq_left hv] at hle
      rw [agentMaxVal_eq, hval]
      exact hle
  · rcases Nat.eq_zero_or_pos (I.toGraphicalInstance.maxVal ⟨a, ha⟩) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨e0, he0⟩ := I.toGraphicalInstance.exists_val_eq_maxVal hpos
      obtain ⟨idx, rfl⟩ := (edgeEquiv hwf).surjective e0
      rw [val_edgeEquiv hwf idx ⟨a, ha⟩] at he0
      have hmem := List.getElem_mem idx.isLt
      rw [← he0]
      split_ifs with hu hv
      · exact (hge _ hmem).1 hu
      · exact (hge _ hmem).2 hu hv
      · exact Nat.zero_le _

private theorem typeMaxSelf_fold_spec (τ : AgentType) (init : ℕ) :
    let res := τ.foldl (fun acc o =>
      o.elim acc fun p => if decide (acc ≤ p.1) then p.1 else acc) init
    init ≤ res ∧
    (∀ p, some p ∈ τ → p.1 ≤ res) ∧
    (res = init ∨ ∃ p, some p ∈ τ ∧ res = p.1) := by
  induction τ generalizing init with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons o os ih =>
    let init' := o.elim init fun p => if decide (init ≤ p.1) then p.1 else init
    obtain ⟨h1, h2, h3⟩ := ih init'
    have hinit_le : init ≤ init' := by
      cases o with
      | none => exact le_rfl
      | some p =>
        dsimp only [init', Option.elim]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    refine ⟨hinit_le.trans h1, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with heq | hmem
      · subst heq
        have hle : p.1 ≤ init' := by
          dsimp only [init', Option.elim]; simp only [decide_eq_true_eq]; split_ifs <;> omega
        exact hle.trans h1
      · exact h2 p hmem
    · rcases h3 with hres | ⟨p, hp, hval⟩
      · cases o with
        | none => exact Or.inl hres
        | some p =>
          by_cases hle : init ≤ p.1
          · exact Or.inr ⟨p, List.mem_cons_self, by simpa [init', hle] using hres⟩
          · exact Or.inl (by simpa [init', hle] using hres)
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hval⟩

private theorem typeMaxSelf_eq_foldl (τ : AgentType) :
    typeMaxSelf τ = τ.foldl (fun acc o =>
      o.elim acc fun p => if decide (acc ≤ p.1) then p.1 else acc) 0 := by
  rw [typeMaxSelf_eq]
  congr 1
  funext acc o
  cases o <;> rfl

theorem typeMaxSelf_eq_maxVal {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S) {v : ℕ} (hv : v ∈ indepAgents I S) :
    typeMaxSelf (agentType I S v) =
      I.toGraphicalInstance.maxVal ⟨v, by
        have h := (List.mem_filter.1 hv).1; exact List.mem_range.1 h⟩ := by
  have hv_lt : v < I.numAgents := List.mem_range.1 (List.mem_filter.1 hv).1
  have hv_notS : v ∉ S := by
    have h := (List.mem_filter.1 hv).2; simpa using h
  rw [← agentMaxVal_eq_maxVal hwf hv_lt]
  obtain ⟨_, hge_t, hach_t⟩ := typeMaxSelf_fold_spec (agentType I S v) 0
  obtain ⟨_, hge_a, hach_a⟩ := agentMaxVal_fold_spec I.edges v 0
  rw [typeMaxSelf_eq_foldl]
  apply le_antisymm
  · rcases hach_t with h0 | ⟨p, hp, hval⟩
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨s, _, hse⟩ := List.mem_map.1 hp
      obtain ⟨e, he, ⟨hu, _, hvalU, _⟩ | ⟨_, hv', hvalV, _⟩⟩ :=
        (edgeValBetween_eq_some_iff hwf).1 hse
      · rw [hval, ← hvalU, agentMaxVal_eq]; exact (hge_a e he).1 hu
      · have hne : e.u ≠ v := by have := (hwf.1 e he).2.2; omega
        rw [hval, ← hvalV, agentMaxVal_eq]; exact (hge_a e he).2 hne hv'
  · rcases hach_a with h0 | ⟨e, he, ⟨hu, hval⟩ | ⟨_, hv', hval⟩⟩
    · rw [agentMaxVal_eq, h0]; exact Nat.zero_le _
    · have hother : e.v ∈ S := (validCover_edge_mem hwf hS he).resolve_left (hu ▸ hv_notS)
      have hmem : some (e.valU, e.valV) ∈ agentType I S v :=
        List.mem_map.2 ⟨e.v, hother, hu ▸ (edgeValBetween_of_mem hwf he).1⟩
      rw [agentMaxVal_eq, hval]
      exact hge_t (e.valU, e.valV) hmem
    · have hother : e.u ∈ S := (validCover_edge_mem hwf hS he).resolve_right (hv' ▸ hv_notS)
      have hmem : some (e.valV, e.valU) ∈ agentType I S v :=
        List.mem_map.2 ⟨e.u, hother, hv' ▸ (edgeValBetween_of_mem hwf he).2⟩
      rw [agentMaxVal_eq, hval]
      exact hge_t (e.valV, e.valU) hmem

/-- Unified independent-set utility identity: if `φ` matches `mask` on all edges incident to
`v ∈ indepAgents I S`, then `agentUtil φ v = typeSelfUtil (agentType I S v) mask`. -/
theorem agentUtil_indep_eq_typeSelfUtil {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S)
    {φ : I.toGraphicalInstance.Allocation} {v mask : ℕ} (hv : v ∈ indepAgents I S)
    (hmatch : ∀ (idx : Fin I.edges.length) (j : Fin S.length),
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, S[j.val]) →
      ((φ (edgeEquiv hwf idx)).val = v ↔ mask.testBit j.val = true)) :
    let hv_lt : v < I.numAgents := List.mem_range.1 (List.mem_filter.1 hv).1
    I.toGraphicalInstance.agentUtil φ ⟨v, hv_lt⟩ = typeSelfUtil (agentType I S v) mask := by
  intro hv_lt
  have hv_notS : v ∉ S := by have := (List.mem_filter.1 hv).2; simpa using this
  rw [agentUtil_eq_sum_fin hwf φ ⟨v, hv_lt⟩, typeSelfUtil_eq_sum_fin]
  let sL := Finset.univ.filter fun idx : Fin I.edges.length =>
    I.edges[idx.val].u = v ∨ I.edges[idx.val].v = v
  let sR := Finset.univ.filter fun j : Fin S.length => (edgeValBetween I v S[j.val]).isSome
  have hLHS : ∑ idx : Fin I.edges.length,
      (if φ (edgeEquiv hwf idx) = ⟨v, hv_lt⟩ then
        if I.edges[idx.val].u = v then I.edges[idx.val].valU
        else if I.edges[idx.val].v = v then I.edges[idx.val].valV else 0
      else 0) =
      ∑ idx ∈ sL,
        (if φ (edgeEquiv hwf idx) = ⟨v, hv_lt⟩ then
          if I.edges[idx.val].u = v then I.edges[idx.val].valU
          else if I.edges[idx.val].v = v then I.edges[idx.val].valV else 0
        else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
    simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    simp [hnot.1, hnot.2]
  have hRHS : ∑ j : Fin S.length,
      (if mask.testBit j.val then
        match edgeValBetween I v S[j.val] with | none => 0 | some p => p.1
      else 0) =
      ∑ j ∈ sR,
        (if mask.testBit j.val then
          match edgeValBetween I v S[j.val] with | none => 0 | some p => p.1
        else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
      not_exists] at hnot
    cases h : edgeValBetween I v S[j.val] with
    | none => simp
    | some p => exact absurd h (hnot p)
  rw [hLHS, hRHS]
  let otherEnd : Fin I.edges.length → ℕ := fun idx =>
    if I.edges[idx.val].u = v then I.edges[idx.val].v else I.edges[idx.val].u
  have hother_mem : ∀ idx ∈ sL, otherEnd idx ∈ S := fun idx hidx => by
    have hor := (Finset.mem_filter.1 hidx).2
    have hmem := List.getElem_mem idx.isLt
    dsimp only [otherEnd]
    split_ifs with hu
    · exact (validCover_edge_mem hwf hS hmem).resolve_left (hu ▸ hv_notS)
    · exact (validCover_edge_mem hwf hS hmem).resolve_right ((hor.resolve_left hu) ▸ hv_notS)
  refine Finset.sum_bij (fun idx hidx =>
      ⟨S.idxOf (otherEnd idx), List.idxOf_lt_length_of_mem (hother_mem idx hidx)⟩)
    (fun idx hidx => ?_) (fun idx₁ h₁ idx₂ h₂ hEq => ?_) (fun j hj => ?_) (fun idx hidx => ?_)
  · simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and]
    have hor := (Finset.mem_filter.1 hidx).2
    have hmem := List.getElem_mem idx.isLt
    have hidx_lt := List.idxOf_lt_length_of_mem (hother_mem idx hidx)
    have hget : S[S.idxOf (otherEnd idx)]'hidx_lt = otherEnd idx := List.getElem_idxOf hidx_lt
    rw [hget]
    dsimp only [otherEnd]
    split_ifs with hu
    · have h1 := (edgeValBetween_of_mem hwf hmem).1
      rw [hu] at h1
      rw [h1]; rfl
    · have hv' : I.edges[idx.val].v = v := hor.resolve_left hu
      have h2 := (edgeValBetween_of_mem hwf hmem).2
      rw [hv'] at h2
      rw [h2]; rfl
  · have hor₁ := (Finset.mem_filter.1 h₁).2
    have hor₂ := (Finset.mem_filter.1 h₂).2
    have hidx_eq : S.idxOf (otherEnd idx₁) = S.idxOf (otherEnd idx₂) := congrArg Fin.val hEq
    have hother_eq : otherEnd idx₁ = otherEnd idx₂ := by
      have hg₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hother_mem idx₁ h₁))
      have hg₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hother_mem idx₂ h₂))
      rw [← hg₁, ← hg₂]; congr 1
    have hsym₁ : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) = s(v, otherEnd idx₁) := by
      dsimp only [otherEnd]; split_ifs with hu
      · rw [hu]
      · rw [hor₁.resolve_left hu, Sym2.eq_swap]
    have hsym₂ : s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) = s(v, otherEnd idx₂) := by
      dsimp only [otherEnd]; split_ifs with hu
      · rw [hu]
      · rw [hor₂.resolve_left hu, Sym2.eq_swap]
    have hsym : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) =
        s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) := by
      rw [hsym₁, hsym₂, hother_eq]
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨idx₁.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨idx₂.val, by simp⟩ := hnd (by simpa using hsym)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj
    obtain ⟨⟨valA, valB⟩, hsome⟩ := hj
    obtain ⟨e, he, ⟨hu, hv', _, _⟩ | ⟨hu, hv', _, _⟩⟩ := (edgeValBetween_eq_some_iff hwf).1 hsome
    · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
      refine ⟨⟨idx, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hu⟩, Fin.ext ?_⟩
      simp only [otherEnd, hu, ↓reduceIte, hv']
      exact List.Nodup.idxOf_getElem hS.1 j.val j.isLt
    · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
      have hne : I.edges[idx].u ≠ v := by have := (hwf.1 _ he).2.2; omega
      refine ⟨⟨idx, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hv'⟩, Fin.ext ?_⟩
      dsimp only [otherEnd]
      rw [ite_eq_right hne, hu]
      exact List.Nodup.idxOf_getElem hS.1 j.val j.isLt
  · have hor := (Finset.mem_filter.1 hidx).2
    have hmem := List.getElem_mem idx.isLt
    let jFin : Fin S.length :=
      ⟨S.idxOf (otherEnd idx), List.idxOf_lt_length_of_mem (hother_mem idx hidx)⟩
    have hj_get : S[jFin.val] = otherEnd idx := List.getElem_idxOf _
    have hsym : s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, S[jFin.val]) := by
      rw [hj_get]; dsimp only [otherEnd]
      split_ifs with hu
      · rw [hu]
      · rw [hor.resolve_left hu, Sym2.eq_swap]
    have hiff : φ (edgeEquiv hwf idx) = ⟨v, hv_lt⟩ ↔ mask.testBit jFin.val = true := by
      rw [Fin.ext_iff]; exact hmatch idx jFin hsym
    change (if φ (edgeEquiv hwf idx) = ⟨v, hv_lt⟩ then _ else 0) =
      (if mask.testBit jFin.val = true then
        match edgeValBetween I v S[jFin.val] with | none => 0 | some p => p.1
      else 0)
    simp only [hiff, hj_get]
    split_ifs with hbit hu hv'
    · have h1 := (edgeValBetween_of_mem hwf hmem).1
      rw [hu] at h1
      dsimp only [otherEnd]; rw [ite_eq_left hu, h1]
    · have h2 := (edgeValBetween_of_mem hwf hmem).2
      rw [hv'] at h2
      dsimp only [otherEnd]; rw [ite_eq_right hu, h2]
    · exfalso; rcases hor with h1 | h2 <;> [exact hu h1; exact hv' h2]
    · rfl

/-- Unified vertex-cover utility identity: if `φ` is an orientation matching `yVal` on `edgesInS`
and `maskFn` on cross-edges between `indepAgents` and `S`, then `S[j]`'s utility splits into its
`E(S)` utility plus `∑_{v ∈ indepAgents I S} crossUtil j (agentType I S v) (maskFn v)`. -/
theorem agentUtil_cover_eq_sum_inS_add_cross {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S)
    {φ : I.toGraphicalInstance.Allocation} (hor : I.toGraphicalInstance.IsOrientation φ)
    {j : Fin S.length} (maskFn : ℕ → ℕ)
    (hcross : ∀ (idx : Fin I.edges.length) (v : ℕ), v ∈ indepAgents I S →
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, S[j.val]) →
      ((φ (edgeEquiv hwf idx)).val = v ↔ (maskFn v).testBit j.val = true))
    (yVal : Fin (edgesInS I S).length → Bool)
    (hinS : ∀ (idx : Fin I.edges.length) (q : Fin (edgesInS I S).length),
      I.edges[idx.val] = (edgesInS I S)[q.val] →
      ((φ (edgeEquiv hwf idx)).val = I.edges[idx.val].u ↔ yVal q = true)) :
    let hs_lt : S[j.val] < I.numAgents := hS.2.1 S[j.val] (List.getElem_mem j.isLt)
    I.toGraphicalInstance.agentUtil φ ⟨S[j.val], hs_lt⟩ =
      (∑ q : Fin (edgesInS I S).length,
        if (edgesInS I S)[q.val].u = S[j.val] then
          if yVal q then (edgesInS I S)[q.val].valU else 0
        else if (edgesInS I S)[q.val].v = S[j.val] then
          if yVal q then 0 else (edgesInS I S)[q.val].valV
        else 0) +
      ∑ v ∈ (indepAgents I S).toFinset, crossUtil j.val (agentType I S v) (maskFn v) := by
  intro hs_lt
  set s := S[j.val]
  rw [agentUtil_eq_sum_fin hwf φ ⟨s, hs_lt⟩]
  let fEdge : Fin I.edges.length → ℕ := fun idx =>
    if φ (edgeEquiv hwf idx) = ⟨s, hs_lt⟩ then
      if I.edges[idx.val].u = s then I.edges[idx.val].valU
      else if I.edges[idx.val].v = s then I.edges[idx.val].valV else 0
    else 0
  have hpart : ∑ idx : Fin I.edges.length, fEdge idx =
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin I.edges.length =>
          I.edges[idx.val].u ∈ S ∧ I.edges[idx.val].v ∈ S), fEdge idx) +
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin I.edges.length =>
          ¬(I.edges[idx.val].u ∈ S ∧ I.edges[idx.val].v ∈ S)), fEdge idx) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  congr 1
  · have hnd_I : I.edges.Nodup := List.Nodup.of_map (fun e : WeightedEdge => s(e.u, e.v)) hwf.2
    have hnd_eS : (edgesInS I S).Nodup := hnd_I.filter _
    refine Finset.sum_bij
      (fun idx hidx => by
        have hmem : I.edges[idx.val] ∈ edgesInS I S := by
          have hb := (Finset.mem_filter.1 hidx).2
          exact List.mem_filter.2 ⟨List.getElem_mem idx.isLt, by simp [hb.1, hb.2]⟩
        exact ⟨(edgesInS I S).idxOf I.edges[idx.val], List.idxOf_lt_length_of_mem hmem⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun idx₁ h₁ idx₂ h₂ hEq => by
        have hmem₁ : I.edges[idx₁.val] ∈ edgesInS I S :=
          List.mem_filter.2 ⟨List.getElem_mem idx₁.isLt, by
            have hb := (Finset.mem_filter.1 h₁).2; simp [hb.1, hb.2]⟩
        have hmem₂ : I.edges[idx₂.val] ∈ edgesInS I S :=
          List.mem_filter.2 ⟨List.getElem_mem idx₂.isLt, by
            have hb := (Finset.mem_filter.1 h₂).2; simp [hb.1, hb.2]⟩
        have hget : I.edges[idx₁.val] = I.edges[idx₂.val] := by
          rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem₁),
            ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem₂)]
          congr 1; exact congrArg Fin.val hEq
        exact (List.nodup_iff_injective_getElem.1 hnd_I) hget)
      (fun q _ => by
        have hmem_I : (edgesInS I S)[q.val] ∈ I.edges :=
          (List.mem_filter.1 (List.getElem_mem q.isLt)).1
        have hfilt := (List.mem_filter.1 (List.getElem_mem q.isLt)).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
        obtain ⟨idx, hi, hEq⟩ := List.getElem_of_mem hmem_I
        refine ⟨⟨idx, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [hEq] using hfilt⟩,
          Fin.ext ?_⟩
        dsimp only
        rw [hEq]
        exact List.Nodup.idxOf_getElem hnd_eS q.val q.isLt)
      (fun idx hidx => by
        have hmem : I.edges[idx.val] ∈ edgesInS I S := by
          have hb := (Finset.mem_filter.1 hidx).2
          exact List.mem_filter.2 ⟨List.getElem_mem idx.isLt, by simp [hb.1, hb.2]⟩
        let q : Fin (edgesInS I S).length :=
          ⟨(edgesInS I S).idxOf I.edges[idx.val], List.idxOf_lt_length_of_mem hmem⟩
        have hq_eq : (edgesInS I S)[q.val] = I.edges[idx.val] := List.getElem_idxOf _
        have hy := hinS idx q hq_eq.symm
        have hne : I.edges[idx.val].u ≠ I.edges[idx.val].v :=
          (hwf.1 _ (List.getElem_mem idx.isLt)).2.2
        have hor_e : (φ (edgeEquiv hwf idx)).val = I.edges[idx.val].u ∨
            (φ (edgeEquiv hwf idx)).val = I.edges[idx.val].v := by
          have hmem_e := (I.toGraphicalInstance.isOrientation_iff.1 hor) (edgeEquiv hwf idx)
          change φ (edgeEquiv hwf idx) ∈
            s((⟨I.edges[idx.val].u, _⟩ : Fin I.numAgents), ⟨I.edges[idx.val].v, _⟩) at hmem_e
          simp only [Sym2.mem_iff] at hmem_e
          exact hmem_e.imp (congrArg Fin.val) (congrArg Fin.val)
        dsimp only [fEdge]
        change (if φ (edgeEquiv hwf idx) = ⟨s, hs_lt⟩ then _ else 0) =
          (if (edgesInS I S)[q.val].u = s then
            if yVal q = true then (edgesInS I S)[q.val].valU else 0
          else if (edgesInS I S)[q.val].v = s then
            if yVal q = true then 0 else (edgesInS I S)[q.val].valV
          else 0)
        rw [hq_eq]
        by_cases hu : I.edges[idx.val].u = s
        · rw [ite_eq_left hu, ite_eq_left hu]
          have hiff : φ (edgeEquiv hwf idx) = ⟨s, hs_lt⟩ ↔ yVal q = true := by
            rw [Fin.ext_iff]; dsimp only; rw [← hu]; exact hy
          split_ifs with h1 h2 h3
          · rfl
          · exact absurd (hiff.1 h1) h2
          · exact absurd (hiff.2 h3) h1
          · rfl
        · rw [ite_eq_right hu, ite_eq_right hu]
          by_cases hv : I.edges[idx.val].v = s
          · rw [ite_eq_left hv, ite_eq_left hv]
            have hiff : φ (edgeEquiv hwf idx) = ⟨s, hs_lt⟩ ↔ yVal q = false := by
              rw [Fin.ext_iff]; dsimp only; rw [← hv]
              constructor
              · intro heq
                cases hyb : yVal q
                · rfl
                · exfalso; exact hne ((hy.2 hyb).symm.trans heq)
              · intro hyf
                rcases hor_e with h1 | h2
                · exfalso; have := hy.1 h1; rw [hyf] at this; cases this
                · exact h2
            cases hyb : yVal q
            · simp only [Bool.false_eq_true, ↓reduceIte, hiff, hyb]
            · simp only [↓reduceIte, hiff, hyb, Bool.true_eq_false]
          · rw [ite_eq_right hv, ite_eq_right hv]; split_ifs <;> rfl)
  · let sL := Finset.univ.filter fun idx : Fin I.edges.length =>
      ¬(I.edges[idx.val].u ∈ S ∧ I.edges[idx.val].v ∈ S) ∧
        (I.edges[idx.val].u = s ∨ I.edges[idx.val].v = s)
    let sR := (indepAgents I S).toFinset.filter fun v => (edgeValBetween I v s).isSome
    have hL_sub : (∑ idx ∈ Finset.univ.filter (fun idx : Fin I.edges.length =>
          ¬(I.edges[idx.val].u ∈ S ∧ I.edges[idx.val].v ∈ S)), fEdge idx) =
        ∑ idx ∈ sL, fEdge idx := by
      symm
      refine Finset.sum_subset (fun idx h => by
        simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1)
        fun idx h1 h2 => ?_
      simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hnot : I.edges[idx.val].u ≠ s ∧ I.edges[idx.val].v ≠ s := by tauto
      simp [fEdge, hnot.1, hnot.2]
    have hR_sub : (∑ v ∈ (indepAgents I S).toFinset, crossUtil j.val (agentType I S v) (maskFn v)) =
        ∑ v ∈ sR, crossUtil j.val (agentType I S v) (maskFn v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
      simp only [sR, Finset.mem_filter, hv, true_and, Option.isSome_iff_exists, not_exists] at hnot
      rw [crossUtil_eq]
      have hget : (agentType I S v).getD j.val none = edgeValBetween I v s := by
        rw [agentType_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
      rw [hget]
      cases h : edgeValBetween I v s with
      | none => simp
      | some p => exact absurd h (hnot p)
    rw [hL_sub, hR_sub]
    refine Finset.sum_bij
      (fun idx _ => if I.edges[idx.val].u = s then I.edges[idx.val].v else I.edges[idx.val].u)
      (fun idx hidx => ?_) (fun idx₁ h₁ idx₂ h₂ hEq => ?_) (fun v hv => ?_) (fun idx hidx => ?_)
    · simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      obtain ⟨hnotboth, hor_s⟩ := hidx
      have hmem := List.getElem_mem idx.isLt
      have hs_mem : s ∈ S := List.getElem_mem j.isLt
      simp only [sR, Finset.mem_filter, List.mem_toFinset]
      split_ifs with hu
      · have hv_notS : I.edges[idx.val].v ∉ S := fun hvS => hnotboth ⟨hu ▸ hs_mem, hvS⟩
        refine ⟨List.mem_filter.2 ⟨List.mem_range.2 (hwf.1 _ hmem).2.1, by simp [hv_notS]⟩, ?_⟩
        rw [← hu, (edgeValBetween_of_mem hwf hmem).2]; rfl
      · have hv_eq : I.edges[idx.val].v = s := hor_s.resolve_left hu
        have hu_notS : I.edges[idx.val].u ∉ S := fun huS => hnotboth ⟨huS, hv_eq ▸ hs_mem⟩
        refine ⟨List.mem_filter.2 ⟨List.mem_range.2 (hwf.1 _ hmem).1, by simp [hu_notS]⟩, ?_⟩
        rw [← hv_eq, (edgeValBetween_of_mem hwf hmem).1]; rfl
    · simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hsym₁ : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) =
          s(s, if I.edges[idx₁.val].u = s then I.edges[idx₁.val].v else I.edges[idx₁.val].u) := by
        split_ifs with hu
        · rw [hu]
        · rw [h₁.2.resolve_left hu, Sym2.eq_swap]
      have hsym₂ : s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) =
          s(s, if I.edges[idx₂.val].u = s then I.edges[idx₂.val].v else I.edges[idx₂.val].u) := by
        split_ifs with hu
        · rw [hu]
        · rw [h₂.2.resolve_left hu, Sym2.eq_swap]
      have hsym : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) =
          s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) := by rw [hsym₁, hsym₂, hEq]
      have hnd := List.nodup_iff_injective_getElem.1 hwf.2
      have hfin : (⟨idx₁.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
          ⟨idx₂.val, by simp⟩ := hnd (by simpa using hsym)
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · simp only [sR, Finset.mem_filter, List.mem_toFinset, Option.isSome_iff_exists] at hv
      obtain ⟨hv_ind, ⟨valA, valB⟩, hsome⟩ := hv
      have hv_notS : v ∉ S := by have := (List.mem_filter.1 hv_ind).2; simpa using this
      obtain ⟨e, he, ⟨hu, hv', _, _⟩ | ⟨hu, hv', _, _⟩⟩ := (edgeValBetween_eq_some_iff hwf).1 hsome
      · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
        have hne : I.edges[idx].u ≠ s := by have := (hwf.1 _ he).2.2; omega
        refine ⟨⟨idx, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨fun hboth => hv_notS (hu ▸ hboth.1), Or.inr hv'⟩⟩,
          by dsimp only; rw [ite_eq_right hne, hu]⟩
      · obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem he
        refine ⟨⟨idx, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨fun hboth => hv_notS (hv' ▸ hboth.2), Or.inl hu⟩⟩, by simp [hu, hv']⟩
    · simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      obtain ⟨hnotboth, hor_s⟩ := hidx
      have hmem := List.getElem_mem idx.isLt
      have hs_mem : s ∈ S := List.getElem_mem j.isLt
      let v := if I.edges[idx.val].u = s then I.edges[idx.val].v else I.edges[idx.val].u
      have hv_ind : v ∈ indepAgents I S := by
        dsimp only [v]
        split_ifs with hu
        · have hv_notS : I.edges[idx.val].v ∉ S := fun hvS => hnotboth ⟨hu ▸ hs_mem, hvS⟩
          exact List.mem_filter.2 ⟨List.mem_range.2 (hwf.1 _ hmem).2.1, by simp [hv_notS]⟩
        · have hv_eq : I.edges[idx.val].v = s := hor_s.resolve_left hu
          have hu_notS : I.edges[idx.val].u ∉ S := fun huS => hnotboth ⟨huS, hv_eq ▸ hs_mem⟩
          exact List.mem_filter.2 ⟨List.mem_range.2 (hwf.1 _ hmem).1, by simp [hu_notS]⟩
      have hsym : s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, s) := by
        dsimp only [v]
        split_ifs with hu
        · rw [hu, Sym2.eq_swap]
        · rw [hor_s.resolve_left hu]
      have hne_vs : v ≠ s := by
        dsimp only [v]
        have hne := (hwf.1 _ hmem).2.2
        split_ifs with hu
        · omega
        · have := hor_s.resolve_left hu; omega
      have hor_e : (φ (edgeEquiv hwf idx)).val = v ∨ (φ (edgeEquiv hwf idx)).val = s := by
        have hmem_e := (I.toGraphicalInstance.isOrientation_iff.1 hor) (edgeEquiv hwf idx)
        change φ (edgeEquiv hwf idx) ∈
          s((⟨I.edges[idx.val].u, _⟩ : Fin I.numAgents), ⟨I.edges[idx.val].v, _⟩) at hmem_e
        simp only [Sym2.mem_iff] at hmem_e
        rcases hmem_e with h1 | h2
        · have h1' := congrArg Fin.val h1
          dsimp only [v]; split_ifs with hu
          · exact Or.inr (h1'.trans hu)
          · exact Or.inl h1'
        · have h2' := congrArg Fin.val h2
          dsimp only [v]; split_ifs with hu
          · exact Or.inl h2'
          · exact Or.inr (h2'.trans (hor_s.resolve_left hu))
      have hbit_iff : φ (edgeEquiv hwf idx) = ⟨s, hs_lt⟩ ↔ (maskFn v).testBit j.val = false := by
        rw [Fin.ext_iff]
        have hcv := hcross idx v hv_ind hsym
        constructor
        · intro heq
          cases hb : (maskFn v).testBit j.val
          · rfl
          · exfalso; exact hne_vs ((hcv.2 hb).symm.trans heq)
        · intro hbf
          rcases hor_e with h1 | h2
          · exfalso; have := hcv.1 h1; rw [hbf] at this; cases this
          · exact h2
      have hget : (agentType I S v).getD j.val none = edgeValBetween I v s := by
        rw [agentType_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
      dsimp only [fEdge]
      rw [crossUtil_eq]
      rw [hget]
      cases hb : (maskFn v).testBit j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, hbit_iff, hb]
        split_ifs with hu hv'
        · have h2 := (edgeValBetween_of_mem hwf hmem).2
          rw [hu] at h2
          dsimp only [v]; rw [ite_eq_left hu, h2]
        · have h1 := (edgeValBetween_of_mem hwf hmem).1
          rw [hv'] at h1
          dsimp only [v]; rw [ite_eq_right hu, h1]
        · exfalso; rcases hor_s with h1 | h2 <;> [exact hu h1; exact hv' h2]
      · simp only [↓reduceIte, hbit_iff, hb, Bool.true_eq_false]

end Bridges

/-! ### Block-partition selection identity for `selectMaskForRank` -/

section SelectMaskIdentity

/-- Single fold step of `selectMaskForRank`. -/
abbrev selectStep (τ : AgentType) (acc : (Bool × ℕ) × ℕ) (q : (AgentType × ℕ) × ℤ) :
    (Bool × ℕ) × ℕ :=
  if !acc.1.1 && decide (q.1.1 = τ) then
    let c := q.2.toNat
    if decide (acc.1.2 < c) then ((true, acc.1.2), q.1.2)
    else ((false, acc.1.2 - c), acc.2)
  else acc

theorem foldl_selectStep_true (τ : AgentType) (L : List ((AgentType × ℕ) × ℤ)) (r ch : ℕ) :
    L.foldl (selectStep τ) ((true, r), ch) = ((true, r), ch) := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, selectStep, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact ih

theorem selectStep_fold_mem (τ : AgentType) (L : List ((AgentType × ℕ) × ℤ)) (r : ℕ)
    (hr : r < (L.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum) :
    ∃ q ∈ L, q.1.1 = τ ∧ (L.foldl (selectStep τ) ((false, r), 0)).2 = q.1.2 := by
  induction L generalizing r with
  | nil => simp at hr
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons] at hr
    by_cases hτ : q.1.1 = τ
    · simp only [hτ, decide_true, ↓reduceIte] at hr
      by_cases hlt : r < q.2.toNat
      · refine ⟨q, List.mem_cons_self, hτ, ?_⟩
        rw [List.foldl_cons]
        have h1 : selectStep τ ((false, r), 0) q = ((true, r), q.1.2) := by
          simp [selectStep, hτ, hlt]
        rw [h1, foldl_selectStep_true]
      · have h1 : selectStep τ ((false, r), 0) q = ((false, r - q.2.toNat), 0) := by
          simp [selectStep, hτ, hlt]
        obtain ⟨q', hq', hq'τ, hval⟩ := ih (r - q.2.toNat) (by omega)
        exact ⟨q', List.mem_cons_of_mem _ hq', hq'τ, by rw [List.foldl_cons, h1]; exact hval⟩
    · simp only [hτ, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hr
      have h1 : selectStep τ ((false, r), 0) q = ((false, r), 0) := by
        simp [selectStep, hτ]
      obtain ⟨q', hq', hq'τ, hval⟩ := ih r hr
      exact ⟨q', List.mem_cons_of_mem _ hq', hq'τ, by rw [List.foldl_cons, h1]; exact hval⟩

theorem sum_selectStep_range (τ : AgentType) (L : List ((AgentType × ℕ) × ℤ)) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.range ((L.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum),
      f (L.foldl (selectStep τ) ((false, r), 0)).2 =
      (L.map fun q => if decide (q.1.1 = τ) then q.2.toNat * f q.1.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hτ : q.1.1 = τ
    · simp only [hτ, decide_true, ↓reduceIte]
      rw [Finset.sum_range_add]
      have hleft : ∑ r ∈ Finset.range q.2.toNat,
          f ((q :: qs).foldl (selectStep τ) ((false, r), 0)).2 = q.2.toNat * f q.1.2 := by
        have hterm : ∀ r ∈ Finset.range q.2.toNat,
            f ((q :: qs).foldl (selectStep τ) ((false, r), 0)).2 = f q.1.2 := fun r hr => by
          have hlt : r < q.2.toNat := Finset.mem_range.1 hr
          rw [List.foldl_cons]
          have h1 : selectStep τ ((false, r), 0) q = ((true, r), q.1.2) := by
            simp [selectStep, hτ, hlt]
          rw [h1, foldl_selectStep_true]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hright :
          ∑ r ∈ Finset.range ((qs.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum),
            f ((q :: qs).foldl (selectStep τ) ((false, q.2.toNat + r), 0)).2 =
          ∑ r ∈ Finset.range ((qs.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum),
            f (qs.foldl (selectStep τ) ((false, r), 0)).2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [List.foldl_cons]
        have h1 : selectStep τ ((false, q.2.toNat + r), 0) q = ((false, r), 0) := by
          simp [selectStep, hτ]
        rw [h1]
      rw [hleft, hright, ih]
    · simp only [hτ, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hterm : ∀ r, (q :: qs).foldl (selectStep τ) ((false, r), 0) =
          qs.foldl (selectStep τ) ((false, r), 0) := fun r => by
        rw [List.foldl_cons]
        simp [selectStep, hτ]
      simp_rw [hterm]
      exact ih

/-- Padding `sol` with trailing zeros does not change `selectMaskForRank`. -/
theorem selectMaskForRank_eq_padded (gps : List (AgentType × ℕ)) (sol : List ℤ)
    (τ : AgentType) (rank : ℕ) :
    selectMaskForRank gps sol τ rank =
      ((List.ofFn fun idx : Fin gps.length => (gps[idx.val], sol.getD idx.val 0)).foldl
        (selectStep τ) ((false, rank), 0)).2 := by
  rw [selectMaskForRank_eq]
  have hzero_noop : ∀ (L : List ((AgentType × ℕ) × ℤ)) (acc : (Bool × ℕ) × ℕ),
      (∀ q ∈ L, q.2 = 0) → L.foldl (selectStep τ) acc = acc := by
    intro L acc h0
    induction L generalizing acc with
    | nil => rfl
    | cons q qs ih =>
      rw [List.foldl_cons]
      have hq0 : q.2 = 0 := h0 q List.mem_cons_self
      have hstep : selectStep τ acc q = acc := by
        rcases acc with ⟨⟨b, r⟩, ch⟩
        cases b <;> simp [selectStep, hq0]
      rw [hstep]
      exact ih acc fun q' hq' => h0 q' (List.mem_cons_of_mem _ hq')
  set pad := List.ofFn fun idx : Fin gps.length => (gps[idx.val], sol.getD idx.val 0)
  have hsplit : pad = gps.zip sol ++ pad.drop (gps.zip sol).length := by
    have htake : pad.take (gps.zip sol).length = gps.zip sol := by
      apply List.ext_getElem
      · simp [pad]
      · intro i hi₁ hi₂
        have hi_g : i < gps.length := by simp at hi₂; omega
        have hi_s : i < sol.length := by simp at hi₂; omega
        simp [pad, hi_s]
    conv_lhs => rw [← List.take_append_drop (gps.zip sol).length pad]
    rw [htake]
  have hdrop_zero : ∀ q ∈ pad.drop (gps.zip sol).length, q.2 = 0 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hlen : (gps.zip sol).length + i < gps.length := by
      simp only [pad, List.length_drop, List.length_ofFn, List.length_zip] at hi ⊢; omega
    have hge : sol.length ≤ (gps.zip sol).length + i := by
      simp only [List.length_zip] at hlen ⊢; omega
    simp only [pad, List.getElem_drop, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none hge]
    rfl
  change ((gps.zip sol).foldl (selectStep τ) ((false, rank), 0)).2 =
    (pad.foldl (selectStep τ) ((false, rank), 0)).2
  conv_rhs => rw [hsplit, List.foldl_append, hzero_noop _ _ hdrop_zero]

/-- Rank bijection: the agents in `indepAgents I S` of type `τ` have ranks forming
`0 .. count - 1`. -/
theorem rank_bij_indep (I : EncodedGraphicalInstance) (S : List ℕ) (τ : AgentType) :
    let grp := (indepAgents I S).filter fun v => decide (agentType I S v = τ)
    let rankFn : ℕ → ℕ := fun v =>
      ((indepAgents I S).filter fun u => decide (u < v) && decide (agentType I S u = τ)).length
    (∀ v ∈ grp, rankFn v < grp.length) ∧
    (∀ v₁ ∈ grp, ∀ v₂ ∈ grp, rankFn v₁ = rankFn v₂ → v₁ = v₂) ∧
    (∀ r < grp.length, ∃ v ∈ grp, rankFn v = r) := by
  intro grp rankFn
  have hsorted : grp.Pairwise (· < ·) := by
    have h1 : (List.range I.numAgents).Pairwise (· < ·) := List.pairwise_lt_range
    exact (h1.filter _).filter _
  have hrank_eq : ∀ i (hi : i < grp.length), rankFn grp[i] = i := by
    intro i hi
    have hfilt_eq :
        ((indepAgents I S).filter fun u => decide (u < grp[i]) && decide (agentType I S u = τ)) =
        grp.take i := by
      have hcomm :
          ((indepAgents I S).filter fun u => decide (u < grp[i]) && decide (agentType I S u = τ)) =
          grp.filter fun u => decide (u < grp[i]) := by
        simp only [grp, List.filter_filter]
      rw [hcomm]
      let x := grp[i]
      change grp.filter (fun u => decide (u < x)) = grp.take i
      have htake_drop : grp = grp.take i ++ grp.drop i := (List.take_append_drop i grp).symm
      conv_lhs => rw [htake_drop, List.filter_append]
      have hleft : (grp.take i).filter (fun u => decide (u < x)) = grp.take i := by
        rw [List.filter_eq_self]
        intro u hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        have hj_lt : j < i := by simp at hj; omega
        have hj_g : j < grp.length := hj_lt.trans hi
        simp only [List.getElem_take, decide_eq_true_eq]
        exact List.pairwise_iff_getElem.1 hsorted j i hj_g hi hj_lt
      have hright : (grp.drop i).filter (fun u => decide (u < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        have hji : i + j < grp.length := by simp at hj; omega
        simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp [x]
        · exact (List.pairwise_iff_getElem.1 hsorted i (i + j) hi hji (by omega)).le
      rw [hleft, hright, List.append_nil]
    dsimp only [rankFn]
    rw [hfilt_eq, List.length_take, Nat.min_eq_left hi.le]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [hrank_eq i hi]; exact hi
  · intro v₁ hv₁ v₂ hv₂ hEq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv₂
    rw [hrank_eq i hi, hrank_eq j hj] at hEq
    subst hEq; rfl
  · intro r hr
    exact ⟨grp[r], List.getElem_mem hr, hrank_eq r hr⟩

theorem sum_fin_add_split {n1 n2 : ℕ} (f : Fin (n1 + n2) → ℤ) :
    ∑ r : Fin (n1 + n2), f r =
      (∑ i : Fin n1, f ⟨i.val, by omega⟩) + (∑ q : Fin n2, f ⟨n1 + q.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

end SelectMaskIdentity

end Papers.arxiv_2410_14272
