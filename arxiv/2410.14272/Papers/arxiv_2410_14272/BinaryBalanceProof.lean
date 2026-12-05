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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2410_14272.BinaryBalance
import Mathlib.Data.Finset.Card

/-!
# Correctness of the Augmenting-Path Balancer `balanceBinaryOwners`

This module proves that `balanceBinaryOwners` preserves non-wastefulness (`ValidOwners`) and
terminates in `|E|^2` rounds at a balanced (`IsBalanced`) owner list with no augmenting transfer
path of utility gap `≥ 2`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators

section BalanceCorrectness

/-- Valid non-wasteful binary owner list invariant for `balanceBinaryOwners`. -/
structure ValidOwners (I : EncodedGraphicalInstance) (owners : List ℕ) : Prop where
  len_eq : owners.length = I.edges.length
  in_bounds : ∀ w ∈ owners, w < I.numAgents
  non_wasteful : ∀ idx : Fin I.edges.length,
    (I.edges[idx.val].valU = 1 ∨ I.edges[idx.val].valV = 1) →
    (owners.getD idx.val 0 = I.edges[idx.val].u ∧ I.edges[idx.val].valU = 1) ∨
      (owners.getD idx.val 0 = I.edges[idx.val].v ∧ I.edges[idx.val].valV = 1)

/-- Directed transfer edge `a → b`: `a` currently owns a `(1, 1)`-edge incident to `b`. -/
def transferRel (I : EncodedGraphicalInstance) (owners : List ℕ)
    (a b : Fin I.numAgents) : Prop :=
  ∃ idx : Fin I.edges.length,
    I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 1 ∧
    ((owners.getD idx.val 0 = I.edges[idx.val].u ∧
        I.edges[idx.val].u = a.val ∧ I.edges[idx.val].v = b.val) ∨
      (owners.getD idx.val 0 = I.edges[idx.val].v ∧
        I.edges[idx.val].v = a.val ∧ I.edges[idx.val].u = b.val))

/-- `utilOf I owners v.val` matches `agentUtil` of the decoded allocation on well-formed binary
instances. -/
theorem utilOf_eq_agentUtil {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) {owners : List ℕ} (hvo : ValidOwners I owners)
    (hpos : 0 < I.numAgents) (v : Fin I.numAgents) :
    utilOf I owners v.val = I.toGraphicalInstance.agentUtil (I.decodeAllocation owners hpos) v := by
  classical
  let φ := I.decodeAllocation owners hpos
  have hzip_len : (I.edges.zip owners).length = I.edges.length := by simp [hvo.len_eq]
  -- Count matching indices in `Fin I.edges.length`
  let idxSet : Finset (Fin I.edges.length) :=
    Finset.univ.filter fun idx =>
      (I.edges[idx.val].u = v.val ∧ I.edges[idx.val].valU = 1 ∧ owners.getD idx.val 0 = v.val) ∨
        (I.edges[idx.val].v = v.val ∧ I.edges[idx.val].valV = 1 ∧ owners.getD idx.val 0 = v.val)
  have hcount : utilOf I owners v.val = idxSet.card := by
    rw [utilOf_eq_countP, List.countP_eq_length_filter]
    have h1 : ∀ l : List (WeightedEdge × ℕ), ∀ P : WeightedEdge × ℕ → Bool,
        (l.filter P).length =
          (Finset.univ.filter fun i : Fin l.length => P l[i.val] = true).card := by
      intro l P
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        cases hPa : P a
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
          · intro i hi; simpa using hi
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            cases j using Fin.cases with
            | zero => simp [hPa] at hj
            | succ i => exact ⟨i, by simpa using hj, rfl⟩
        · simp only [↓reduceIte, List.length_cons, ih]
          have h0 : (0 : Fin (t.length + 1)) ∈
              Finset.univ.filter (fun i : Fin (t.length + 1) => P (a :: t)[i.val] = true) := by
            simp [hPa]
          rw [← Finset.card_erase_add_one h0]
          congr 1
          refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨Fin.succ_ne_zero i, by simpa using hi⟩
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            cases j using Fin.cases with
            | zero => exact absurd rfl hj.1
            | succ i => exact ⟨i, by simpa using hj.2, rfl⟩
    rw [h1]
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] at hi ⊢
      have hi_lt : i.val < owners.length := by have := hvo.len_eq; omega
      have hget : (I.edges.zip owners)[i.val] =
          (I.edges[i.val]'(by omega), owners.getD i.val 0) := by
        rw [List.getElem_zip, list_getD_of_lt owners 0 hi_lt]
      rw [hget] at hi
      simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro idx hidx
      refine ⟨⟨idx.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] at hidx ⊢
      have hi_lt : idx.val < owners.length := by have := hvo.len_eq; omega
      have hget : (I.edges.zip owners)[idx.val]'(by omega) =
          (I.edges[idx.val], owners.getD idx.val 0) := by
        rw [List.getElem_zip, list_getD_of_lt owners 0 hi_lt]
      rw [hget]
      simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hidx
  -- Now compare `idxSet.card` with `agentUtil φ v`
  rw [hcount, I.toGraphicalInstance.agentUtil_eq, I.toGraphicalInstance.bundleUtil_eq_sum]
  let posBundle := (I.toGraphicalInstance.bundle φ v).filter fun e =>
    I.toGraphicalInstance.val v e.1 = 1
  have hsum_eq : ∑ e ∈ I.toGraphicalInstance.bundle φ v, I.toGraphicalInstance.val v e.1 =
      posBundle.card := by
    rw [← Finset.sum_filter_add_sum_filter_not (I.toGraphicalInstance.bundle φ v)
      (fun e => I.toGraphicalInstance.val v e.1 = 1)]
    have h0 : ∑ e ∈ (I.toGraphicalInstance.bundle φ v).filter
        (fun e => ¬I.toGraphicalInstance.val v e.1 = 1), I.toGraphicalInstance.val v e.1 = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hne1 := (Finset.mem_filter.1 he).2
      rcases (I.toGraphicalInstance.isBinary_iff.1 hbin) v e.1 with h | h
      · exact h
      · exact absurd h hne1
    have h1 : ∑ e ∈ posBundle, I.toGraphicalInstance.val v e.1 = posBundle.card := by
      calc ∑ e ∈ posBundle, I.toGraphicalInstance.val v e.1
          = ∑ _ ∈ posBundle, 1 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.1 he).2
        _ = posBundle.card := by simp
    rw [h0, add_zero, h1]
  rw [hsum_eq]
  refine Finset.card_bij
    (fun idx _ =>
      ⟨s(⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩,
         ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩),
        (I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)).1⟩)
    ?_ ?_ ?_
  · intro idx hidx
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    simp only [posBundle, Finset.mem_filter, I.toGraphicalInstance.mem_bundle]
    have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
    have hdec := I.decodeAllocation_edge hwf hvo.len_eq hvo.in_bounds hpos idx
    have hi_lt : idx.val < owners.length := by have := hvo.len_eq; omega
    rw [← list_getD_of_lt owners 0 hi_lt] at hdec
    rcases hidx with ⟨hu, hU1, hown⟩ | ⟨hv, hV1, hown⟩
    · refine ⟨Fin.ext (hdec.trans hown), ?_⟩
      rw [show v = ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩ from
        Fin.ext hu.symm, hval.2.1, hU1]
    · refine ⟨Fin.ext (hdec.trans hown), ?_⟩
      rw [show v = ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩ from
        Fin.ext hv.symm, hval.2.2, hV1]
  · intro idx₁ _ idx₂ _ heq
    have hsym : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) =
        s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) :=
      congrArg (fun x : I.toGraphicalInstance.graph.edgeSet => x.1.map Fin.val) heq
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨idx₁.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨idx₂.val, by simp⟩ := hnd (by simpa using hsym)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro ⟨e, he⟩ hmem
    simp only [posBundle, Finset.mem_filter, I.toGraphicalInstance.mem_bundle] at hmem
    obtain ⟨hφ, hval1⟩ := hmem
    refine Sym2.ind (fun a b hab hφ' hval1' => ?_) e he hφ hval1
    obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hedge
    let u' : Fin I.numAgents := ⟨I.edges[idx].u, (hwf.1 _ (List.getElem_mem hlt)).1⟩
    let v' : Fin I.numAgents := ⟨I.edges[idx].v, (hwf.1 _ (List.getElem_mem hlt)).2.1⟩
    have hpair : s(a, b) = s(u', v') := sym2_fin_eq hsym
    have hsub : (⟨s(a, b), hab⟩ : I.toGraphicalInstance.graph.edgeSet) =
        ⟨s(u', v'), (I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)).1⟩ :=
      Subtype.ext hpair
    have hdec := I.decodeAllocation_edge hwf hvo.len_eq hvo.in_bounds hpos ⟨idx, hlt⟩
    dsimp only at hdec
    dsimp only [φ] at hφ'
    rw [← hsub, hφ'] at hdec
    have hi_lt : idx < owners.length := by have := hvo.len_eq; omega
    have hown : owners.getD idx 0 = v.val := by rw [list_getD_of_lt owners 0 hi_lt, ← hdec]
    have hval_e := I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)
    have hv_mem : v ∈ s(u', v') := hpair ▸ I.toGraphicalInstance.mem_of_val_pos (by omega)
    refine ⟨⟨idx, hlt⟩, ?_, hsub.symm⟩
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpair] at hval1'
    rcases Sym2.mem_iff.1 hv_mem with rfl | rfl
    · rw [hval_e.2.1] at hval1'
      exact Or.inl ⟨rfl, hval1', hown⟩
    · rw [hval_e.2.2] at hval1'
      exact Or.inr ⟨rfl, hval1', hown⟩

/-- `ValidOwners` implies `IsNonWasteful` for the decoded allocation. -/
theorem validOwners_isNonWasteful {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) {owners : List ℕ} (hvo : ValidOwners I owners)
    (hpos : 0 < I.numAgents) :
    I.toGraphicalInstance.IsNonWasteful (I.decodeAllocation owners hpos) := by
  rw [I.toGraphicalInstance.isNonWasteful_iff]
  intro ⟨e, he⟩ ⟨agent, hagent⟩
  refine Sym2.ind (fun a b hab hagent' => ?_) e he hagent
  obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
  obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hedge
  let u' : Fin I.numAgents := ⟨I.edges[idx].u, (hwf.1 _ (List.getElem_mem hlt)).1⟩
  let v' : Fin I.numAgents := ⟨I.edges[idx].v, (hwf.1 _ (List.getElem_mem hlt)).2.1⟩
  have hpair : s(a, b) = s(u', v') := sym2_fin_eq hsym
  have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)
  have ⟨hU, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem hlt)
  have hpos_e : I.edges[idx].valU = 1 ∨ I.edges[idx].valV = 1 := by
    dsimp only at hagent'
    have ham : agent ∈ s(u', v') := hpair ▸ I.toGraphicalInstance.mem_of_val_pos hagent'
    rw [hpair] at hagent'
    rcases Sym2.mem_iff.1 ham with rfl | rfl
    · rw [hval.2.1] at hagent'; omega
    · rw [hval.2.2] at hagent'; omega
  have hsub : (⟨s(a, b), hab⟩ : I.toGraphicalInstance.graph.edgeSet) = ⟨s(u', v'), hval.1⟩ :=
    Subtype.ext hpair
  have hdec := I.decodeAllocation_edge hwf hvo.len_eq hvo.in_bounds hpos ⟨idx, hlt⟩
  have hi_lt : idx < owners.length := by have := hvo.len_eq; omega
  rw [← list_getD_of_lt owners 0 hi_lt] at hdec
  rw [hsub]
  rcases hvo.non_wasteful ⟨idx, hlt⟩ hpos_e with ⟨hown, hU1⟩ | ⟨hown, hV1⟩
  · have hφ : I.decodeAllocation owners hpos ⟨s(u', v'), hval.1⟩ = u' :=
      Fin.ext (hdec.trans hown)
    rw [hφ, hval.2.1, hU1]; exact Nat.one_pos
  · have hφ : I.decodeAllocation owners hpos ⟨s(u', v'), hval.1⟩ = v' :=
      Fin.ext (hdec.trans hown)
    rw [hφ, hval.2.2, hV1]; exact Nat.one_pos

/-- Valid BFS parent table invariant at round `k` from source `s`. -/
private structure ValidBFS (I : EncodedGraphicalInstance) (owners : List ℕ) (s : Fin I.numAgents)
    (k : ℕ) (parent : List (Option (ℕ × ℕ))) : Prop where
  len_eq : parent.length = I.numAgents
  root_eq : parent.getD s.val none = some (s.val, I.edges.length)
  exists_depth : ∃ depth : Fin I.numAgents → ℕ,
    depth s = 0 ∧
    (∀ w : Fin I.numAgents, (parent.getD w.val none).isSome = true → depth w ≤ k) ∧
    (∀ w : Fin I.numAgents, w ≠ s → ∀ prev idx, parent.getD w.val none = some (prev, idx) →
      ∃ (hp : prev < I.numAgents) (hi : idx < I.edges.length),
        (parent.getD prev none).isSome = true ∧
        depth ⟨prev, hp⟩ < depth w ∧
        I.edges[idx].valU = 1 ∧ I.edges[idx].valV = 1 ∧
        ((owners.getD idx 0 = I.edges[idx].u ∧ I.edges[idx].u = prev ∧ I.edges[idx].v = w.val) ∨
          (owners.getD idx 0 = I.edges[idx].v ∧ I.edges[idx].v = prev ∧ I.edges[idx].u = w.val)))
  complete_le : ∀ w : Fin I.numAgents, ∀ len ≤ k,
    (∃ path : Fin (len + 1) → Fin I.numAgents,
      path 0 = s ∧ path ⟨len, Nat.lt_succ_self len⟩ = w ∧
      ∀ r : Fin len, transferRel I owners (path ⟨r.val, by omega⟩) (path r.succ)) →
    (parent.getD w.val none).isSome = true

private theorem bfsLoop_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hvo : ValidOwners I owners) (s : Fin I.numAgents) :
    ValidBFS I owners s I.numAgents (bfsLoop I owners s.val) := by
  classical
  have hiter : ∀ k : ℕ, ValidBFS I owners s k ((bfsStep I owners)^[k] (bfsInit I s.val)) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      refine ⟨bfsInit_length I s.val, ?_, ?_, ?_⟩
      · rw [bfsInit_getD I s.val s.isLt]; simp
      · refine ⟨fun _ => 0, rfl, fun _ _ => le_refl 0, fun w hws prev idx hget => ?_⟩
        rw [bfsInit_getD I s.val w.isLt] at hget
        have hne : w.val ≠ s.val := fun h => hws (Fin.ext h)
        rw [ite_eq_right hne] at hget
        cases hget
      · intro w len hlen ⟨path, h0, hend, _⟩
        have hlen0 : len = 0 := by omega
        subst hlen0
        have hws : w = s := hend.symm.trans h0
        rw [hws, bfsInit_getD I s.val s.isLt]
        simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set par := (bfsStep I owners)^[k] (bfsInit I s.val)
      obtain ⟨depth, hd0, hd_le, hd_step⟩ := ih.exists_depth
      have hlen' : (bfsStep I owners par).length = I.numAgents :=
        (bfsStep_length _ _ _).trans ih.len_eq
      have hroot' : (bfsStep I owners par).getD s.val none = some (s.val, I.edges.length) :=
        bfsStep_getD_of_some (ih.len_eq.symm ▸ s.isLt) ih.root_eq
      have hmono : ∀ w : Fin I.numAgents, (par.getD w.val none).isSome = true →
          ((bfsStep I owners par).getD w.val none).isSome = true := by
        intro w hw
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hw
        rw [bfsStep_getD_of_some (ih.len_eq.symm ▸ w.isLt) hp]
        rfl
      refine ⟨hlen', hroot', ?_, ?_⟩
      · let depth' : Fin I.numAgents → ℕ := fun w =>
          if (par.getD w.val none).isSome then depth w else k + 1
        refine ⟨depth', ?_, ?_, ?_⟩
        · dsimp only [depth']
          rw [ih.root_eq]
          simp [hd0]
        · intro w _
          dsimp only [depth']
          split_ifs with h
          · exact (hd_le w h).trans (Nat.le_succ k)
          · exact le_refl _
        · intro w hws prev idx hget'
          cases hparw : par.getD w.val none with
          | some p =>
            rw [bfsStep_getD_of_some (ih.len_eq.symm ▸ w.isLt) hparw] at hget'
            have hpeq : p = (prev, idx) := Option.some.inj hget'
            subst hpeq
            obtain ⟨hp, hi, hps, hlt, hU1, hV1, hor⟩ := hd_step w hws prev idx hparw
            refine ⟨hp, hi, hmono ⟨prev, hp⟩ hps, ?_, hU1, hV1, hor⟩
            dsimp only [depth']
            rw [hps, hparw]
            simpa using hlt
          | none =>
            rw [bfsStep_getD_of_none (ih.len_eq.symm ▸ w.isLt) hparw] at hget'
            cases hf : ((I.edges.zip owners).zipIdx.find? fun t =>
                decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
                  ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = w.val) &&
                      (par.getD t.1.1.u none).isSome) ||
                    (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = w.val) &&
                      (par.getD t.1.1.v none).isSome))) with
            | none => rw [hf] at hget'; cases hget'
            | some t =>
              rw [hf] at hget'
              injection hget' with hp_eq
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
              have htmem := List.mem_of_find?_eq_some hf
              have htpred := List.find?_some hf
              obtain ⟨hlt_z, hget_z⟩ :=
                List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 htmem)
              have hi : t.2 < I.edges.length := by
                have : (I.edges.zip owners).length = I.edges.length := by simp [hvo.len_eq]
                omega
              have hte : t.1.1 = I.edges[t.2] := by
                have h1 : t.1 = (I.edges.zip owners)[t.2] := hget_z.symm
                simpa [List.getElem_zip] using congrArg Prod.fst h1
              have hto : t.1.2 = owners.getD t.2 0 := by
                have h1 : t.1 = (I.edges.zip owners)[t.2] := hget_z.symm
                have h2 : t.1.2 = owners[t.2]'(by have := hvo.len_eq; omega) := by
                  simpa [List.getElem_zip] using congrArg Prod.snd h1
                rw [list_getD_of_lt owners 0 (by have := hvo.len_eq; omega), h2]
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hte] at htpred
              have hwf_e := hwf.1 _ (List.getElem_mem hi)
              rcases htpred.2 with ⟨⟨ho, hv⟩, hreach⟩ | ⟨⟨ho, hu⟩, hreach⟩
              · have hp : t.1.2 < I.numAgents := ho ▸ hwf_e.1
                have hps : (par.getD t.1.2 none).isSome = true := by rwa [ho]
                refine ⟨hp, hi, hmono ⟨t.1.2, hp⟩ hps, ?_, htpred.1.1, htpred.1.2,
                  Or.inl ⟨hto.symm.trans ho, ho.symm, hv⟩⟩
                dsimp only [depth']
                rw [hps, hparw]
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                exact Nat.lt_succ_of_le (hd_le ⟨t.1.2, hp⟩ hps)
              · have hp : t.1.2 < I.numAgents := ho ▸ hwf_e.2.1
                have hps : (par.getD t.1.2 none).isSome = true := by rwa [ho]
                refine ⟨hp, hi, hmono ⟨t.1.2, hp⟩ hps, ?_, htpred.1.1, htpred.1.2,
                  Or.inr ⟨hto.symm.trans ho, ho.symm, hu⟩⟩
                dsimp only [depth']
                rw [hps, hparw]
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                exact Nat.lt_succ_of_le (hd_le ⟨t.1.2, hp⟩ hps)
      · intro w len hlen ⟨path, h0, hend, hsteps⟩
        by_cases hle_k : len ≤ k
        · exact hmono w (ih.complete_le w len hle_k ⟨path, h0, hend, hsteps⟩)
        · have hlen_eq : len = k + 1 := by omega
          subst hlen_eq
          let prev := path ⟨k, by omega⟩
          have hprev_reach : (par.getD prev.val none).isSome = true := by
            refine ih.complete_le prev k (le_refl k) ⟨fun r => path ⟨r.val, by omega⟩, h0, rfl, ?_⟩
            intro r
            exact hsteps ⟨r.val, by omega⟩
          have hlast : transferRel I owners prev w := by
            simpa [prev, hend] using hsteps ⟨k, Nat.lt_succ_self k⟩
          cases hparw : par.getD w.val none with
          | some p =>
            rw [bfsStep_getD_of_some (ih.len_eq.symm ▸ w.isLt) hparw]
            rfl
          | none =>
            rw [bfsStep_getD_of_none (ih.len_eq.symm ▸ w.isLt) hparw]
            obtain ⟨idx, hU1, hV1, hor⟩ := hlast
            have hzip_len : (I.edges.zip owners).length = I.edges.length := by simp [hvo.len_eq]
            have hmem_z : ((I.edges[idx.val], owners.getD idx.val 0), idx.val) ∈
                (I.edges.zip owners).zipIdx := by
              rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
              refine ⟨by omega, ?_⟩
              rw [List.getElem_zip, list_getD_of_lt owners 0 (by have := hvo.len_eq; omega)]
            have hsome : ((I.edges.zip owners).zipIdx.find? fun t =>
                decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
                  ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = w.val) &&
                      (par.getD t.1.1.u none).isSome) ||
                    (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = w.val) &&
                      (par.getD t.1.1.v none).isSome))).isSome := by
              rw [List.find?_isSome]
              refine ⟨_, hmem_z, ?_⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              refine ⟨⟨hU1, hV1⟩, ?_⟩
              rcases hor with ⟨ho, hu, hv⟩ | ⟨ho, hv, hu⟩
              · exact Or.inl ⟨⟨ho, hv⟩, hu ▸ hprev_reach⟩
              · exact Or.inr ⟨⟨ho, hu⟩, hv ▸ hprev_reach⟩
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
            rw [ht]
            rfl
  rw [bfsLoop_eq_iterate]
  exact hiter I.numAgents

/-- Any `ReflTransGen` path on a finite type `Fin n` can be shortened to length `≤ n`. -/
private theorem reflTransGen_exists_short_path {n : ℕ} {R : Fin n → Fin n → Prop}
    {s t : Fin n} (h : Relation.ReflTransGen R s t) :
    ∃ len ≤ n, ∃ path : Fin (len + 1) → Fin n,
      path 0 = s ∧ path ⟨len, Nat.lt_succ_self len⟩ = t ∧
      ∀ r : Fin len, R (path ⟨r.val, by omega⟩) (path r.succ) := by
  classical
  have hex : ∃ len : ℕ, ∃ path : Fin (len + 1) → Fin n,
      path 0 = s ∧ path ⟨len, Nat.lt_succ_self len⟩ = t ∧
      ∀ r : Fin len, R (path ⟨r.val, by omega⟩) (path r.succ) := by
    induction h with
    | refl =>
      exact ⟨0, fun _ => s, rfl, rfl, fun r => r.elim0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨len, path, h0, hend, hsteps⟩ := ih
      refine ⟨len + 1, fun r => if hr : r.val ≤ len then path ⟨r.val, by omega⟩ else c, ?_, ?_, ?_⟩
      · simp [h0]
      · simp
      · intro r
        by_cases hlt : r.val < len
        · have h1 : r.val ≤ len := by omega
          have h2 : r.val + 1 ≤ len := by omega
          simpa [h1, h2] using hsteps ⟨r.val, hlt⟩
        · have heq : r.val = len := by omega
          have h1 : r.val ≤ len := by omega
          have h2 : ¬(r.val + 1 ≤ len) := by omega
          simpa [h1, h2, heq, hend] using hbc
  let len := Nat.find hex
  obtain ⟨path, h0, hend, hsteps⟩ := Nat.find_spec hex
  refine ⟨len, ?_, path, h0, hend, hsteps⟩
  by_contra hgt
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (len + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, hne⟩ := Fintype.exists_ne_map_eq_of_card_lt path hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  let len' := len - (j.val - i.val)
  have hlt_len : len' < len := by omega
  have hshorter : ∃ path' : Fin (len' + 1) → Fin n,
      path' 0 = s ∧ path' ⟨len', Nat.lt_succ_self len'⟩ = t ∧
      ∀ r : Fin len', R (path' ⟨r.val, by omega⟩) (path' r.succ) := by
    let path' : Fin (len' + 1) → Fin n := fun r =>
      if hr : r.val ≤ i.val then path ⟨r.val, by omega⟩
      else path ⟨r.val + (j.val - i.val), by omega⟩
    refine ⟨path', ?_, ?_, ?_⟩
    · simp [path', h0]
    · dsimp only [path']
      split_ifs with h
      · have hje : j.val = len := by omega
        have hie : i.val = len' := by omega
        have : path ⟨len', by omega⟩ = path i := congrArg path (Fin.ext hie.symm)
        rw [this, hne]
        exact (congrArg path (Fin.ext hje)).trans hend
      · have hsum : len' + (j.val - i.val) = len := by omega
        exact (congrArg path (Fin.ext hsum)).trans hend
    · intro r
      by_cases hr1 : r.val < i.val
      · have ha : r.val ≤ i.val := by omega
        have hb : r.succ.val ≤ i.val := by simp; omega
        dsimp only [path']
        rw [dite_eq_left ha, dite_eq_left hb]
        exact hsteps ⟨r.val, by omega⟩
      · by_cases hr2 : r.val = i.val
        · have ha : r.val ≤ i.val := by omega
          have hb : ¬(r.succ.val ≤ i.val) := by simp; omega
          dsimp only [path']
          rw [dite_eq_left ha, dite_eq_right hb]
          have h1 : (⟨r.val, by omega⟩ : Fin (len + 1)) = i := Fin.ext hr2
          have h2 : (⟨r.succ.val + (j.val - i.val), by simp; omega⟩ : Fin (len + 1)) =
              (⟨j.val, by omega⟩ : Fin len).succ := Fin.ext (by simp; omega)
          rw [h1, hne, h2]
          exact hsteps ⟨j.val, by omega⟩
        · have ha : ¬(r.val ≤ i.val) := by omega
          have hb : ¬(r.succ.val ≤ i.val) := by simp; omega
          dsimp only [path']
          rw [dite_eq_right ha, dite_eq_right hb]
          have h2 : (⟨r.succ.val + (j.val - i.val), by simp; omega⟩ : Fin (len + 1)) =
              (⟨r.val + (j.val - i.val), by omega⟩ : Fin len).succ := Fin.ext (by simp; omega)
          rw [h2]
          exact hsteps ⟨r.val + (j.val - i.val), by omega⟩
  exact Nat.find_min hex hlt_len hshorter

/-- Single edge flip of a `(1, 1)`-edge `idx` from `prev` to `cur` changes `utilOf` by `-1` at
`prev`, `+1` at `cur`, and `0` elsewhere. -/
private theorem utilOf_set_flip {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hlen : owners.length = I.edges.length)
    {idx : ℕ} (hi : idx < I.edges.length) {prev cur : ℕ}
    (hU1 : I.edges[idx].valU = 1) (hV1 : I.edges[idx].valV = 1)
    (hown : owners.getD idx 0 = prev)
    (hend : (I.edges[idx].u = prev ∧ I.edges[idx].v = cur) ∨
      (I.edges[idx].v = prev ∧ I.edges[idx].u = cur)) (v : ℕ) :
    (utilOf I (owners.set idx cur) v =
      if v = cur then utilOf I owners v + 1
      else if v = prev then utilOf I owners v - 1
      else utilOf I owners v) ∧
    (v = prev → 1 ≤ utilOf I owners v) := by
  have hne_pc : prev ≠ cur := by
    have hne := (hwf.1 _ (List.getElem_mem hi)).2.2
    rcases hend with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> omega
  let P : WeightedEdge × ℕ → Bool := fun p =>
    (decide (p.1.u = v) && decide (p.1.valU = 1) && decide (p.2 = v)) ||
      (decide (p.1.v = v) && decide (p.1.valV = 1) && decide (p.2 = v))
  have hlist : ∀ l₁ : List WeightedEdge, ∀ l₂ : List ℕ, l₂.length = l₁.length →
      ∀ j, (hj : j < l₁.length) →
      l₁[j].valU = 1 → l₁[j].valV = 1 → l₂.getD j 0 = prev →
      ((l₁[j].u = prev ∧ l₁[j].v = cur) ∨ (l₁[j].v = prev ∧ l₁[j].u = cur)) →
      (l₁.zip (l₂.set j cur)).countP P =
        (if v = cur then (l₁.zip l₂).countP P + 1
         else if v = prev then (l₁.zip l₂).countP P - 1
         else (l₁.zip l₂).countP P) ∧
      (v = prev → 1 ≤ (l₁.zip l₂).countP P) := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | cons e es ih =>
      intro l₂ hl₂ j hj hU hV ho he
      cases l₂ with
      | nil => simp at hl₂
      | cons o os =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getD_cons_zero] at hU hV ho he
          subst ho
          simp only [List.set_cons_zero, List.zip_cons_cons, List.countP_cons]
          have hP_old : P (e, o) = decide (v = o) := by
            simp only [P, hU, hV, decide_true, Bool.and_true]
            rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · by_cases hvo : v = o
              · rw [hvo, hu]; simp
              · simp [hvo, Ne.symm hvo]
            · by_cases hvo : v = o
              · rw [hvo, hv]; simp
              · simp [hvo, Ne.symm hvo]
          have hP_new : P (e, cur) = decide (v = cur) := by
            simp only [P, hU, hV, decide_true, Bool.and_true]
            rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · by_cases hvc : v = cur
              · rw [hvc, hv]; simp
              · simp [hvc, Ne.symm hvc]
            · by_cases hvc : v = cur
              · rw [hvc, hu]; simp
              · simp [hvc, Ne.symm hvc]
          rw [hP_old, hP_new]
          by_cases hvc : v = cur
          · have hvo : v ≠ o := hvc ▸ hne_pc.symm
            rw [ite_eq_left hvc, decide_eq_true hvc, decide_eq_false hvo]
            exact ⟨by simp, fun h => absurd h hvo⟩
          · by_cases hvo : v = o
            · rw [ite_eq_right hvc, ite_eq_left hvo, decide_eq_false hvc, decide_eq_true hvo]
              exact ⟨by simp, fun _ => by simp⟩
            · rw [ite_eq_right hvc, ite_eq_right hvo, decide_eq_false hvc, decide_eq_false hvo]
              exact ⟨rfl, fun h => absurd h hvo⟩
        | succ m =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₂
          simp only [List.getElem_cons_succ, List.getD_cons_succ] at hU hV ho he
          have ⟨h1, h2⟩ := ih os hl₂ m (Nat.lt_of_succ_lt_succ hj) hU hV ho he
          simp only [List.set_cons_succ, List.zip_cons_cons, List.countP_cons]
          by_cases hvc : v = cur
          · have hvp : v ≠ prev := hvc ▸ hne_pc.symm
            rw [ite_eq_left hvc] at h1 ⊢
            exact ⟨by omega, fun h => absurd h hvp⟩
          · by_cases hvp : v = prev
            · have hpos_p := h2 hvp
              rw [ite_eq_right hvc, ite_eq_left hvp] at h1 ⊢
              exact ⟨by cases P (e, o) <;> simp <;> omega, fun _ => by omega⟩
            · rw [ite_eq_right hvc, ite_eq_right hvp] at h1 ⊢
              exact ⟨by omega, fun h => absurd h hvp⟩
  have hres := hlist I.edges owners hlen idx hi hU1 hV1 hown hend
  rw [utilOf_eq_countP, utilOf_eq_countP]
  exact hres

/-- Flipping edges along a valid BFS parent tree from `t ≠ s` back to `s` preserves `ValidOwners`
and strictly drops the squared-utility potential `∑ v, (utilOf v)^2` by at least `2` when
`utilOf t + 2 ≤ utilOf s`. -/
private theorem flipLoop_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hvo : ValidOwners I owners)
    {s t : Fin I.numAgents} {parent : List (Option (ℕ × ℕ))}
    (hbfs : ValidBFS I owners s I.numAgents parent)
    (ht_reach : (parent.getD t.val none).isSome = true)
    (hgap : utilOf I owners t.val + 2 ≤ utilOf I owners s.val) :
    let owners' := (flipLoop I.numAgents s.val parent t.val owners).2
    ValidOwners I owners' ∧
      (∑ v : Fin I.numAgents, (utilOf I owners' v.val) ^ 2) + 2 ≤
        ∑ v : Fin I.numAgents, (utilOf I owners v.val) ^ 2 := by
  classical
  obtain ⟨depth, hd0, hd_le, hd_step⟩ := hbfs.exists_depth
  have hst : t ≠ s := by intro h; subst h; omega
  let u₀ := utilOf I owners
  -- Depth-monotone path invariant over `r` steps of `flipStep`
  have hinv : ∀ r : ℕ,
      let st := (flipStep s.val parent)^[r] (t.val, owners)
      ∃ cur : Fin I.numAgents,
        st.1 = cur.val ∧
        (parent.getD cur.val none).isSome = true ∧
        depth cur ≤ depth t ∧
        (cur = s ∨ depth cur + r ≤ depth t) ∧
        ValidOwners I st.2 ∧
        (∀ w : Fin I.numAgents, w ≠ s → ∀ prev idx,
          parent.getD w.val none = some (prev, idx) → depth w ≤ depth cur →
          st.2.getD idx 0 = prev) ∧
        (if cur = t then ∀ v : ℕ, utilOf I st.2 v = u₀ v
         else utilOf I st.2 t.val = u₀ t.val + 1 ∧
           utilOf I st.2 cur.val + 1 = u₀ cur.val ∧
           ∀ v : ℕ, v ≠ t.val → v ≠ cur.val → utilOf I st.2 v = u₀ v) := by
    intro r
    induction r with
    | zero =>
      refine ⟨t, rfl, ht_reach, le_refl _, Or.inr (by omega), hvo, ?_, by simp [u₀]⟩
      intro w hws prev idx hp _
      obtain ⟨_, _, _, _, _, _, hor⟩ := hd_step w hws prev idx hp
      rcases hor with ⟨ho, hu, _⟩ | ⟨ho, hv, _⟩ <;> exact ho.trans (by assumption)
    | succ r ih =>
      simp only [Function.iterate_succ_apply']
      obtain ⟨cur, hcur_eq, hcur_r, hcur_le, hcur_prog, hvo_r, huntouch, hutil⟩ := ih
      by_cases hcs : cur = s
      · subst hcs
        have hstep : flipStep cur.val parent
            ((flipStep cur.val parent)^[r] (t.val, owners)) =
            (flipStep cur.val parent)^[r] (t.val, owners) := by
          rcases hst_r : (flipStep cur.val parent)^[r] (t.val, owners) with ⟨a, b⟩
          rw [hst_r] at hcur_eq
          dsimp only at hcur_eq
          subst hcur_eq
          exact flipStep_of_eq cur.val parent b
        rw [hstep]
        exact ⟨cur, hcur_eq, hcur_r, hcur_le, Or.inl rfl, hvo_r, huntouch, hutil⟩
      · obtain ⟨⟨prev, idx⟩, hp_cur⟩ := Option.isSome_iff_exists.1 hcur_r
        obtain ⟨hp_lt, hi_lt, hprev_r, hdepth_lt, hU1, hV1, hor⟩ :=
          hd_step cur hcs prev idx hp_cur
        let prevF : Fin I.numAgents := ⟨prev, hp_lt⟩
        have hown_idx : ((flipStep s.val parent)^[r] (t.val, owners)).2.getD idx 0 = prev :=
          huntouch cur hcs prev idx hp_cur (le_refl _)
        have hstep : flipStep s.val parent ((flipStep s.val parent)^[r] (t.val, owners)) =
            (prev, ((flipStep s.val parent)^[r] (t.val, owners)).2.set idx cur.val) := by
          rcases hst_r : (flipStep s.val parent)^[r] (t.val, owners) with ⟨a, b⟩
          rw [hst_r] at hcur_eq
          dsimp only at hcur_eq
          subst hcur_eq
          exact flipStep_of_ne_some (fun h => hcs (Fin.ext h)) hp_cur
        rw [hstep]
        set ow := ((flipStep s.val parent)^[r] (t.val, owners)).2
        have hdepth_lt' : depth prevF < depth cur := hdepth_lt
        have hprev_ne_t : prevF ≠ t := by
          intro hEq; rw [hEq] at hdepth_lt'; omega
        have hprev_ne_cur : prevF ≠ cur := by
          intro hEq; rw [hEq] at hdepth_lt'; omega
        have hend : (I.edges[idx].u = prev ∧ I.edges[idx].v = cur.val) ∨
            (I.edges[idx].v = prev ∧ I.edges[idx].u = cur.val) := by
          rcases hor with ⟨_, hu, hv⟩ | ⟨_, hv, hu⟩
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hv, hu⟩
        have hvo' : ValidOwners I (ow.set idx cur.val) := {
          len_eq := by simp [hvo_r.len_eq]
          in_bounds := fun w hw => by
            rcases List.mem_or_eq_of_mem_set hw with hold | rfl
            · exact hvo_r.in_bounds w hold
            · exact cur.isLt
          non_wasteful := fun j hj => by
            by_cases hji : j.val = idx
            · have hget : (ow.set idx cur.val).getD j.val 0 = cur.val := by
                rw [hji, list_getD_of_lt _ 0 (by simp [hvo_r.len_eq, hi_lt]), List.getElem_set_self]
              rw [hget]
              rcases hend with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact Or.inr ⟨by simpa [hji] using hv.symm, by simpa [hji] using hV1⟩
              · exact Or.inl ⟨by simpa [hji] using hu.symm, by simpa [hji] using hU1⟩
            · have hget : (ow.set idx cur.val).getD j.val 0 = ow.getD j.val 0 := by
                rw [list_getD_of_lt _ 0 (by simp [hvo_r.len_eq, j.isLt]),
                  list_getD_of_lt _ 0 (by have := hvo_r.len_eq; omega),
                  List.getElem_set_of_ne (Ne.symm hji)]
              rw [hget]
              exact hvo_r.non_wasteful j hj
        }
        have huntouch' : ∀ w : Fin I.numAgents, w ≠ s → ∀ p' idx',
            parent.getD w.val none = some (p', idx') → depth w ≤ depth prevF →
            (ow.set idx cur.val).getD idx' 0 = p' := by
          intro w hws p' idx' hpw hdw
          obtain ⟨_, hi', _, _, _, _, hor'⟩ := hd_step w hws p' idx' hpw
          have hne_idx : idx' ≠ idx := by
            intro hEq
            subst hEq
            have hcur_eq_p : ow.getD idx' 0 = p' :=
              huntouch w hws p' idx' hpw (hdw.trans (Nat.le_of_lt hdepth_lt))
            have hp_eq : p' = prev := hcur_eq_p.symm.trans hown_idx
            subst hp_eq
            have hne_uv := (hwf.1 _ (List.getElem_mem hi')).2.2
            have hw_eq_cur : w.val = cur.val := by
              rcases hor' with ⟨_, hu', hv'⟩ | ⟨_, hv', hu'⟩ <;>
                rcases hend with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> omega
            have : w = cur := Fin.ext hw_eq_cur
            rw [this] at hdw
            exact absurd hdw (not_le_of_gt hdepth_lt')
          rw [list_getD_of_lt _ 0 (by simp [hvo_r.len_eq, hi']),
            List.getElem_set_of_ne (Ne.symm hne_idx),
            ← list_getD_of_lt ow 0 (by have := hvo_r.len_eq; omega)]
          exact huntouch w hws p' idx' hpw (hdw.trans (Nat.le_of_lt hdepth_lt))
        refine ⟨prevF, rfl, hprev_r, (Nat.le_of_lt hdepth_lt).trans hcur_le, ?_, hvo', huntouch',
          ?_⟩
        · rcases hcur_prog with h | h
          · exact absurd h hcs
          · exact Or.inr (by omega)
        · rw [ite_eq_right hprev_ne_t]
          have hflip := fun v =>
            utilOf_set_flip hwf hvo_r.len_eq hi_lt hU1 hV1 hown_idx hend v
          have hprev_pos : 1 ≤ utilOf I ow prev := (hflip prev).2 rfl
          have hprev_val : utilOf I (ow.set idx cur.val) prev = utilOf I ow prev - 1 := by
            have h1 := (hflip prev).1
            have hne : prev ≠ cur.val := fun h => hprev_ne_cur (Fin.ext h)
            simpa [hne] using h1
          have hcur_val : utilOf I (ow.set idx cur.val) cur.val = utilOf I ow cur.val + 1 := by
            simpa using (hflip cur.val).1
          by_cases hct : cur = t
          · rw [ite_eq_left hct] at hutil
            refine ⟨?_, ?_, ?_⟩
            · rw [← hct, hcur_val, hutil cur.val]
            · change utilOf I (ow.set idx cur.val) prev + 1 = u₀ prev
              rw [hprev_val, hutil prev]
              have : 1 ≤ u₀ prev := hutil prev ▸ hprev_pos
              omega
            · intro v hvt hvp
              have h1 := (hflip v).1
              have hvc : v ≠ cur.val := hct ▸ hvt
              rw [ite_eq_right hvc, ite_eq_right hvp] at h1
              exact h1.trans (hutil v)
          · rw [ite_eq_right hct] at hutil
            obtain ⟨hut, huc, hu_rest⟩ := hutil
            refine ⟨?_, ?_, ?_⟩
            · have h1 := (hflip t.val).1
              have htc : t.val ≠ cur.val := fun h => hct (Fin.ext h.symm)
              have htp : t.val ≠ prev := fun h => hprev_ne_t (Fin.ext h.symm)
              rw [ite_eq_right htc, ite_eq_right htp] at h1
              exact h1.trans hut
            · have hpt : prev ≠ t.val := fun h => hprev_ne_t (Fin.ext h)
              have hpc : prev ≠ cur.val := fun h => hprev_ne_cur (Fin.ext h)
              have hup := hu_rest prev hpt hpc
              change utilOf I (ow.set idx cur.val) prev + 1 = u₀ prev
              rw [hprev_val, hup]
              have : 1 ≤ u₀ prev := hup ▸ hprev_pos
              omega
            · intro v hvt hvp
              by_cases hvc : v = cur.val
              · rw [hvc, hcur_val]; omega
              · have h1 := (hflip v).1
                rw [ite_eq_right hvc, ite_eq_right hvp] at h1
                exact h1.trans (hu_rest v hvt hvc)
  -- Evaluate invariant at `r = I.numAgents`!
  have hfin := hinv I.numAgents
  rw [← flipLoop_eq_iterate] at hfin
  obtain ⟨cur, _, hcur_r, _, hprog, hvo', _, hutil⟩ := hfin
  have hcur_s : cur = s := by
    rcases hprog with rfl | hle
    · rfl
    · by_contra hcs
      obtain ⟨⟨prev, idx⟩, hp_cur⟩ := Option.isSome_iff_exists.1 hcur_r
      obtain ⟨hp_lt, _, _, hdepth_lt, _, _, _⟩ := hd_step cur hcs prev idx hp_cur
      have hdt : depth t ≤ I.numAgents := hd_le t ht_reach
      omega
  subst hcur_s
  rw [ite_eq_right hst.symm] at hutil
  obtain ⟨hut, hus, hu_rest⟩ := hutil
  refine ⟨hvo', ?_⟩
  set owners' := (flipLoop I.numAgents cur.val parent t.val owners).2
  have hst_ne : cur ≠ t := hst.symm
  have hsplit_new :
      ∑ v : Fin I.numAgents, (utilOf I owners' v.val) ^ 2 =
        (utilOf I owners' cur.val) ^ 2 + (utilOf I owners' t.val) ^ 2 +
          ∑ v ∈ (Finset.univ.erase cur).erase t, (utilOf I owners' v.val) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cur),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hst, Finset.mem_univ t⟩)]
    ring
  have hsplit_old :
      ∑ v : Fin I.numAgents, (utilOf I owners v.val) ^ 2 =
        (utilOf I owners cur.val) ^ 2 + (utilOf I owners t.val) ^ 2 +
          ∑ v ∈ (Finset.univ.erase cur).erase t, (utilOf I owners v.val) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cur),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hst, Finset.mem_univ t⟩)]
    ring
  have hrest_eq :
      ∑ v ∈ (Finset.univ.erase cur).erase t, (utilOf I owners' v.val) ^ 2 =
        ∑ v ∈ (Finset.univ.erase cur).erase t, (utilOf I owners v.val) ^ 2 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvt : v ≠ t := Finset.ne_of_mem_erase hv
    have hvc : v ≠ cur := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    rw [hu_rest v.val (fun h => hvt (Fin.ext h)) (fun h => hvc (Fin.ext h))]
  rw [hsplit_new, hsplit_old, hrest_eq]
  have hsq :
      (utilOf I owners' cur.val) ^ 2 + (utilOf I owners' t.val) ^ 2 + 2 ≤
        (utilOf I owners cur.val) ^ 2 + (utilOf I owners t.val) ^ 2 := by
    dsimp only [u₀] at hut hus
    nlinarith
  omega

/-- No augmenting path exists: every reachable pair `s →* t` satisfies `utilOf s ≤ utilOf t + 1`. -/
def IsBalanced (I : EncodedGraphicalInstance) (owners : List ℕ) : Prop :=
  ∀ s t : Fin I.numAgents,
    Relation.ReflTransGen (transferRel I owners) s t →
      utilOf I owners s.val ≤ utilOf I owners t.val + 1

private theorem balanceStep_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hvo : ValidOwners I owners) :
    let owners' := balanceStep I owners
    ValidOwners I owners' ∧
      (IsBalanced I owners ∨
        (∑ v : Fin I.numAgents, (utilOf I owners' v.val) ^ 2) + 2 ≤
          ∑ v : Fin I.numAgents, (utilOf I owners v.val) ^ 2) := by
  intro owners'
  rw [show owners' = balanceStep I owners from rfl, balanceStep_eq]
  cases hfs : (List.range I.numAgents).find? fun s => (findTargetFrom I owners s).isSome with
  | none =>
    simp only [Option.elim_none]
    refine ⟨hvo, Or.inl fun s t hreach => ?_⟩
    have hbfs := bfsLoop_spec hwf hvo s
    obtain ⟨len, hlen, path, h0, hend, hsteps⟩ := reflTransGen_exists_short_path hreach
    have htreach : ((bfsLoop I owners s.val).getD t.val none).isSome = true :=
      hbfs.complete_le t len hlen ⟨path, h0, hend, hsteps⟩
    have hnone_s : (findTargetFrom I owners s.val).isSome = false :=
      Bool.eq_false_iff.2 (List.find?_eq_none.1 hfs s.val (List.mem_range.2 s.isLt))
    have hnone_t : findTargetFrom I owners s.val = none :=
      Option.not_isSome_iff_eq_none.1 (by simp [hnone_s])
    rw [findTargetFrom_eq] at hnone_t
    have hfalse := List.find?_eq_none.1 hnone_t t.val (List.mem_range.2 t.isLt)
    simp only [htreach, Bool.true_and, decide_eq_true_eq, not_lt] at hfalse
    omega
  | some s =>
    have hs_lt : s < I.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some hfs)
    have hspred : (findTargetFrom I owners s).isSome = true :=
      List.find?_some (p := fun s => (findTargetFrom I owners s).isSome) hfs
    obtain ⟨t, hft⟩ := Option.isSome_iff_exists.1 hspred
    have hft' := hft
    rw [findTargetFrom_eq] at hft'
    have ht_lt : t < I.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some hft')
    have htpred := List.find?_some hft'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htpred
    simp only [Option.elim_some, hft]
    have hbfs := bfsLoop_spec hwf hvo ⟨s, hs_lt⟩
    obtain ⟨hvo', hdrop⟩ := flipLoop_spec hwf hvo (s := ⟨s, hs_lt⟩) (t := ⟨t, ht_lt⟩)
      hbfs htpred.1 (by dsimp only; omega)
    exact ⟨hvo', Or.inr hdrop⟩

/-- After `|E|^2` rounds, `balanceBinaryOwners` produces a valid, balanced owner list. -/
theorem balanceBinaryOwners_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) {owners : List ℕ} (hvo : ValidOwners I owners)
    (hpos : 0 < I.numAgents) :
    let bal := balanceBinaryOwners I owners
    ValidOwners I bal ∧ IsBalanced I bal := by
  let pot : List ℕ → ℕ := fun ow => ∑ v : Fin I.numAgents, (utilOf I ow v.val) ^ 2
  have hiter : ∀ k : ℕ,
      let st := (balanceStep I)^[k] owners
      (ValidOwners I st ∧ pot st + 2 * k ≤ pot owners) ∨
        (ValidOwners I st ∧ IsBalanced I st) := by
    intro k
    induction k with
    | zero => exact Or.inl ⟨hvo, by simp⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with ⟨hvk, hpot⟩ | ⟨hvk, hbal⟩
      · obtain ⟨hv', hstep⟩ := balanceStep_spec hwf hvk
        rcases hstep with hbal | hdrop
        · have hfix : balanceStep I ((balanceStep I)^[k] owners) = (balanceStep I)^[k] owners := by
            rw [balanceStep_eq]
            have hnone : ((List.range I.numAgents).find? fun s =>
                (findTargetFrom I ((balanceStep I)^[k] owners) s).isSome) = none := by
              rw [List.find?_eq_none]
              intro s hs
              have hs_lt : s < I.numAgents := List.mem_range.1 hs
              simp only [Option.isSome_iff_exists]
              rintro ⟨t, ht⟩
              rw [findTargetFrom_eq] at ht
              have ht_lt : t < I.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some ht)
              have htpred := List.find?_some ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htpred
              have hbfs := bfsLoop_spec hwf hvk ⟨s, hs_lt⟩
              obtain ⟨depth, _, _, hd_step⟩ := hbfs.exists_depth
              have hreach : ∀ d : ℕ, ∀ w : Fin I.numAgents,
                  ((bfsLoop I ((balanceStep I)^[k] owners) s).getD w.val none).isSome = true →
                  depth w ≤ d →
                  Relation.ReflTransGen (transferRel I ((balanceStep I)^[k] owners))
                    ⟨s, hs_lt⟩ w := by
                intro d
                induction d with
                | zero =>
                  intro w hw hdw
                  by_cases hws : w = ⟨s, hs_lt⟩
                  · exact hws ▸ Relation.ReflTransGen.refl
                  · obtain ⟨⟨p, idx⟩, hp⟩ := Option.isSome_iff_exists.1 hw
                    obtain ⟨_, _, _, hlt, _, _, _⟩ := hd_step w hws p idx hp
                    omega
                | succ d ihd =>
                  intro w hw hdw
                  by_cases hws : w = ⟨s, hs_lt⟩
                  · exact hws ▸ Relation.ReflTransGen.refl
                  · obtain ⟨⟨p, idx⟩, hp⟩ := Option.isSome_iff_exists.1 hw
                    obtain ⟨hp_lt, hi_lt, hpr, hlt, hU1, hV1, hor⟩ := hd_step w hws p idx hp
                    have hrp := ihd ⟨p, hp_lt⟩ hpr (by omega)
                    exact Relation.ReflTransGen.tail hrp ⟨⟨idx, hi_lt⟩, hU1, hV1, hor⟩
              have hst := hreach (depth ⟨t, ht_lt⟩) ⟨t, ht_lt⟩ htpred.1 (le_refl _)
              have hle := hbal ⟨s, hs_lt⟩ ⟨t, ht_lt⟩ hst
              dsimp only at hle
              omega
            rw [hnone]; rfl
          rw [hfix]
          exact Or.inr ⟨hvk, hbal⟩
        · exact Or.inl ⟨hv', by dsimp only [pot] at hpot ⊢; omega⟩
      · have hfix : balanceStep I ((balanceStep I)^[k] owners) = (balanceStep I)^[k] owners := by
          rw [balanceStep_eq]
          have hnone : ((List.range I.numAgents).find? fun s =>
              (findTargetFrom I ((balanceStep I)^[k] owners) s).isSome) = none := by
            rw [List.find?_eq_none]
            intro s hs
            have hs_lt : s < I.numAgents := List.mem_range.1 hs
            simp only [Option.isSome_iff_exists]
            rintro ⟨t, ht⟩
            rw [findTargetFrom_eq] at ht
            have ht_lt : t < I.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some ht)
            have htpred := List.find?_some ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htpred
            have hbfs := bfsLoop_spec hwf hvk ⟨s, hs_lt⟩
            obtain ⟨depth, _, _, hd_step⟩ := hbfs.exists_depth
            have hreach : ∀ d : ℕ, ∀ w : Fin I.numAgents,
                ((bfsLoop I ((balanceStep I)^[k] owners) s).getD w.val none).isSome = true →
                depth w ≤ d →
                Relation.ReflTransGen (transferRel I ((balanceStep I)^[k] owners))
                  ⟨s, hs_lt⟩ w := by
              intro d
              induction d with
              | zero =>
                intro w hw hdw
                by_cases hws : w = ⟨s, hs_lt⟩
                · exact hws ▸ Relation.ReflTransGen.refl
                · obtain ⟨⟨p, idx⟩, hp⟩ := Option.isSome_iff_exists.1 hw
                  obtain ⟨_, _, _, hlt, _, _, _⟩ := hd_step w hws p idx hp
                  omega
              | succ d ihd =>
                intro w hw hdw
                by_cases hws : w = ⟨s, hs_lt⟩
                · exact hws ▸ Relation.ReflTransGen.refl
                · obtain ⟨⟨p, idx⟩, hp⟩ := Option.isSome_iff_exists.1 hw
                  obtain ⟨hp_lt, hi_lt, hpr, hlt, hU1, hV1, hor⟩ := hd_step w hws p idx hp
                  have hrp := ihd ⟨p, hp_lt⟩ hpr (by omega)
                  exact Relation.ReflTransGen.tail hrp ⟨⟨idx, hi_lt⟩, hU1, hV1, hor⟩
            have hst := hreach (depth ⟨t, ht_lt⟩) ⟨t, ht_lt⟩ htpred.1 (le_refl _)
            have hle := hbal ⟨s, hs_lt⟩ ⟨t, ht_lt⟩ hst
            dsimp only at hle
            omega
          rw [hnone]; rfl
        rw [hfix]
        exact Or.inr ⟨hvk, hbal⟩
  -- Bound initial potential `pot owners ≤ I.edges.length ^ 2`!
  have hsum_le : ∑ v : Fin I.numAgents, utilOf I owners v.val ≤ I.edges.length := by
    have hsum_eq : ∑ v : Fin I.numAgents, utilOf I owners v.val =
        I.toGraphicalInstance.utilitarianWelfare (I.decodeAllocation owners hpos) := by
      rw [I.toGraphicalInstance.utilitarianWelfare_eq_sum]
      exact Finset.sum_congr rfl fun v _ => utilOf_eq_agentUtil hwf hbin hvo hpos v
    rw [hsum_eq, I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges]
    calc ∑ e : I.toGraphicalInstance.graph.edgeSet,
            I.toGraphicalInstance.val (I.decodeAllocation owners hpos e) e.1
        ≤ ∑ _ : I.toGraphicalInstance.graph.edgeSet, 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rcases (I.toGraphicalInstance.isBinary_iff.1 hbin)
            (I.decodeAllocation owners hpos e) e.1 with h | h
          · rw [h]; exact Nat.zero_le 1
          · rw [h]
      _ = Fintype.card I.toGraphicalInstance.graph.edgeSet := by simp
      _ ≤ I.edges.length := by
          have hinj : ∀ e : I.toGraphicalInstance.graph.edgeSet,
              ∃ idx : Fin I.edges.length,
                e.1 = s(⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩,
                  ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩) := by
            intro ⟨p, hp⟩
            refine Sym2.ind (fun a b hab => ?_) p hp
            obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
            obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hedge
            exact ⟨⟨idx, hlt⟩, sym2_fin_eq hsym⟩
          classical
          choose f hf using hinj
          have hf_inj : Function.Injective f := by
            intro e₁ e₂ heq
            exact Subtype.ext ((hf e₁).trans (by rw [heq]; exact (hf e₂).symm))
          simpa using Fintype.card_le_of_injective f hf_inj
  have hpot_le : pot owners ≤ (∑ v : Fin I.numAgents, utilOf I owners v.val) ^ 2 := by
    have hsq_sum : ∀ s : Finset (Fin I.numAgents), ∀ g : Fin I.numAgents → ℕ,
        ∑ v ∈ s, (g v) ^ 2 ≤ (∑ v ∈ s, g v) ^ 2 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hsq : (g a + ∑ x ∈ s, g x) ^ 2 =
            g a ^ 2 + 2 * g a * (∑ x ∈ s, g x) + (∑ x ∈ s, g x) ^ 2 := by ring
        omega
    exact hsq_sum Finset.univ (fun v => utilOf I owners v.val)
  have hpot_m2 : pot owners ≤ I.edges.length * I.edges.length := by
    calc pot owners ≤ (∑ v : Fin I.numAgents, utilOf I owners v.val) ^ 2 := hpot_le
      _ ≤ I.edges.length ^ 2 := Nat.pow_le_pow_left hsum_le 2
      _ = I.edges.length * I.edges.length := sq _
  have hfin := hiter (I.edges.length * I.edges.length)
  rw [← balanceBinaryOwners_eq_iterate] at hfin
  rcases hfin with ⟨hv_fin, hpot_fin⟩ | ⟨hv_fin, hbal_fin⟩
  · -- If `pot bal + 2 * m^2 ≤ pot owners ≤ m^2`, then `m = 0` and `pot bal = 0`!
    have hm0 : I.edges.length = 0 := by nlinarith
    refine ⟨hv_fin, fun s t hreach => ?_⟩
    have hu0 : utilOf I (balanceBinaryOwners I owners) s.val = 0 := by
      have h1 : (utilOf I (balanceBinaryOwners I owners) s.val) ^ 2 ≤
          pot (balanceBinaryOwners I owners) :=
        Finset.single_le_sum
          (f := fun v : Fin I.numAgents => (utilOf I (balanceBinaryOwners I owners) v.val) ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      nlinarith
    omega
  · exact ⟨hv_fin, hbal_fin⟩

theorem transferRel_iff {I : EncodedGraphicalInstance} {owners : List ℕ}
    {a b : Fin I.numAgents} :
    transferRel I owners a b ↔
      ∃ idx : Fin I.edges.length,
        I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 1 ∧
        ((owners.getD idx.val 0 = I.edges[idx.val].u ∧
            I.edges[idx.val].u = a.val ∧ I.edges[idx.val].v = b.val) ∨
          (owners.getD idx.val 0 = I.edges[idx.val].v ∧
            I.edges[idx.val].v = a.val ∧ I.edges[idx.val].u = b.val)) := by
  rfl

theorem isBalanced_iff {I : EncodedGraphicalInstance} {owners : List ℕ} :
    IsBalanced I owners ↔
      ∀ s t : Fin I.numAgents,
        Relation.ReflTransGen (transferRel I owners) s t →
          utilOf I owners s.val ≤ utilOf I owners t.val + 1 := by
  rfl

end BalanceCorrectness

end Papers.arxiv_2410_14272
