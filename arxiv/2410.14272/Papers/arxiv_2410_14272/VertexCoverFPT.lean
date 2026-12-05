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

public import Papers.arxiv_2410_14272.VertexCoverFPTBridges
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Parameter Tractability of Envy-Free Graphical Allocations by Vertex Cover Number

This module proves **Theorem 8 (`thm:ILP_VC`, `main.tex:291-356`)** of Neeldhara Misra and Aditi
Sethia, *"Envy-Free and Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`):

* `Papers.arxiv_2410_14272.findEFByVertexCover_sound`,
  `Papers.arxiv_2410_14272.findEFByVertexCover_spec`: `findEFByVertexCover I` returns an encoded
  envy-free orientation of `I` if and only if `I` is well-formed and admits an EF allocation.
* `Papers.arxiv_2410_14272.efGraphical_mem_FPT_vc_distinct`: deciding existence of an EF
  allocation on graphical instances is in `FPT` parameterized by
  `I.vertexCoverNumber + I.distinctUtilities.card`.
* `Papers.arxiv_2410_14272.boundedUtilityEFGraphical_mem_FPT_vc`: for every fixed bound `b` on
  the number of distinct utilities, `BoundedUtilityEFGraphical b` is in `FPT` parameterized by the
  vertex cover number `EncodedGraphicalInstance.vertexCoverNumber`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Exact equivalence between EF existence and `buildVCILPFrom` feasibility -/

section ILPEquivalence

/-- Forward direction: if `I` is well-formed and admits an EF allocation, then
`buildVCILPFrom I S (computeGoodPairs I S)` is feasible for every valid vertex cover `S`. -/
theorem exists_ef_imp_vcILP_feasible {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S)
    (hEF_ex : ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ) :
    buildVCILPFrom I S (computeGoodPairs I S) ∈ IntegerProgram.Feasible := by
  classical
  have hwfB : I.wellFormedBool = true := (I.wellFormedBool_eq_true_iff).2 hwf
  set gps := computeGoodPairs I S
  set eS := edgesInS I S
  set n1 := gps.length
  set n2 := eS.length
  obtain ⟨φ, hor, hEF⟩ :=
    I.toGraphicalInstance.exists_ef_iff_exists_ef_orientation.1 hEF_ex
  have hmax_all : ∀ i : Fin I.numAgents,
      I.toGraphicalInstance.maxVal i ≤ I.toGraphicalInstance.agentUtil φ i :=
    (I.toGraphicalInstance.isEF_iff_forall_maxVal_le_of_isOrientation hor).1 hEF
  by_cases hzero : I.numAgents = 0
  · have hedges_nil : I.edges = [] := by
      cases h : I.edges with
      | nil => rfl
      | cons e _ => have := (hwf.1 e (h ▸ List.mem_cons_self)).1; omega
    have hS_nil : S = [] := by
      cases h : S with
      | nil => rfl
      | cons s _ => have := hS.2.1 s (h ▸ List.mem_cons_self); omega
    refine ⟨fun _ => 0, fun c hc => ?_⟩
    have hind_nil : indepAgents I S = [] := by simp [indepAgents_eq, hzero]
    have hobs_nil : observedTypes I S = [] := by simp [observedTypes_eq, hind_nil]
    have hgps_nil : gps = [] := by
      have hle := (computeGoodPairs_spec I S).2.1
      rw [hobs_nil] at hle
      exact List.eq_nil_of_length_eq_zero (by simpa [gps] using hle)
    change c ∈ (buildVCILPFrom I S gps).constraints at hc
    rw [hgps_nil, hS_nil] at hc
    simp [buildVCILPFrom_eq, hwfB, hedges_nil, edgesInS_eq, observedTypes_eq, indepAgents_eq,
      hzero, vcNonnegX_eq, vcNonnegY_eq, vcUpperY_eq, vcTypeUpper_eq, vcTypeLower_eq,
      vcCoverEF_eq] at hc
  let bitOf : ℕ → ℕ → Bool := fun v j =>
    if h1 : v < I.numAgents then
      if h2 : j < S.length then
        let u : Fin I.numAgents := ⟨v, h1⟩
        let s : Fin I.numAgents := ⟨S[j], hS.2.1 S[j] (List.getElem_mem h2)⟩
        if hedge : s(u, s) ∈ I.toGraphicalInstance.graph.edgeSet then
          decide (φ ⟨s(u, s), hedge⟩ = u)
        else false
      else false
    else false
  let maskOf : ℕ → ℕ := fun v =>
    (BitVec.ofBoolListLE ((List.range S.length).map (bitOf v))).toNat
  have hmask_lt : ∀ v, maskOf v < 2 ^ S.length := fun v =>
    (BitVec.isLt _).trans_eq (by simp)
  have hmask_bit : ∀ v j, j < S.length → (maskOf v).testBit j = bitOf v j := fun v j hj => by
    dsimp only [maskOf]
    rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hmatch_edge : ∀ {v : ℕ} (hv : v ∈ indepAgents I S) (idx : Fin I.edges.length)
      (j : Fin S.length),
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, S[j.val]) →
      ((φ (edgeEquiv hwf idx)).val = v ↔ (maskOf v).testBit j.val = true) := by
    intro v hv idx j hsym
    have hv_lt : v < I.numAgents := List.mem_range.1 (List.mem_filter.1 hv).1
    have hs_lt : S[j.val] < I.numAgents := hS.2.1 S[j.val] (List.getElem_mem j.isLt)
    have hpair_eq :
        (edgeEquiv hwf idx).1 = s((⟨v, hv_lt⟩ : Fin I.numAgents), ⟨S[j.val], hs_lt⟩) := by
      change s((⟨I.edges[idx.val].u, _⟩ : Fin I.numAgents), ⟨I.edges[idx.val].v, _⟩) = _
      rw [Sym2.eq_iff] at hsym ⊢
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    have hedge : s((⟨v, hv_lt⟩ : Fin I.numAgents), ⟨S[j.val], hs_lt⟩) ∈
        I.toGraphicalInstance.graph.edgeSet := hpair_eq ▸ (edgeEquiv hwf idx).2
    have hsub_eq : edgeEquiv hwf idx = ⟨s(⟨v, hv_lt⟩, ⟨S[j.val], hs_lt⟩), hedge⟩ :=
      Subtype.ext hpair_eq
    rw [hmask_bit v j.val j.isLt]
    dsimp only [bitOf]
    rw [dite_eq_left hv_lt, dite_eq_left j.isLt, dite_eq_left hedge, hsub_eq]
    simp [Fin.ext_iff]
  have hmem_gps : ∀ v ∈ indepAgents I S, (agentType I S v, maskOf v) ∈ gps := by
    intro v hv
    have hv_lt : v < I.numAgents := List.mem_range.1 (List.mem_filter.1 hv).1
    rw [(computeGoodPairs_spec I S).2.2]
    refine ⟨mem_dedupList.2 (List.mem_map.2 ⟨v, hv, rfl⟩), hmask_lt v, ?_⟩
    rw [isGoodMask_eq]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [maskOnlyPresent_eq]
      rw [List.all_eq_true]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hj_S : j < S.length := by simpa [agentType_eq] using hj
      simp only [List.getElem_zipIdx, zero_add, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hbit : (maskOf v).testBit j = true
      · right
        rw [hmask_bit v j hj_S] at hbit
        dsimp only [bitOf] at hbit
        rw [dite_eq_left hv_lt, dite_eq_left hj_S] at hbit
        split_ifs at hbit with hedge
        have hadj : I.toSimpleGraph.Adj ⟨v, hv_lt⟩ ⟨S[j], hS.2.1 _ (List.getElem_mem hj_S)⟩ :=
          hedge
        obtain ⟨_, e, he, hsym⟩ := (I.toSimpleGraph_adj_iff _ _).1 hadj
        simp only [agentType_eq, List.getElem_map]
        rcases Sym2.eq_iff.1 hsym with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
        · dsimp only at hu hv'
          have h1 := (edgeValBetween_of_mem hwf he).1
          rw [hu, hv'] at h1
          rw [h1]; rfl
        · dsimp only at hu hv'
          have h2 := (edgeValBetween_of_mem hwf he).2
          rw [hu, hv'] at h2
          rw [h2]; rfl
      · left; exact Bool.eq_false_iff.2 hbit
    · rw [typeMaxSelf_eq_maxVal hwf hS hv,
        ← agentUtil_indep_eq_typeSelfUtil hwf hS hv (hmatch_edge hv)]
      exact hmax_all ⟨v, hv_lt⟩
  have heS_in_I : ∀ q : Fin n2, ∃ idx : Fin I.edges.length, I.edges[idx.val] = eS[q.val] :=
    fun q => by
      have hmem : eS[q.val] ∈ I.edges := (List.mem_filter.1 (List.getElem_mem q.isLt)).1
      obtain ⟨idx, hi, hEq⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hi⟩, hEq⟩
  let yVal : Fin n2 → Bool := fun q =>
    decide ((φ (edgeEquiv hwf (Classical.choose (heS_in_I q)))).val = eS[q.val].u)
  have hinS_match : ∀ (idx : Fin I.edges.length) (q : Fin n2),
      I.edges[idx.val] = eS[q.val] →
      ((φ (edgeEquiv hwf idx)).val = I.edges[idx.val].u ↔ yVal q = true) := by
    intro idx q hEq
    have hnd_I : I.edges.Nodup := List.Nodup.of_map (fun e : WeightedEdge => s(e.u, e.v)) hwf.2
    have hch := Classical.choose_spec (heS_in_I q)
    have hidx_eq : idx = Classical.choose (heS_in_I q) :=
      List.nodup_iff_injective_getElem.1 hnd_I (hEq.trans hch.symm)
    dsimp only [yVal]
    rw [hidx_eq, hch, decide_eq_true_eq]
  let xNat : Fin n1 → ℕ := fun i =>
    (indepAgents I S).countP fun v =>
      decide (agentType I S v = gps[i.val].1) && decide (maskOf v = gps[i.val].2)
  let xVec : Fin (n1 + n2) → ℤ := fun r =>
    if h : r.val < n1 then (xNat ⟨r.val, h⟩ : ℤ)
    else if yVal ⟨r.val - n1, by omega⟩ then 1 else 0
  have hnd_ind : (indepAgents I S).Nodup := List.nodup_range.filter _
  have hnd_gps : gps.Nodup := (computeGoodPairs_spec I S).1
  have htype_sum_nat : ∀ τ : AgentType,
      (∑ i : Fin n1, if gps[i.val].1 = τ then xNat i else 0) =
        (indepAgents I S).countP fun v => decide (agentType I S v = τ) := by
    intro τ
    have hcnt_eq : ∀ i : Fin n1,
        xNat i = ((indepAgents I S).toFinset.filter fun v =>
          agentType I S v = gps[i.val].1 ∧ maskOf v = gps[i.val].2).card := fun i => by
      dsimp only [xNat]
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_ind.filter _)]
      congr 1; ext v; simp
    have htot_eq : ((indepAgents I S).countP fun v => decide (agentType I S v = τ)) =
        ((indepAgents I S).toFinset.filter fun v => agentType I S v = τ).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_ind.filter _)]
      congr 1; ext v; simp
    rw [htot_eq]
    simp_rw [hcnt_eq, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n1 => gps[i.val].1 = τ),
          ∑ _ ∈ (indepAgents I S).toFinset.filter (fun v =>
            agentType I S v = gps[i.val].1 ∧ maskOf v = gps[i.val].2), 1
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n1 => gps[i.val].1 = τ),
            ∑ v ∈ (indepAgents I S).toFinset,
              if v ∈ (indepAgents I S).toFinset.filter (fun u =>
                agentType I S u = gps[i.val].1 ∧ maskOf u = gps[i.val].2) then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
      _ = ∑ v ∈ (indepAgents I S).toFinset,
            ∑ i ∈ Finset.univ.filter (fun i : Fin n1 => gps[i.val].1 = τ),
              if v ∈ (indepAgents I S).toFinset.filter (fun u =>
                agentType I S u = gps[i.val].1 ∧ maskOf u = gps[i.val].2) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ v ∈ (indepAgents I S).toFinset, if agentType I S v = τ then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv_l := List.mem_toFinset.1 hv
          by_cases hτv : agentType I S v = τ
          · rw [ite_eq_left hτv]
            obtain ⟨i₀, hi₀, hEq⟩ := List.getElem_of_mem (hmem_gps v hv_l)
            rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
            · simp [hv, hEq]
            · intro i _ hne
              have hneq_p : gps[i.val] ≠ (agentType I S v, maskOf v) := fun he =>
                hne (List.nodup_iff_injective_getElem.1 hnd_gps (he.trans hEq.symm))
              simp only [Finset.mem_filter, hv, true_and, ite_eq_right_iff]
              intro ⟨h1, h2⟩; exact absurd (Prod.ext h1.symm h2.symm) hneq_p
            · intro hnot; exfalso; apply hnot; simp [hEq, hτv]
          · rw [ite_eq_right hτv]
            refine Finset.sum_eq_zero fun i hi => ?_
            have h1 := (Finset.mem_filter.1 hi).2
            simp only [Finset.mem_filter, hv, true_and, ite_eq_right_iff]
            intro ⟨h2, _⟩; exact absurd (h2.trans h1) hτv
      _ = ∑ _ ∈ (indepAgents I S).toFinset.filter (fun v => agentType I S v = τ), 1 := by
          rw [Finset.sum_filter]
  have hP_vars : (buildVCILPFrom I S gps).numVars = n1 + n2 := by
    simp [buildVCILPFrom_eq, hwfB, n1, n2, eS]
  refine ⟨fun r => xVec ⟨r.val, hP_vars ▸ r.isLt⟩, fun c hc => ?_⟩
  have hsum_cast :
      (∑ j : Fin (buildVCILPFrom I S gps).numVars,
        c.coeffs.getD j.val 0 * xVec ⟨j.val, hP_vars ▸ j.isLt⟩) =
      ∑ r : Fin (n1 + n2), c.coeffs.getD r.val 0 * xVec r :=
    Finset.sum_bij (fun j _ => ⟨j.val, hP_vars ▸ j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.val, hP_vars.symm ▸ r.isLt⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_cast]
  simp only [buildVCILPFrom_eq, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.mem_append] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
  · simp only [vcNonnegX_eq, List.mem_map, List.mem_range] at hc
    obtain ⟨idx, hidx, rfl⟩ := hc
    have hidx' : idx < n1 := hidx
    change (∑ r : Fin (n1 + n2),
      (((List.range (n1 + n2)).map fun r => if decide (r = idx) then (-1 : ℤ) else 0).getD
        r.val 0) * xVec r) ≤ 0
    have hterm : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = idx) then (-1 : ℤ) else 0).getD
          r.val 0) * xVec r = if r = ⟨idx, by omega⟩ then -xVec ⟨idx, by omega⟩ else 0 := by
      intro r
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨idx, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ idx := fun h => hr (Fin.ext h)
        simp [hr, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, xVec, hidx', ↓reduceDIte]
    omega
  · simp only [vcNonnegY_eq, List.mem_map, List.mem_range] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    have hq' : q < n2 := hq
    change (∑ r : Fin (n1 + n2),
      (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (-1 : ℤ) else 0).getD
        r.val 0) * xVec r) ≤ 0
    have hterm : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (-1 : ℤ) else 0).getD
          r.val 0) * xVec r =
          if r = ⟨n1 + q, by omega⟩ then -xVec ⟨n1 + q, by omega⟩ else 0 := by
      intro r
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨n1 + q, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ n1 + q := fun h => hr (Fin.ext h)
        simp [hr, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, xVec,
      show ¬(n1 + q < n1) by omega, ↓reduceDIte]
    split_ifs <;> omega
  · simp only [vcUpperY_eq, List.mem_map, List.mem_range] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    have hq' : q < n2 := hq
    change (∑ r : Fin (n1 + n2),
      (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (1 : ℤ) else 0).getD
        r.val 0) * xVec r) ≤ 1
    have hterm : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (1 : ℤ) else 0).getD
          r.val 0) * xVec r =
          if r = ⟨n1 + q, by omega⟩ then xVec ⟨n1 + q, by omega⟩ else 0 := by
      intro r
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨n1 + q, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ n1 + q := fun h => hr (Fin.ext h)
        simp [hr, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, xVec,
      show ¬(n1 + q < n1) by omega, ↓reduceDIte]
    split_ifs <;> omega
  · simp only [vcTypeUpper_eq, List.mem_map] at hc
    obtain ⟨τ, -, rfl⟩ := hc
    rw [sum_fin_add_split]
    have hright : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (1 : ℤ) else 0) ++
          List.replicate n2 0).getD (n1 + q.val) 0 * xVec ⟨n1 + q.val, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]), List.getElem_append_right (by simp [n1])]
      simp [n1]
    have hleft : ∑ i : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (1 : ℤ) else 0) ++
          List.replicate n2 0).getD i.val 0 * xVec ⟨i.val, by omega⟩ =
        ∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then (xNat i : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega),
        List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map, xVec, i.isLt, ↓reduceDIte, decide_eq_true_eq]
      split_ifs <;> simp
    rw [hleft, hright, add_zero]
    have hcast : (∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then (xNat i : ℤ) else 0) =
        ((∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then xNat i else 0 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    rw [hcast, htype_sum_nat τ]
  · simp only [vcTypeLower_eq, List.mem_map] at hc
    obtain ⟨τ, -, rfl⟩ := hc
    rw [sum_fin_add_split]
    have hright : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++
          List.replicate n2 0).getD (n1 + q.val) 0 * xVec ⟨n1 + q.val, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]), List.getElem_append_right (by simp [n1])]
      simp [n1]
    have hleft : ∑ i : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++
          List.replicate n2 0).getD i.val 0 * xVec ⟨i.val, by omega⟩ =
        -(∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then (xNat i : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega),
        List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map, xVec, i.isLt, ↓reduceDIte, decide_eq_true_eq]
      split_ifs <;> simp
    rw [hleft, hright, add_zero]
    have hcast : (∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then (xNat i : ℤ) else 0) =
        ((∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then xNat i else 0 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    rw [hcast, htype_sum_nat τ]
  · simp only [vcCoverEF_eq, List.mem_map] at hc
    obtain ⟨⟨s, j⟩, hsj, rfl⟩ := hc
    obtain ⟨j', hj', hpair⟩ := List.getElem_of_mem hsj
    have hj_lt : j' < S.length := by simpa using hj'
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hs_lt : S[j'] < I.numAgents := hS.2.1 S[j'] (List.getElem_mem hj_lt)
    have hutil_eq := agentUtil_cover_eq_sum_inS_add_cross hwf hS hor (j := ⟨j', hj_lt⟩) maskOf
      (fun idx v hv hsym => hmatch_edge hv idx ⟨j', hj_lt⟩ hsym) yVal hinS_match
    have hmax_ge : agentMaxVal I S[j'] ≤ I.toGraphicalInstance.agentUtil φ ⟨S[j'], hs_lt⟩ := by
      rw [agentMaxVal_eq_maxVal hwf hs_lt]; exact hmax_all ⟨S[j'], hs_lt⟩
    have hcross_sum :
        (∑ v ∈ (indepAgents I S).toFinset, crossUtil j' (agentType I S v) (maskOf v)) =
        ∑ i : Fin n1, xNat i * crossUtil j' (gps[i.val]'i.isLt).1 (gps[i.val]'i.isLt).2 := by
      have hcnt_eq : ∀ i : Fin n1,
          xNat i * crossUtil j' (gps[i.val]'i.isLt).1 (gps[i.val]'i.isLt).2 =
            ∑ v ∈ (indepAgents I S).toFinset.filter (fun u =>
              agentType I S u = (gps[i.val]'i.isLt).1 ∧ maskOf u = (gps[i.val]'i.isLt).2),
              crossUtil j' (agentType I S v) (maskOf v) := fun i => by
        have hcongr : ∑ v ∈ (indepAgents I S).toFinset.filter (fun u =>
              agentType I S u = (gps[i.val]'i.isLt).1 ∧ maskOf u = (gps[i.val]'i.isLt).2),
              crossUtil j' (agentType I S v) (maskOf v) =
            ∑ _ ∈ (indepAgents I S).toFinset.filter (fun u =>
              agentType I S u = (gps[i.val]'i.isLt).1 ∧ maskOf u = (gps[i.val]'i.isLt).2),
              crossUtil j' (gps[i.val]'i.isLt).1 (gps[i.val]'i.isLt).2 :=
          Finset.sum_congr rfl fun v hv => by
            have hf := (Finset.mem_filter.1 hv).2; rw [hf.1, hf.2]
        rw [hcongr, Finset.sum_const, smul_eq_mul]
        congr 1
        dsimp only [xNat]
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_ind.filter _)]
        congr 1; ext v; simp
      simp_rw [hcnt_eq]
      symm
      calc ∑ i : Fin n1,
            ∑ v ∈ (indepAgents I S).toFinset.filter (fun u =>
              agentType I S u = (gps[i.val]'i.isLt).1 ∧ maskOf u = (gps[i.val]'i.isLt).2),
              crossUtil j' (agentType I S v) (maskOf v)
          = ∑ i : Fin n1, ∑ v ∈ (indepAgents I S).toFinset,
              if agentType I S v = (gps[i.val]'i.isLt).1 ∧ maskOf v = (gps[i.val]'i.isLt).2 then
                crossUtil j' (agentType I S v) (maskOf v) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
        _ = ∑ v ∈ (indepAgents I S).toFinset, ∑ i : Fin n1,
              if agentType I S v = (gps[i.val]'i.isLt).1 ∧ maskOf v = (gps[i.val]'i.isLt).2 then
                crossUtil j' (agentType I S v) (maskOf v) else 0 := Finset.sum_comm
        _ = ∑ v ∈ (indepAgents I S).toFinset, crossUtil j' (agentType I S v) (maskOf v) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨i₀, hi₀, hEq⟩ := List.getElem_of_mem (hmem_gps v (List.mem_toFinset.1 hv))
            rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
            · simp [hEq]
            · intro i _ hne
              have hneq_p : gps[i.val]'i.isLt ≠ (agentType I S v, maskOf v) := fun he =>
                hne (List.nodup_iff_injective_getElem.1 hnd_gps (he.trans hEq.symm))
              simp only [ite_eq_right_iff]
              intro ⟨h1, h2⟩; exact absurd (Prod.ext h1.symm h2.symm) hneq_p
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [sum_fin_add_split]
    have hX_eval : ∑ i : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => -((crossUtil j' p.1 p.2 : ℕ) : ℤ)) ++
          (eS.map fun e => if decide (e.u = S[j']) then -((e.valU : ℕ) : ℤ)
            else if decide (e.v = S[j']) then ((e.valV : ℕ) : ℤ) else 0)).getD i.val 0 *
          xVec ⟨i.val, by omega⟩ =
        -((∑ i : Fin n1,
          xNat i * crossUtil j' (gps[i.val]'i.isLt).1 (gps[i.val]'i.isLt).2 : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega), List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map, xVec, i.isLt, ↓reduceDIte]
      ring
    have hY_eval : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => -((crossUtil j' p.1 p.2 : ℕ) : ℤ)) ++
          (eS.map fun e => if decide (e.u = S[j']) then -((e.valU : ℕ) : ℤ)
            else if decide (e.v = S[j']) then ((e.valV : ℕ) : ℤ) else 0)).getD (n1 + q.val) 0 *
          xVec ⟨n1 + q.val, by omega⟩ =
        (((eS.map fun e => if decide (e.v = S[j']) then e.valV else 0).sum : ℕ) : ℤ) -
          ((∑ q : Fin n2,
            if (eS[q.val]'q.isLt).u = S[j'] then if yVal q then (eS[q.val]'q.isLt).valU else 0
            else if (eS[q.val]'q.isLt).v = S[j'] then if yVal q then 0 else (eS[q.val]'q.isLt).valV
            else 0 : ℕ) : ℤ) := by
      rw [list_sum_map_eq_sum_fin eS (fun e => if decide (e.v = S[j']) then e.valV else 0)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hlen1 : (gps.map fun (p : AgentType × ℕ) =>
          -((crossUtil j' p.1 p.2 : ℕ) : ℤ)).length = n1 := by simp [n1]
      rw [List.getD_eq_getElem _ _ (by simp [n1, n2]), List.getElem_append_right (by omega)]
      simp only [hlen1, Nat.add_sub_cancel_left, List.getElem_map, xVec,
        show ¬(n1 + q.val < n1) by omega, ↓reduceDIte]
      have hne_q : (eS[q.val]'q.isLt).u ≠ (eS[q.val]'q.isLt).v :=
        (hwf.1 _ (List.mem_filter.1 (List.getElem_mem q.isLt)).1).2.2
      by_cases hu : (eS[q.val]'q.isLt).u = S[j']
      · have hnv : (eS[q.val]'q.isLt).v ≠ S[j'] := by omega
        simp only [hu, decide_true, ↓reduceIte, hnv, decide_false, Bool.false_eq_true]
        cases yVal q <;> simp
      · by_cases hv : (eS[q.val]'q.isLt).v = S[j']
        · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, hv, decide_true]
          cases yVal q <;> simp
        · simp [hu, hv]
    rw [hX_eval, hY_eval]
    rw [hutil_eq, hcross_sum] at hmax_ge
    change _ ≤ (((eS.map fun e => if decide (e.v = S[j']) then e.valV else 0).sum : ℕ) : ℤ) -
      (agentMaxVal I S[j'] : ℤ)
    have hmax_z : (agentMaxVal I S[j'] : ℤ) ≤
        ((∑ q : Fin n2,
          if (eS[q.val]'q.isLt).u = S[j'] then if yVal q then (eS[q.val]'q.isLt).valU else 0
          else if (eS[q.val]'q.isLt).v = S[j'] then if yVal q then 0 else (eS[q.val]'q.isLt).valV
          else 0 : ℕ) : ℤ) +
        ((∑ i : Fin n1,
          xNat i * crossUtil j' (gps[i.val]'i.isLt).1 (gps[i.val]'i.isLt).2 : ℕ) : ℤ) := by
      exact_mod_cast hmax_ge
    linarith

/-- Backward direction: from any verified integer solution `sol` of
`buildVCILPFrom I S (computeGoodPairs I S)` on well-formed `I` and valid cover `S`,
`reconstructVCOwners I S (computeGoodPairs I S) sol` decodes to an envy-free orientation of `I`. -/
theorem reconstructVCOwners_spec {I : EncodedGraphicalInstance} {S : List ℕ}
    (hwf : I.WellFormed) (hS : ValidCover I S) {sol : List ℤ}
    (hchk : IntegerProgram.check (buildVCILPFrom I S (computeGoodPairs I S), sol) = true) :
    let gps := computeGoodPairs I S
    let owners := reconstructVCOwners I S gps sol
    owners.length = I.edges.length ∧
    (∀ w ∈ owners, w < I.numAgents) ∧
    (∀ hpos : 0 < I.numAgents, I.toGraphicalInstance.IsEF (I.decodeAllocation owners hpos)) := by
  classical
  have hwfB : I.wellFormedBool = true := (I.wellFormedBool_eq_true_iff).2 hwf
  set gps := computeGoodPairs I S
  set eS := edgesInS I S
  set n1 := gps.length
  set n2 := eS.length
  set owners := reconstructVCOwners I S gps sol
  have hlen : owners.length = I.edges.length := by simp [owners, reconstructVCOwners_eq]
  have howner_end : ∀ idx : Fin I.edges.length,
      owners[idx.val]'(by omega) = I.edges[idx.val].u ∨
      owners[idx.val]'(by omega) = I.edges[idx.val].v := fun idx => by
    simp only [owners, reconstructVCOwners_eq, List.getElem_map]
    split_ifs <;> simp
  have hbound : ∀ w ∈ owners, w < I.numAgents := by
    intro w hw
    obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : idx < I.edges.length := by omega
    rcases howner_end ⟨idx, hi'⟩ with h1 | h2
    · rw [h1]; exact (hwf.1 _ (List.getElem_mem hi')).1
    · rw [h2]; exact (hwf.1 _ (List.getElem_mem hi')).2.1
  refine ⟨hlen, hbound, fun hpos => ?_⟩
  have hP_vars : (buildVCILPFrom I S gps).numVars = n1 + n2 := by
    simp [buildVCILPFrom_eq, hwfB, n1, n2, eS]
  have hall_c : ∀ c ∈ (buildVCILPFrom I S gps).constraints,
      ∑ r : Fin (n1 + n2), c.coeffs.getD r.val 0 * sol.getD r.val 0 ≤ c.rhs := by
    intro c hc
    simp only [IntegerProgram.check, List.all_eq_true, decide_eq_true_eq] at hchk
    have hc' := hchk c hc
    rw [Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq] at hc'
    have heq : ∑ r : Fin (n1 + n2), c.coeffs.getD r.val 0 * sol.getD r.val 0 =
        _root_.dotProduct (Mathlib.Tactic.Matrix.ofList (buildVCILPFrom I S gps).numVars c.coeffs)
          (Mathlib.Tactic.Matrix.ofList (buildVCILPFrom I S gps).numVars sol) := by
      unfold _root_.dotProduct
      refine Finset.sum_bij (fun r _ => ⟨r.val, hP_vars.symm ▸ r.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, hP_vars ▸ j.isLt⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => by simp [Mathlib.Tactic.Matrix.ofList_apply])
    exact heq.trans_le hc'
  have hc_mem : ∀ c, c ∈ vcNonnegX n1 n2 ∨ c ∈ vcNonnegY n1 n2 ∨ c ∈ vcUpperY n1 n2 ∨
      c ∈ vcTypeUpper I S gps ∨ c ∈ vcTypeLower I S gps ∨ c ∈ vcCoverEF I S gps →
      ∑ r : Fin (n1 + n2), c.coeffs.getD r.val 0 * sol.getD r.val 0 ≤ c.rhs := by
    intro c hc
    apply hall_c c
    simp only [buildVCILPFrom_eq, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_append]
    tauto
  have hx_nonneg : ∀ idx : Fin n1, 0 ≤ sol.getD idx.val 0 := by
    intro idx
    have hrow := hc_mem _ (Or.inl (List.mem_map.2 ⟨idx.val, List.mem_range.2 idx.isLt, rfl⟩))
    have hterm : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = idx.val) then (-1 : ℤ) else 0).getD
          r.val 0) * sol.getD r.val 0 =
        if r = ⟨idx.val, by omega⟩ then -sol.getD idx.val 0 else 0 := fun r => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨idx.val, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ idx.val := fun h => hr (Fin.ext h)
        simp [hr, hne]
    simp_rw [hterm] at hrow
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    omega
  have hy_bin : ∀ q : Fin n2, sol.getD (n1 + q.val) 0 = 0 ∨ sol.getD (n1 + q.val) 0 = 1 := by
    intro q
    have hlo := hc_mem _ (Or.inr (Or.inl (List.mem_map.2 ⟨q.val, List.mem_range.2 q.isLt, rfl⟩)))
    have hhi := hc_mem _ (Or.inr (Or.inr (Or.inl
      (List.mem_map.2 ⟨q.val, List.mem_range.2 q.isLt, rfl⟩))))
    have ht1 : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q.val) then (-1 : ℤ) else 0).getD
          r.val 0) * sol.getD r.val 0 =
        if r = ⟨n1 + q.val, by omega⟩ then -sol.getD (n1 + q.val) 0 else 0 := fun r => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨n1 + q.val, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ n1 + q.val := fun h => hr (Fin.ext h)
        simp [hr, hne]
    have ht2 : ∀ r : Fin (n1 + n2),
        (((List.range (n1 + n2)).map fun r => if decide (r = n1 + q.val) then (1 : ℤ) else 0).getD
          r.val 0) * sol.getD r.val 0 =
        if r = ⟨n1 + q.val, by omega⟩ then sol.getD (n1 + q.val) 0 else 0 := fun r => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hr : r = ⟨n1 + q.val, by omega⟩
      · subst hr; simp
      · have hne : r.val ≠ n1 + q.val := fun h => hr (Fin.ext h)
        simp [hr, hne]
    simp_rw [ht1] at hlo
    simp_rw [ht2] at hhi
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlo hhi
    omega
  set pad := List.ofFn fun idx : Fin n1 => (gps[idx.val], sol.getD idx.val 0)
  have hpad_sum : ∀ τ ∈ observedTypes I S,
      (pad.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum =
        ((indepAgents I S).filter fun v => decide (agentType I S v = τ)).length := by
    intro τ hτ
    have hup := hc_mem _ (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_map.2 ⟨τ, hτ, rfl⟩)))))
    have hlo := hc_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_map.2 ⟨τ, hτ, rfl⟩))))))
    rw [sum_fin_add_split] at hup hlo
    have hrup : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (1 : ℤ) else 0) ++
          List.replicate n2 0).getD (n1 + q.val) 0 * sol.getD (n1 + q.val) 0 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]), List.getElem_append_right (by simp [n1])]
      simp [n1]
    have hrlo : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++
          List.replicate n2 0).getD (n1 + q.val) 0 * sol.getD (n1 + q.val) 0 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]), List.getElem_append_right (by simp [n1])]
      simp [n1]
    have hlup : ∑ i : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (1 : ℤ) else 0) ++
          List.replicate n2 0).getD i.val 0 * sol.getD i.val 0 =
        ∑ i : Fin n1, if (gps[i.val]'i.isLt).1 = τ then ((sol.getD i.val 0).toNat : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega), List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map, decide_eq_true_eq]
      have hnn := hx_nonneg i
      split_ifs <;> omega
    have hllo : ∑ i : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++
          List.replicate n2 0).getD i.val 0 * sol.getD i.val 0 =
        -(∑ i : Fin n1,
          if (gps[i.val]'i.isLt).1 = τ then ((sol.getD i.val 0).toNat : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega), List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map, decide_eq_true_eq]
      have hnn := hx_nonneg i
      split_ifs <;> omega
    rw [hlup, hrup, add_zero] at hup
    rw [hllo, hrlo, add_zero] at hlo
    dsimp only at hup hlo
    have heq_z : (∑ i : Fin n1,
        if (gps[i.val]'i.isLt).1 = τ then ((sol.getD i.val 0).toNat : ℤ) else 0) =
        (((indepAgents I S).countP fun v => decide (agentType I S v = τ)) : ℤ) := by linarith
    have hpad_fin : (pad.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0).sum =
        ∑ i : Fin n1, if gps[i.val].1 = τ then (sol.getD i.val 0).toNat else 0 := by
      have hm : (pad.map fun q => if decide (q.1.1 = τ) then q.2.toNat else 0) =
          List.ofFn fun i : Fin n1 => if gps[i.val].1 = τ then (sol.getD i.val 0).toNat else 0 := by
        apply List.ext_getElem (by simp [pad])
        intro i hi₁ hi₂
        simp [pad]
      rw [hm, List.sum_ofFn]
    rw [hpad_fin, ← List.countP_eq_length_filter]
    have hcast :
        ((∑ i : Fin n1, if gps[i.val].1 = τ then (sol.getD i.val 0).toNat else 0 : ℕ) : ℤ) =
        ∑ i : Fin n1, if gps[i.val].1 = τ then ((sol.getD i.val 0).toNat : ℤ) else 0 := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    exact_mod_cast hcast.trans heq_z
  set φ := I.decodeAllocation owners hpos
  have hφ_edge : ∀ idx : Fin I.edges.length,
      (φ (edgeEquiv hwf idx)).val = owners[idx.val]'(by omega) := fun idx =>
    I.decodeAllocation_edge hwf hlen hbound hpos idx
  have hor : I.toGraphicalInstance.IsOrientation φ := by
    rw [I.toGraphicalInstance.isOrientation_iff]
    intro e
    obtain ⟨idx, rfl⟩ := (edgeEquiv hwf).surjective e
    have h1 := hφ_edge idx
    change φ (edgeEquiv hwf idx) ∈
      s((⟨I.edges[idx.val].u, _⟩ : Fin I.numAgents), ⟨I.edges[idx.val].v, _⟩)
    rw [Sym2.mem_iff]
    rcases howner_end idx with hu | hv
    · exact Or.inl (Fin.ext (h1.trans hu))
    · exact Or.inr (Fin.ext (h1.trans hv))
  let maskFn : ℕ → ℕ := assignMaskOfAgent I S gps sol
  have hcross_match : ∀ (idx : Fin I.edges.length) {v : ℕ} (hv : v ∈ indepAgents I S)
      (j : Fin S.length),
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(v, S[j.val]) →
      ((φ (edgeEquiv hwf idx)).val = v ↔ (maskFn v).testBit j.val = true) := by
    intro idx v hv j hsym
    have hv_notS : v ∉ S := by have := (List.mem_filter.1 hv).2; simpa using this
    have hs_mem : S[j.val] ∈ S := List.getElem_mem j.isLt
    have hne_vs : v ≠ S[j.val] := fun h => hv_notS (h ▸ hs_mem)
    rw [hφ_edge idx]
    simp only [owners, reconstructVCOwners_eq, List.getElem_map]
    rcases Sym2.eq_iff.1 hsym with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
    · have hu_notS : I.edges[idx.val].u ∉ S := hu ▸ hv_notS
      have hidxS : S.idxOf I.edges[idx.val].v = j.val := by
        rw [hv']; exact List.Nodup.idxOf_getElem hS.1 j.val j.isLt
      have hnot_both : ¬(decide (I.edges[idx.val].u ∈ S) && decide (I.edges[idx.val].v ∈ S)) =
          true := by simp [hu_notS]
      have hnot_u : ¬(decide (I.edges[idx.val].u ∈ S) = true) := by simp [hu_notS]
      rw [ite_eq_right hnot_both, ite_eq_right hnot_u, hidxS, hu]
      change (if (maskFn v).testBit j.val = true then v else I.edges[idx.val].v) = v ↔ _
      cases hb : (maskFn v).testBit j.val
      · simp [hv', hne_vs.symm]
      · simp
    · have hv_notS' : I.edges[idx.val].v ∉ S := hv' ▸ hv_notS
      have hu_mem : I.edges[idx.val].u ∈ S := hu ▸ hs_mem
      have hidxS : S.idxOf I.edges[idx.val].u = j.val := by
        rw [hu]; exact List.Nodup.idxOf_getElem hS.1 j.val j.isLt
      have hnot_both : ¬(decide (I.edges[idx.val].u ∈ S) && decide (I.edges[idx.val].v ∈ S)) =
          true := by simp [hv_notS']
      have hu_dec : decide (I.edges[idx.val].u ∈ S) = true := decide_eq_true hu_mem
      rw [ite_eq_right hnot_both, ite_eq_left hu_dec, hidxS, hv']
      change (if (maskFn v).testBit j.val = true then v else I.edges[idx.val].u) = v ↔ _
      cases hb : (maskFn v).testBit j.val
      · simp [hu, hne_vs.symm]
      · simp
  let yVal : Fin n2 → Bool := fun q => decide (sol.getD (n1 + q.val) 0 = 1)
  have hinS_match : ∀ (idx : Fin I.edges.length) (q : Fin n2),
      I.edges[idx.val] = eS[q.val] →
      ((φ (edgeEquiv hwf idx)).val = I.edges[idx.val].u ↔ yVal q = true) := by
    intro idx q hEq
    have hnd_eS : eS.Nodup :=
      (List.Nodup.of_map (fun e : WeightedEdge => s(e.u, e.v)) hwf.2).filter _
    have hfilt := (List.mem_filter.1 (List.getElem_mem q.isLt)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    have hne : I.edges[idx.val].u ≠ I.edges[idx.val].v :=
      (hwf.1 _ (List.getElem_mem idx.isLt)).2.2
    rw [hφ_edge idx]
    simp only [owners, reconstructVCOwners_eq, List.getElem_map]
    have hidxQ : eS.idxOf I.edges[idx.val] = q.val := by
      rw [hEq]; exact List.Nodup.idxOf_getElem hnd_eS q.val q.isLt
    have huS : I.edges[idx.val].u ∈ S := hEq ▸ hfilt.1
    have hvS : I.edges[idx.val].v ∈ S := hEq ▸ hfilt.2
    have hboth : (decide (I.edges[idx.val].u ∈ S) && decide (I.edges[idx.val].v ∈ S)) = true := by
      simp [huS, hvS]
    rw [ite_eq_left hboth, hidxQ]
    dsimp only [yVal]
    cases hb : decide (sol.getD (n1 + q.val) 0 = 1)
    · simp [hne.symm]
    · simp
  rw [I.toGraphicalInstance.isEF_iff_forall_maxVal_le_of_isOrientation hor]
  intro i
  by_cases hiS : i.val ∈ S
  · obtain ⟨j, hj, hSj⟩ := List.getElem_of_mem hiS
    have hutil_eq := agentUtil_cover_eq_sum_inS_add_cross hwf hS hor (j := ⟨j, hj⟩) maskFn
      (fun idx v hv hsym => hcross_match idx hv ⟨j, hj⟩ hsym) yVal hinS_match
    have hfi : i = ⟨S[j], hS.2.1 S[j] (List.getElem_mem hj)⟩ := Fin.ext hSj.symm
    rw [hfi, hutil_eq, ← agentMaxVal_eq_maxVal hwf]
    have hcross_eq :
        (∑ v ∈ (indepAgents I S).toFinset, crossUtil j (agentType I S v) (maskFn v)) =
        ∑ idx : Fin n1, (sol.getD idx.val 0).toNat * crossUtil j gps[idx.val].1 gps[idx.val].2 := by
      have hgroup :
          (∑ v ∈ (indepAgents I S).toFinset, crossUtil j (agentType I S v) (maskFn v)) =
          ∑ τ ∈ (observedTypes I S).toFinset,
            ∑ v ∈ (indepAgents I S).toFinset.filter (fun u => agentType I S u = τ),
              crossUtil j τ (maskFn v) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := agentType I S)
          (t := (observedTypes I S).toFinset)
          (fun v hv => List.mem_toFinset.2 (mem_dedupList.2
            (List.mem_map.2 ⟨v, List.mem_toFinset.1 hv, rfl⟩)))]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.1 hv).2]
      rw [hgroup]
      have hper_type : ∀ τ ∈ (observedTypes I S).toFinset,
          (∑ v ∈ (indepAgents I S).toFinset.filter (fun u => agentType I S u = τ),
            crossUtil j τ (maskFn v)) =
          (pad.map fun q =>
            if decide (q.1.1 = τ) then q.2.toNat * crossUtil j τ q.1.2 else 0).sum := by
        intro τ hτ
        have hτ_l := List.mem_toFinset.1 hτ
        obtain ⟨hr_lt, hr_inj, hr_surj⟩ := rank_bij_indep I S τ
        set grp := (indepAgents I S).filter fun v => decide (agentType I S v = τ)
        have hfin_eq : (indepAgents I S).toFinset.filter (fun u => agentType I S u = τ) =
            grp.toFinset := by ext v; simp [grp]
        rw [hfin_eq]
        have hbij : ∑ v ∈ grp.toFinset, crossUtil j τ (maskFn v) =
            ∑ r ∈ Finset.range grp.length,
              crossUtil j τ (pad.foldl (selectStep τ) ((false, r), 0)).2 := by
          refine Finset.sum_bij
            (fun v _ => ((indepAgents I S).filter fun u =>
              decide (u < v) && decide (agentType I S u = τ)).length)
            (fun v hv => Finset.mem_range.2 (hr_lt v (List.mem_toFinset.1 hv)))
            (fun v₁ h₁ v₂ h₂ hEq => hr_inj v₁ (List.mem_toFinset.1 h₁) v₂
              (List.mem_toFinset.1 h₂) hEq)
            (fun r hr => by
              obtain ⟨v, hv, hrv⟩ := hr_surj r (Finset.mem_range.1 hr)
              exact ⟨v, List.mem_toFinset.2 hv, hrv⟩)
            (fun v hv => by
              have hτv : agentType I S v = τ := by
                have := (List.mem_filter.1 (List.mem_toFinset.1 hv)).2; simpa using this
              dsimp only [maskFn]
              rw [assignMaskOfAgent_eq]
              rw [hτv, selectMaskForRank_eq_padded])
        rw [hbij, ← hpad_sum τ hτ_l, sum_selectStep_range]
      rw [Finset.sum_congr rfl hper_type]
      have hpad_fin : ∀ τ : AgentType,
          (pad.map fun q =>
            if decide (q.1.1 = τ) then q.2.toNat * crossUtil j τ q.1.2 else 0).sum =
          ∑ idx : Fin n1,
            if gps[idx.val].1 = τ then
              (sol.getD idx.val 0).toNat * crossUtil j gps[idx.val].1 gps[idx.val].2
            else 0 := fun τ => by
        have hm : (pad.map fun q =>
            if decide (q.1.1 = τ) then q.2.toNat * crossUtil j τ q.1.2 else 0) =
            List.ofFn fun idx : Fin n1 =>
              if gps[idx.val].1 = τ then
                (sol.getD idx.val 0).toNat * crossUtil j gps[idx.val].1 gps[idx.val].2
              else 0 := by
          apply List.ext_getElem (by simp [pad])
          intro idx hi₁ hi₂
          simp only [pad, List.getElem_map, List.getElem_ofFn, decide_eq_true_eq]
          split_ifs with h1
          · rw [h1]
          · rfl
        rw [hm, List.sum_ofFn]
      simp_rw [hpad_fin]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hmem_obs : (gps[idx.val]'idx.isLt).1 ∈ (observedTypes I S).toFinset :=
        List.mem_toFinset.2 ((computeGoodPairs_spec I S).2.2 (gps[idx.val]'idx.isLt) |>.1
          (List.getElem_mem idx.isLt)).1
      rw [Finset.sum_ite_eq, ite_eq_left hmem_obs]
    have hmem_zip : (S[j], j) ∈ S.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [hj]
    have hcov_ineq := hc_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (List.mem_map.2 ⟨(S[j], j), hmem_zip, rfl⟩))))))
    rw [sum_fin_add_split] at hcov_ineq
    have hX_eval : ∑ idx : Fin n1,
        ((gps.map fun (p : AgentType × ℕ) => -((crossUtil j p.1 p.2 : ℕ) : ℤ)) ++
          (eS.map fun e => if decide (e.u = S[j]) then -((e.valU : ℕ) : ℤ)
            else if decide (e.v = S[j]) then ((e.valV : ℕ) : ℤ) else 0)).getD idx.val 0 *
          sol.getD idx.val 0 =
        -((∑ idx : Fin n1, (sol.getD idx.val 0).toNat *
          crossUtil j (gps[idx.val]'idx.isLt).1 (gps[idx.val]'idx.isLt).2 : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [n1]; omega), List.getElem_append_left (by simp [n1])]
      simp only [List.getElem_map]
      have hnn := hx_nonneg idx
      have hcast : ((sol.getD idx.val 0).toNat : ℤ) = sol.getD idx.val 0 := Int.toNat_of_nonneg hnn
      rw [hcast]; ring
    have hY_eval : ∑ q : Fin n2,
        ((gps.map fun (p : AgentType × ℕ) => -((crossUtil j p.1 p.2 : ℕ) : ℤ)) ++
          (eS.map fun e => if decide (e.u = S[j]) then -((e.valU : ℕ) : ℤ)
            else if decide (e.v = S[j]) then ((e.valV : ℕ) : ℤ) else 0)).getD (n1 + q.val) 0 *
          sol.getD (n1 + q.val) 0 =
        (((eS.map fun e => if decide (e.v = S[j]) then e.valV else 0).sum : ℕ) : ℤ) -
          ((∑ q : Fin n2,
            if (eS[q.val]'q.isLt).u = S[j] then if yVal q then (eS[q.val]'q.isLt).valU else 0
            else if (eS[q.val]'q.isLt).v = S[j] then if yVal q then 0 else (eS[q.val]'q.isLt).valV
            else 0 : ℕ) : ℤ) := by
      rw [list_sum_map_eq_sum_fin eS (fun e => if decide (e.v = S[j]) then e.valV else 0)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hlen1 : (gps.map fun (p : AgentType × ℕ) =>
          -((crossUtil j p.1 p.2 : ℕ) : ℤ)).length = n1 := by simp [n1]
      rw [List.getD_eq_getElem _ _ (by simp [n1, n2]), List.getElem_append_right (by omega)]
      simp only [hlen1, Nat.add_sub_cancel_left, List.getElem_map]
      have hne_q : (eS[q.val]'q.isLt).u ≠ (eS[q.val]'q.isLt).v :=
        (hwf.1 _ (List.mem_filter.1 (List.getElem_mem q.isLt)).1).2.2
      dsimp only [yVal]
      rcases hy_bin q with h0 | h1
      · simp only [h0]
        by_cases hu : (eS[q.val]'q.isLt).u = S[j]
        · have hnv : (eS[q.val]'q.isLt).v ≠ S[j] := by omega
          simp [hu, hnv]
        · by_cases hv : (eS[q.val]'q.isLt).v = S[j]
          · simp [hu, hv]
          · simp [hu, hv]
      · simp only [h1]
        by_cases hu : (eS[q.val]'q.isLt).u = S[j]
        · have hnv : (eS[q.val]'q.isLt).v ≠ S[j] := by omega
          simp [hu, hnv]
        · by_cases hv : (eS[q.val]'q.isLt).v = S[j]
          · simp [hu, hv]
          · simp [hu, hv]
    rw [hX_eval, hY_eval] at hcov_ineq
    rw [hcross_eq]
    have hcov_z :
        -((∑ idx : Fin n1, (sol.getD idx.val 0).toNat *
            crossUtil j (gps[idx.val]'idx.isLt).1 (gps[idx.val]'idx.isLt).2 : ℕ) : ℤ) +
          ((((eS.map fun e => if decide (e.v = S[j]) then e.valV else 0).sum : ℕ) : ℤ) -
            ((∑ q : Fin n2,
              if (eS[q.val]'q.isLt).u = S[j] then if yVal q then (eS[q.val]'q.isLt).valU else 0
              else if (eS[q.val]'q.isLt).v = S[j] then if yVal q then 0 else (eS[q.val]'q.isLt).valV
              else 0 : ℕ) : ℤ)) ≤
          (((eS.map fun e => if decide (e.v = S[j]) then e.valV else 0).sum : ℕ) : ℤ) -
            (agentMaxVal I S[j] : ℤ) := hcov_ineq
    have hge_z : (agentMaxVal I S[j] : ℤ) ≤
        ((∑ q : Fin n2,
          if (eS[q.val]'q.isLt).u = S[j] then if yVal q then (eS[q.val]'q.isLt).valU else 0
          else if (eS[q.val]'q.isLt).v = S[j] then if yVal q then 0 else (eS[q.val]'q.isLt).valV
          else 0 : ℕ) : ℤ) +
        ((∑ idx : Fin n1, (sol.getD idx.val 0).toNat *
          crossUtil j (gps[idx.val]'idx.isLt).1 (gps[idx.val]'idx.isLt).2 : ℕ) : ℤ) := by linarith
    exact_mod_cast hge_z
  · have hv_ind : i.val ∈ indepAgents I S :=
      List.mem_filter.2 ⟨List.mem_range.2 i.isLt, by simp [hiS]⟩
    have hτ_obs : agentType I S i.val ∈ observedTypes I S :=
      mem_dedupList.2 (List.mem_map.2 ⟨i.val, hv_ind, rfl⟩)
    obtain ⟨hr_lt, _, _⟩ := rank_bij_indep I S (agentType I S i.val)
    have hrank_lt :
        ((indepAgents I S).filter fun u =>
          decide (u < i.val) && decide (agentType I S u = agentType I S i.val)).length <
        (pad.map fun q => if decide (q.1.1 = agentType I S i.val) then q.2.toNat else 0).sum := by
      rw [hpad_sum _ hτ_obs]
      exact hr_lt i.val (List.mem_filter.2 ⟨hv_ind, by simp⟩)
    obtain ⟨q, hq_pad, hq_τ, hq_mask⟩ :=
      selectStep_fold_mem (agentType I S i.val) pad _ hrank_lt
    have hq_gps : q.1 ∈ gps := by
      obtain ⟨idx, hi, hEq⟩ := List.getElem_of_mem hq_pad
      have hi' : idx < n1 := by simpa [pad] using hi
      have : q.1 = gps[idx] := by
        have := congrArg Prod.fst hEq; simpa [pad] using this.symm
      rw [this]; exact List.getElem_mem hi'
    have hgood : isGoodMask (agentType I S i.val) (maskFn i.val) = true := by
      have hmeq : maskFn i.val = q.1.2 := by
        dsimp only [maskFn]
        rw [assignMaskOfAgent_eq]
        rw [selectMaskForRank_eq_padded]
        exact hq_mask
      rw [hmeq, ← hq_τ]
      exact ((computeGoodPairs_spec I S).2.2 q.1 |>.1 hq_gps).2.2
    have hge_type : typeMaxSelf (agentType I S i.val) ≤
        typeSelfUtil (agentType I S i.val) (maskFn i.val) := by
      rw [isGoodMask_eq] at hgood
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
      exact hgood.2
    have hutil_eq := agentUtil_indep_eq_typeSelfUtil hwf hS hv_ind (mask := maskFn i.val)
      (fun idx j hsym => hcross_match idx hv_ind j hsym)
    have hmax_eq := typeMaxSelf_eq_maxVal hwf hS hv_ind
    simpa [hmax_eq, hutil_eq] using hge_type

end ILPEquivalence

/-! ### Headline theorems for Theorem 8 (`thm:ILP_VC`, `main.tex:291-356`) -/

section HeadlineTheorems

/-- **Soundness of `findEFByVertexCover`**: whenever `findEFByVertexCover I = some owners`, `I` is
well-formed, `owners` has one valid agent index per edge, and decoding `owners` yields an envy-free
allocation of `I.toGraphicalInstance`. -/
theorem findEFByVertexCover_sound {I : EncodedGraphicalInstance} {owners : List ℕ}
    (h : findEFByVertexCover I = some owners) :
    I.WellFormed ∧
    owners.length = I.edges.length ∧
    (∀ w ∈ owners, w < I.numAgents) ∧
    (∀ hpos : 0 < I.numAgents, I.toGraphicalInstance.IsEF (I.decodeAllocation owners hpos)) := by
  rw [findEFByVertexCover_eq] at h
  cases hwfB : I.wellFormedBool with
  | false => simp [hwfB] at h
  | true =>
    have hwf : I.WellFormed := (I.wellFormedBool_eq_true_iff).1 hwfB
    simp only [hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hsol : lenstraSolve
        (buildVCILPFrom I (findMinVertexCover I) (computeGoodPairs I (findMinVertexCover I))) with
    | none => rw [hsol] at h; cases h
    | some sol =>
      rw [hsol] at h
      injection h with hown
      subst hown
      have hchk := lenstraSolve_sound hsol
      exact ⟨hwf, reconstructVCOwners_spec hwf (validCover_findMinVertexCover I) hchk⟩

/-- Exact characterization of `(findEFByVertexCover I).isSome` as membership in `EFGraphical`. -/
theorem findEFByVertexCover_isSome_iff (I : EncodedGraphicalInstance) :
    (findEFByVertexCover I).isSome = true ↔ I ∈ EFGraphical := by
  rw [mem_EFGraphical_iff]
  constructor
  · intro hsome
    obtain ⟨owners, hown⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hwf, _, _, hEF⟩ := findEFByVertexCover_sound hown
    refine ⟨hwf, ?_⟩
    by_cases hzero : I.numAgents = 0
    · refine ⟨fun e => False.elim (by
          obtain ⟨p, _⟩ := e
          have hex : ∃ a : Fin I.numAgents, a ∈ p := Quot.inductionOn p fun q =>
            ⟨q.1, Sym2.mem_mk_left q.1 q.2⟩
          obtain ⟨a, _⟩ := hex
          exact Fin.elim0 (hzero ▸ a)), ?_⟩
      rw [I.toGraphicalInstance.isEF_iff]
      intro i; exact Fin.elim0 (hzero ▸ i)
    · exact ⟨I.decodeAllocation owners (Nat.pos_of_ne_zero hzero),
        hEF (Nat.pos_of_ne_zero hzero)⟩
  · rintro ⟨hwf, hEF⟩
    have hwfB : I.wellFormedBool = true := (I.wellFormedBool_eq_true_iff).2 hwf
    have hfeas := exists_ef_imp_vcILP_feasible hwf (validCover_findMinVertexCover I) hEF
    obtain ⟨sol, hsol, _⟩ := (lenstraSolve_spec _).2 hfeas
    rw [findEFByVertexCover_eq]
    simp [hwfB, hsol]

/-- **Constructive specification for Theorem 8 (`thm:ILP_VC`)**: on any well-formed encoded
graphical instance `I`, `findEFByVertexCover I` returns an encoded envy-free orientation if and
only if `I` admits an envy-free allocation. -/
theorem findEFByVertexCover_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed) :
    (∃ owners : List ℕ,
      findEFByVertexCover I = some owners ∧
      owners.length = I.edges.length ∧
      (∀ w ∈ owners, w < I.numAgents) ∧
      (∀ hpos : 0 < I.numAgents, I.toGraphicalInstance.IsEF (I.decodeAllocation owners hpos))) ↔
      ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ := by
  constructor
  · rintro ⟨owners, hown, _, _, _⟩
    exact (mem_EFGraphical_iff.1 ((findEFByVertexCover_isSome_iff I).1 (by simp [hown]))).2
  · intro hEF
    have hsome := (findEFByVertexCover_isSome_iff I).2 (mem_EFGraphical_iff.2 ⟨hwf, hEF⟩)
    obtain ⟨owners, hown⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨_, hlen, hbd, hEF'⟩ := findEFByVertexCover_sound hown
    exact ⟨owners, hown, hlen, hbd, hEF'⟩

/-- **Theorem 8 (`thm:ILP_VC`, combined parameter form)**: Deciding existence of an EF allocation
on graphical instances is in `FPT` parameterized by
`I.vertexCoverNumber + I.distinctUtilities.card`. -/
theorem efGraphical_mem_FPT_vc_distinct :
    EFGraphical ∈ FPT encGraphicalInstance
      (fun I => I.vertexCoverNumber + I.distinctUtilities.card) := by
  rw [mem_FPT_iff_computableInFPTTime]
  refine ⟨fun I => (findEFByVertexCover I).isSome, ?_, fun I =>
    (findEFByVertexCover_isSome_iff I).symm⟩
  have hisSome : ComputableInPolyTime (Option.isSome (α := List ℕ))
      (encOption (encList encNat)) encBool := optionIsSome id'
  exact (hisSome.computableInFPTTime (fun _ => 0)).comp computableInFPTTime_findEFByVertexCover
    (h := fun _ => 0) (fun _ => le_rfl)

/-- Executable check that `I.distinctUtilities.card ≤ b`. -/
private def checkDistinctLe (b : ℕ) (I : EncodedGraphicalInstance) : Bool :=
  decide ((dedupList (0 :: I.edges.flatMap fun e => [e.valU, e.valV])).length ≤ b)

private theorem checkDistinctLe_eq_true_iff (b : ℕ) (I : EncodedGraphicalInstance) :
    checkDistinctLe b I = true ↔ I.distinctUtilities.card ≤ b := by
  unfold checkDistinctLe
  rw [decide_eq_true_eq]
  have hcard : (dedupList (0 :: I.edges.flatMap fun e => [e.valU, e.valV])).length =
      I.distinctUtilities.card := by
    rw [← List.toFinset_card_of_nodup (nodup_dedupList _)]
    congr 1
    ext x
    simp [EncodedGraphicalInstance.distinctUtilities_eq, mem_dedupList]
  rw [hcard]

private theorem computableInPolyTime_checkDistinctLe (b : ℕ) :
    ComputableInPolyTime (checkDistinctLe b) encGraphicalInstance encBool := by
  unfold checkDistinctLe
  have hflat : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => I.edges.flatMap fun e => [e.valU, e.valV])
      encGraphicalInstance (encList encNat) := by
    refine flatMapWithInput (encGraphicalInstance_edges_polyTime id') ?_
    exact (ComputableInPolyTime.cons encNat).comp ((encWeightedEdge_valU_polyTime (snd _ _)).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((encWeightedEdge_valV_polyTime (snd _ _)).prod (const []))))
  have hcons : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => 0 :: I.edges.flatMap fun e => [e.valU, e.valV])
      encGraphicalInstance (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((const 0).prod hflat)
  have hlen : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance =>
        (dedupList (0 :: I.edges.flatMap fun e => [e.valU, e.valV])).length)
      encGraphicalInstance encUnary :=
    (length_list encNat).comp ((computableInPolyTime_dedupList encNat).comp hcons)
  exact unary_le.comp (hlen.prod (const b))

/-- **Theorem 8 (`thm:ILP_VC`, `main.tex:291-294`)**: Given a graphical allocation instance with at
most `b` distinct utilities, deciding (and constructing via `findEFByVertexCover`) an EF allocation
is fixed-parameter tractable parameterized by the vertex cover number `vertexCoverNumber`. -/
theorem boundedUtilityEFGraphical_mem_FPT_vc (b : ℕ) :
    BoundedUtilityEFGraphical b ∈
      FPT encGraphicalInstance EncodedGraphicalInstance.vertexCoverNumber := by
  rw [mem_FPT_iff_computableInFPTTime]
  let clamp : EncodedGraphicalInstance → EncodedGraphicalInstance :=
    fun I => if checkDistinctLe b I then I else ⟨0, []⟩
  have hclamp_poly : ComputableInPolyTime clamp encGraphicalInstance encGraphicalInstance :=
    (computableInPolyTime_checkDistinctLe b).ite' id' (const (⟨0, []⟩ : EncodedGraphicalInstance))
  have hclamp_param : ∀ I : EncodedGraphicalInstance,
      (clamp I).vertexCoverNumber + (clamp I).distinctUtilities.card ≤
        I.vertexCoverNumber + (b + 1) := by
    intro I
    dsimp only [clamp]
    cases h : checkDistinctLe b I with
    | true =>
      simp only [↓reduceIte]
      have hle := (checkDistinctLe_eq_true_iff b I).1 h
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hvc0 : (⟨0, []⟩ : EncodedGraphicalInstance).vertexCoverNumber = 0 := by
        have hle := (mem_VertexCover_iff_exists_card_le.1
          (Graph.vertexCoverNum_mem_VertexCover
            (⟨0, []⟩ : EncodedGraphicalInstance).toCslibGraph)).1
        simpa [EncodedGraphicalInstance.vertexCoverNumber_eq,
          EncodedGraphicalInstance.toCslibGraph_vertices] using hle
      have hdist1 : (⟨0, []⟩ : EncodedGraphicalInstance).distinctUtilities.card = 1 := by
        simp [EncodedGraphicalInstance.distinctUtilities_eq]
      rw [hvc0, hdist1]
      omega
  have hisSome : ComputableInPolyTime (Option.isSome (α := List ℕ))
      (encOption (encList encNat)) encBool := optionIsSome id'
  have hsolve_fpt : ComputableInFPTTime (fun I => (findEFByVertexCover I).isSome)
      encGraphicalInstance encBool (fun I => I.vertexCoverNumber + I.distinctUtilities.card) :=
    (hisSome.computableInFPTTime (fun _ => 0)).comp computableInFPTTime_findEFByVertexCover
      (h := fun _ => 0) (fun _ => le_rfl)
  have hcomp : ComputableInFPTTime (fun I => (findEFByVertexCover (clamp I)).isSome)
      encGraphicalInstance encBool EncodedGraphicalInstance.vertexCoverNumber :=
    hsolve_fpt.comp (hclamp_poly.computableInFPTTime EncodedGraphicalInstance.vertexCoverNumber)
      (h := fun k => k + (b + 1)) hclamp_param
  refine ⟨fun I => if checkDistinctLe b I then (findEFByVertexCover (clamp I)).isSome else false,
    (computableInPolyTime_checkDistinctLe b).computableInFPTTime _ |>.ite hcomp
      ((ComputableInPolyTime.const false).computableInFPTTime _),
    fun I => ?_⟩
  rw [mem_BoundedUtilityEFGraphical_iff]
  cases h : checkDistinctLe b I with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false, not_and]
    intro _ hle
    exact absurd ((checkDistinctLe_eq_true_iff b I).2 hle) (by simp [h])
  | true =>
    have hle := (checkDistinctLe_eq_true_iff b I).1 h
    simp only [↓reduceIte, clamp, h, findEFByVertexCover_isSome_iff, mem_EFGraphical_iff]
    exact ⟨fun ⟨hwf, _, hEF⟩ => ⟨hwf, hEF⟩, fun ⟨hwf, hEF⟩ => ⟨hwf, hle, hEF⟩⟩

end HeadlineTheorems

end Papers.arxiv_2410_14272
