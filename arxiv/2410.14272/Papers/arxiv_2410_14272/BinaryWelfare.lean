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

public import Papers.arxiv_2410_14272.BinaryAlgorithms
public import Papers.arxiv_2410_14272.BinaryBalanceProof
public import Papers.arxiv_2410_14272.TernaryPoF
import Mathlib.Data.Finset.Card

/-!
# Simultaneous EFX and Utilitarian / Egalitarian / Nash Optimality for `{0, 1}`-Valuations

This module proves **Corollary 14 (`cor:Egalone`, `main.tex:498-501`)**, **Corollary 15
(`cor:Nashone`, `main.tex:510-513`)**, and **Corollary 16 (`main.tex:526-528`)** of Neeldhara
Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations for Graphical Valuations"*
(`arXiv:2410.14272`).
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators ENNReal

section BalanceCorrectness

private theorem lorenz_dom_of_balanced {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) {owners : List ℕ} (hvo : ValidOwners I owners)
    (hbal : IsBalanced I owners) (hpos : 0 < I.numAgents) :
    let φ := I.decodeAllocation owners hpos
    ∀ ψ : I.toGraphicalInstance.Allocation, ∀ k : ℕ,
      ∑ v : Fin I.numAgents, min (I.toGraphicalInstance.agentUtil ψ v) k ≤
        ∑ v : Fin I.numAgents, min (I.toGraphicalInstance.agentUtil φ v) k := by
  classical
  intro φ ψ k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  let t := k - 1
  have ht1 : t + 1 = k := Nat.sub_add_cancel hkpos
  let A : Finset (Fin I.numAgents) :=
    Finset.univ.filter fun v =>
      ∃ y : Fin I.numAgents,
        Relation.ReflTransGen (transferRel I owners) v y ∧
        I.toGraphicalInstance.agentUtil φ y ≤ t
  have hφ_in : ∀ v ∈ A, I.toGraphicalInstance.agentUtil φ v ≤ k := by
    intro v hv
    obtain ⟨y, hvy, hy⟩ := (Finset.mem_filter.1 hv).2
    have h1 := (isBalanced_iff.1 hbal) v y hvy
    rw [utilOf_eq_agentUtil hwf hbin hvo hpos v, utilOf_eq_agentUtil hwf hbin hvo hpos y] at h1
    dsimp only [φ] at hy ⊢
    omega
  have hφ_out : ∀ v : Fin I.numAgents, v ∉ A → k ≤ I.toGraphicalInstance.agentUtil φ v := by
    intro v hv
    by_contra hlt
    apply hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, v, Relation.ReflTransGen.refl, by omega⟩
  have hnw := validOwners_isNonWasteful hwf hbin hvo hpos
  -- Every edge valued `1` by some `v ∈ A` is already owned by some vertex in `A` under `φ`!
  have hclosed : ∀ e : I.toGraphicalInstance.graph.edgeSet,
      (∃ v ∈ A, I.toGraphicalInstance.val v e.1 = 1) →
      φ e ∈ A ∧ I.toGraphicalInstance.val (φ e) e.1 = 1 := by
    intro e ⟨v, hvA, hve⟩
    have hpos_φ : 0 < I.toGraphicalInstance.val (φ e) e.1 :=
      (I.toGraphicalInstance.isNonWasteful_iff.1 hnw) e ⟨v, by omega⟩
    have hval_φ : I.toGraphicalInstance.val (φ e) e.1 = 1 := by
      rcases (I.toGraphicalInstance.isBinary_iff.1 hbin) (φ e) e.1 with h | h <;> omega
    refine ⟨?_, hval_φ⟩
    by_cases hEq : φ e = v
    · exact hEq ▸ hvA
    · -- Show `transferRel I owners (φ e) v`!
      have htr : transferRel I owners (φ e) v := by
        rcases e with ⟨p, hp⟩
        refine Sym2.ind (fun a b hab hve' hval_φ' hEq' => ?_) p hp hve hval_φ hEq
        obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
        obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hedge
        let u' : Fin I.numAgents := ⟨I.edges[idx].u, (hwf.1 _ (List.getElem_mem hlt)).1⟩
        let v' : Fin I.numAgents := ⟨I.edges[idx].v, (hwf.1 _ (List.getElem_mem hlt)).2.1⟩
        have hpair : s(a, b) = s(u', v') := sym2_fin_eq hsym
        have hval_e := I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)
        have hsub : (⟨s(a, b), hab⟩ : I.toGraphicalInstance.graph.edgeSet) =
            ⟨s(u', v'), hval_e.1⟩ := Subtype.ext hpair
        have hdec := I.decodeAllocation_edge hwf hvo.len_eq hvo.in_bounds hpos ⟨idx, hlt⟩
        dsimp only at hdec
        rw [← hsub] at hdec
        have hi_lt : idx < owners.length := by have := hvo.len_eq; omega
        have hown : owners.getD idx 0 = (φ ⟨s(a, b), hab⟩).val := by
          rw [list_getD_of_lt owners 0 hi_lt, ← hdec]
        dsimp only at hve' hval_φ'
        have hv_mem : v ∈ s(u', v') := hpair ▸ I.toGraphicalInstance.mem_of_val_pos
          (by omega : 0 < I.toGraphicalInstance.val v s(a, b))
        have hφ_mem : φ ⟨s(a, b), hab⟩ ∈ s(u', v') := hpair ▸ I.toGraphicalInstance.mem_of_val_pos
          (by omega : 0 < I.toGraphicalInstance.val _ s(a, b))
        rw [hpair] at hve'
        have hval_φ'' : I.toGraphicalInstance.val (φ ⟨s(a, b), hab⟩) s(u', v') = 1 :=
          hpair ▸ hval_φ'
        rcases Sym2.mem_iff.1 hφ_mem with hφu | hφv <;>
          rcases Sym2.mem_iff.1 hv_mem with hvu | hvv
        · exact absurd (hφu.trans hvu.symm) hEq'
        · rw [hφu, hval_e.2.1] at hval_φ''
          rw [hvv, hval_e.2.2] at hve'
          rw [transferRel_iff]; refine ⟨⟨idx, hlt⟩, hval_φ'', hve', Or.inl ⟨?_, ?_, ?_⟩⟩
          · rw [hown, hφu]
          · exact (congrArg Fin.val hφu).symm
          · exact (congrArg Fin.val hvv).symm
        · rw [hφv, hval_e.2.2] at hval_φ''
          rw [hvu, hval_e.2.1] at hve'
          rw [transferRel_iff]; refine ⟨⟨idx, hlt⟩, hve', hval_φ'', Or.inr ⟨?_, ?_, ?_⟩⟩
          · rw [hown, hφv]
          · exact (congrArg Fin.val hφv).symm
          · exact (congrArg Fin.val hvu).symm
        · exact absurd (hφv.trans hvv.symm) hEq'
      obtain ⟨y, hvy, hy⟩ := (Finset.mem_filter.1 hvA).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, Relation.ReflTransGen.head htr hvy, hy⟩
  -- Therefore `∑_{v ∈ A} u_v(ψ) ≤ ∑_{v ∈ A} u_v(φ)`!
  have hsumA : ∑ v ∈ A, I.toGraphicalInstance.agentUtil ψ v ≤
      ∑ v ∈ A, I.toGraphicalInstance.agentUtil φ v := by
    have hrewrite : ∀ χ : I.toGraphicalInstance.Allocation,
        ∑ v ∈ A, I.toGraphicalInstance.agentUtil χ v =
          ∑ e : I.toGraphicalInstance.graph.edgeSet,
            if χ e ∈ A then I.toGraphicalInstance.val (χ e) e.1 else 0 := by
      intro χ
      have h1 : ∑ v ∈ A, I.toGraphicalInstance.agentUtil χ v =
          ∑ v ∈ A, ∑ e ∈ I.toGraphicalInstance.bundle χ v, I.toGraphicalInstance.val v e.1 :=
        Finset.sum_congr rfl fun v _ => by
          rw [I.toGraphicalInstance.agentUtil_eq, I.toGraphicalInstance.bundleUtil_eq_sum]
      rw [h1]
      have h2 : ∑ v ∈ A, ∑ e ∈ I.toGraphicalInstance.bundle χ v, I.toGraphicalInstance.val v e.1 =
          ∑ v ∈ A, ∑ e ∈ Finset.univ.filter (fun e => χ e = v),
            I.toGraphicalInstance.val (χ e) e.1 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hbv : I.toGraphicalInstance.bundle χ v = Finset.univ.filter (fun e => χ e = v) := by
          ext e; simp [I.toGraphicalInstance.mem_bundle]
        rw [hbv]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [(Finset.mem_filter.1 he).2]
      rw [h2, ← Finset.sum_filter (p := fun e => χ e ∈ A)]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun e => χ e ∈ A) (t := A) (g := χ)
        (fun e he => (Finset.mem_filter.1 he).2)
        (fun e => I.toGraphicalInstance.val (χ e) e.1)
      rw [← hfib]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
    rw [hrewrite ψ, hrewrite φ]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with hψA hφA hφA
    · rcases (I.toGraphicalInstance.isBinary_iff.1 hbin) (ψ e) e.1 with h0 | h1
      · rw [h0]; exact Nat.zero_le _
      · rw [h1, (hclosed e ⟨ψ e, hψA, h1⟩).2]
    · rcases (I.toGraphicalInstance.isBinary_iff.1 hbin) (ψ e) e.1 with h0 | h1
      · rw [h0]
      · exact absurd (hclosed e ⟨ψ e, hψA, h1⟩).1 hφA
    · exact Nat.zero_le _
    · exact le_refl 0
  -- Combine `A` and `Aᶜ`!
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ A),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ A)]
  have hA_eq : Finset.univ.filter (fun v : Fin I.numAgents => v ∈ A) = A := by
    ext v; simp
  rw [hA_eq]
  have hpart1 : ∑ v ∈ A, min (I.toGraphicalInstance.agentUtil ψ v) k ≤
      ∑ v ∈ A, min (I.toGraphicalInstance.agentUtil φ v) k := by
    calc ∑ v ∈ A, min (I.toGraphicalInstance.agentUtil ψ v) k
        ≤ ∑ v ∈ A, I.toGraphicalInstance.agentUtil ψ v :=
          Finset.sum_le_sum fun v _ => Nat.min_le_left _ _
      _ ≤ ∑ v ∈ A, I.toGraphicalInstance.agentUtil φ v := hsumA
      _ = ∑ v ∈ A, min (I.toGraphicalInstance.agentUtil φ v) k :=
          Finset.sum_congr rfl fun v hv => (Nat.min_eq_left (hφ_in v hv)).symm
  have hpart2 : ∑ v ∈ Finset.univ.filter (fun v : Fin I.numAgents => v ∉ A),
        min (I.toGraphicalInstance.agentUtil ψ v) k ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin I.numAgents => v ∉ A),
        min (I.toGraphicalInstance.agentUtil φ v) k := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hv' : v ∉ A := (Finset.mem_filter.1 hv).2
    rw [Nat.min_eq_right (hφ_out v hv')]
    exact Nat.min_le_right _ _
  exact Nat.add_le_add hpart1 hpart2

/-- Main correctness theorem for **Corollary 16 (`main.tex:526-528`)**: on any well-formed
`{0, 1}`-graphical instance with `0 < I.numAgents`, `findEFXAllWelfareBinary I` decodes to a
single allocation that is simultaneously non-wasteful, EFX, Utilitarian Maximal, Egalitarian
Maximal, and Nash Maximal. -/
theorem findEFXAllWelfareBinary_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) (hpos : 0 < I.numAgents) :
    let φ := I.decodeAllocation (findEFXAllWelfareBinary I) hpos
    I.toGraphicalInstance.IsNonWasteful φ ∧
      I.toGraphicalInstance.IsEFX φ ∧
      I.toGraphicalInstance.IsUtilitarianMax φ ∧
      I.toGraphicalInstance.IsEgalitarianMax φ ∧
      I.toGraphicalInstance.IsNashMax φ := by
  classical
  intro φ
  -- Base allocation from `findEFXBinary I` satisfies `ValidOwners`
  obtain ⟨hv, -, -, hzero⟩ := orientBinaryLoop_spec hwf
  obtain ⟨hnw_base, hEFX_base, hum_base⟩ := findEFXBinary_spec hwf hbin hpos
  have hvo_base : ValidOwners I (findEFXBinary I) := by
    have hlen : (findEFXBinary I).length = I.edges.length := by
      rw [findEFXBinary_eq, finalizeBinaryOwners_length, hv.len_eq]
    have hbound : ∀ w ∈ findEFXBinary I, w < I.numAgents := by
      intro w hw
      rw [findEFXBinary_eq] at hw
      rcases mem_finalizeBinaryOwners hw with rfl | hmem
      · exact chooseNonEnvied_lt hpos _
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        have hj' : j < I.edges.length := by have := hv.len_eq; omega
        have hgetD : (orientBinaryLoop I).getD j none = some w := by
          rw [list_getD_of_lt _ none hj, hget]
        rcases hv.owner_valid ⟨j, hj'⟩ w hgetD with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hwf.1 _ (List.getElem_mem hj')).1
        · exact (hwf.1 _ (List.getElem_mem hj')).2.1
    refine ⟨hlen, hbound, fun idx hpos_e => ?_⟩
    have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
    let u' : Fin I.numAgents := ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩
    let v' : Fin I.numAgents := ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
    let ed : I.toGraphicalInstance.graph.edgeSet := ⟨s(u', v'), hval.1⟩
    have hex_pos : ∃ i, 0 < I.toGraphicalInstance.val i ed.1 := by
      rcases hpos_e with hU1 | hV1
      · exact ⟨u', by rw [hval.2.1, hU1]; exact Nat.one_pos⟩
      · exact ⟨v', by rw [hval.2.2, hV1]; exact Nat.one_pos⟩
    have hpos_own := (I.toGraphicalInstance.isNonWasteful_iff.1 hnw_base) ed hex_pos
    have hmem_ed := I.toGraphicalInstance.mem_of_val_pos hpos_own
    have hdec := I.decodeAllocation_edge hwf hlen hbound hpos idx
    have hi_lt : idx.val < (findEFXBinary I).length := by omega
    rw [← list_getD_of_lt _ 0 hi_lt] at hdec
    rcases Sym2.mem_iff.1 hmem_ed with hu | hv'
    · rw [hu, hval.2.1] at hpos_own
      have ⟨hU, _⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem idx.isLt)
      exact Or.inl ⟨hdec.symm.trans (congrArg Fin.val hu), by omega⟩
    · rw [hv', hval.2.2] at hpos_own
      have ⟨_, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem idx.isLt)
      exact Or.inr ⟨hdec.symm.trans (congrArg Fin.val hv'), by omega⟩
  set bal := balanceBinaryOwners I (findEFXBinary I)
  obtain ⟨hvo_bal, hbal⟩ := balanceBinaryOwners_spec hwf hbin hvo_base hpos
  let φ_bal := I.decodeAllocation bal hpos
  have hnw_bal : I.toGraphicalInstance.IsNonWasteful φ_bal :=
    validOwners_isNonWasteful hwf hbin hvo_bal hpos
  have hum_bal : I.toGraphicalInstance.IsUtilitarianMax φ_bal :=
    I.toGraphicalInstance.isUtilitarianMax_of_isNonWasteful_binary hbin hnw_bal
  have hlorenz := lorenz_dom_of_balanced hwf hbin hvo_bal hbal hpos
  obtain ⟨hegal_bal, hnash_bal⟩ := egalitarian_and_nash_max_of_lorenz hlorenz hum_bal
  have : Nonempty (Fin I.numAgents) := ⟨⟨0, hpos⟩⟩
  by_cases hzero_any : ((List.range I.numAgents).any fun v => decide (utilOf I bal v = 0)) = true
  · -- Some agent has utility `0` under `φ_bal`, hence optimal Egalitarian = `0` and Nash = `0`!
    have hφ_eq : φ = I.decodeAllocation (findEFXBinary I) hpos := by
      dsimp only [φ]
      rw [findEFXAllWelfareBinary_eq, ite_eq_left hzero_any]
    rw [hφ_eq]
    rw [List.any_eq_true] at hzero_any
    obtain ⟨v0, hv0_mem, hv0_eq⟩ := hzero_any
    have hv0_lt : v0 < I.numAgents := List.mem_range.1 hv0_mem
    simp only [decide_eq_true_eq] at hv0_eq
    have hbal_v0 : I.toGraphicalInstance.agentUtil φ_bal ⟨v0, hv0_lt⟩ = 0 := by
      rw [← utilOf_eq_agentUtil hwf hbin hvo_bal hpos ⟨v0, hv0_lt⟩, hv0_eq]
    have hegal_bal0 : I.toGraphicalInstance.egalitarianWelfare φ_bal = 0 :=
      Nat.le_zero.1 (hbal_v0 ▸ I.toGraphicalInstance.egalitarianWelfare_le_agentUtil ⟨v0, hv0_lt⟩)
    have hnash_bal0 : I.toGraphicalInstance.nashProduct φ_bal = 0 := by
      rw [I.toGraphicalInstance.nashProduct_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨v0, hv0_lt⟩) hbal_v0
    refine ⟨hnw_base, hEFX_base, hum_base, ?_, ?_⟩
    · rw [I.toGraphicalInstance.isEgalitarianMax_iff]
      intro ψ
      have hle := (I.toGraphicalInstance.isEgalitarianMax_iff.1 hegal_bal) ψ
      rw [hegal_bal0] at hle
      exact hle.trans (Nat.zero_le _)
    · rw [I.toGraphicalInstance.isNashMax_iff_product]
      intro ψ
      have hle := (I.toGraphicalInstance.isNashMax_iff_product.1 hnash_bal) ψ
      rw [hnash_bal0] at hle
      exact hle.trans (Nat.zero_le _)
  · -- Every agent has utility `≥ 1` under `φ_bal`, so `φ_bal` is EF (hence EFX)!
    have hφ_eq : φ = φ_bal := by
      dsimp only [φ, φ_bal]
      rw [findEFXAllWelfareBinary_eq, ite_eq_right hzero_any]
    rw [hφ_eq]
    have hEF_bal : I.toGraphicalInstance.IsEF φ_bal := by
      rw [I.toGraphicalInstance.isEF_iff_forall_maxVal_le_of_isNonWasteful hnw_bal]
      intro i
      have hnot0 : utilOf I bal i.val ≠ 0 := by
        intro h0
        apply hzero_any
        rw [List.any_eq_true]
        exact ⟨i.val, List.mem_range.2 i.isLt, by simp [h0]⟩
      have hpos_i : 1 ≤ I.toGraphicalInstance.agentUtil φ_bal i := by
        rw [← utilOf_eq_agentUtil hwf hbin hvo_bal hpos i]
        exact Nat.pos_of_ne_zero hnot0
      exact (I.toGraphicalInstance.maxVal_le_one_of_isBinary hbin i).trans hpos_i
    exact ⟨hnw_bal, hEF_bal.isEFX, hum_bal, hegal_bal, hnash_bal⟩

/-- Universal existence for **Corollaries 14, 15, and 16**: every `{0, 1}`-graphical instance on
`Fin n` admits a single allocation that is simultaneously non-wasteful, EFX, Utilitarian Maximal,
Egalitarian Maximal, and Nash Maximal. -/
theorem exists_efx_all_welfare_binary {n : ℕ} (I : GraphicalInstance (Fin n) ℕ)
    [Fintype I.graph.edgeSet] (hbin : I.IsBinary) :
    ∃ φ : I.Allocation,
      I.IsNonWasteful φ ∧ I.IsEFX φ ∧ I.IsUtilitarianMax φ ∧
        I.IsEgalitarianMax φ ∧ I.IsNashMax φ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun e => False.elim (Sym2.ind (fun a _ => a.elim0) e.1), ?_, ?_, ?_, ?_, ?_⟩
    · rw [I.isNonWasteful_iff]; intro e; exact False.elim (Sym2.ind (fun a _ => a.elim0) e.1)
    · rw [I.isEFX_iff]; intro i; exact i.elim0
    · rw [I.isUtilitarianMax_iff]; intro ψ; simp [I.utilitarianWelfare_eq_sum]
    · rw [I.isEgalitarianMax_iff]; intro ψ; simp [I.egalitarianWelfare_of_isEmpty]
    · rw [I.isNashMax_iff]; intro ψ; simp [I.nashWelfare_eq, I.nashProduct_eq_prod]
  let edgeList : List (Sym2 (Fin n)) := I.graph.edgeFinset.toList
  let mkWE : Sym2 (Fin n) → WeightedEdge := fun p =>
    let ab := p.out
    ⟨ab.1.val, ab.2.val, I.val ab.1 p, I.val ab.2 p⟩
  let encI : EncodedGraphicalInstance := ⟨n, edgeList.map mkWE⟩
  have hmk_sym : ∀ p : Sym2 (Fin n), s((mkWE p).u, (mkWE p).v) = p.map Fin.val := by
    intro p
    change s(p.out.1.val, p.out.2.val) = p.map Fin.val
    conv_rhs => rw [← Quot.out_eq p]
    rfl
  have hwf : encI.WellFormed := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      have hp_edge : p ∈ I.graph.edgeSet := SimpleGraph.mem_edgeFinset.1 (Finset.mem_toList.1 hp)
      have hne : p.out.1 ≠ p.out.2 := by
        intro hEq
        have hdiag : p.IsDiag := by
          rw [← Quot.out_eq p]
          change (s(p.out.1, p.out.2) : Sym2 (Fin n)).IsDiag
          rw [hEq]
          exact Sym2.mk_isDiag_iff.2 rfl
        exact I.graph.not_isDiag_of_mem_edgeSet hp_edge hdiag
      exact ⟨p.out.1.isLt, p.out.2.isLt, fun h => hne (Fin.ext h)⟩
    · have hmap : (encI.edges.map fun e => s(e.u, e.v)) = edgeList.map (Sym2.map Fin.val) := by
        simp [encI, List.map_map, Function.comp_def, hmk_sym]
      rw [hmap]
      exact (Finset.nodup_toList _).map (Sym2.map.injective Fin.val_injective)
  have hgraph_eq : encI.toGraphicalInstance.graph = I.graph := by
    ext a b
    rw [show encI.toGraphicalInstance.graph = encI.toSimpleGraph from rfl,
      encI.toSimpleGraph_adj_iff]
    constructor
    · rintro ⟨hab, e, he, hsym⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      have hp_edge : p ∈ I.graph.edgeSet := SimpleGraph.mem_edgeFinset.1 (Finset.mem_toList.1 hp)
      rw [hmk_sym] at hsym
      have hsym' : p.map Fin.val = (s(a, b) : Sym2 (Fin n)).map Fin.val := hsym
      have hp_eq : p = s(a, b) := Sym2.map.injective Fin.val_injective hsym'
      rw [hp_eq] at hp_edge
      exact hp_edge
    · intro hab
      refine ⟨hab.ne, mkWE s(a, b), List.mem_map.2 ⟨s(a, b),
        Finset.mem_toList.2 (SimpleGraph.mem_edgeFinset.2 hab), rfl⟩, hmk_sym s(a, b)⟩
  have hval_eq : encI.toGraphicalInstance.val = I.val := by
    funext i p
    by_cases hp : p ∈ I.graph.edgeSet
    · have hp' : p ∈ edgeList := Finset.mem_toList.2 (SimpleGraph.mem_edgeFinset.2 hp)
      have hwe : mkWE p ∈ encI.edges := List.mem_map.2 ⟨p, hp', rfl⟩
      have hve := encI.toGraphicalInstance_val_edge hwf hwe
      have hp_out : s(⟨(mkWE p).u, (hwf.1 _ hwe).1⟩, ⟨(mkWE p).v, (hwf.1 _ hwe).2.1⟩) = p :=
        Quot.out_eq p
      by_cases hi : i ∈ p
      · rw [← hp_out] at hi
        rcases Sym2.mem_iff.1 hi with rfl | rfl
        · have h1 := hve.2.1; rw [hp_out] at h1; exact h1
        · have h2 := hve.2.2; rw [hp_out] at h2; exact h2
      · rw [encI.toGraphicalInstance.val_eq_zero_of_notMem i p hi,
          I.val_eq_zero_of_notMem i p hi]
    · have hp' : p ∉ encI.toGraphicalInstance.graph.edgeSet := by rw [hgraph_eq]; exact hp
      rw [encI.toGraphicalInstance.val_eq_zero_of_not_edge i p hp',
        I.val_eq_zero_of_not_edge i p hp]
  have hI_eq : encI.toGraphicalInstance = I := GraphicalInstance.ext hgraph_eq hval_eq
  have hbin' : encI.toGraphicalInstance.IsBinary := hI_eq.symm ▸ hbin
  obtain ⟨hnw, hEFX, hum, hegal, hnash⟩ := findEFXAllWelfareBinary_spec hwf hbin' hpos
  have htrans : ∀ (I₁ I₂ : GraphicalInstance (Fin n) ℕ)
      [Fintype I₁.graph.edgeSet] [Fintype I₂.graph.edgeSet],
      I₁ = I₂ →
      (∃ φ : I₁.Allocation, I₁.IsNonWasteful φ ∧ I₁.IsEFX φ ∧ I₁.IsUtilitarianMax φ ∧
        I₁.IsEgalitarianMax φ ∧ I₁.IsNashMax φ) →
      (∃ φ : I₂.Allocation, I₂.IsNonWasteful φ ∧ I₂.IsEFX φ ∧ I₂.IsUtilitarianMax φ ∧
        I₂.IsEgalitarianMax φ ∧ I₂.IsNashMax φ) := by
    rintro J _ _ _ rfl h
    convert h
  exact @htrans encI.toGraphicalInstance I encI.instFintypeEdgeSet _ hI_eq
    ⟨_, hnw, hEFX, hum, hegal, hnash⟩

/-- **Corollary 14 (`cor:Egalone`, `main.tex:498-501`):** For `{0, 1}`-graphical instances, the
Price of EFX with respect to Egalitarian social welfare is `1`. -/
theorem priceOfEFXEgalBinary_eq_one : priceOfEFXEgalBinary = 1 := by
  apply le_antisymm
  · refine priceOfEFXEgalBinary_le fun n I _ hbin => ?_
    obtain ⟨φ, _, hEFX, _, hegal, _⟩ := exists_efx_all_welfare_binary I hbin
    exact instancePoF_le_one_of_exists_fair_opt I hEFX
      (fun ψ => Nat.cast_le.2 ((I.isEgalitarianMax_iff.1 hegal) ψ))
  · obtain ⟨φ, _, hEFX, _, hegal, _⟩ :=
      exists_efx_all_welfare_binary k3BinaryInstance k3BinaryInstance_isBinary
    have hk3_egal_pos : 0 < k3BinaryInstance.egalitarianWelfare φ := by
      have h1 : 1 ≤ k3BinaryInstance.egalitarianWelfare k3CyclicAlloc := by
        rw [k3BinaryInstance.le_egalitarianWelfare_iff]
        intro i
        have := k3CyclicAlloc_agentUtil i
        omega
      exact Nat.lt_of_lt_of_le Nat.one_pos
        (h1.trans ((k3BinaryInstance.isEgalitarianMax_iff.1 hegal) _))
    have hk3_pof :
        instancePoF k3BinaryInstance k3BinaryInstance.IsEFX
          (fun ψ => (k3BinaryInstance.egalitarianWelfare ψ : ℝ≥0∞)) = 1 :=
      instancePoF_eq_one_of_exists_fair_opt k3BinaryInstance hEFX
        (fun ψ => Nat.cast_le.2 ((k3BinaryInstance.isEgalitarianMax_iff.1 hegal) ψ))
        (Nat.cast_pos.2 hk3_egal_pos) (ENNReal.natCast_ne_top _)
    rw [← hk3_pof]
    exact le_priceOfEFXEgalBinary 3 k3BinaryInstance k3BinaryInstance_isBinary

/-- **Corollary 15 (`cor:Nashone`, `main.tex:510-513`):** For `{0, 1}`-graphical instances, the
Price of EFX with respect to Nash social welfare is `1`. -/
theorem priceOfEFXNashBinary_eq_one : priceOfEFXNashBinary = 1 := by
  apply le_antisymm
  · refine priceOfEFXNashBinary_le fun n I _ hbin => ?_
    obtain ⟨φ, _, hEFX, _, _, hnash⟩ := exists_efx_all_welfare_binary I hbin
    exact instancePoF_le_one_of_exists_fair_opt I hEFX
      (fun ψ => ENNReal.ofReal_le_ofReal ((I.isNashMax_iff.1 hnash) ψ))
  · obtain ⟨φ, _, hEFX, _, _, hnash⟩ :=
      exists_efx_all_welfare_binary k3BinaryInstance k3BinaryInstance_isBinary
    have hk3_nash_pos : (0 : ℝ) < k3BinaryInstance.nashWelfare φ := by
      have hcyc_prod : k3BinaryInstance.nashProduct k3CyclicAlloc = 1 := by
        rw [k3BinaryInstance.nashProduct_eq_prod]
        simp [k3CyclicAlloc_agentUtil]
      have hcyc_pos : (0 : ℝ) < k3BinaryInstance.nashWelfare k3CyclicAlloc := by
        rw [k3BinaryInstance.nashWelfare_eq, hcyc_prod]
        norm_num
      exact lt_of_lt_of_le hcyc_pos ((k3BinaryInstance.isNashMax_iff.1 hnash) k3CyclicAlloc)
    have hk3_pof :
        instancePoF k3BinaryInstance k3BinaryInstance.IsEFX
          (fun ψ => ENNReal.ofReal (k3BinaryInstance.nashWelfare ψ)) = 1 :=
      instancePoF_eq_one_of_exists_fair_opt k3BinaryInstance hEFX
        (fun ψ => ENNReal.ofReal_le_ofReal ((k3BinaryInstance.isNashMax_iff.1 hnash) ψ))
        (ENNReal.ofReal_pos.2 hk3_nash_pos) ENNReal.ofReal_ne_top
    rw [← hk3_pof]
    exact le_priceOfEFXNashBinary 3 k3BinaryInstance k3BinaryInstance_isBinary

end BalanceCorrectness

end Papers.arxiv_2410_14272
