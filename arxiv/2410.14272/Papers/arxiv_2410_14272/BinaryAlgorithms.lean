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

public import Papers.arxiv_2410_14272.BinaryOrient
import Mathlib.Data.Finset.Card

/-!
# Correctness and Complexity for `{0, 1}`-Graphical EF and EFX Allocations

This module proves **Theorem 5 (`thm:EFexists01`, `main.tex:231-234`)** and **Theorem 9
(`thm:EFXutil`, `main.tex:363-366`)** of Neeldhara Misra and Aditi Sethia, *"Envy-Free and
Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`):

## Main results

* `Papers.arxiv_2410_14272.findEFXBinary_spec`,
  `Papers.arxiv_2410_14272.exists_nonWasteful_isEFX_binary`,
  `Papers.arxiv_2410_14272.priceOfEFXUtilBinary_eq_one`: **Theorem 9 (`thm:EFXutil`)** —
  a non-wasteful EFX (hence Utilitarian Maximal) allocation always exists for `{0, 1}`-graphical
  instances, is found in polynomial time (`computableInPolyTime_findEFXBinary`), and satisfies
  `priceOfEFXUtilBinary = 1`.
* `Papers.arxiv_2410_14272.findEFBinary_spec`,
  `Papers.arxiv_2410_14272.binaryEFGraphical_mem_P`: **Theorem 5 (`thm:EFexists01`)** —
  deciding and constructing an EF allocation on `{0, 1}`-graphical instances is in `P`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset Cslib.Complexity
open scoped BigOperators ENNReal

section Correctness

/-- Helper: every owner in `findEFXBinary I` is strictly below `I.numAgents` on a well-formed
instance with `0 < I.numAgents`. -/
private theorem findEFXBinary_bound {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hpos : 0 < I.numAgents) :
    ∀ w ∈ findEFXBinary I, w < I.numAgents := by
  obtain ⟨hv, -, -, -⟩ := orientBinaryLoop_spec hwf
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

/-- Main correctness theorem for **Theorem 9 (`thm:EFXutil`)** on encoded `{0, 1}`-graphical
instances: `findEFXBinary I` produces a non-wasteful EFX (hence Utilitarian Maximal) allocation. -/
theorem findEFXBinary_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) (hpos : 0 < I.numAgents) :
    let φ := I.decodeAllocation (findEFXBinary I) hpos
    I.toGraphicalInstance.IsNonWasteful φ ∧
      I.toGraphicalInstance.IsEFX φ ∧
      I.toGraphicalInstance.IsUtilitarianMax φ := by
  classical
  intro φ
  obtain ⟨hv, -, hefx, hzero⟩ := orientBinaryLoop_spec hwf
  set loop := orientBinaryLoop I with hloop_def
  set w0 := chooseNonEnvied I loop with hw0_def
  have hfin_len : (findEFXBinary I).length = I.edges.length := by
    rw [findEFXBinary_eq, finalizeBinaryOwners_length, hv.len_eq]
  have hw0_lt : w0 < I.numAgents := chooseNonEnvied_lt hpos loop
  have hfin_bound : ∀ w ∈ findEFXBinary I, w < I.numAgents := findEFXBinary_bound hwf hpos
  have hedge_idx : ∀ e : I.toGraphicalInstance.graph.edgeSet,
      ∃ idx : Fin I.edges.length,
        let u : Fin I.numAgents := ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩
        let v : Fin I.numAgents := ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
        e.1 = s(u, v) ∧ (φ e).val = (findEFXBinary I)[idx.val]'(by omega) := by
    intro ⟨e, he⟩
    refine Sym2.ind (fun a b hab => ?_) e he
    obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hedge
    let u : Fin I.numAgents := ⟨I.edges[idx].u, (hwf.1 _ (List.getElem_mem hlt)).1⟩
    let v : Fin I.numAgents := ⟨I.edges[idx].v, (hwf.1 _ (List.getElem_mem hlt)).2.1⟩
    have hpair : s(a, b) = s(u, v) := sym2_fin_eq hsym
    refine ⟨⟨idx, hlt⟩, hpair, ?_⟩
    have hsub : (⟨s(a, b), hab⟩ : I.toGraphicalInstance.graph.edgeSet) =
        ⟨s(u, v), (I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)).1⟩ :=
      Subtype.ext hpair
    rw [hsub]
    exact I.decodeAllocation_edge hwf hfin_len hfin_bound hpos ⟨idx, hlt⟩
  have hpos_oriented : ∀ idx : Fin I.edges.length,
      (I.edges[idx.val].valU = 1 ∨ I.edges[idx.val].valV = 1) →
      ∃ w : ℕ, loop.getD idx.val none = some w ∧
        ((w = I.edges[idx.val].u ∧ I.edges[idx.val].valU = 1) ∨
          (w = I.edges[idx.val].v ∧ I.edges[idx.val].valV = 1)) := by
    intro idx hpos_e
    have ⟨hU, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem idx.isLt)
    cases hget : loop.getD idx.val none with
    | some w => exact ⟨w, rfl, hv.owner_valid idx w hget⟩
    | none =>
      exfalso
      rcases hU with hU0 | hU1 <;> rcases hV with hV0 | hV1
      · omega
      · have := (hv.asym_done idx).2 ⟨hU0, hV1⟩
        rw [hget] at this; cases this
      · have := (hv.asym_done idx).1 ⟨hU1, hV0⟩
        rw [hget] at this; cases this
      · have hact : isActiveEdge I.edges[idx.val] (loop.getD idx.val none) = true :=
          (isActiveEdge_eq_true_iff _ _).2 ⟨hget, hU1, hV1⟩
        have hcpos : 0 < activeCount I loop := by
          rw [activeCount_eq_countP, List.countP_pos_iff]
          refine ⟨(I.edges[idx.val], loop.getD idx.val none), ?_, hact⟩
          have hm := List.getElem_mem (l := I.edges.zip loop) (n := idx.val)
            (by simp [hv.len_eq, idx.isLt])
          rwa [List.getElem_zip, ← list_getD_of_lt loop none (by have := hv.len_eq; omega)] at hm
        omega
  have hfin_get : ∀ idx : Fin I.edges.length,
      (findEFXBinary I)[idx.val]'(by omega) = (loop.getD idx.val none).getD w0 := by
    intro idx
    have hi : idx.val < loop.length := by have := hv.len_eq; omega
    simpa only [findEFXBinary_eq] using finalizeBinaryOwners_getElem I loop hi
  -- 1. Non-wastefulness
  have hnw : I.toGraphicalInstance.IsNonWasteful φ := by
    rw [I.toGraphicalInstance.isNonWasteful_iff]
    intro e ⟨agent, hagent⟩
    obtain ⟨idx, he_eq, hφ_eq⟩ := hedge_idx e
    have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
    have hpos_e : I.edges[idx.val].valU = 1 ∨ I.edges[idx.val].valV = 1 := by
      have hmem := I.toGraphicalInstance.mem_of_val_pos hagent
      rw [he_eq] at hmem hagent
      have ⟨hU, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem idx.isLt)
      rcases Sym2.mem_iff.1 hmem with rfl | rfl
      · rw [hval.2.1] at hagent; omega
      · rw [hval.2.2] at hagent; omega
    obtain ⟨w, hw_loop, hw_ok⟩ := hpos_oriented idx hpos_e
    rw [hfin_get idx, hw_loop, Option.getD_some] at hφ_eq
    rw [he_eq]
    rcases hw_ok with ⟨hwu, hU1⟩ | ⟨hwv, hV1⟩
    · have : φ e = ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩ :=
        Fin.ext (hφ_eq.trans hwu)
      rw [this, hval.2.1, hU1]; exact Nat.one_pos
    · have : φ e = ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩ :=
        Fin.ext (hφ_eq.trans hwv)
      rw [this, hval.2.2, hV1]; exact Nat.one_pos
  -- Satisfied vertices get utility ≥ 1
  have hsat_util : ∀ i : Fin I.numAgents, i ∈ satSet I loop →
      1 ≤ I.toGraphicalInstance.agentUtil φ i := by
    intro i hi
    obtain ⟨idx, hidx⟩ := (mem_satSet_iff hv.len_eq).1 hi
    have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
    let u : Fin I.numAgents := ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩
    let v : Fin I.numAgents := ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
    let e : I.toGraphicalInstance.graph.edgeSet := ⟨s(u, v), hval.1⟩
    have hφe : φ e = i := by
      apply Fin.ext
      rw [I.decodeAllocation_edge hwf hfin_len hfin_bound hpos idx, hfin_get idx, hidx]
      rfl
    have hval_i : I.toGraphicalInstance.val i e.1 = 1 := by
      rcases hv.owner_valid idx i.val hidx with ⟨hiu, hU1⟩ | ⟨hiv, hV1⟩
      · rw [show i = u from Fin.ext hiu, hval.2.1, hU1]
      · rw [show i = v from Fin.ext hiv, hval.2.2, hV1]
    rw [I.toGraphicalInstance.agentUtil_eq]
    exact hval_i ▸ I.toGraphicalInstance.val_le_bundleUtil (I.toGraphicalInstance.mem_bundle.2 hφe)
  -- 2. EFX
  have hEFX : I.toGraphicalInstance.IsEFX φ := by
    rw [I.toGraphicalInstance.isEFX_iff]
    intro i j e he
    by_cases hisat : i ∈ satSet I loop
    · have hmax : I.toGraphicalInstance.maxVal i ≤ I.toGraphicalInstance.agentUtil φ i :=
        (I.toGraphicalInstance.maxVal_le_one_of_isBinary hbin i).trans (hsat_util i hisat)
      rcases eq_or_ne i j with rfl | hij
      · rw [I.toGraphicalInstance.agentUtil_eq]
        exact I.toGraphicalInstance.bundleUtil_mono i Finset.sdiff_subset
      · calc I.toGraphicalInstance.bundleUtil i (I.toGraphicalInstance.bundle φ j \ {e})
            ≤ I.toGraphicalInstance.bundleUtil i (I.toGraphicalInstance.bundle φ j) :=
              I.toGraphicalInstance.bundleUtil_mono i Finset.sdiff_subset
          _ ≤ I.toGraphicalInstance.maxVal i :=
              I.toGraphicalInstance.bundleUtil_le_maxVal_of_pos_mem hij fun f hφf hposf =>
                I.toGraphicalInstance.mem_of_val_pos
                  (hφf ▸ (I.toGraphicalInstance.isNonWasteful_iff.1 hnw) f ⟨i, hposf⟩)
          _ ≤ I.toGraphicalInstance.agentUtil φ i := hmax
    · have hisat_f : isSatBool loop i.val = false :=
        Bool.eq_false_iff.2 (fun h => hisat (mem_satSet.2 h))
      have hw0_notsat : (⟨w0, hw0_lt⟩ : Fin I.numAgents) ∉ satSet I loop := by
        rw [mem_satSet]
        have hf := chooseNonEnvied_not_sat (I := I) hisat_f
        simp [w0, hf]
      have hzero_rem : ∀ f ∈ I.toGraphicalInstance.bundle φ j \ {e},
          I.toGraphicalInstance.val i f.1 = 0 := by
        intro f hf
        rw [Finset.mem_sdiff, Finset.mem_singleton, I.toGraphicalInstance.mem_bundle] at hf
        by_contra hnz
        have hpos_f : 0 < I.toGraphicalInstance.val i f.1 := Nat.pos_of_ne_zero hnz
        obtain ⟨idx, hf_eq, hφf_eq⟩ := hedge_idx f
        have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
        have hj_pos : 0 < I.toGraphicalInstance.val j f.1 :=
          hf.1 ▸ (I.toGraphicalInstance.isNonWasteful_iff.1 hnw) f ⟨i, hpos_f⟩
        have ⟨hU, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem idx.isLt)
        have hij : i ≠ j := by
          intro hEqij
          subst hEqij
          have hpos_e : I.edges[idx.val].valU = 1 ∨ I.edges[idx.val].valV = 1 := by
            have hmem := I.toGraphicalInstance.mem_of_val_pos hpos_f
            rw [hf_eq] at hmem hpos_f
            rcases Sym2.mem_iff.1 hmem with rfl | rfl
            · rw [hval.2.1] at hpos_f; omega
            · rw [hval.2.2] at hpos_f; omega
          obtain ⟨w, hw_loop, _⟩ := hpos_oriented idx hpos_e
          rw [hfin_get idx, hw_loop, Option.getD_some, hf.1] at hφf_eq
          exact hisat ((mem_satSet_iff hv.len_eq).2 ⟨idx, hφf_eq ▸ hw_loop⟩)
        have hsym_f : s(I.edges[idx.val].u, I.edges[idx.val].v) = s(i.val, j.val) := by
          have hi_m := I.toGraphicalInstance.mem_of_val_pos hpos_f
          have hj_m := I.toGraphicalInstance.mem_of_val_pos hj_pos
          have hfij : f.1 = s(i, j) := (Sym2.mem_and_mem_iff hij).1 ⟨hi_m, hj_m⟩
          simpa using congrArg (Sym2.map Fin.val) (hf_eq.symm.trans hfij)
        have hUV1 : I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 1 := by
          have hi_m := I.toGraphicalInstance.mem_of_val_pos hpos_f
          have hj_m := I.toGraphicalInstance.mem_of_val_pos hj_pos
          rw [hf_eq] at hi_m hj_m hpos_f hj_pos
          rcases Sym2.mem_iff.1 hi_m with rfl | rfl <;>
            rcases Sym2.mem_iff.1 hj_m with rfl | rfl
          · exact absurd rfl hij
          · rw [hval.2.1] at hpos_f; rw [hval.2.2] at hj_pos; omega
          · rw [hval.2.2] at hpos_f; rw [hval.2.1] at hj_pos; omega
          · exact absurd rfl hij
        obtain ⟨w, hw_loop, _⟩ := hpos_oriented idx (Or.inl hUV1.1)
        rw [hfin_get idx, hw_loop, Option.getD_some, hf.1] at hφf_eq
        have hj_loop : loop.getD idx.val none = some j.val := by rw [hw_loop, ← hφf_eq]
        have hj_sat : j ∈ satSet I loop := (mem_satSet_iff hv.len_eq).2 ⟨idx, hj_loop⟩
        have hj_ne_w0 : j.val ≠ w0 := fun h =>
          hw0_notsat ((show (⟨w0, hw0_lt⟩ : Fin I.numAgents) = j from Fin.ext h.symm) ▸ hj_sat)
        have hng_i : ¬GoodVertex I loop i := fun hgi =>
          hisat ((goodVertex_iff_mem_satSet_of_activeCount_zero hv.len_eq hzero i).1 hgi)
        obtain ⟨huniq_j, _⟩ :=
          (singletonEFXInv_iff.1 hefx) i j hng_i idx hUV1.1 hUV1.2 hsym_f hj_loop
        obtain ⟨idx_e, he_eq, hφe_eq⟩ := hedge_idx e
        have he_own : φ e = j := I.toGraphicalInstance.mem_bundle.1 he
        rw [he_own, hfin_get idx_e] at hφe_eq
        have he_loop : loop.getD idx_e.val none = some j.val := by
          cases hge : loop.getD idx_e.val none with
          | none =>
            rw [hge, Option.getD_none] at hφe_eq
            exact absurd hφe_eq hj_ne_w0
          | some a =>
            rw [hge, Option.getD_some] at hφe_eq
            rw [hφe_eq]
        have hidx_eq : idx_e = idx := huniq_j idx_e he_loop
        have hfe : f = e := Subtype.ext (by rw [hf_eq, he_eq, hidx_eq])
        exact hf.2 hfe
      rw [I.toGraphicalInstance.bundleUtil_eq_sum, Finset.sum_eq_zero hzero_rem]
      exact Nat.zero_le _
  exact ⟨hnw, hEFX, I.toGraphicalInstance.isUtilitarianMax_of_isNonWasteful_binary hbin hnw⟩

/-- Main correctness theorem for **Theorem 5 (`thm:EFexists01`)** on encoded `{0, 1}`-graphical
instances: `findEFBinary I` returns `some owners` if and only if `I ∈ BinaryEFGraphical`, and in
that case `owners` decodes to a non-wasteful EF orientation. -/
theorem findEFBinary_spec (I : EncodedGraphicalInstance) :
    (∀ owners, findEFBinary I = some owners →
      I.WellFormed ∧ I.toGraphicalInstance.IsBinary ∧
      ∀ hpos : 0 < I.numAgents,
        let φ := I.decodeAllocation owners hpos
        I.toGraphicalInstance.IsNonWasteful φ ∧ I.toGraphicalInstance.IsEF φ) ∧
    (I ∈ BinaryEFGraphical ↔ (findEFBinary I).isSome = true) := by
  classical
  have hnec : ∀ (hwf : I.WellFormed) (hbin : I.toGraphicalInstance.IsBinary),
      (∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ) →
      allPositiveSatBool I (orientBinaryLoop I) = true := by
    intro hwf hbin hEF
    obtain ⟨φ, _, _, hφEF⟩ :=
      I.toGraphicalInstance.exists_ef_iff_exists_nonWasteful_ef_orientation.1 hEF
    obtain ⟨hv, hgood, -, -⟩ := orientBinaryLoop_spec hwf
    rw [allPositiveSatBool_eq_true_iff]
    intro e he
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem he
    have hwf_e := hwf.1 _ (List.getElem_mem hlt)
    have hval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)
    have hgood_of_max1 : ∀ x : Fin I.numAgents,
        1 ≤ I.toGraphicalInstance.maxVal x → GoodVertex I (initBinaryOwners I) x := by
      intro x hmax1
      by_contra hng
      let G₀ := activeGraph I (initBinaryOwners I)
      let C := reachComp G₀ x
      let E₀ := compEdges G₀ C
      have hno_sat : ∀ z ∈ C, z ∉ satSet I (initBinaryOwners I) :=
        fun z hz hzs => hng (goodVertex_iff.2 (Or.inr (Or.inl ⟨z, hz, hzs⟩)))
      have hcard_lt : E₀.card < C.card := by
        by_contra hge
        exact hng (goodVertex_iff.2 (Or.inr (Or.inr (not_lt.1 hge))))
      have hz_max1 : ∀ z ∈ C, 1 ≤ I.toGraphicalInstance.maxVal z := by
        intro z hz
        by_cases hzx : z = x
        · exact hzx ▸ hmax1
        · obtain ⟨p⟩ := (mem_reachComp.1 hz).symm
          cases p with
          | nil => exact absurd rfl hzx
          | cons hab _ =>
            obtain ⟨_, j, hjact, hjsym⟩ := (activeGraph_adj_iff I (initBinaryOwners I) z _).1 hab
            have hjval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem j.isLt)
            have hjparts := (isActiveEdge_eq_true_iff _ _).1 hjact
            have hmem_z : z.val ∈ s(I.edges[j.val].u, I.edges[j.val].v) := by
              rw [hjsym]; exact Sym2.mem_mk_left _ _
            let e_j : I.toGraphicalInstance.graph.edgeSet :=
              ⟨s(⟨I.edges[j.val].u, (hwf.1 _ (List.getElem_mem j.isLt)).1⟩,
                 ⟨I.edges[j.val].v, (hwf.1 _ (List.getElem_mem j.isLt)).2.1⟩), hjval.1⟩
            have hv1 : I.toGraphicalInstance.val z e_j.1 = 1 := by
              rcases Sym2.mem_iff.1 hmem_z with hzu | hzv
              · rw [show z = ⟨I.edges[j.val].u, (hwf.1 _ (List.getElem_mem j.isLt)).1⟩ from
                  Fin.ext hzu, hjval.2.1, hjparts.2.1]
              · rw [show z = ⟨I.edges[j.val].v, (hwf.1 _ (List.getElem_mem j.isLt)).2.1⟩ from
                  Fin.ext hzv, hjval.2.2, hjparts.2.2]
            exact hv1 ▸ I.toGraphicalInstance.val_le_maxVal z e_j
      have hmap : ∀ z ∈ C,
          ∃ g ∈ E₀, ∃ hg : g ∈ I.toGraphicalInstance.graph.edgeSet, φ ⟨g, hg⟩ = z := by
        intro z hz
        have hutil :=
          (hz_max1 z hz).trans (I.toGraphicalInstance.maxVal_le_agentUtil_of_isEF hφEF z)
        have hne_b :
            ∃ f ∈ I.toGraphicalInstance.bundle φ z, 0 < I.toGraphicalInstance.val z f.1 := by
          by_contra h0
          push Not at h0
          have hsum0 : I.toGraphicalInstance.agentUtil φ z = 0 := by
            rw [I.toGraphicalInstance.agentUtil_eq, I.toGraphicalInstance.bundleUtil_eq_sum]
            exact Finset.sum_eq_zero fun f hf => Nat.le_zero.1 (h0 f hf)
          omega
        obtain ⟨⟨g, hg⟩, hgb, hpos_g⟩ := hne_b
        have hφg : φ ⟨g, hg⟩ = z := I.toGraphicalInstance.mem_bundle.1 hgb
        refine ⟨g, ?_, hg, hφg⟩
        refine Sym2.ind (fun a b hab hpos_ab => ?_) g hg hpos_g
        obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
        obtain ⟨j, hlt_j, rfl⟩ := List.getElem_of_mem hedge
        have hjval := I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt_j)
        have ⟨hU, hV⟩ := edge_vals_binary_of_isBinary hwf hbin (List.getElem_mem hlt_j)
        have hz_mem : z ∈ s(a, b) := I.toGraphicalInstance.mem_of_val_pos hpos_ab
        have hsym' : s(a, b) =
            s(⟨I.edges[j].u, (hwf.1 _ (List.getElem_mem hlt_j)).1⟩,
              ⟨I.edges[j].v, (hwf.1 _ (List.getElem_mem hlt_j)).2.1⟩) := sym2_fin_eq hsym
        dsimp only at hpos_ab
        rw [hsym'] at hz_mem hpos_ab
        have hUV1 : I.edges[j].valU = 1 ∧ I.edges[j].valV = 1 := by
          rcases Sym2.mem_iff.1 hz_mem with hzu | hzv
          · rw [hzu, hjval.2.1] at hpos_ab
            have hU1 : I.edges[j].valU = 1 := by omega
            rcases hV with hV0 | hV1
            · exfalso
              have hinit := (validState_init (I := I)).asym_done ⟨j, hlt_j⟩
              have hsat_z : z ∈ satSet I (initBinaryOwners I) := by
                rw [mem_satSet_iff (validState_init (I := I)).len_eq]
                exact ⟨⟨j, hlt_j⟩, by rw [hinit.1 ⟨hU1, hV0⟩, hzu]⟩
              exact hno_sat z hz hsat_z
            · exact ⟨hU1, hV1⟩
          · rw [hzv, hjval.2.2] at hpos_ab
            have hV1 : I.edges[j].valV = 1 := by omega
            rcases hU with hU0 | hU1
            · exfalso
              have hinit := (validState_init (I := I)).asym_done ⟨j, hlt_j⟩
              have hsat_z : z ∈ satSet I (initBinaryOwners I) := by
                rw [mem_satSet_iff (validState_init (I := I)).len_eq]
                exact ⟨⟨j, hlt_j⟩, by rw [hinit.2 ⟨hU0, hV1⟩, hzv]⟩
              exact hno_sat z hz hsat_z
            · exact ⟨hU1, hV1⟩
        have hact_j : isActiveEdge I.edges[j] ((initBinaryOwners I).getD j none) = true := by
          rw [isActiveEdge_eq_true_iff, initBinaryOwners_getD I ⟨j, hlt_j⟩]
          refine ⟨?_, hUV1.1, hUV1.2⟩
          have h1 : ¬(I.edges[j].valU = 1 ∧ I.edges[j].valV = 0) := by omega
          have h2 : ¬(I.edges[j].valU = 0 ∧ I.edges[j].valV = 1) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
        have hadj_G0 : G₀.Adj a b :=
          (activeGraph_adj_iff I (initBinaryOwners I) a b).2
            ⟨(I.toGraphicalInstance.graph.mem_edgeSet.1 hab).ne, ⟨j, hlt_j⟩, hact_j, hsym⟩
        rw [mem_compEdges]
        exact ⟨hadj_G0, z, hz, hsym'.symm ▸ hz_mem⟩
      choose g hgE hgedge hφg using hmap
      have hcard_le : C.card ≤ E₀.card := by
        refine Finset.card_le_card_of_injOn
          (fun z => if hz : z ∈ C then g z hz else s(x, x))
          (fun z hz => by
            dsimp only
            rw [dite_eq_left (Finset.mem_coe.1 hz)]
            exact Finset.mem_coe.2 (hgE z (Finset.mem_coe.1 hz))) ?_
        intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        split_ifs at heq with h₁ h₂
        · have h1 := hφg z₁ h₁
          have h2 := hφg z₂ h₂
          have hsub : (⟨g z₁ h₁, hgedge z₁ h₁⟩ : I.toGraphicalInstance.graph.edgeSet) =
              ⟨g z₂ h₂, hgedge z₂ h₂⟩ := Subtype.ext heq
          rw [hsub] at h1
          exact h1.symm.trans h2
        · exact absurd hz₂ h₂
        · exact absurd hz₁ h₁
        · exact absurd hz₁ h₁
      omega
    constructor
    · by_cases hU0 : I.edges[idx].valU = 0
      · exact Or.inl hU0
      · right
        let u : Fin I.numAgents := ⟨I.edges[idx].u, hwf_e.1⟩
        have hmax : 1 ≤ I.toGraphicalInstance.maxVal u := by
          let ed : I.toGraphicalInstance.graph.edgeSet :=
            ⟨s(u, ⟨I.edges[idx].v, hwf_e.2.1⟩), hval.1⟩
          have hv1 : I.toGraphicalInstance.val u ed.1 = I.edges[idx].valU := hval.2.1
          have := I.toGraphicalInstance.val_le_maxVal u ed
          omega
        exact mem_satSet.1 (hgood u (hgood_of_max1 u hmax))
    · by_cases hV0 : I.edges[idx].valV = 0
      · exact Or.inl hV0
      · right
        let v : Fin I.numAgents := ⟨I.edges[idx].v, hwf_e.2.1⟩
        have hmax : 1 ≤ I.toGraphicalInstance.maxVal v := by
          let ed : I.toGraphicalInstance.graph.edgeSet :=
            ⟨s(⟨I.edges[idx].u, hwf_e.1⟩, v), hval.1⟩
          have hv1 : I.toGraphicalInstance.val v ed.1 = I.edges[idx].valV := hval.2.2
          have := I.toGraphicalInstance.val_le_maxVal v ed
          omega
        exact mem_satSet.1 (hgood v (hgood_of_max1 v hmax))
  have hsuff : ∀ (hwf : I.WellFormed) (hbin : I.toGraphicalInstance.IsBinary)
      (hall : allPositiveSatBool I (orientBinaryLoop I) = true) (hpos : 0 < I.numAgents),
      let φ := I.decodeAllocation (findEFXBinary I) hpos
      I.toGraphicalInstance.IsNonWasteful φ ∧ I.toGraphicalInstance.IsEF φ := by
    intro hwf hbin hall hpos φ
    obtain ⟨hnw, _, _⟩ := findEFXBinary_spec hwf hbin hpos
    refine ⟨hnw, ?_⟩
    rw [I.toGraphicalInstance.isEF_iff_forall_maxVal_le_of_isNonWasteful hnw]
    intro i
    rcases Nat.eq_zero_or_pos (I.toGraphicalInstance.maxVal i) with hm0 | hmpos
    · rw [hm0]; exact Nat.zero_le _
    · obtain ⟨⟨e, he⟩, hval_e⟩ := I.toGraphicalInstance.exists_val_eq_maxVal hmpos
      have hmle := I.toGraphicalInstance.maxVal_le_one_of_isBinary hbin i
      have hm1 : I.toGraphicalInstance.maxVal i = 1 := by omega
      rw [hm1] at hval_e ⊢
      obtain ⟨hv, -, -, -⟩ := orientBinaryLoop_spec hwf
      have hisat : i ∈ satSet I (orientBinaryLoop I) := by
        rw [mem_satSet]
        refine Sym2.ind (fun a b hab hval_ab => ?_) e he hval_e
        obtain ⟨_, edge, hedge, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
        have hall_e := (allPositiveSatBool_eq_true_iff I _).1 hall edge hedge
        have hval_edge := I.toGraphicalInstance_val_edge hwf hedge
        dsimp only at hval_ab
        have hi_mem :=
          I.toGraphicalInstance.mem_of_val_pos (by omega : 0 < I.toGraphicalInstance.val i s(a, b))
        have hsym' : s(a, b) =
            s(⟨edge.u, (hwf.1 edge hedge).1⟩, ⟨edge.v, (hwf.1 edge hedge).2.1⟩) :=
          sym2_fin_eq hsym
        rw [hsym'] at hi_mem hval_ab
        rcases Sym2.mem_iff.1 hi_mem with hiu | hiv
        · rw [hiu, hval_edge.2.1] at hval_ab
          have h1 : isSatBool (orientBinaryLoop I) edge.u = true :=
            hall_e.1.resolve_left (by omega)
          simpa [hiu] using h1
        · rw [hiv, hval_edge.2.2] at hval_ab
          have h1 : isSatBool (orientBinaryLoop I) edge.v = true :=
            hall_e.2.resolve_left (by omega)
          simpa [hiv] using h1
      obtain ⟨idx, hidx⟩ := (mem_satSet_iff hv.len_eq).1 hisat
      have hfin_len : (findEFXBinary I).length = I.edges.length := by
        rw [findEFXBinary_eq, finalizeBinaryOwners_length, hv.len_eq]
      have hfin_bound : ∀ w ∈ findEFXBinary I, w < I.numAgents := findEFXBinary_bound hwf hpos
      have hval_idx := I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)
      let ed : I.toGraphicalInstance.graph.edgeSet :=
        ⟨s(⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩,
           ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩), hval_idx.1⟩
      have hφed : φ ed = i := by
        apply Fin.ext
        rw [I.decodeAllocation_edge hwf hfin_len hfin_bound hpos idx]
        have hi_lt : idx.val < (orientBinaryLoop I).length := by have := hv.len_eq; omega
        have hget : (findEFXBinary I)[idx.val]'(by omega) =
            ((orientBinaryLoop I).getD idx.val none).getD
              (chooseNonEnvied I (orientBinaryLoop I)) :=
          by simpa only [findEFXBinary_eq] using finalizeBinaryOwners_getElem I _ hi_lt
        rw [hget, hidx]
        rfl
      have hval_i : I.toGraphicalInstance.val i ed.1 = 1 := by
        rcases hv.owner_valid idx i.val hidx with ⟨hiu, hU1⟩ | ⟨hiv, hV1⟩
        · rw [show i = ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩ from
            Fin.ext hiu, hval_idx.2.1, hU1]
        · rw [show i = ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩ from
            Fin.ext hiv, hval_idx.2.2, hV1]
      rw [I.toGraphicalInstance.agentUtil_eq]
      exact hval_i ▸
        I.toGraphicalInstance.val_le_bundleUtil (I.toGraphicalInstance.mem_bundle.2 hφed)
  constructor
  · intro owners hsome
    rw [findEFBinary_eq] at hsome
    split_ifs at hsome with hcheck hall
    · simp only [Bool.and_eq_true] at hcheck
      have hwf := (I.wellFormedBool_eq_true_iff).1 hcheck.1
      have hbin := (isBinaryBool_eq_true_iff hwf).1 hcheck.2
      injection hsome with hown
      subst hown
      exact ⟨hwf, hbin, fun hpos => hsuff hwf hbin hall hpos⟩
  · rw [mem_BinaryEFGraphical_iff]
    constructor
    · rintro ⟨hwf, hbin, hEF⟩
      have hwfB := (I.wellFormedBool_eq_true_iff).2 hwf
      have hbinB := (isBinaryBool_eq_true_iff hwf).2 hbin
      have hall := hnec hwf hbin hEF
      rw [findEFBinary_eq]
      simp [hwfB, hbinB, hall]
    · intro hsome
      obtain ⟨owners, hown⟩ := Option.isSome_iff_exists.1 hsome
      rw [findEFBinary_eq] at hown
      split_ifs at hown with hcheck hall
      · simp only [Bool.and_eq_true] at hcheck
        have hwf := (I.wellFormedBool_eq_true_iff).1 hcheck.1
        have hbin := (isBinaryBool_eq_true_iff hwf).1 hcheck.2
        rcases Nat.eq_zero_or_pos I.numAgents with h0 | hpos
        · refine ⟨hwf, hbin, fun e => ?_, ?_⟩
          · exfalso
            have : e.1.out.1.val < 0 := h0 ▸ e.1.out.1.isLt
            omega
          · rw [I.toGraphicalInstance.isEF_iff]
            intro i
            have : i.val < 0 := h0 ▸ i.isLt
            omega
        · exact ⟨hwf, hbin, _, (hsuff hwf hbin hall hpos).2⟩

/-- Convert any abstract `{0, 1}`-graphical instance on `Fin n` to a well-formed
`EncodedGraphicalInstance` with identical graph and valuations, yielding universal existence of
non-wasteful EFX allocations (**Theorem 9 (`thm:EFXutil`)**). -/
theorem exists_nonWasteful_isEFX_binary {n : ℕ} (I : GraphicalInstance (Fin n) ℕ)
    [Fintype I.graph.edgeSet] (hbin : I.IsBinary) :
    ∃ φ : I.Allocation, I.IsNonWasteful φ ∧ I.IsEFX φ ∧ I.IsUtilitarianMax φ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun e => e.1.out.1.elim0, ?_, ?_, ?_⟩
    · rw [I.isNonWasteful_iff]; intro e; exact e.1.out.1.elim0
    · rw [I.isEFX_iff]; intro i; exact i.elim0
    · rw [I.isUtilitarianMax_iff]; intro ψ; simp [I.utilitarianWelfare_eq_sum]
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
          change Sym2.IsDiag s(p.out.1, p.out.2)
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
      have hp_eq : p = s(a, b) := Sym2.map.injective Fin.val_injective hsym
      exact I.graph.mem_edgeSet.1 (hp_eq ▸ hp_edge)
    · intro hab
      refine ⟨hab.ne, mkWE s(a, b), List.mem_map.2 ⟨s(a, b),
        Finset.mem_toList.2 (SimpleGraph.mem_edgeFinset.2 hab), rfl⟩, hmk_sym s(a, b)⟩
  have hval_eq : encI.toGraphicalInstance.val = I.val := by
    funext i p
    by_cases hp : p ∈ I.graph.edgeSet
    · have hp' : p ∈ edgeList := Finset.mem_toList.2 (SimpleGraph.mem_edgeFinset.2 hp)
      have hwe : mkWE p ∈ encI.edges := List.mem_map.2 ⟨p, hp', rfl⟩
      have hve := encI.toGraphicalInstance_val_edge hwf hwe
      have hp_out : s(⟨(mkWE p).u, (hwf.1 _ hwe).1⟩, ⟨(mkWE p).v, (hwf.1 _ hwe).2.1⟩) = p := by
        change s(p.out.1, p.out.2) = p
        exact Quot.out_eq p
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
  obtain ⟨hnw, hEFX, hum⟩ := findEFXBinary_spec hwf hbin' hpos
  have htrans : ∀ (I₁ I₂ : GraphicalInstance (Fin n) ℕ)
      [Fintype I₁.graph.edgeSet] [Fintype I₂.graph.edgeSet],
      I₁ = I₂ →
      (∃ φ : I₁.Allocation, I₁.IsNonWasteful φ ∧ I₁.IsEFX φ ∧ I₁.IsUtilitarianMax φ) →
      (∃ φ : I₂.Allocation, I₂.IsNonWasteful φ ∧ I₂.IsEFX φ ∧ I₂.IsUtilitarianMax φ) := by
    rintro J _ _ _ rfl h
    convert h
  exact @htrans encI.toGraphicalInstance I encI.instFintypeEdgeSet _ hI_eq
    ⟨encI.decodeAllocation (findEFXBinary encI) hpos, hnw, hEFX, hum⟩

/-- **Theorem 9 (`thm:EFXutil`, `main.tex:363-366`):** For `{0, 1}`-graphical instances, the Price
of EFX with respect to Utilitarian social welfare is `1`. -/
theorem priceOfEFXUtilBinary_eq_one : priceOfEFXUtilBinary = 1 := by
  apply le_antisymm
  · refine priceOfEFXUtilBinary_le fun n I _ hbin => ?_
    obtain ⟨φ, _, hEFX, hum⟩ := exists_nonWasteful_isEFX_binary I hbin
    exact instancePoF_le_one_of_exists_fair_opt I hEFX
      (fun ψ => Nat.cast_le.2 ((I.isUtilitarianMax_iff.1 hum) ψ))
  · have hk3_poF :
        instancePoF k3BinaryInstance k3BinaryInstance.IsEFX
          (fun φ => (k3BinaryInstance.utilitarianWelfare φ : ℝ≥0∞)) = 1 := by
      have hum : k3BinaryInstance.IsUtilitarianMax k3CyclicAlloc :=
        k3BinaryInstance.isUtilitarianMax_of_isNonWasteful_binary k3BinaryInstance_isBinary
          k3CyclicAlloc_isNonWasteful
      refine instancePoF_eq_one_of_exists_fair_opt k3BinaryInstance k3CyclicAlloc_isEF.isEFX
        (fun ψ => Nat.cast_le.2 ((k3BinaryInstance.isUtilitarianMax_iff.1 hum) ψ))
        ?_ (ENNReal.natCast_ne_top _)
      rw [k3CyclicAlloc_utilitarianWelfare]
      norm_num
    rw [← hk3_poF]
    exact le_priceOfEFXUtilBinary 3 k3BinaryInstance k3BinaryInstance_isBinary

/-- **Theorem 5 (`thm:EFexists01`, `main.tex:231-234`):** Deciding whether a `{0, 1}`-graphical
instance admits an EF allocation belongs to `P`. -/
theorem binaryEFGraphical_mem_P : BinaryEFGraphical ∈ P encGraphicalInstance :=
  ⟨decideBinaryEF, computableInPolyTime_decideBinaryEF, fun I => by
    rw [decideBinaryEF_eq_isSome]
    exact (findEFBinary_spec I).2⟩

end Correctness

end Papers.arxiv_2410_14272
