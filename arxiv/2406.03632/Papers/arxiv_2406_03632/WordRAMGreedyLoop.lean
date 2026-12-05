module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.WordRAMGreedyBase
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Phase 3: Delayed-greedy outer loop specification, realization, and complexity

This module certifies the outer loop `greedyPhaseProg` of Phase 3 of the Word-RAM matching
algorithm of Biedl and Gokhale (`main.tex:380-412, 517-525`), proving exact equivalence with
Algorithm 2 (`delayedGreedyPairsOn`), `Basis.exact` Word-RAM realization, `ValidHistory`, and
the `O((L + n) * (h + 1))` memory-step complexity bound.

## Main definitions

- `Papers.arxiv_2406_03632.greedyPhaseProg`: complete `n`-step delayed-greedy Word-RAM phase.

## Main results

- `Papers.arxiv_2406_03632.greedyPhaseProg_spec`: exact correspondence between the emitted pairs
  and `delayedGreedyPairsOn (inst.G.comap σ) (List.finRange inst.n)`.
- `Papers.arxiv_2406_03632.greedyPhaseProg_realizes`: `Basis.exact` realization with zero extra
  work.
- `Papers.arxiv_2406_03632.validHistory_greedyPhaseProg`: full Word-RAM `ValidHistory`
  certificate.
- `Papers.arxiv_2406_03632.memoryCost_greedyPhaseProg_le`: `O((L + n) * (h + 1))` memory-step
  bound.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-- Full Phase-3 Word-RAM loop running `greedyOuterStep` for `n` iterations, returning `outCnt`. -/
@[expose] def greedyPhaseProg (p : GreedyParam) : Memory.Prog ℕ := do
  let res ← iterate greedyOuterStep p p.1.2 (0, 0)
  pure res.2

/-- Boolean equality from equivalence of `= false`. -/
private theorem bool_eq_of_eq_false_iff {a b : Bool} (h : a = false ↔ b = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Common initial memory reads `(v, lStart, lEnd)` for `greedyOuterStep`. -/
private theorem greedyOuter_reads (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    {j : ℕ} (hj : j < inst.n) {t : Memory.State} (hL : InputLoaded inst t)
    (hord : ∀ i : Fin inst.n, t.mem (ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + i.1)
      = (σ i).1) :
    let v := σ ⟨j, hj⟩
    t.mem (ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + j) = v.1 ∧
    t.mem (inLeafStartBase inst.m inst.n + v.1) = inst.leafStart ⟨v.1, by omega⟩ ∧
    t.mem (inLeafStartBase inst.m inst.n + (v.1 + 1)) = inst.leafStart ⟨v.1 + 1, by omega⟩ :=
  ⟨hord ⟨j, hj⟩, hL.2.2.2.2.2.2.2.1 ⟨(σ ⟨j, hj⟩).1, by omega⟩,
    hL.2.2.2.2.2.2.2.1 ⟨(σ ⟨j, hj⟩).1 + 1, by omega⟩⟩

/-- Per-vertex memory cost bound for `greedyOuterStep`. -/
private theorem greedyOuter_cost (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    {h rem j outCnt : ℕ} {s₀ t : Memory.State}
    (hi : GreedyInv inst σ h s₀ (rem + 1) (j, outCnt) t) :
    let base := scratchBase inst.m inst.n inst.L
    let p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
    let jFin : Fin inst.n := ⟨j, by have := hi.1; omega⟩
    let degL := inst.leafStart ⟨(σ jFin).1 + 1, by omega⟩ - inst.leafStart ⟨(σ jFin).1, by omega⟩
    memoryCost (greedyOuterStep (p, (j, outCnt))) t ≤ degL * (6 * h + 6) + (12 * h + 17) := by
  obtain ⟨hsum, _, hL, hord, _, _, _, _, _, _, _, _, _⟩ := hi
  have hj_lt : j < inst.n := by omega
  set base := scratchBase inst.m inst.n inst.L
  set p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
  set jFin : Fin inst.n := ⟨j, hj_lt⟩
  set v := σ jFin
  set lStart := inst.leafStart ⟨v.1, by omega⟩
  set lEnd := inst.leafStart ⟨v.1 + 1, by omega⟩
  obtain ⟨hv_mem, hls_mem, hle_mem⟩ := greedyOuter_reads inst hj_lt hL hord
  have hlc : memoryCost (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n)) t ≤
      (lEnd - lStart) * (6 * h + 6) := by
    have := memoryCost_iterate_le_of greedyLeafStep (6 * h + 6) p
      (fun x u ↦ memoryCost_greedyLeafStep_le (p, x) u) (lEnd - lStart) (lStart, inst.n) t
    exact Nat.mul_comm _ _ ▸ this
  dsimp only [p]; rw [greedyOuterStep_eq]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hls_mem,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hle_mem]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (memoryCost_bind_le hlc fun _ _ ↦
      memoryCost_ite_le (k := 12 * h + 14)
        (le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
          memoryCost_read_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
          memoryCost_ite_le (k := 12 * h + 10)
            (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
              memoryCost_read_bind_le fun _ _ ↦
              memoryCost_bind_le (memoryCost_segUpdateProg_le _ _ _ _ _ _ _) fun _ _ ↦
              memoryCost_bind_le (memoryCost_segUpdateProg_le _ _ _ _ _ _ _) fun _ _ ↦
              memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ u ↦
              (memoryCost_pure _ u).le) (by omega))
            (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ u ↦
              (memoryCost_pure _ u).le) (by omega))) (by omega))
        (le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
          memoryCost_write_bind_le fun _ _ ↦
          memoryCost_ite_le (k := 12 * h + 10)
            (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
              memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
              memoryCost_bind_le (memoryCost_segUpdateProg_le _ _ _ _ _ _ _) fun _ _ ↦
              memoryCost_bind_le (memoryCost_segUpdateProg_le _ _ _ _ _ _ _) fun _ u ↦
              (memoryCost_pure _ u).le) (by omega))
            (le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
              memoryCost_write_bind_le fun _ u ↦ (memoryCost_pure _ u).le) (by omega)))
          (by omega))) 1) 1) 1) (by dsimp only [lEnd, lStart, v, jFin]; omega)

/-- Postcondition of a single outer step of `greedyPhaseProg`. -/
private def GreedyOuterStepGoal (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (h rem j outCnt : ℕ) (hj : j < inst.n) (s₀ t : Memory.State) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
  let jFin : Fin inst.n := ⟨j, hj⟩
  let degL := inst.leafStart ⟨(σ jFin).1 + 1, by omega⟩ - inst.leafStart ⟨(σ jFin).1, by omega⟩
  (∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) → GreedyOuterSafe w (p, (j, outCnt)) t) ∧
  (∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
      (greedyOuterStep (p, (j, outCnt))))) ∧
  GreedyInv inst σ h s₀ rem
    ((Memory.spec 0).clientResult t (greedyOuterStep (p, (j, outCnt))))
    ((Memory.spec 0).clientState t (greedyOuterStep (p, (j, outCnt)))) ∧
  memoryCost (greedyOuterStep (p, (j, outCnt))) t ≤ degL * (6 * h + 6) + (12 * h + 17)

/-- Matched branch (`nbrs.Nonempty`) of `greedyOuter_step`. -/
private theorem greedyOuter_matched (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    (hbu : inst.rep.IsBottomUpOrder σ) {h rem j outCnt : ℕ} {s₀ t : Memory.State}
    (h2K : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ h) (hP_le : 2 ^ h ≤ 4 * inst.n + 1)
    (hi : GreedyInv inst σ h s₀ (rem + 1) (j, outCnt) t)
    (hne : (freeNbrs inst σ
      (delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)).2
      ⟨j, by have := hi.1; omega⟩).Nonempty) :
    GreedyOuterStepGoal inst σ h rem j outCnt (by have := hi.1; omega) s₀ t := by
  classical
  have hm := inst.hm
  have hP1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hcost := greedyOuter_cost inst hi
  obtain ⟨hsum, hfr0, hL, hord, htin, htout, hqPos, hinvTin, hcard_eq, hFlt, hq, hseg,
    pairs, hp_len, hp_nod, hp_fin, hp_mem⟩ := hi
  have hj_lt : j < inst.n := by omega
  set base := scratchBase inst.m inst.n inst.L
  set E := inst.toCompressedEulerTour
  have hK : E.K ≤ inst.n := inst.markedCount_root_le_n
  set P := 2 ^ h
  set p : GreedyParam := (((base, inst.m), inst.n), (P, h))
  set jFin : Fin inst.n := ⟨j, hj_lt⟩
  set v := σ jFin
  set lStart := inst.leafStart ⟨v.1, by omega⟩
  set lEnd := inst.leafStart ⟨v.1 + 1, by omega⟩
  set G' := inst.G.comap σ
  set dg := delayedGreedyFold G' (∅, ∅) ((List.finRange inst.n).take j)
  set F := dg.2
  set nbrs := freeNbrs inst σ F jFin
  have hlse : lStart ≤ lEnd := inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hlEnd_le : lEnd ≤ inst.L :=
    inst.leafStart_last ▸ inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨hv_mem, hls_mem, hle_mem⟩ := greedyOuter_reads inst hj_lt hL hord
  have htake_succ : (List.finRange inst.n).take (j + 1) =
      (List.finRange inst.n).take j ++ [jFin] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp [jFin]
  have hdg_succ : delayedGreedyFold G' (∅, ∅) ((List.finRange inst.n).take (j + 1)) =
      delayedGreedyStep G' dg jFin := by
    rw [htake_succ, delayedGreedyFold_append, delayedGreedyFold_cons, delayedGreedyFold_nil]
  obtain ⟨hleaf_res, hleaf_safe, hleaf_vh⟩ :=
    greedyLeaf_run inst hbu h2K hP_le
      ⟨hsum, hfr0, hL, hord, htin, htout, hqPos, hinvTin, hcard_eq, hFlt, hq, hseg,
        pairs, hp_len, hp_nod, hp_fin, hp_mem⟩
  have hleaf_st : (Memory.spec 0).clientState t
      (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n)) = t :=
    clientState_iterate_eq_of greedyLeafStep p (fun _ u ↦ clientState_greedyLeafStep _ u) _ _ t
  set iMin := nbrs.min' hne
  have hiMin_mem : iMin ∈ nbrs := Finset.min'_mem nbrs hne
  obtain ⟨hiMinF, hiMinAdj⟩ := (mem_freeNbrs_iff inst σ F jFin iMin).mp hiMin_mem
  have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨iMin, hiMinF⟩
  have hout_lt : 2 * outCnt + 1 < inst.n := by omega
  have hbest_eq : ((Memory.spec 0).clientResult t
      (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n))).2 = iMin.1 := by
    rw [hleaf_res, dite_eq_left hne]
  set uV := σ iMin
  set uNode := inst.rep.top uV
  have huNode_top : inst.isTopBool uNode = true
    := (inst.isTopBool_eq_true_iff uNode).mpr ⟨uV, rfl⟩
  have hq_u_ne : qList inst σ F uNode ≠ [] := by
    rw [ne_eq, qList_eq_nil_iff, (activeBool_eq_true_iff inst σ F uNode).mpr ⟨iMin, hiMinF, rfl⟩]
    decide
  obtain ⟨hd, tl, hq_u_eq⟩ := List.exists_cons_of_ne_nil hq_u_ne
  -- Prove `hd = iMin`!
  have hhd_eq : hd = iMin := by
    have hhd_mem := (mem_qList_iff inst σ F uNode hd).mp (hq_u_eq ▸ List.mem_cons_self)
    have hhd_lt : hd < jFin := Fin.mk_lt_mk.mpr (hFlt hd hhd_mem.1)
    have hiMin_lt : iMin < jFin := Fin.mk_lt_mk.mpr (hFlt iMin hiMinF)
    obtain ⟨b, hb_leaf, hb_anc⟩ :=
      (adj_iff_exists_leaf_isAncestor_top_of_bottomUp inst hbu hiMin_lt).mp hiMinAdj
    have hhd_adj : G'.Adj hd jFin :=
      (adj_iff_exists_leaf_isAncestor_top_of_bottomUp inst hbu hhd_lt).mpr
        ⟨b, hb_leaf, hhd_mem.2.symm ▸ hb_anc⟩
    have hle1 : iMin ≤ hd :=
      Finset.min'_le nbrs hd ((mem_freeNbrs_iff inst σ F jFin hd).mpr ⟨hhd_mem.1, hhd_adj⟩)
    have hiMin_q : iMin ∈ hd :: tl
      := hq_u_eq ▸ (mem_qList_iff inst σ F uNode iMin).mpr ⟨hiMinF, rfl⟩
    rcases List.mem_cons.mp hiMin_q with rfl | hitl
    · rfl
    · have hpw := qList_pairwise_lt inst σ F uNode
      rw [hq_u_eq, List.pairwise_cons] at hpw
      exact absurd (hpw.1 iMin hitl) (not_lt.mpr hle1)
  subst hhd_eq
  have hti_lt : E.tin uNode < P := by
    have := E.tin_lt_tout uNode huNode_top; have := E.tout_lt uNode huNode_top; omega
  have hto_lt : E.tout uNode < P := lt_of_lt_of_le (E.tout_lt uNode huNode_top) h2K
  have huV_mem : t.mem (ordBase base inst.m inst.n + iMin.1) = uV.1 := hord iMin
  have huNode_mem : t.mem (inTopBase inst.m + uV.1) = uNode.1 := hL.2.2.2.2.2.2.1 uV
  have hti_mem : t.mem (tinBase base inst.m + uNode.1) = E.tin uNode := htin uNode huNode_top
  have hto_mem : t.mem (toutBase base inst.m + uNode.1) = E.tout uNode := htout uNode huNode_top
  obtain ⟨hhead_u, htail_u, hchain_u⟩ := (hq uNode).2 iMin tl hq_u_eq
  obtain ⟨hq_erase_u, hq_erase_other⟩ := qList_erase_head inst σ F uNode iMin tl hq_u_eq
  have hdg_eq : delayedGreedyStep G' dg jFin = (insert (iMin, jFin) dg.1, F.erase iMin) :=
    delayedGreedyStep_of_nonempty (fun i ↦ mem_freeNbrs_iff inst σ F jFin i) hne
  have hpair_nmem : (iMin, jFin) ∉ pairs := by
    intro hm'
    have hmem1 : (iMin, jFin) ∈ dg.1 := hp_fin ▸ List.mem_toFinset.mpr hm'
    rcases delayedGreedyFold_pair_snd_mem G' (∅, ∅) ((List.finRange inst.n).take j) hmem1 with
      h0 | hjmem
    · simp at h0
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hjmem
      rw [List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt hj_lt)] at hk
      rw [List.getElem_take, List.getElem_finRange] at hget
      have : k = j := congrArg Fin.val hget
      omega
  -- Prove `GreedyOuterSafe`
  have hsafe : ∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) →
      GreedyOuterSafe w (p, (j, outCnt)) t := fun w hfit ↦ by
    refine ⟨hm, rfl, hP1, by omega, by dsimp only [base]; rw [scratchBase_eq]; omega, hfit,
      hj_lt, hseg.toValid, ?_⟩
    dsimp only; rw [hv_mem, hls_mem, hle_mem]
    refine ⟨v.2, hlse, hleaf_safe w hfit, ?_, ?_⟩
    · intro _; rw [hbest_eq, huV_mem, huNode_mem, hti_mem, hto_mem]
      exact ⟨hout_lt, uV.2, uNode.2, hti_lt, hto_lt⟩
    · intro hge; rw [hbest_eq] at hge; omega
  -- Case split on `tl = []` (`nxt = n`, queue becomes empty) vs `tl = y :: ys` (`nxt = y.1 < n`)
  cases tl with
  | nil =>
    have hnxt_eq : t.mem (activeNextBase base inst.m inst.n + iMin.1) = inst.n := hchain_u
    have hact_upd : activeBool inst σ (F.erase iMin) = Function.update (activeBool inst σ F)
      uNode false := by
      ext x
      by_cases hxu : x = uNode
      · subst hxu; rw [Function.update_self, ← qList_eq_nil_iff, hq_erase_u]
      · rw [Function.update_of_ne hxu]
        exact bool_eq_of_eq_false_iff (by
          rw [← qList_eq_nil_iff, ← qList_eq_nil_iff, hq_erase_other x hxu])
    set t1 : Memory.State
      := ⟨Function.update t.mem (activeHeadBase base inst.m + uNode.1) inst.n, t.frontier⟩
    set t2 : Memory.State
      := ⟨Function.update t1.mem (activeTailBase base inst.m + uNode.1) inst.n, t.frontier⟩
    have ht2_seg : SegTreeInv (segSumBase base inst.m inst.n) (segMaxBase base inst.m inst.n) h
        (E.bracketVal (activeBool inst σ F)) t2 :=
      hseg.of_mem_eq
        (fun i hi ↦ by
          dsimp only [t2, t1]
          rw [Function.update_of_ne (by rw [segSumBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [segSumBase_eq, activeHeadBase_eq]; omega)])
        (fun i hi ↦ by
          dsimp only [t2, t1]
          rw [Function.update_of_ne (by rw [segMaxBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [segMaxBase_eq, activeHeadBase_eq]; omega)])
    have hseg_disj : segSumBase base inst.m inst.n + 2 * P ≤ segMaxBase base inst.m inst.n ∨
        segMaxBase base inst.m inst.n + 2 * P ≤ segSumBase base inst.m inst.n :=
      Or.inl (by rw [segSumBase_eq, segMaxBase_eq]; omega)
    set t3 := (Memory.spec 0).clientState t2
      (segUpdateProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n), (P, h)),
        (E.tin uNode, 1)))
    set t4 := (Memory.spec 0).clientState t3
      (segUpdateProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n), (P, h)),
        (E.tout uNode, 1)))
    obtain ⟨ht3_fr, ht3_seg, ht3_out⟩
      := segUpdateProg_spec hseg_disj ht2_seg hti_lt (by decide : (1 : ℕ) ≤ 2)
    obtain ⟨ht4_fr, ht4_seg, ht4_out⟩
      := segUpdateProg_spec hseg_disj ht3_seg hto_lt (by decide : (1 : ℕ) ≤ 2)
    have hbr_eq : Function.update (Function.update (E.bracketVal (activeBool inst σ F))
        (E.tin uNode) ((1 : ℕ) - 1 : ℤ)) (E.tout uNode) ((1 : ℕ) - 1 : ℤ) =
        E.bracketVal (activeBool inst σ (F.erase iMin)) := by
      rw [hact_upd, E.bracketVal_update_active _ huNode_top false]
      simp
    rw [hbr_eq] at ht4_seg
    have ht4_nonseg : ∀ a, (a < segSumBase base inst.m inst.n ∨
      segSumBase base inst.m inst.n + 2 * P ≤ a) →
        (a < segMaxBase base inst.m inst.n ∨ segMaxBase base inst.m inst.n + 2 * P ≤ a) →
        t4.mem a = t2.mem a := fun a ha1 ha2 ↦ (ht4_out a ha1 ha2).trans (ht3_out a ha1 ha2)
    set tEnd : Memory.State :=
      ⟨Function.update (Function.update t4.mem (outPairsAt base inst.m inst.n + 2 * outCnt) uV.1)
        (outPairsAt base inst.m inst.n + (2 * outCnt + 1)) v.1, t4.frontier⟩
    have hres_st :
      (Memory.spec 0).clientResult t (greedyOuterStep (p, (j, outCnt))) = (j + 1, outCnt + 1) ∧
        (Memory.spec 0).clientState t (greedyOuterStep (p, (j, outCnt))) = tEnd := by
      dsimp only [p]; rw [greedyOuterStep_eq]
      rw [clientResult_bind_read, clientState_bind_read, hv_mem,
        clientResult_bind_read, clientState_bind_read, hls_mem,
        clientResult_bind_read, clientState_bind_read, hle_mem,
        clientResult_bind, clientState_bind, hleaf_st, hbest_eq, ite_eq_left iMin.2,
        clientResult_bind_read, clientState_bind_read, huV_mem,
        clientResult_bind_read, clientState_bind_read, huNode_mem,
        clientResult_bind_read, clientState_bind_read, hnxt_eq,
        clientResult_bind_write, clientState_bind_write, ite_eq_left rfl,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read]
      have hti2 : t2.mem (tinBase base inst.m + uNode.1) = E.tin uNode := by
        dsimp only [t2, t1]
        rw [Function.update_of_ne (by rw [tinBase_eq, activeTailBase_eq]; omega),
          Function.update_of_ne (by rw [tinBase_eq, activeHeadBase_eq]; omega)]
        exact hti_mem
      have hto2 : t2.mem (toutBase base inst.m + uNode.1) = E.tout uNode := by
        dsimp only [t2, t1]
        rw [Function.update_of_ne (by rw [toutBase_eq, activeTailBase_eq]; omega),
          Function.update_of_ne (by rw [toutBase_eq, activeHeadBase_eq]; omega)]
        exact hto_mem
      change (Memory.spec 0).clientResult t2 _ = _ ∧ (Memory.spec 0).clientState t2 _ = _
      rw [hti2, clientResult_bind_read, clientState_bind_read, hto2,
        clientResult_bind, clientState_bind, clientResult_bind, clientState_bind]
      change (Memory.spec 0).clientResult t4 _ = _ ∧ (Memory.spec 0).clientState t4 _ = _
      rw [clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨rfl, rfl⟩
    -- ValidHistory for matched-empty branch
    have hvh : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (greedyOuterStep (p, (j, outCnt)))) := by
      intro w hwf hfr
      have hf := hwf.frontier_fits
      have hfr_raw : 12 * inst.m + 24 * inst.n + inst.L + 11 ≤ t.frontier := hfr
      have hfit_ws : ∀ x ≤ rdvWorkspace inst.m inst.n inst.L, Fits w x :=
        fun _ hx ↦ hf.of_le (le_trans hx hfr)
      dsimp only [p]; rw [greedyOuterStep_eq]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [hv_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hls_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hle_mem]
      refine validHistory_bind_step (hleaf_vh w hwf hfr) ?_
      rw [hleaf_st, hbest_eq, ite_eq_left iMin.2]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [huV_mem]
      refine validHistory_read_bind (by rw [inTopBase_eq]; omega) ?_
      rw [huNode_mem]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega) ?_
      rw [hnxt_eq]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      rw [ite_eq_left rfl]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeTailBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      have hti2 : t2.mem (tinBase base inst.m + uNode.1) = E.tin uNode := by
        dsimp only [t2, t1]
        rw [Function.update_of_ne (by rw [tinBase_eq, activeTailBase_eq]; omega),
          Function.update_of_ne (by rw [tinBase_eq, activeHeadBase_eq]; omega)]
        exact hti_mem
      have hto2 : t2.mem (toutBase base inst.m + uNode.1) = E.tout uNode := by
        dsimp only [t2, t1]
        rw [Function.update_of_ne (by rw [toutBase_eq, activeTailBase_eq]; omega),
          Function.update_of_ne (by rw [toutBase_eq, activeHeadBase_eq]; omega)]
        exact hto_mem
      change (Memory.spec w).ValidHistory t2 _
      have hwf2 : Memory.WellFormed w t2 := by
        have hv1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (Memory.write (activeHeadBase base inst.m + uNode.1) inst.n)) :=
          validHistory_write
            (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega)
            (hfit_ws _ (by rw [rdvWorkspace_eq]; omega))
        have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwf hv1
        have hv2 : (Memory.spec w).ValidHistory t1 ((Memory.spec w).clientHistory t1
            (Memory.write (activeTailBase base inst.m + uNode.1) inst.n)) :=
          validHistory_write
            (by dsimp only [t1, base]; rw [activeTailBase_eq, scratchBase_eq]; omega)
            (hfit_ws _ (by rw [rdvWorkspace_eq]; omega))
        exact wellFormed_clientState hwf1 hv2
      refine validHistory_read_bind
        (by dsimp only [t2, t1, base]; rw [tinBase_eq, scratchBase_eq]; omega) ?_
      rw [hti2]
      refine validHistory_read_bind
        (by dsimp only [t2, t1, base]; rw [toutBase_eq, scratchBase_eq]; omega) ?_
      rw [hto2]
      have hvu1 := validHistory_segUpdateProg (F := rdvWorkspace inst.m inst.n inst.L) ⟨hwf2, hfr⟩
        hseg_disj (by dsimp only [base]; rw [segSumBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (by dsimp only [base]; rw [segMaxBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ht2_seg hti_lt (by decide : (1 : ℕ) ≤ 2)
      have hwf3 : Memory.WellFormed w t3 := wellFormed_clientState hwf2 hvu1
      have hfr3 : rdvWorkspace inst.m inst.n inst.L ≤ t3.frontier := by rw [ht3_fr]; exact hfr
      have hvu2 := validHistory_segUpdateProg (F := rdvWorkspace inst.m inst.n inst.L)
        ⟨hwf3, hfr3⟩
        hseg_disj (by dsimp only [base]; rw [segSumBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (by dsimp only [base]; rw [segMaxBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ht3_seg hto_lt (by decide : (1 : ℕ) ≤ 2)
      refine validHistory_bind_step hvu1 (validHistory_bind_step hvu2 ?_)
      change (Memory.spec w).ValidHistory t4 _
      have hfr4 : rdvWorkspace inst.m inst.n inst.L ≤ t4.frontier := by
        rw [ht4_fr, ht3_fr]; exact hfr
      have hfr4_raw : 12 * inst.m + 24 * inst.n + inst.L + 11 ≤ t4.frontier := hfr4
      refine validHistory_write_bind
        (by dsimp only [base]; rw [outPairsAt_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      exact validHistory_write_bind
        (by dsimp only [base]; rw [outPairsAt_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) (validHistory_pure _ _ _)
    refine ⟨hsafe, hvh, ?_, hcost⟩
    rw [hres_st.1, hres_st.2]
    have htEnd_nonout : ∀ a, a < outPairsAt base inst.m inst.n → tEnd.mem a = t4.mem a
      := fun a ha ↦ by
      dsimp only [tEnd]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have htEnd_pre : ∀ a, a < activeHeadBase base inst.m → tEnd.mem a = t.mem a := fun a ha ↦ by
      rw [htEnd_nonout a (by rw [activeHeadBase_eq] at ha; rw [outPairsAt_eq]; omega),
        ht4_nonseg a (Or.inl (by rw [activeHeadBase_eq] at ha; rw [segSumBase_eq]; omega))
          (Or.inl (by rw [activeHeadBase_eq] at ha; rw [segMaxBase_eq]; omega))]
      dsimp only [t2, t1]
      rw [Function.update_of_ne (by rw [activeHeadBase_eq] at ha; rw [activeTailBase_eq]; omega),
        Function.update_of_ne (by omega)]
    have htEnd_mid : ∀ a, activeTailBase base inst.m + inst.m ≤ a →
        a < segSumBase base inst.m inst.n → tEnd.mem a = t.mem a := fun a ha1 ha2 ↦ by
      rw [htEnd_nonout a (by rw [segSumBase_eq] at ha2; rw [outPairsAt_eq]; omega),
        ht4_nonseg a (Or.inl ha2)
          (Or.inl (by rw [segSumBase_eq] at ha2; rw [segMaxBase_eq]; omega))]
      dsimp only [t2, t1]
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by rw [activeTailBase_eq] at ha1; rw [activeHeadBase_eq]; omega)]
    refine ⟨by omega, by dsimp only [tEnd]; rw [ht4_fr, ht3_fr]; exact hfr0,
      inputLoaded_of_mem_eq hL (fun a ha ↦ htEnd_pre a (by rw [activeHeadBase_eq]; omega)),
      fun i ↦ (htEnd_mid _ (by rw [activeTailBase_eq, ordBase_eq]; omega)
        (by rw [ordBase_eq, segSumBase_eq]; omega)).trans (hord i),
      fun u hu ↦ (htEnd_pre _ (by rw [tinBase_eq, activeHeadBase_eq]; omega)).trans (htin u hu),
      fun u hu ↦ (htEnd_pre _ (by rw [toutBase_eq, activeHeadBase_eq]; omega)).trans (htout u hu),
      fun u ↦ (htEnd_pre _ (by rw [qPosBase_eq, activeHeadBase_eq]; omega)).trans (hqPos u),
      fun u hu ↦ (htEnd_mid _ (by rw [activeTailBase_eq, invTinBase_eq]; omega)
        (by rw [invTinBase_eq, segSumBase_eq]
            have := E.tin_lt_tout u hu; have := E.tout_lt u hu
            dsimp only [E] at *; omega)).trans (hinvTin u hu),
      by rw [hdg_succ, hdg_eq]; dsimp only
         rw [Finset.card_erase_of_mem hiMinF]; omega,
      fun i hi ↦ by rw [hdg_succ, hdg_eq] at hi; exact Nat.lt_succ_of_lt (hFlt i
        (Finset.mem_of_mem_erase hi)),
      ?_, ?_, ?_⟩
    · intro u
      rw [hdg_succ, hdg_eq]; dsimp only
      by_cases hxu : u = uNode
      · subst hxu
        rw [hq_erase_u]
        refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ _ hc ↦ by simp at hc⟩
        · rw [htEnd_nonout _ (by rw [activeHeadBase_eq, outPairsAt_eq]; omega),
            ht4_nonseg _ (Or.inl (by rw [activeHeadBase_eq, segSumBase_eq]; omega))
              (Or.inl (by rw [activeHeadBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t2, t1]
          rw [Function.update_of_ne (by rw [activeHeadBase_eq, activeTailBase_eq]; omega),
            Function.update_self]
        · rw [htEnd_nonout _ (by rw [activeTailBase_eq, outPairsAt_eq]; omega),
            ht4_nonseg _ (Or.inl (by rw [activeTailBase_eq, segSumBase_eq]; omega))
              (Or.inl (by rw [activeTailBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t2, t1]; exact Function.update_self _ _ _
      · rw [hq_erase_other u hxu]
        have hhd_eq' : tEnd.mem (activeHeadBase base inst.m + u.1) =
            t.mem (activeHeadBase base inst.m + u.1) := by
          rw [htEnd_nonout _ (by rw [activeHeadBase_eq, outPairsAt_eq]; omega),
            ht4_nonseg _ (Or.inl (by rw [activeHeadBase_eq, segSumBase_eq]; omega))
              (Or.inl (by rw [activeHeadBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t2, t1]
          have hne : u.1 ≠ uNode.1 := fun h ↦ hxu (Fin.ext h)
          rw [Function.update_of_ne (by rw [activeHeadBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by omega)]
        have htl_eq' : tEnd.mem (activeTailBase base inst.m + u.1) =
            t.mem (activeTailBase base inst.m + u.1) := by
          rw [htEnd_nonout _ (by rw [activeTailBase_eq, outPairsAt_eq]; omega),
            ht4_nonseg _ (Or.inl (by rw [activeTailBase_eq, segSumBase_eq]; omega))
              (Or.inl (by rw [activeTailBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t2, t1]
          have hne : u.1 ≠ uNode.1 := fun h ↦ hxu (Fin.ext h)
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by rw [activeTailBase_eq, activeHeadBase_eq]; omega)]
        refine ⟨fun hnil ↦ ⟨hhd_eq'.trans ((hq u).1 hnil).1, htl_eq'.trans ((hq u).1 hnil).2⟩,
          fun hd' tl' hcons ↦ ⟨hhd_eq'.trans ((hq u).2 hd' tl' hcons).1,
            htl_eq'.trans ((hq u).2 hd' tl' hcons).2.1,
            activeChainMatches_of_mem_eq ((hq u).2 hd' tl' hcons).2.2 fun z _ ↦
              htEnd_mid _ (by rw [activeTailBase_eq, activeNextBase_eq]; omega)
                (by rw [activeNextBase_eq, segSumBase_eq]; omega)⟩⟩
    · rw [hdg_succ, hdg_eq]; dsimp only
      exact ht4_seg.of_mem_eq
        (fun i hi ↦ htEnd_nonout _ (by rw [segSumBase_eq, outPairsAt_eq]; omega))
        (fun i hi ↦ htEnd_nonout _ (by rw [segMaxBase_eq, outPairsAt_eq]; omega))
    · refine ⟨pairs ++ [(iMin, jFin)], by simp [hp_len],
        List.nodup_append.mpr ⟨hp_nod, List.nodup_singleton _, fun x hx y hy ↦ by
          simp only [List.mem_singleton] at hy; subst hy; exact fun heq ↦ hpair_nmem (heq ▸ hx)⟩,
        by rw [hdg_succ, hdg_eq]; simp [List.toFinset_append, hp_fin],
        fun k hk ↦ ?_⟩
      by_cases hko : k = outCnt
      · subst hko
        have hget : (pairs ++ [(iMin, jFin)])[pairs.length]'(by simp) = (iMin, jFin) := by simp
        dsimp only [tEnd, base]
        simp only [hp_len] at hget ⊢
        rw [hget]
        refine ⟨?_, Function.update_self _ _ _⟩
        rw [Function.update_of_ne (by omega), Function.update_self]
      · have hk_lt : k < pairs.length := by omega
        have hget : (pairs ++ [(iMin, jFin)])[k]'(by simp; omega) = pairs[k]'hk_lt :=
          List.getElem_append_left hk_lt
        rw [hget]
        have h1 : tEnd.mem (outPairsAt base inst.m inst.n + 2 * k) =
            t.mem (outPairsAt base inst.m inst.n + 2 * k) := by
          dsimp only [tEnd]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            ht4_nonseg _ (Or.inr (by rw [segSumBase_eq, outPairsAt_eq]; omega))
              (Or.inr (by rw [segMaxBase_eq, outPairsAt_eq]; omega))]
          dsimp only [t2, t1]
          rw [Function.update_of_ne (by rw [outPairsAt_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)]
        have h2 : tEnd.mem (outPairsAt base inst.m inst.n + (2 * k + 1)) =
            t.mem (outPairsAt base inst.m inst.n + (2 * k + 1)) := by
          dsimp only [tEnd]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            ht4_nonseg _ (Or.inr (by rw [segSumBase_eq, outPairsAt_eq]; omega))
              (Or.inr (by rw [segMaxBase_eq, outPairsAt_eq]; omega))]
          dsimp only [t2, t1]
          rw [Function.update_of_ne (by rw [outPairsAt_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)]
        exact ⟨h1.trans (hp_mem k (by omega)).1, h2.trans (hp_mem k (by omega)).2⟩
  | cons y ys =>
    -- Queue stays nonempty (`nxt = y.1 < inst.n`): no segment-tree update!
    have hnxt_eq : t.mem (activeNextBase base inst.m inst.n + iMin.1) = y.1 := hchain_u.1
    have hnxt_ne : y.1 ≠ inst.n := ne_of_lt y.2
    have hact_eq : activeBool inst σ (F.erase iMin) = activeBool inst σ F := by
      ext x
      by_cases hxu : x = uNode
      · subst hxu
        have h1 : activeBool inst σ (F.erase iMin) uNode = true := by
          cases hc : activeBool inst σ (F.erase iMin) uNode
          · have := (qList_eq_nil_iff inst σ (F.erase iMin) uNode).mpr hc
            rw [hq_erase_u] at this; simp at this
          · rfl
        have h2 : activeBool inst σ F uNode = true :=
          (activeBool_eq_true_iff inst σ F uNode).mpr ⟨iMin, hiMinF, rfl⟩
        rw [h1, h2]
      · have h1 := qList_eq_nil_iff inst σ (F.erase iMin) x
        have h2 := qList_eq_nil_iff inst σ F x
        rw [hq_erase_other x hxu] at h1
        cases ha1 : activeBool inst σ (F.erase iMin) x <;>
          cases ha2 : activeBool inst σ F x <;> simp_all
    set tEnd : Memory.State :=
      ⟨Function.update (Function.update (Function.update t.mem
        (activeHeadBase base inst.m + uNode.1) y.1)
        (outPairsAt base inst.m inst.n + 2 * outCnt) uV.1)
        (outPairsAt base inst.m inst.n + (2 * outCnt + 1)) v.1, t.frontier⟩
    have hres_st :
      (Memory.spec 0).clientResult t (greedyOuterStep (p, (j, outCnt))) = (j + 1, outCnt + 1) ∧
        (Memory.spec 0).clientState t (greedyOuterStep (p, (j, outCnt))) = tEnd := by
      dsimp only [p]; rw [greedyOuterStep_eq]
      rw [clientResult_bind_read, clientState_bind_read, hv_mem,
        clientResult_bind_read, clientState_bind_read, hls_mem,
        clientResult_bind_read, clientState_bind_read, hle_mem,
        clientResult_bind, clientState_bind, hleaf_st, hbest_eq, ite_eq_left iMin.2,
        clientResult_bind_read, clientState_bind_read, huV_mem,
        clientResult_bind_read, clientState_bind_read, huNode_mem,
        clientResult_bind_read, clientState_bind_read, hnxt_eq,
        clientResult_bind_write, clientState_bind_write, ite_eq_right hnxt_ne,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨rfl, rfl⟩
    have hvh : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (greedyOuterStep (p, (j, outCnt)))) := by
      intro w hwf hfr
      have hf := hwf.frontier_fits
      have hfr_raw : 12 * inst.m + 24 * inst.n + inst.L + 11 ≤ t.frontier := hfr
      have hfit_ws : ∀ x ≤ rdvWorkspace inst.m inst.n inst.L, Fits w x :=
        fun _ hx ↦ hf.of_le (le_trans hx hfr)
      dsimp only [p]; rw [greedyOuterStep_eq]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [hv_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hls_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hle_mem]
      refine validHistory_bind_step (hleaf_vh w hwf hfr) ?_
      rw [hleaf_st, hbest_eq, ite_eq_left iMin.2]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [huV_mem]
      refine validHistory_read_bind (by rw [inTopBase_eq]; omega) ?_
      rw [huNode_mem]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega) ?_
      rw [hnxt_eq]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      rw [ite_eq_right hnxt_ne]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [outPairsAt_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      exact validHistory_write_bind
        (by dsimp only [base]; rw [outPairsAt_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) (validHistory_pure _ _ _)
    refine ⟨hsafe, hvh, ?_, hcost⟩
    rw [hres_st.1, hres_st.2]
    have htEnd_ne : ∀ a, a ≠ activeHeadBase base inst.m + uNode.1 →
        a < outPairsAt base inst.m inst.n → tEnd.mem a = t.mem a := fun a ha1 ha2 ↦ by
      dsimp only [tEnd]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne ha1]
    refine ⟨by omega, hfr0,
      inputLoaded_of_mem_eq hL (fun a ha ↦ htEnd_ne a
        (by rw [activeHeadBase_eq]; omega)
        (by rw [outPairsAt_eq]; omega)),
      fun i ↦ (htEnd_ne _ (by rw [ordBase_eq, activeHeadBase_eq]; omega)
        (by rw [ordBase_eq, outPairsAt_eq]; omega)).trans (hord i),
      fun u hu ↦ (htEnd_ne _ (by rw [tinBase_eq, activeHeadBase_eq]; omega)
        (by rw [tinBase_eq, outPairsAt_eq]; omega)).trans (htin u hu),
      fun u hu ↦ (htEnd_ne _ (by rw [toutBase_eq, activeHeadBase_eq]; omega)
        (by rw [toutBase_eq, outPairsAt_eq]; omega)).trans (htout u hu),
      fun u ↦ (htEnd_ne _ (by rw [qPosBase_eq, activeHeadBase_eq]; omega)
        (by rw [qPosBase_eq, outPairsAt_eq]; omega)).trans (hqPos u),
      fun u hu ↦ (htEnd_ne _ (by rw [invTinBase_eq, activeHeadBase_eq]; omega)
        (by rw [invTinBase_eq, outPairsAt_eq]
            have := E.tin_lt_tout u hu; have := E.tout_lt u hu
            dsimp only [E] at *; omega)).trans (hinvTin u hu),
      by rw [hdg_succ, hdg_eq]; dsimp only
         rw [Finset.card_erase_of_mem hiMinF]; omega,
      fun i hi ↦ by rw [hdg_succ, hdg_eq] at hi; exact Nat.lt_succ_of_lt (hFlt i
        (Finset.mem_of_mem_erase hi)),
      ?_, ?_, ?_⟩
    · intro u
      rw [hdg_succ, hdg_eq]; dsimp only
      by_cases hxu : u = uNode
      · subst hxu
        rw [hq_erase_u]
        refine ⟨fun hc ↦ by simp at hc, fun hd' tl' hcons ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [tEnd]
          rw [Function.update_of_ne (by rw [activeHeadBase_eq, outPairsAt_eq]; omega),
            Function.update_of_ne (by rw [activeHeadBase_eq, outPairsAt_eq]; omega),
            Function.update_self]
        · rw [htEnd_ne _ (by rw [activeTailBase_eq, activeHeadBase_eq]; omega)
            (by rw [activeTailBase_eq, outPairsAt_eq]; omega), htail_u]
          rfl
        · exact activeChainMatches_of_mem_eq hchain_u.2 fun z _ ↦
            htEnd_ne _ (by rw [activeNextBase_eq, activeHeadBase_eq]; omega)
              (by rw [activeNextBase_eq, outPairsAt_eq]; omega)
      · rw [hq_erase_other u hxu]
        have hne : u.1 ≠ uNode.1 := fun h ↦ hxu (Fin.ext h)
        have hhd_eq' := htEnd_ne (activeHeadBase base inst.m + u.1)
          (by omega) (by rw [activeHeadBase_eq, outPairsAt_eq]; omega)
        have htl_eq' := htEnd_ne (activeTailBase base inst.m + u.1)
          (by rw [activeTailBase_eq, activeHeadBase_eq]; omega)
          (by rw [activeTailBase_eq, outPairsAt_eq]; omega)
        refine ⟨fun hnil ↦ ⟨hhd_eq'.trans ((hq u).1 hnil).1, htl_eq'.trans ((hq u).1 hnil).2⟩,
          fun hd' tl' hcons ↦ ⟨hhd_eq'.trans ((hq u).2 hd' tl' hcons).1,
            htl_eq'.trans ((hq u).2 hd' tl' hcons).2.1,
            activeChainMatches_of_mem_eq ((hq u).2 hd' tl' hcons).2.2 fun z _ ↦
              htEnd_ne _ (by rw [activeNextBase_eq, activeHeadBase_eq]; omega)
                (by rw [activeNextBase_eq, outPairsAt_eq]; omega)⟩⟩
    · rw [hdg_succ, hdg_eq]; dsimp only; rw [hact_eq]
      exact hseg.of_mem_eq
        (fun i hi ↦ htEnd_ne _ (by rw [segSumBase_eq, activeHeadBase_eq]; omega)
          (by rw [segSumBase_eq, outPairsAt_eq]; omega))
        (fun i hi ↦ htEnd_ne _ (by rw [segMaxBase_eq, activeHeadBase_eq]; omega)
          (by rw [segMaxBase_eq, outPairsAt_eq]; omega))
    · refine ⟨pairs ++ [(iMin, jFin)], by simp [hp_len],
        List.nodup_append.mpr ⟨hp_nod, List.nodup_singleton _, fun x hx y hy ↦ by
          simp only [List.mem_singleton] at hy; subst hy; exact fun heq ↦ hpair_nmem (heq ▸ hx)⟩,
        by rw [hdg_succ, hdg_eq]; simp [List.toFinset_append, hp_fin],
        fun k hk ↦ ?_⟩
      by_cases hko : k = outCnt
      · subst hko
        have hget : (pairs ++ [(iMin, jFin)])[pairs.length]'(by simp) = (iMin, jFin) := by simp
        dsimp only [tEnd, base]
        simp only [hp_len] at hget ⊢
        rw [hget]
        refine ⟨?_, Function.update_self _ _ _⟩
        rw [Function.update_of_ne (by omega), Function.update_self]
      · have hk_lt : k < pairs.length := by omega
        have hget : (pairs ++ [(iMin, jFin)])[k]'(by simp; omega) = pairs[k]'hk_lt :=
          List.getElem_append_left hk_lt
        rw [hget]
        dsimp only [tEnd, base]
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)]
          exact (hp_mem k (by omega)).1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)]
          exact (hp_mem k (by omega)).2

/-- Unmatched branch (`¬nbrs.Nonempty`) of `greedyOuter_step`. -/
private theorem greedyOuter_unmatched (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    (hbu : inst.rep.IsBottomUpOrder σ) {h rem j outCnt : ℕ} {s₀ t : Memory.State}
    (h2K : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ h) (hP_le : 2 ^ h ≤ 4 * inst.n + 1)
    (hi : GreedyInv inst σ h s₀ (rem + 1) (j, outCnt) t)
    (hne : ¬(freeNbrs inst σ
      (delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)).2
      ⟨j, by have := hi.1; omega⟩).Nonempty) :
    GreedyOuterStepGoal inst σ h rem j outCnt (by have := hi.1; omega) s₀ t := by
  classical
  have hm := inst.hm
  have hP1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hcost := greedyOuter_cost inst hi
  obtain ⟨hsum, hfr0, hL, hord, htin, htout, hqPos, hinvTin, hcard_eq, hFlt, hq, hseg,
    pairs, hp_len, hp_nod, hp_fin, hp_mem⟩ := hi
  have hj_lt : j < inst.n := by omega
  set base := scratchBase inst.m inst.n inst.L
  set E := inst.toCompressedEulerTour
  have hK : E.K ≤ inst.n := inst.markedCount_root_le_n
  set P := 2 ^ h
  set p : GreedyParam := (((base, inst.m), inst.n), (P, h))
  set jFin : Fin inst.n := ⟨j, hj_lt⟩
  set v := σ jFin
  set lStart := inst.leafStart ⟨v.1, by omega⟩
  set lEnd := inst.leafStart ⟨v.1 + 1, by omega⟩
  set G' := inst.G.comap σ
  set dg := delayedGreedyFold G' (∅, ∅) ((List.finRange inst.n).take j)
  set F := dg.2
  set nbrs := freeNbrs inst σ F jFin
  have hlse : lStart ≤ lEnd := inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hlEnd_le : lEnd ≤ inst.L :=
    inst.leafStart_last ▸ inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨hv_mem, hls_mem, hle_mem⟩ := greedyOuter_reads inst hj_lt hL hord
  have htake_succ : (List.finRange inst.n).take (j + 1) =
      (List.finRange inst.n).take j ++ [jFin] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp [jFin]
  have hdg_succ : delayedGreedyFold G' (∅, ∅) ((List.finRange inst.n).take (j + 1)) =
      delayedGreedyStep G' dg jFin := by
    rw [htake_succ, delayedGreedyFold_append, delayedGreedyFold_cons, delayedGreedyFold_nil]
  obtain ⟨hleaf_res, hleaf_safe, hleaf_vh⟩ :=
    greedyLeaf_run inst hbu h2K hP_le
      ⟨hsum, hfr0, hL, hord, htin, htout, hqPos, hinvTin, hcard_eq, hFlt, hq, hseg,
        pairs, hp_len, hp_nod, hp_fin, hp_mem⟩
  have hleaf_st : (Memory.spec 0).clientState t
      (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n)) = t :=
    clientState_iterate_eq_of greedyLeafStep p (fun _ u ↦ clientState_greedyLeafStep _ u) _ _ t
  have hbest_eq : ((Memory.spec 0).clientResult t
      (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n))).2 = inst.n := by
    rw [hleaf_res, dite_eq_right hne]
  set tNode := inst.rep.top v
  have htNode_top : inst.isTopBool tNode = true := (inst.isTopBool_eq_true_iff tNode).mpr ⟨v, rfl⟩
  have hti_lt : E.tin tNode < P := by
    have := E.tin_lt_tout tNode htNode_top; have := E.tout_lt tNode htNode_top; omega
  have hto_lt : E.tout tNode < P := lt_of_lt_of_le (E.tout_lt tNode htNode_top) h2K
  have htNode_mem : t.mem (inTopBase inst.m + v.1) = tNode.1 := hL.2.2.2.2.2.2.1 v
  have hti_mem : t.mem (tinBase base inst.m + tNode.1) = E.tin tNode := htin tNode htNode_top
  have hto_mem : t.mem (toutBase base inst.m + tNode.1) = E.tout tNode := htout tNode htNode_top
  have hdg_eq : delayedGreedyStep G' dg jFin = (dg.1, insert jFin F) :=
    delayedGreedyStep_of_empty fun i hiF hiA ↦
      hne ⟨i, (mem_freeNbrs_iff inst σ F jFin i).mpr ⟨hiF, hiA⟩⟩
  have hj_nmemF : jFin ∉ F := fun hm' ↦ Nat.lt_irrefl j (hFlt jFin hm')
  obtain ⟨hq_ins_t, hq_ins_other⟩ :=
    qList_insert_tail inst σ F jFin (fun x hx ↦ Fin.mk_lt_mk.mpr (hFlt x hx))
  -- Prove `GreedyOuterSafe`
  have hsafe : ∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) →
      GreedyOuterSafe w (p, (j, outCnt)) t := fun w hfit ↦ by
    refine ⟨hm, rfl, hP1, by omega, by dsimp only [base]; rw [scratchBase_eq]; omega, hfit,
      hj_lt, hseg.toValid, ?_⟩
    dsimp only; rw [hv_mem, hls_mem, hle_mem]
    refine ⟨v.2, hlse, hleaf_safe w hfit, fun hlt ↦ by rw [hbest_eq] at hlt; omega, fun _ ↦ ?_⟩
    rw [htNode_mem, hti_mem, hto_mem]
    refine ⟨tNode.2, hti_lt, hto_lt, fun hhd_ne ↦ ?_⟩
    cases hq_cur : qList inst σ F tNode with
    | nil => exact (hhd_ne ((hq tNode).1 hq_cur).1).elim
    | cons hd tl =>
      rw [((hq tNode).2 hd tl hq_cur).2.1]
      exact ((hd :: tl).getLast (List.cons_ne_nil hd tl)).2
  cases hq_cur : qList inst σ F tNode with
  | nil =>
    -- Queue was empty: activate `tNode` in segment tree (`tin ↦ +1`, `tout ↦ -1`)!
    have hhd_eq : t.mem (activeHeadBase base inst.m + tNode.1) = inst.n := ((hq tNode).1 hq_cur).1
    have hact_upd : activeBool inst σ (insert jFin F) =
        Function.update (activeBool inst σ F) tNode true := by
      ext x
      by_cases hxt : x = tNode
      · subst hxt
        rw [Function.update_self,
          (activeBool_eq_true_iff inst σ (insert jFin F) tNode).mpr
            ⟨jFin, Finset.mem_insert_self _ _, rfl⟩]
      · rw [Function.update_of_ne hxt]
        exact bool_eq_of_eq_false_iff (by
          rw [← qList_eq_nil_iff, ← qList_eq_nil_iff, hq_ins_other x hxt])
    set t1 : Memory.State
      := ⟨Function.update t.mem (activeNextBase base inst.m inst.n + j) inst.n, t.frontier⟩
    set t2 : Memory.State
      := ⟨Function.update t1.mem (activeHeadBase base inst.m + tNode.1) j, t.frontier⟩
    set t3 : Memory.State
      := ⟨Function.update t2.mem (activeTailBase base inst.m + tNode.1) j, t.frontier⟩
    have ht3_seg : SegTreeInv (segSumBase base inst.m inst.n) (segMaxBase base inst.m inst.n) h
        (E.bracketVal (activeBool inst σ F)) t3 :=
      hseg.of_mem_eq
        (fun i hi ↦ by
          dsimp only [t3, t2, t1]
          rw [Function.update_of_ne (by rw [segSumBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [segSumBase_eq, activeHeadBase_eq]; omega),
            Function.update_of_ne (by rw [segSumBase_eq, activeNextBase_eq]; omega)])
        (fun i hi ↦ by
          dsimp only [t3, t2, t1]
          rw [Function.update_of_ne (by rw [segMaxBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [segMaxBase_eq, activeHeadBase_eq]; omega),
            Function.update_of_ne (by rw [segMaxBase_eq, activeNextBase_eq]; omega)])
    have hseg_disj : segSumBase base inst.m inst.n + 2 * P ≤ segMaxBase base inst.m inst.n ∨
        segMaxBase base inst.m inst.n + 2 * P ≤ segSumBase base inst.m inst.n :=
      Or.inl (by rw [segSumBase_eq, segMaxBase_eq]; omega)
    set t4 := (Memory.spec 0).clientState t3
      (segUpdateProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n), (P, h)),
        (E.tin tNode, 2)))
    set tEnd := (Memory.spec 0).clientState t4
      (segUpdateProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n), (P, h)),
        (E.tout tNode, 0)))
    obtain ⟨ht4_fr, ht4_seg, ht4_out⟩
      := segUpdateProg_spec hseg_disj ht3_seg hti_lt (by decide : (2 : ℕ) ≤ 2)
    obtain ⟨htE_fr, htE_seg, htE_out⟩
      := segUpdateProg_spec hseg_disj ht4_seg hto_lt (by decide : (0 : ℕ) ≤ 2)
    have hbr_eq : Function.update (Function.update (E.bracketVal (activeBool inst σ F))
        (E.tin tNode) ((2 : ℕ) - 1 : ℤ)) (E.tout tNode) ((0 : ℕ) - 1 : ℤ) =
        E.bracketVal (activeBool inst σ (insert jFin F)) := by
      rw [hact_upd, E.bracketVal_update_active _ htNode_top true]
      norm_num
    rw [hbr_eq] at htE_seg
    have htE_nonseg : ∀ a, (a < segSumBase base inst.m inst.n ∨
      segSumBase base inst.m inst.n + 2 * P ≤ a) →
        (a < segMaxBase base inst.m inst.n ∨ segMaxBase base inst.m inst.n + 2 * P ≤ a) →
        tEnd.mem a = t3.mem a := fun a ha1 ha2 ↦ (htE_out a ha1 ha2).trans (ht4_out a ha1 ha2)
    have hti3 : t3.mem (tinBase base inst.m + tNode.1) = E.tin tNode := by
      dsimp only [t3, t2, t1]
      rw [Function.update_of_ne (by rw [tinBase_eq, activeTailBase_eq]; omega),
        Function.update_of_ne (by rw [tinBase_eq, activeHeadBase_eq]; omega),
        Function.update_of_ne (by rw [tinBase_eq, activeNextBase_eq]; omega)]
      exact hti_mem
    have hto3 : t3.mem (toutBase base inst.m + tNode.1) = E.tout tNode := by
      dsimp only [t3, t2, t1]
      rw [Function.update_of_ne (by rw [toutBase_eq, activeTailBase_eq]; omega),
        Function.update_of_ne (by rw [toutBase_eq, activeHeadBase_eq]; omega),
        Function.update_of_ne (by rw [toutBase_eq, activeNextBase_eq]; omega)]
      exact hto_mem
    have hres_st :
      (Memory.spec 0).clientResult t (greedyOuterStep (p, (j, outCnt))) = (j + 1, outCnt) ∧
        (Memory.spec 0).clientState t (greedyOuterStep (p, (j, outCnt))) = tEnd := by
      dsimp only [p]; rw [greedyOuterStep_eq]
      rw [clientResult_bind_read, clientState_bind_read, hv_mem,
        clientResult_bind_read, clientState_bind_read, hls_mem,
        clientResult_bind_read, clientState_bind_read, hle_mem,
        clientResult_bind, clientState_bind, hleaf_st, hbest_eq, ite_eq_right (Nat.lt_irrefl _),
        clientResult_bind_read, clientState_bind_read, htNode_mem,
        clientResult_bind_read, clientState_bind_read, hhd_eq,
        clientResult_bind_write, clientState_bind_write, ite_eq_left rfl,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read]
      change (Memory.spec 0).clientResult t3 _ = _ ∧ (Memory.spec 0).clientState t3 _ = _
      rw [hti3, clientResult_bind_read, clientState_bind_read, hto3,
        clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
        clientResult_pure, clientState_pure]
      exact ⟨rfl, rfl⟩
    have hvh : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (greedyOuterStep (p, (j, outCnt)))) := by
      intro w hwf hfr
      have hf := hwf.frontier_fits
      have hfr_raw : 12 * inst.m + 24 * inst.n + inst.L + 11 ≤ t.frontier := hfr
      have hfit_ws : ∀ x ≤ rdvWorkspace inst.m inst.n inst.L, Fits w x :=
        fun _ hx ↦ hf.of_le (le_trans hx hfr)
      dsimp only [p]; rw [greedyOuterStep_eq]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [hv_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hls_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hle_mem]
      refine validHistory_bind_step (hleaf_vh w hwf hfr) ?_
      rw [hleaf_st, hbest_eq, ite_eq_right (Nat.lt_irrefl _)]
      refine validHistory_read_bind (by rw [inTopBase_eq]; omega) ?_
      rw [htNode_mem]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega) ?_
      rw [hhd_eq]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      rw [ite_eq_left rfl]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeTailBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      change (Memory.spec w).ValidHistory t3 _
      have hwf3 : Memory.WellFormed w t3 := by
        have hv1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (Memory.write (activeNextBase base inst.m inst.n + j) inst.n)) :=
          validHistory_write
            (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega)
            (hfit_ws _ (by rw [rdvWorkspace_eq]; omega))
        have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwf hv1
        have hv2 : (Memory.spec w).ValidHistory t1 ((Memory.spec w).clientHistory t1
            (Memory.write (activeHeadBase base inst.m + tNode.1) j)) :=
          validHistory_write
            (by dsimp only [t1, base]; rw [activeHeadBase_eq, scratchBase_eq]; omega)
            (hfit_ws _ (by rw [rdvWorkspace_eq]; omega))
        have hwf2 : Memory.WellFormed w t2 := wellFormed_clientState hwf1 hv2
        have hv3 : (Memory.spec w).ValidHistory t2 ((Memory.spec w).clientHistory t2
            (Memory.write (activeTailBase base inst.m + tNode.1) j)) :=
          validHistory_write
            (by dsimp only [t2, t1, base]; rw [activeTailBase_eq, scratchBase_eq]; omega)
            (hfit_ws _ (by rw [rdvWorkspace_eq]; omega))
        exact wellFormed_clientState hwf2 hv3
      refine validHistory_read_bind
        (by dsimp only [t3, t2, t1, base]; rw [tinBase_eq, scratchBase_eq]; omega) ?_
      rw [hti3]
      refine validHistory_read_bind
        (by dsimp only [t3, t2, t1, base]; rw [toutBase_eq, scratchBase_eq]; omega) ?_
      rw [hto3]
      have hvu1 := validHistory_segUpdateProg (F := rdvWorkspace inst.m inst.n inst.L) ⟨hwf3, hfr⟩
        hseg_disj (by dsimp only [base]; rw [segSumBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (by dsimp only [base]; rw [segMaxBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ht3_seg hti_lt (by decide : (2 : ℕ) ≤ 2)
      have hwf4 : Memory.WellFormed w t4 := wellFormed_clientState hwf3 hvu1
      have hfr4 : rdvWorkspace inst.m inst.n inst.L ≤ t4.frontier := by rw [ht4_fr]; exact hfr
      have hvu2 := validHistory_segUpdateProg (F := rdvWorkspace inst.m inst.n inst.L)
        ⟨hwf4, hfr4⟩
        hseg_disj (by dsimp only [base]; rw [segSumBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (by dsimp only [base]; rw [segMaxBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ht4_seg hto_lt (by decide : (0 : ℕ) ≤ 2)
      exact validHistory_bind_step hvu1 (validHistory_bind_step hvu2 (validHistory_pure _ _ _))
    refine ⟨hsafe, hvh, ?_, hcost⟩
    rw [hres_st.1, hres_st.2]
    have htE_out3 : ∀ a, a ≠ activeHeadBase base inst.m + tNode.1 →
        a ≠ activeTailBase base inst.m + tNode.1 → a ≠ activeNextBase base inst.m inst.n + j →
        (a < segSumBase base inst.m inst.n ∨ segSumBase base inst.m inst.n + 2 * P ≤ a) →
        (a < segMaxBase base inst.m inst.n ∨ segMaxBase base inst.m inst.n + 2 * P ≤ a) →
        tEnd.mem a = t.mem a := fun a h1 h2 h3 hs1 hs2 ↦ by
      rw [htE_nonseg a hs1 hs2]
      dsimp only [t3, t2, t1]
      rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h3]
    have htE_lt : ∀ a, a < activeHeadBase base inst.m → tEnd.mem a = t.mem a := fun a ha ↦
      htE_out3 a (by omega)
        (by rw [activeHeadBase_eq] at ha; rw [activeTailBase_eq]; omega)
        (by rw [activeHeadBase_eq] at ha; rw [activeNextBase_eq]; omega)
        (Or.inl (by rw [activeHeadBase_eq] at ha; rw [segSumBase_eq]; omega))
        (Or.inl (by rw [activeHeadBase_eq] at ha; rw [segMaxBase_eq]; omega))
    have htE_mid : ∀ a, activeTailBase base inst.m + inst.m ≤ a →
        a < activeNextBase base inst.m inst.n → tEnd.mem a = t.mem a := fun a ha1 ha2 ↦
      htE_out3 a (by rw [activeTailBase_eq] at ha1; rw [activeHeadBase_eq]; omega)
        (by omega) (by omega)
        (Or.inl (by rw [activeNextBase_eq] at ha2; rw [segSumBase_eq]; omega))
        (Or.inl (by rw [activeNextBase_eq] at ha2; rw [segMaxBase_eq]; omega))
    refine ⟨by omega, htE_fr.trans (ht4_fr.trans hfr0),
      inputLoaded_of_mem_eq hL (fun a ha ↦ htE_lt a (by rw [activeHeadBase_eq]; omega)),
      fun i ↦ (htE_mid _ (by rw [activeTailBase_eq, ordBase_eq]; omega)
        (by rw [ordBase_eq, activeNextBase_eq]; omega)).trans (hord i),
      fun u hu ↦ (htE_lt _ (by rw [tinBase_eq, activeHeadBase_eq]; omega)).trans (htin u hu),
      fun u hu ↦ (htE_lt _ (by rw [toutBase_eq, activeHeadBase_eq]; omega)).trans (htout u hu),
      fun u ↦ (htE_lt _ (by rw [qPosBase_eq, activeHeadBase_eq]; omega)).trans (hqPos u),
      fun u hu ↦ (htE_mid _ (by rw [activeTailBase_eq, invTinBase_eq]; omega)
        (by rw [invTinBase_eq, activeNextBase_eq]
            have := E.tin_lt_tout u hu; have := E.tout_lt u hu
            dsimp only [E] at *; omega)).trans (hinvTin u hu),
      by rw [hdg_succ, hdg_eq]; dsimp only; rw [Finset.card_insert_of_notMem hj_nmemF]; omega,
      fun i hi ↦ by
        rw [hdg_succ, hdg_eq] at hi
        rcases Finset.mem_insert.mp hi with rfl | hiF
        · dsimp only [jFin]; omega
        · exact Nat.lt_succ_of_lt (hFlt i hiF),
      ?_, ?_, ?_⟩
    · intro u
      rw [hdg_succ, hdg_eq]; dsimp only
      by_cases hxt : u = tNode
      · subst hxt
        rw [hq_ins_t, hq_cur, List.nil_append]
        refine ⟨fun hc ↦ by simp at hc, fun hd' tl' hcons ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        refine ⟨?_, ?_, ?_⟩
        · rw [htE_nonseg _ (Or.inl (by rw [activeHeadBase_eq, segSumBase_eq]; omega))
            (Or.inl (by rw [activeHeadBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t3, t2, t1]
          rw [Function.update_of_ne (by rw [activeHeadBase_eq, activeTailBase_eq]; omega),
            Function.update_self]
        · rw [htE_nonseg _ (Or.inl (by rw [activeTailBase_eq, segSumBase_eq]; omega))
            (Or.inl (by rw [activeTailBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t3, t2, t1]; exact Function.update_self _ _ _
        · rw [activeChainMatches_singleton]
          rw [htE_nonseg _ (Or.inl (by rw [activeNextBase_eq, segSumBase_eq]; omega))
            (Or.inl (by rw [activeNextBase_eq, segMaxBase_eq]; omega))]
          dsimp only [t3, t2, t1]
          rw [Function.update_of_ne (by rw [activeNextBase_eq, activeTailBase_eq]; omega),
            Function.update_of_ne (by rw [activeNextBase_eq, activeHeadBase_eq]; omega)]
          exact Function.update_self _ _ _
      · rw [hq_ins_other u hxt]
        have hne : u.1 ≠ tNode.1 := fun h ↦ hxt (Fin.ext h)
        have hhd_eq' := htE_out3 (activeHeadBase base inst.m + u.1)
          (by omega) (by rw [activeHeadBase_eq, activeTailBase_eq]; omega)
          (by rw [activeHeadBase_eq, activeNextBase_eq]; omega)
          (Or.inl (by rw [activeHeadBase_eq, segSumBase_eq]; omega))
          (Or.inl (by rw [activeHeadBase_eq, segMaxBase_eq]; omega))
        have htl_eq' := htE_out3 (activeTailBase base inst.m + u.1)
          (by rw [activeTailBase_eq, activeHeadBase_eq]; omega) (by omega)
          (by rw [activeTailBase_eq, activeNextBase_eq]; omega)
          (Or.inl (by rw [activeTailBase_eq, segSumBase_eq]; omega))
          (Or.inl (by rw [activeTailBase_eq, segMaxBase_eq]; omega))
        refine ⟨fun hnil ↦ ⟨hhd_eq'.trans ((hq u).1 hnil).1, htl_eq'.trans ((hq u).1 hnil).2⟩,
          fun hd' tl' hcons ↦ ⟨hhd_eq'.trans ((hq u).2 hd' tl' hcons).1,
            htl_eq'.trans ((hq u).2 hd' tl' hcons).2.1,
            activeChainMatches_of_mem_eq ((hq u).2 hd' tl' hcons).2.2 fun z hz ↦ by
              have hzF : z ∈ F := ((mem_qList_iff inst σ F u z).mp (hcons ▸ hz)).1
              have hz_lt : z.1 < j := hFlt z hzF
              exact htE_out3 _ (by rw [activeNextBase_eq, activeHeadBase_eq]; omega)
                (by rw [activeNextBase_eq, activeTailBase_eq]; omega)
                (by dsimp only [base]; omega)
                (Or.inl (by rw [activeNextBase_eq, segSumBase_eq]; omega))
                (Or.inl (by rw [activeNextBase_eq, segMaxBase_eq]; omega))⟩⟩
    · rw [hdg_succ, hdg_eq]; exact htE_seg
    · refine ⟨pairs, hp_len, hp_nod, by rw [hdg_succ, hdg_eq]; exact hp_fin, fun k hk ↦ ?_⟩
      have h1 := htE_out3 (outPairsAt base inst.m inst.n + 2 * k)
        (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)
        (by rw [outPairsAt_eq, activeTailBase_eq]; omega)
        (by rw [outPairsAt_eq, activeNextBase_eq]; omega)
        (Or.inr (by rw [outPairsAt_eq, segSumBase_eq]; omega))
        (Or.inr (by rw [outPairsAt_eq, segMaxBase_eq]; omega))
      have h2 := htE_out3 (outPairsAt base inst.m inst.n + (2 * k + 1))
        (by rw [outPairsAt_eq, activeHeadBase_eq]; omega)
        (by rw [outPairsAt_eq, activeTailBase_eq]; omega)
        (by rw [outPairsAt_eq, activeNextBase_eq]; omega)
        (Or.inr (by rw [outPairsAt_eq, segSumBase_eq]; omega))
        (Or.inr (by rw [outPairsAt_eq, segMaxBase_eq]; omega))
      exact ⟨h1.trans (hp_mem k hk).1, h2.trans (hp_mem k hk).2⟩
  | cons hd tl =>
    -- Queue was already nonempty: link `activeNext[last] := j`, `activeTail[tNode] := j`
    obtain ⟨hhd_eq, htl_eq, hch_eq⟩ := (hq tNode).2 hd tl hq_cur
    set last := (hd :: tl).getLast (List.cons_ne_nil hd tl)
    have hhd_ne : hd.1 ≠ inst.n := ne_of_lt hd.2
    have hact_eq : activeBool inst σ (insert jFin F) = activeBool inst σ F := by
      ext x
      by_cases hxt : x = tNode
      · subst hxt
        have h1 : activeBool inst σ (insert jFin F) tNode = true :=
          (activeBool_eq_true_iff inst σ (insert jFin F) tNode).mpr
            ⟨jFin, Finset.mem_insert_self _ _, rfl⟩
        have h2 : activeBool inst σ F tNode = true := by
          cases hc : activeBool inst σ F tNode
          · have := (qList_eq_nil_iff inst σ F tNode).mpr hc
            rw [hq_cur] at this; simp at this
          · rfl
        rw [h1, h2]
      · have h1 := qList_eq_nil_iff inst σ (insert jFin F) x
        have h2 := qList_eq_nil_iff inst σ F x
        rw [hq_ins_other x hxt] at h1
        cases ha1 : activeBool inst σ (insert jFin F) x <;>
          cases ha2 : activeBool inst σ F x <;> simp_all
    set tEnd : Memory.State :=
      ⟨Function.update (Function.update (Function.update t.mem
        (activeNextBase base inst.m inst.n + j) inst.n)
        (activeNextBase base inst.m inst.n + last.1) j)
        (activeTailBase base inst.m + tNode.1) j, t.frontier⟩
    have hres_st :
      (Memory.spec 0).clientResult t (greedyOuterStep (p, (j, outCnt))) = (j + 1, outCnt) ∧
        (Memory.spec 0).clientState t (greedyOuterStep (p, (j, outCnt))) = tEnd := by
      dsimp only [p]; rw [greedyOuterStep_eq]
      rw [clientResult_bind_read, clientState_bind_read, hv_mem,
        clientResult_bind_read, clientState_bind_read, hls_mem,
        clientResult_bind_read, clientState_bind_read, hle_mem,
        clientResult_bind, clientState_bind, hleaf_st, hbest_eq, ite_eq_right (Nat.lt_irrefl _),
        clientResult_bind_read, clientState_bind_read, htNode_mem,
        clientResult_bind_read, clientState_bind_read, hhd_eq,
        clientResult_bind_write, clientState_bind_write, ite_eq_right hhd_ne,
        clientResult_bind_read, clientState_bind_read]; dsimp only
      rw [Function.update_of_ne (by rw [activeTailBase_eq, activeNextBase_eq]; omega), htl_eq,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨rfl, rfl⟩
    have hvh : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (greedyOuterStep (p, (j, outCnt)))) := by
      intro w hwf hfr
      have hf := hwf.frontier_fits
      have hfr_raw : 12 * inst.m + 24 * inst.n + inst.L + 11 ≤ t.frontier := hfr
      have hfit_ws : ∀ x ≤ rdvWorkspace inst.m inst.n inst.L, Fits w x :=
        fun _ hx ↦ hf.of_le (le_trans hx hfr)
      dsimp only [p]; rw [greedyOuterStep_eq]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [ordBase_eq, scratchBase_eq]; omega) ?_
      rw [hv_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hls_mem]
      refine validHistory_read_bind (by rw [inLeafStartBase_eq]; omega) ?_
      rw [hle_mem]
      refine validHistory_bind_step (hleaf_vh w hwf hfr) ?_
      rw [hleaf_st, hbest_eq, ite_eq_right (Nat.lt_irrefl _)]
      refine validHistory_read_bind (by rw [inTopBase_eq]; omega) ?_
      rw [htNode_mem]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [activeHeadBase_eq, scratchBase_eq]; omega) ?_
      rw [hhd_eq]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      rw [ite_eq_right hhd_ne]
      refine validHistory_read_bind
        (by dsimp only [base]; rw [activeTailBase_eq, scratchBase_eq]; omega) ?_
      dsimp only
      rw [Function.update_of_ne (by rw [activeTailBase_eq, activeNextBase_eq]; omega), htl_eq]
      refine validHistory_write_bind
        (by dsimp only [base]; rw [activeNextBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) ?_
      exact validHistory_write_bind
        (by dsimp only [base]; rw [activeTailBase_eq, scratchBase_eq]; omega)
        (hfit_ws _ (by rw [rdvWorkspace_eq]; omega)) (validHistory_pure _ _ _)
    refine ⟨hsafe, hvh, ?_, hcost⟩
    rw [hres_st.1, hres_st.2]
    have htEnd_ne : ∀ a, a ≠ activeTailBase base inst.m + tNode.1 →
        a ≠ activeNextBase base inst.m inst.n + last.1 →
        a ≠ activeNextBase base inst.m inst.n + j → tEnd.mem a = t.mem a := fun a h1 h2 h3 ↦ by
      dsimp only [tEnd]
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    have htEnd_lt : ∀ a, a < activeTailBase base inst.m → tEnd.mem a = t.mem a := fun a ha ↦
      htEnd_ne a (by omega)
        (by rw [activeTailBase_eq] at ha; rw [activeNextBase_eq]; omega)
        (by rw [activeTailBase_eq] at ha; rw [activeNextBase_eq]; omega)
    have htEnd_mid : ∀ a, activeTailBase base inst.m + inst.m ≤ a →
        a < activeNextBase base inst.m inst.n → tEnd.mem a = t.mem a := fun a ha1 ha2 ↦
      htEnd_ne a (by omega) (by omega) (by omega)
    have htEnd_ge : ∀ a, activeNextBase base inst.m inst.n + inst.n ≤ a → tEnd.mem a = t.mem a :=
      fun a ha ↦ htEnd_ne a
        (by rw [activeNextBase_eq] at ha; rw [activeTailBase_eq]; omega) (by omega) (by omega)
    refine ⟨by omega, hfr0,
      inputLoaded_of_mem_eq hL (fun a ha ↦ htEnd_lt a (by rw [activeTailBase_eq]; omega)),
      fun i ↦ (htEnd_mid _ (by rw [activeTailBase_eq, ordBase_eq]; omega)
        (by rw [ordBase_eq, activeNextBase_eq]; omega)).trans (hord i),
      fun u hu ↦ (htEnd_lt _ (by rw [tinBase_eq, activeTailBase_eq]; omega)).trans (htin u hu),
      fun u hu ↦ (htEnd_lt _ (by rw [toutBase_eq, activeTailBase_eq]; omega)).trans (htout u hu),
      fun u ↦ (htEnd_lt _ (by rw [qPosBase_eq, activeTailBase_eq]; omega)).trans (hqPos u),
      fun u hu ↦ (htEnd_mid _ (by rw [activeTailBase_eq, invTinBase_eq]; omega)
        (by rw [invTinBase_eq, activeNextBase_eq]
            have := E.tin_lt_tout u hu; have := E.tout_lt u hu
            dsimp only [E] at *; omega)).trans (hinvTin u hu),
      by rw [hdg_succ, hdg_eq]; dsimp only; rw [Finset.card_insert_of_notMem hj_nmemF]; omega,
      fun i hi ↦ by
        rw [hdg_succ, hdg_eq] at hi
        rcases Finset.mem_insert.mp hi with rfl | hiF
        · dsimp only [jFin]; omega
        · exact Nat.lt_succ_of_lt (hFlt i hiF),
      ?_, ?_, ?_⟩
    · intro u
      rw [hdg_succ, hdg_eq]; dsimp only
      by_cases hxt : u = tNode
      · subst hxt
        rw [hq_ins_t, hq_cur]
        refine ⟨fun hc ↦ by simp at hc, fun hd' tl' hcons ↦ ?_⟩
        obtain ⟨hhd', htl'⟩ := List.cons.inj (by simpa [List.cons_append] using hcons)
        subst hhd'; subst htl'
        refine ⟨?_, ?_, ?_⟩
        · rw [htEnd_ne _ (by rw [activeHeadBase_eq, activeTailBase_eq]; omega)
            (by rw [activeHeadBase_eq, activeNextBase_eq]; omega)
            (by rw [activeHeadBase_eq, activeNextBase_eq]; omega), hhd_eq]
        · have hgl : (hd :: (tl ++ [jFin])).getLast (List.cons_ne_nil _ _) = jFin := by
            change ((hd :: tl) ++ [jFin]).getLast _ = jFin
            exact List.getLast_append_singleton (l := hd :: tl)
          rw [hgl]; dsimp only [tEnd]; exact Function.update_self _ _ _
        · have hnod : (hd :: tl).Nodup := hq_cur ▸ (qList_pairwise_lt inst σ F tNode).imp ne_of_lt
          have hj_nq : jFin ∉ hd :: tl
            := fun hm' ↦ hj_nmemF ((mem_qList_iff inst σ F tNode jFin).mp (hq_cur ▸ hm')).1
          have happ := activeChainMatches_append_singleton hd tl jFin hj_nq hnod hch_eq
          exact activeChainMatches_of_mem_eq happ fun z _ ↦ by
            dsimp only [tEnd]
            exact Function.update_of_ne
              (by rw [activeNextBase_eq, activeTailBase_eq]; omega) _ _
      · rw [hq_ins_other u hxt]
        have hne : u.1 ≠ tNode.1 := fun h ↦ hxt (Fin.ext h)
        have hhd_eq' := htEnd_ne (activeHeadBase base inst.m + u.1)
          (by rw [activeHeadBase_eq, activeTailBase_eq]; omega)
          (by rw [activeHeadBase_eq, activeNextBase_eq]; omega)
          (by rw [activeHeadBase_eq, activeNextBase_eq]; omega)
        have htl_eq' := htEnd_ne (activeTailBase base inst.m + u.1)
          (by omega)
          (by rw [activeTailBase_eq, activeNextBase_eq]; omega)
          (by rw [activeTailBase_eq, activeNextBase_eq]; omega)
        refine ⟨fun hnil ↦ ⟨hhd_eq'.trans ((hq u).1 hnil).1, htl_eq'.trans ((hq u).1 hnil).2⟩,
          fun hd' tl' hcons ↦ ⟨hhd_eq'.trans ((hq u).2 hd' tl' hcons).1,
            htl_eq'.trans ((hq u).2 hd' tl' hcons).2.1,
            activeChainMatches_of_mem_eq ((hq u).2 hd' tl' hcons).2.2 fun z hz ↦ by
              have hz_mem := (mem_qList_iff inst σ F u z).mp (hcons ▸ hz)
              have hz_lt : z.1 < j := hFlt z hz_mem.1
              have hlast_mem
                := (mem_qList_iff inst σ F tNode last).mp (hq_cur ▸ List.getLast_mem _)
              have hz_ne_last : z ≠ last
                := fun hEq ↦ hxt (hz_mem.2.symm.trans (hEq ▸ hlast_mem.2))
              exact htEnd_ne _ (by rw [activeNextBase_eq, activeTailBase_eq]; omega)
                (by have : z.1 ≠ last.1 := fun h ↦ hz_ne_last (Fin.ext h)
                    dsimp only [base]; omega)
                (by dsimp only [base]; omega)⟩⟩
    · rw [hdg_succ, hdg_eq]; dsimp only; rw [hact_eq]
      exact hseg.of_mem_eq
        (fun i hi ↦ htEnd_ge _ (by rw [activeNextBase_eq, segSumBase_eq]; omega))
        (fun i hi ↦ htEnd_ge _ (by rw [activeNextBase_eq, segMaxBase_eq]; omega))
    · refine ⟨pairs, hp_len, hp_nod, by rw [hdg_succ, hdg_eq]; exact hp_fin, fun k hk ↦ ?_⟩
      exact ⟨(htEnd_ge _ (by rw [activeNextBase_eq, outPairsAt_eq]; omega)).trans (hp_mem k hk).1,
        (htEnd_ge _ (by rw [activeNextBase_eq, outPairsAt_eq]; omega)).trans (hp_mem k hk).2⟩

/-- Single outer step of `greedyPhaseProg`: establishes `GreedyOuterSafe`, preserves `GreedyInv`,
proves `ValidHistory`, and gives the per-vertex memory-cost bound. -/
private theorem greedyOuter_step (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    (hbu : inst.rep.IsBottomUpOrder σ) {h rem j outCnt : ℕ} {s₀ t : Memory.State}
    (h2K : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ h) (hP_le : 2 ^ h ≤ 4 * inst.n + 1)
    (hi : GreedyInv inst σ h s₀ (rem + 1) (j, outCnt) t) :
    GreedyOuterStepGoal inst σ h rem j outCnt (by have := hi.1; omega) s₀ t := by
  by_cases hne : (freeNbrs inst σ
      (delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)).2
      ⟨j, by have := hi.1; omega⟩).Nonempty
  · exact greedyOuter_matched inst hbu h2K hP_le hi hne
  · exact greedyOuter_unmatched inst hbu h2K hP_le hi hne

/-- Combined Phase-3 certificate for `greedyPhaseProg`. -/
private theorem greedyPhaseProg_run (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    {h : ℕ} {s : Memory.State} (hpre : GreedyPreState inst σ h s) :
    let base := scratchBase inst.m inst.n inst.L
    let p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
    let res := (Memory.spec 0).clientResult s (greedyPhaseProg p)
    let s' := (Memory.spec 0).clientState s (greedyPhaseProg p)
    let P := delayedGreedyPairsOn (inst.G.comap σ) (List.finRange inst.n)
    res = P.card ∧
    s'.frontier = s.frontier ∧
    InputLoaded inst s' ∧
    (∃ pairs : List (Fin inst.n × Fin inst.n),
      ∃ hlen : pairs.length = res, pairs.Nodup ∧ pairs.toFinset = P ∧
      ∀ (k : ℕ) (hk : k < res),
        s'.mem (outPairsAt base inst.m inst.n + 2 * k) =
          (σ (pairs[k]'(hlen.symm ▸ hk)).1).1 ∧
        s'.mem (outPairsAt base inst.m inst.n + (2 * k + 1)) =
          (σ (pairs[k]'(hlen.symm ▸ hk)).2).1) ∧
    (∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) →
      iterationSafe greedyOuterStep GreedyOuterSafe w p inst.n (0, 0) s) ∧
    (∀ w, Memory.WellFormed w s → rdvWorkspace inst.m inst.n inst.L ≤ s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (greedyPhaseProg p))) ∧
    memoryCost (greedyPhaseProg p) s ≤ inst.L * (6 * h + 6) + inst.n * (12 * h + 17) := by
  classical
  obtain ⟨hbu, h2K, hP_le, hL, hord, htin, htout, hqPos, hinvTin, hhd, htl, hseg0⟩ := hpre
  set base := scratchBase inst.m inst.n inst.L
  set p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
  have hact_empty : activeBool inst σ ∅ = fun _ ↦ false := activeBool_empty inst σ
  have hinit : GreedyInv inst σ h s inst.n (0, 0) s := by
    have htake0 : delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take 0) =
        (∅, ∅) := by rw [List.take_zero, delayedGreedyFold_nil]
    have hbr0 : inst.toCompressedEulerTour.bracketVal (activeBool inst σ ∅) = fun _ ↦ 0 := by
      ext x; rw [hact_empty, CompressedEulerTour.bracketVal_all_false]
    refine ⟨Nat.zero_add _, rfl, hL, hord, htin, htout, hqPos, hinvTin,
      by rw [htake0]; simp, by rw [htake0]; simp,
      fun u ↦ ⟨fun _ ↦ ⟨hhd u, htl u⟩, fun _ _ hc ↦ by rw [htake0] at hc; simp [qList_empty] at hc⟩,
      by rw [htake0]; dsimp only; rwa [hbr0],
      [], rfl, List.nodup_nil, by rw [htake0]; simp, fun _ h ↦ by omega⟩
  have hfin := iterate_invariant_of greedyOuterStep p (GreedyInv inst σ h s)
    (fun r st u hi ↦ (greedyOuter_step inst hbu h2K hP_le hi).2.2.1) hinit
  have hcost_iter : ∀ (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State)
      (hi : GreedyInv inst σ h s rem st u),
      memoryCost (iterate greedyOuterStep p rem st) u ≤
        (∑ k : Fin rem,
          (inst.leafStart ⟨(σ ⟨st.1 + k.1, by have := hi.1; omega⟩).1 + 1, by omega⟩ -
            inst.leafStart ⟨(σ ⟨st.1 + k.1, by have := hi.1; omega⟩).1, by omega⟩)) *
          (6 * h + 6) + rem * (12 * h + 17) := by
    intro rem
    induction rem with
    | zero => intro st u _; simp [iterate, memoryCost_pure]
    | succ rem ih =>
      intro ⟨j, outCnt⟩ u hi
      dsimp only [iterate]
      obtain ⟨_, _, hi', hc⟩ := greedyOuter_step inst hbu h2K hP_le hi
      have hres_fst :
          ((Memory.spec 0).clientResult u (greedyOuterStep (p, (j, outCnt)))).1 = j + 1 := by
        have h1 := hi'.1; have h2 := hi.1; dsimp only [p, base] at h1 h2 ⊢; omega
      dsimp only [p, base] at hres_fst
      have hhi1 := hi.1
      have hih := ih _ _ hi'
      rw [memoryCost_bind']
      refine le_trans (Nat.add_le_add hc hih) ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero]
      have hsum_eq :
          ∑ x : Fin rem,
            (inst.leafStart ⟨(σ
              ⟨((Memory.spec 0).clientResult u (greedyOuterStep (p, (j, outCnt)))).1 + x.1,
                by dsimp only [p, base]; omega⟩).1 + 1, by omega⟩ -
              inst.leafStart ⟨(σ
                ⟨((Memory.spec 0).clientResult u (greedyOuterStep (p, (j, outCnt)))).1 + x.1,
                by dsimp only [p, base]; omega⟩).1, by omega⟩) =
          ∑ x : Fin rem,
            (inst.leafStart ⟨(σ ⟨j + x.succ.1, by omega⟩).1 + 1, by omega⟩ -
              inst.leafStart ⟨(σ ⟨j + x.succ.1, by omega⟩).1, by omega⟩) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfin : (⟨((Memory.spec 0).clientResult u (greedyOuterStep (p, (j, outCnt)))).1 + x.1,
            by dsimp only [p, base]; omega⟩ : Fin inst.n) = ⟨j + x.succ.1, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_succ, p, base]; omega)
        congr 1 <;> congr 1 <;> apply Fin.ext <;> simp only [hfin]
      rw [hsum_eq]
      nlinarith
  have hsum_leaves :
      ∑ k : Fin inst.n,
        (inst.leafStart ⟨(σ ⟨0 + k.1, by omega⟩).1 + 1, by omega⟩ -
          inst.leafStart ⟨(σ ⟨0 + k.1, by omega⟩).1, by omega⟩) = inst.L := by
    have hbij : ∑ k : Fin inst.n,
        (inst.leafStart ⟨(σ ⟨0 + k.1, by omega⟩).1 + 1, by omega⟩ -
          inst.leafStart ⟨(σ ⟨0 + k.1, by omega⟩).1, by omega⟩) =
        ∑ v : Fin inst.n,
          (inst.leafStart ⟨v.1 + 1, by omega⟩ - inst.leafStart ⟨v.1, by omega⟩) :=
      Fintype.sum_equiv σ _ _ fun k ↦ by simp only [Nat.zero_add, Fin.eta]
    rw [hbij]
    have htele : ∀ (m : ℕ) (hm_le : m ≤ inst.n),
        ∑ k : Fin m, (inst.leafStart ⟨k.1 + 1, by omega⟩ - inst.leafStart ⟨k.1, by omega⟩) =
          inst.leafStart ⟨m, by omega⟩ - inst.leafStart ⟨0, by omega⟩ := by
      intro m hm_le
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h1 : inst.leafStart ⟨0, by omega⟩ ≤ inst.leafStart ⟨m, by omega⟩ :=
          inst.leafStart_mono (Fin.mk_le_mk.mpr (Nat.zero_le m))
        have h2 : inst.leafStart ⟨m, by omega⟩ ≤ inst.leafStart ⟨m + 1, by omega⟩ :=
          inst.leafStart_mono (Fin.mk_le_mk.mpr (Nat.le_succ m))
        omega
    have h0 := htele inst.n le_rfl
    have hfirst : inst.leafStart ⟨0, by omega⟩ = 0 := inst.leafStart_zero
    have hlast : inst.leafStart ⟨inst.n, by omega⟩ = inst.L := inst.leafStart_last
    omega
  obtain ⟨hfin_j, hfin_fr, hfin_L, _, _, _, _, _, _, _, _, _, pairs, hp_len, hp_nod, hp_fin,
    hp_mem⟩ := hfin
  have htake_all : (List.finRange inst.n).take
      ((Memory.spec 0).clientResult s (iterate greedyOuterStep p inst.n (0, 0))).1 =
      List.finRange inst.n := by
    have : ((Memory.spec 0).clientResult s (iterate greedyOuterStep p inst.n (0, 0))).1 = inst.n :=
      by omega
    rw [this, List.take_of_length_le (by simp)]
  rw [htake_all] at hp_fin
  unfold greedyPhaseProg; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  rw [← delayedGreedyPairsOn_eq_fold_fst] at hp_fin
  refine ⟨?_, hfin_fr, hfin_L, ⟨pairs, hp_len, hp_nod, hp_fin, hp_mem⟩, ?_, ?_, ?_⟩
  · rw [← hp_len, ← List.toFinset_card_of_nodup hp_nod, hp_fin]
  · intro w hfit
    exact iterationSafe_of_stepInv greedyOuterStep GreedyOuterSafe w p (GreedyInv inst σ h s)
      (fun r st u hi ↦ ⟨(greedyOuter_step inst hbu h2K hP_le hi).1 w hfit,
        (greedyOuter_step inst hbu h2K hP_le hi).2.2.1⟩) hinit
  · intro w hwf hfr
    refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
    exact validHistory_iterate_stepInv
      (Inv := fun r st u ↦ Memory.WellFormed w u ∧ rdvWorkspace inst.m inst.n inst.L ≤ u.frontier ∧
        GreedyInv inst σ h s r st u)
      greedyOuterStep p inst.n (0, 0) s ⟨hwf, hfr, hinit⟩
      fun r st u ⟨hwfu, hfru, hi⟩ ↦ by
        obtain ⟨_, hv, hi', _⟩ := greedyOuter_step inst hbu h2K hP_le hi
        have hvu := hv w hwfu hfru
        exact ⟨hvu, wellFormed_clientState hwfu hvu,
          MonotoneMemInv.pres (Inv
            := fun z ↦ rdvWorkspace inst.m inst.n inst.L ≤ z.frontier) hfru hvu,
          hi'⟩
  · have hc0 := hcost_iter inst.n (0, 0) s hinit
    rw [hsum_leaves] at hc0
    exact le_trans (memoryCost_bind_le hc0 fun _ u ↦ (memoryCost_pure _ u).le) (by omega)

theorem greedyPhaseProg_spec (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    {h : ℕ} {s : Memory.State} (hpre : GreedyPreState inst σ h s) :
    let base := scratchBase inst.m inst.n inst.L
    let p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
    let res := (Memory.spec 0).clientResult s (greedyPhaseProg p)
    let s' := (Memory.spec 0).clientState s (greedyPhaseProg p)
    let P := delayedGreedyPairsOn (inst.G.comap σ) (List.finRange inst.n)
    res = P.card ∧
    s'.frontier = s.frontier ∧
    InputLoaded inst s' ∧
    ∃ pairs : List (Fin inst.n × Fin inst.n),
      ∃ hlen : pairs.length = res, pairs.Nodup ∧ pairs.toFinset = P ∧
      ∀ (k : ℕ) (hk : k < res),
        s'.mem (outPairsAt base inst.m inst.n + 2 * k) =
          (σ (pairs[k]'(hlen.symm ▸ hk)).1).1 ∧
        s'.mem (outPairsAt base inst.m inst.n + (2 * k + 1)) =
          (σ (pairs[k]'(hlen.symm ▸ hk)).2).1 := by
  obtain ⟨h1, h2, h3, h4, _, _, _⟩ := greedyPhaseProg_run inst hpre
  exact ⟨h1, h2, h3, h4⟩

theorem greedyPhaseProg_realizes :
    Realizes .exact greedyPhaseProg (WordEncoding.encode (α := GreedyParam))
      (WordEncoding.encode (α := ℕ))
      (fun w p s ↦
        ∃ (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n) (h : ℕ),
          p = (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (2 ^ h, h)) ∧
          Fits w (outPairsAt (scratchBase inst.m inst.n inst.L) inst.m inst.n + inst.n) ∧
          GreedyPreState inst σ h s)
      (fun _ _ ↦ 0) := by
  unfold greedyPhaseProg
  realize [greedyOuterStep_realizes]
  obtain ⟨inst, σ, h, rfl, hfit, hpre⟩ := h
  exact (greedyPhaseProg_run inst hpre).2.2.2.2.1 w hfit

theorem validHistory_greedyPhaseProg {w : ℕ} (inst : BoundedLeafInstance)
    {σ : Fin inst.n ≃ Fin inst.n} {h : ℕ} {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ rdvWorkspace inst.m inst.n inst.L ≤ s.frontier)
    (hpre : GreedyPreState inst σ h s) :
    let base := scratchBase inst.m inst.n inst.L
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (greedyPhaseProg (((base, inst.m), inst.n), (2 ^ h, h)))) :=
  (greedyPhaseProg_run inst hpre).2.2.2.2.2.1 w hs.1 hs.2

theorem memoryCost_greedyPhaseProg_le (inst : BoundedLeafInstance)
    {σ : Fin inst.n ≃ Fin inst.n} {h : ℕ} {s : Memory.State}
    (hpre : GreedyPreState inst σ h s) :
    let base := scratchBase inst.m inst.n inst.L
    memoryCost (greedyPhaseProg (((base, inst.m), inst.n), (2 ^ h, h))) s ≤
      inst.L * (6 * h + 6) + inst.n * (12 * h + 17) :=
  (greedyPhaseProg_run inst hpre).2.2.2.2.2.2

end Papers.arxiv_2406_03632

end
