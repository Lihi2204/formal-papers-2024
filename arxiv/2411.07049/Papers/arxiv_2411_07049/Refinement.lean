module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.Invariants
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Refinement Proof: `EPP_hat` Satisfies `I_TCCv` (Lemma 2)

Formalization of Lemma 2 (`lem:epp-refinement`, Section 4.4) of Ghasemirad et al.,
"Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database Transactions"
(`arXiv:2411.07049`): the restricted Eiger-PORT+ protocol model `EPP_hat` refines the TCCv
abstract transaction model `I_TCCv` under `(refMapEPP, eventMapEPP)` strengthened by `EPPInv`.

## Main results

* `eppOrdered_refines_absTCCv`: Invariant-strengthened refinement
  `EPP_hat ≼_{r_EPP, π_EPP} I_TCCv`.
* `epp_refinement` (Lemma 2, `lem:epp-refinement`):
  `refMapEPP initVal '' (eppOrdered initVal).reach ⊆ (absTCCv initVal).reach`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC} {initVal : Key → Val}

private theorem kvsOf_eq_of_extract_eq {s s' : GlobalConf Key Val ClientID}
    (hord : s'.ctsOrder = s.ctsOrder)
    (hext : ∀ k, ∀ t ∈ s.ctsOrder k, extractVersion initVal s' k t = extractVersion initVal s k t) :
    kvsOf initVal s' = kvsOf initVal s := by
  funext k
  apply List.ext_getElem
  · simp [length_kvsOf, hord]
  · intro i hi₁ hi₂
    have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi₂
    rw [getElem_kvsOf, getElem_kvsOf]
    have hget : (s'.ctsOrder k)[i]'(by simpa [hord] using hi_ord) = (s.ctsOrder k)[i] := by
      simp [hord]
    rw [hget]
    exact hext k _ (List.getElem_mem hi_ord)

private theorem kvsOf_eq_of_svrs_eq {s s' : GlobalConf Key Val ClientID}
    (hsvrs : s'.svrs = s.svrs) (hrts : s'.rtxnRts = s.rtxnRts)
    (hord : s'.ctsOrder = s.ctsOrder) :
    kvsOf initVal s' = kvsOf initVal s := by
  apply kvsOf_eq_of_extract_eq hord
  intro k' t _
  cases hst : (s.svrs k').svrState t with
  | noVer => rw [extractVersion_of_noVer (hsvrs ▸ hst), extractVersion_of_noVer hst]
  | reg => rw [extractVersion_of_reg (hsvrs ▸ hst), extractVersion_of_reg hst]
  | prep _ _ _ => rw [extractVersion_of_prep (hsvrs ▸ hst), extractVersion_of_prep hst]
  | commit _ _ _ _ _ =>
    rw [extractVersion_of_commit (hsvrs ▸ hst), extractVersion_of_commit hst, hrts]

private theorem viewsOf_eq_of_eq {s s' : GlobalConf Key Val ClientID}
    (hord : s'.ctsOrder = s.ctsOrder) (hwcts : s'.wtxnCts = s.wtxnCts)
    (hgst : ∀ cl, (s'.cls cl).gst = (s.cls cl).gst) :
    viewsOf s' = viewsOf s := by
  funext cl k
  ext i
  simp [mem_viewsOf_iff, mem_getView_iff, hord, hwcts, hgst]

section StepRefinement

variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

private theorem refMap_step_clReadInvoke {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {keys : Finset Key} {u : View Key}
    (h : EPPInv initVal s) (htr : eppTr s (.clReadInvoke cl keys u) s') :
    absTCCvTr (refMapEPP initVal s) (.xview cl u) (refMapEPP initVal s') := by
  have h' : EPPInv initVal s' :=
    eppInv_step initVal s _ s' ((epp_tr initVal s s' _).mpr htr) h
  obtain ⟨_, _, hcls, hsvrs, hrts, hwcts, hord, hu⟩ := (eppTr_clReadInvoke_iff).mp htr
  rw [absTCCvTr_xview_iff]
  simp only [refMapEPP_kvs, refMapEPP_views]
  have hkvs : kvsOf initVal s' = kvsOf initVal s := kvsOf_eq_of_svrs_eq hsvrs hrts hord
  have hgst_le : (s.cls cl).gst ≤ (s'.cls cl).gst := by
    rw [hcls, Function.update_self]
    exact Finset.le_inf' Finset.univ_nonempty _ fun k _ => (h.ts_chain cl k).1
  refine ⟨?_, ?_, hkvs, ?_⟩
  · rw [viewLe_iff]
    intro k i hi
    rw [hu]
    obtain ⟨hidx, hgv⟩ := mem_viewsOf_iff.mp hi
    obtain ⟨hmem, hvis⟩ := mem_getView_iff.mp hgv
    refine mem_viewsOf_iff.mpr
      ⟨hord ▸ hidx, mem_getView_iff.mpr ⟨List.getElem_mem (hord ▸ hidx), ?_⟩⟩
    have hget : (s'.ctsOrder k)[i]'(hord ▸ hidx) = (s.ctsOrder k)[i] := by simp [hord]
    rw [hget]
    rcases hvis with ⟨c, hc, hle⟩ | hwr
    · exact Or.inl ⟨c, hwcts ▸ hc, le_trans hle hgst_le⟩
    · exact Or.inr hwr
  · rw [hu, ← hkvs]
    exact h'.views_wf cl
  · rw [isViewUpdate_iff]
    refine ⟨hu.symm, fun cl' hne => ?_⟩
    funext k
    ext i
    simp [mem_viewsOf_iff, mem_getView_iff, hord, hwcts, hcls, Function.update_of_ne hne]

private theorem refMap_step_registerRead {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {tw : TxID ClientID}
    (h : EPPInv initVal s) (htr : eppTr s (.registerRead cl sn k tw) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨clk, keys, kvMap, cts, lc, cc, v, rm, hcl, _, rfl, _, htw_comm, _, _,
    hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_registerRead_iff).mp htr
  let tr : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  have htr_rts : s.rtxnRts tr = none := by
    cases hr : s.rtxnRts tr with
    | none => rfl
    | some r => exact absurd (h.rtxnRts_inv _ cl r hr).1 (Nat.lt_irrefl _)
  have htr_not_mem : tr ∉ s.ctsOrder k := fun hmem => by
    have hsome := (h.ctsOrder_mem k tr hmem).1
    have hnone := (h.cl_rtxn_inv cl clk keys kvMap hcl).2.1
    rw [show tr = TxID.tn (s.cls cl).clSn cl from rfl, hnone] at hsome
    simp at hsome
  ext : 1
  · simp only [refMapEPP_kvs]
    apply kvsOf_eq_of_extract_eq hord
    intro k' t ht
    rcases Classical.em (k' = k) with rfl | hk'
    · have hne_tr : t ≠ tr := fun heq => htr_not_mem (heq ▸ ht)
      by_cases htw_eq : t = tw
      · subst htw_eq
        have hst' : (s'.svrs k').svrState t =
            .commit cts lc cc v (Function.update rm tr (some ((s.svrs k').lst,
              max (s.svrs k').svrClock clk + 1))) := by
          rw [hsvrs.at_key]
          dsimp only
          rw [Function.update_of_ne hne_tr, Function.update_self]
        rw [extractVersion_of_commit hst', extractVersion_of_commit htw_comm, hrts]
        refine AbsVersion.ext rfl rfl ?_
        ext t'
        simp only [Set.mem_ofPred_eq]
        by_cases ht' : t' = tr
        · subst ht'; simp [htr_rts]
        · simp [Function.update_of_ne ht']
      · have hst_eq : (s'.svrs k').svrState t = (s.svrs k').svrState t := by
          rw [hsvrs.at_key]
          dsimp only
          rw [Function.update_of_ne hne_tr, Function.update_of_ne htw_eq]
        cases hst : (s.svrs k').svrState t with
        | noVer => rw [extractVersion_of_noVer (hst_eq.trans hst), extractVersion_of_noVer hst]
        | reg => rw [extractVersion_of_reg (hst_eq.trans hst), extractVersion_of_reg hst]
        | prep _ _ _ => rw [extractVersion_of_prep (hst_eq.trans hst), extractVersion_of_prep hst]
        | commit _ _ _ _ _ =>
          rw [extractVersion_of_commit (hst_eq.trans hst), extractVersion_of_commit hst, hrts]
    · have hst_eq : (s'.svrs k').svrState t = (s.svrs k').svrState t := by
        rw [hsvrs.of_ne k' hk']
      cases hst : (s.svrs k').svrState t with
      | noVer => rw [extractVersion_of_noVer (hst_eq.trans hst), extractVersion_of_noVer hst]
      | reg => rw [extractVersion_of_reg (hst_eq.trans hst), extractVersion_of_reg hst]
      | prep _ _ _ => rw [extractVersion_of_prep (hst_eq.trans hst), extractVersion_of_prep hst]
      | commit _ _ _ _ _ =>
        rw [extractVersion_of_commit (hst_eq.trans hst), extractVersion_of_commit hst, hrts]
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts (fun cl' => by rw [hcls])

private theorem refMap_step_clRead {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {tw : TxID ClientID} {v : Val} {ls cs : ℕ}
    (htr : eppTr s (.clRead cl sn k tw v ls cs) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_clRead_iff).mp htr
  ext : 1
  · simp only [refMapEPP_kvs]
    exact kvsOf_eq_of_svrs_eq hsvrs hrts hord
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts fun cl' => by
      rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]

private theorem refMap_step_clReadDone {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {u : View Key} {kvMap : Key → Option Val}
    (h : EPPInv initVal s) (htr : eppTr s (.clReadDone cl sn u kvMap) s') :
    absTCCvTr (refMapEPP initVal s) (.commit cl sn u (readFingerprint kvMap))
      (refMapEPP initVal s') := by
  have h' : EPPInv initVal s' :=
    eppInv_step initVal s _ s' ((epp_tr initVal s s' _).mpr htr) h
  obtain ⟨clk, keys, hcl, hdom, rfl, hu, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_clReadDone_iff).mp htr
  let tr : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  have hviews_eq : viewsOf s' = viewsOf s :=
    viewsOf_eq_of_eq hord hwcts fun cl' => by rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have htr_rts_none : s.rtxnRts tr = none := by
    cases hr : s.rtxnRts tr with
    | none => rfl
    | some r => exact absurd (h.rtxnRts_inv _ cl r hr).1 (Nat.lt_irrefl _)
  have hread_latest : ∀ k v, kvMap k = some v →
      ∃ tw cts lc cc rm ls cs i,
        ∃ hi : i < (s.ctsOrder k).length,
          (s.ctsOrder k)[i] = tw ∧
          (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
          rm tr = some (ls, cs) ∧
          IsLatestInView (kvsOf initVal s) (viewsOf s cl) k i := by
    intro k v hkv
    obtain ⟨_, _, tw, cts, lc, cc, rm, ls, cs, htw_comm, hrm⟩ :=
      (h.cl_rtxn_inv cl clk keys kvMap hcl).2.2 k v hkv
    obtain ⟨hwc, htw_mem, _, _, _⟩ := h.svr_commit_inv k tw cts lc cc v rm htw_comm
    obtain ⟨sn_r, cl_r, htr_eq, _, _, _, _, _, _, hnonown, hact⟩ :=
      h.readermap_inv k tw cts lc cc v rm tr ls cs htw_comm hrm
    obtain ⟨rfl, rfl⟩ := TxID.tn.inj htr_eq
    have htw_gv : tw ∈ getView s cl k := by
      refine mem_getView_iff.mpr ⟨htw_mem, ?_⟩
      cases tw with
      | t0 => exact Or.inl ⟨0, h.hist_t0.1, Nat.zero_le _⟩
      | tn sn' cl' =>
        by_cases hEq : cl' = cl
        · subst hEq; exact Or.inr (by simp)
        · exact Or.inl ⟨cts, hwc, (hnonown sn' cl' rfl hEq).1 rfl⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp htw_mem
    refine ⟨tw, cts, lc, cc, rm, ls, cs, i, hi, hi_eq, htw_comm, hrm, ?_⟩
    rw [isLatestInView_iff]
    refine ⟨mem_viewsOf_iff.mpr ⟨hi, hi_eq ▸ htw_gv⟩, by simpa [length_kvsOf] using hi, ?_⟩
    intro j hj
    obtain ⟨hj_len, hj_gv⟩ := mem_viewsOf_iff.mp hj
    have hle_ut : uniqueTSOf s.wtxnCts (s.ctsOrder k)[j] ≤ uniqueTSOf s.wtxnCts (s.ctsOrder k)[i] :=
      hi_eq ▸ (hact rfl).2.2 _ hj_gv
    exact (h.ctsOrder_ut_le_iff k hj_len hi).mp hle_ut
  rw [absTCCvTr_commit_iff]
  simp only [refMapEPP_kvs, refMapEPP_views]
  refine ⟨viewsOf s' cl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; exact viewLe_refl _
  · rw [hu]; exact h.views_closed cl _
  · rw [hu, hviews_eq]; exact viewLe_refl _
  · exact h'.views_ryw cl _
  · rw [lww_iff]
    intro k v hfp
    simp only [readFingerprint_read] at hfp
    obtain ⟨tw, cts, lc, cc, rm, ls, cs, i, hi, hi_eq, htw_comm, _, hlat⟩ := hread_latest k v hfp
    refine ⟨i, by simpa [length_kvsOf] using hi, hu ▸ hlat, ?_⟩
    rw [getElem_kvsOf, hi_eq, extractVersion_of_commit htw_comm]
  · rw [hu]; exact h.views_wf cl
  · exact h'.views_wf cl
  · rw [mem_nextTxids_iff]
    refine ⟨(s.cls cl).clSn, rfl, fun k ver hver => ?_⟩
    obtain ⟨t, ht_mem, rfl⟩ := mem_kvsOf_iff.mp hver
    refine ⟨fun sn' hwr => ?_, fun sn' hrd => ?_⟩
    · simp only [extractVersion_writer] at hwr
      subst hwr
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h.ctsOrder_mem k _ ht_mem).1
      have hle := (h.wtxnCts_inv sn' cl c hc).2.1
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hnone := (h.cl_rtxn_inv cl clk keys kvMap hcl).2.1
        rw [hnone] at hc; cases hc
      · exact hlt
    · cases hst : (s.svrs k).svrState t with
      | noVer => rw [extractVersion_of_noVer hst] at hrd; exact hrd.elim
      | reg => rw [extractVersion_of_reg hst] at hrd; exact hrd.elim
      | prep _ _ _ => rw [extractVersion_of_prep hst] at hrd; exact hrd.elim
      | commit _ _ _ _ rm =>
        rw [extractVersion_of_commit hst] at hrd
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrd.2
        exact (h.rtxnRts_inv sn' cl r hr).1
  · rw [isUpdateKV_readFingerprint_iff]
    intro k
    cases hkv : kvMap k with
    | none =>
      have hk_not_in : k ∉ keys := fun hk => by
        have hsome := (hdom k).mp hk
        simp [hkv] at hsome
      apply List.ext_getElem
      · simp [length_kvsOf, hord]
      · intro i hi₁ hi₂
        have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi₂
        rw [getElem_kvsOf, getElem_kvsOf]
        have hget : (s'.ctsOrder k)[i]'(by simpa [hord] using hi_ord) = (s.ctsOrder k)[i] := by
          simp [hord]
        rw [hget]
        set t := (s.ctsOrder k)[i]
        cases hst : (s.svrs k).svrState t with
        | noVer => rw [extractVersion_of_noVer (hsvrs ▸ hst), extractVersion_of_noVer hst]
        | reg => rw [extractVersion_of_reg (hsvrs ▸ hst), extractVersion_of_reg hst]
        | prep _ _ _ => rw [extractVersion_of_prep (hsvrs ▸ hst), extractVersion_of_prep hst]
        | commit c l cc v' rm =>
          rw [extractVersion_of_commit (hsvrs ▸ hst), extractVersion_of_commit hst]
          refine AbsVersion.ext rfl rfl ?_
          ext t'
          simp only [Set.mem_ofPred_eq]
          by_cases ht' : t' = tr
          · subst ht'
            have hrm_none : rm tr = none := by
              cases hrm : rm tr with
              | none => rfl
              | some p =>
                obtain ⟨sn_r, cl_r, htr_eq, hreg, _⟩ :=
                  h.readermap_inv k t c l cc v' rm tr p.1 p.2 hst hrm
                obtain ⟨rfl, rfl⟩ := TxID.tn.inj htr_eq
                obtain ⟨_, _, _, hst_cl, hk_in⟩ := (h.svr_reg_inv k _ cl hreg).2.1 rfl
                rw [hcl] at hst_cl
                obtain ⟨rfl, rfl, rfl⟩ := TxnState.rtxnInProg.inj hst_cl
                exact absurd hk_in hk_not_in
            simp [hrm_none]
          · have hne_tr : t' ≠ TxID.tn (s.cls cl).clSn cl := ht'
            rw [hrts, Function.update_of_ne hne_tr]
    | some v =>
      obtain ⟨tw, cts, lc, cc, rm_tw, ls, cs, i_tw, hi_tw, hi_tw_eq, htw_comm, hrm_tw, hlat_tw⟩ :=
        hread_latest k v hkv
      obtain ⟨_, _, _, _, _, _, _, huniq_tw, _, _, _⟩ :=
        h.readermap_inv k tw cts lc cc v rm_tw tr ls cs htw_comm hrm_tw
      refine ⟨by simp [length_kvsOf, hord], fun i hi hi' => ?_⟩
      have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi
      rw [getElem_kvsOf, getElem_kvsOf]
      have hget : (s'.ctsOrder k)[i]'(by simpa [hord] using hi_ord) = (s.ctsOrder k)[i] := by
        simp [hord]
      rw [hget]
      set t := (s.ctsOrder k)[i]
      have hval_wr : (extractVersion initVal s' k t).val = (extractVersion initVal s k t).val ∧
          (extractVersion initVal s' k t).writer = (extractVersion initVal s k t).writer := by
        cases hst : (s.svrs k).svrState t with
        | noVer =>
          rw [extractVersion_of_noVer (hsvrs ▸ hst), extractVersion_of_noVer hst]
          exact ⟨rfl, rfl⟩
        | reg =>
          rw [extractVersion_of_reg (hsvrs ▸ hst), extractVersion_of_reg hst]
          exact ⟨rfl, rfl⟩
        | prep _ _ _ =>
          rw [extractVersion_of_prep (hsvrs ▸ hst), extractVersion_of_prep hst]
          exact ⟨rfl, rfl⟩
        | commit _ _ _ _ _ =>
          rw [extractVersion_of_commit (hsvrs ▸ hst), extractVersion_of_commit hst]
          exact ⟨rfl, rfl⟩
      refine ⟨hval_wr.1, hval_wr.2, fun t' => ?_⟩
      cases hst : (s.svrs k).svrState t with
      | noVer =>
        exfalso
        have hpc := (h.ctsOrder_mem k t (List.getElem_mem hi_ord)).2
        rcases hpc with hp | hc
        · obtain ⟨_, _, _, hp'⟩ := verState_isPrepared_iff.mp hp; rw [hst] at hp'; cases hp'
        · obtain ⟨_, _, _, _, _, hc'⟩ := verState_isCommitted_iff.mp hc; rw [hst] at hc'; cases hc'
      | reg =>
        exfalso
        have hpc := (h.ctsOrder_mem k t (List.getElem_mem hi_ord)).2
        rcases hpc with hp | hc
        · obtain ⟨_, _, _, hp'⟩ := verState_isPrepared_iff.mp hp; rw [hst] at hp'; cases hp'
        · obtain ⟨_, _, _, _, _, hc'⟩ := verState_isCommitted_iff.mp hc; rw [hst] at hc'; cases hc'
      | prep p q v' =>
        rw [extractVersion_of_prep (hsvrs ▸ hst), extractVersion_of_prep hst]
        simp only [Set.mem_empty_iff_false, false_or, false_iff, not_and]
        intro _ hlat_i
        have hi_eq : i = i_tw := isLatestInView_unique (hu ▸ hlat_i) hlat_tw
        have ht_eq : t = tw := by simp only [t, hi_eq, hi_tw_eq]
        rw [ht_eq, htw_comm] at hst; cases hst
      | commit c l cc' v' rm =>
        rw [extractVersion_of_commit (hsvrs ▸ hst), extractVersion_of_commit hst]
        simp only [Set.mem_ofPred_eq]
        by_cases ht' : t' = tr
        · subst ht'
          rw [hrts, htr_rts_none, hu]
          change ((rm tr).isSome = true ∧
              (Function.update s.rtxnRts tr (some (s.cls cl).gst) tr).isSome = true) ↔
            ((rm tr).isSome = true ∧ (none : Option ℕ).isSome = true) ∨
              tr = tr ∧ IsLatestInView (kvsOf initVal s) (viewsOf s cl) k i
          simp only [Function.update_self, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, and_true, and_false, false_or, true_and]
          constructor
          · intro hrm_some
            have ht_eq : t = tw := huniq_tw t c l cc' v' rm hst hrm_some
            have hi_eq : i = i_tw :=
              (List.Nodup.getElem_inj_iff (h.ctsOrder_nodup k)).mp (ht_eq.trans hi_tw_eq.symm)
            exact hi_eq ▸ hlat_tw
          · intro hlat_i
            have hi_eq : i = i_tw := isLatestInView_unique hlat_i hlat_tw
            have ht_eq : t = tw := by simp only [t, hi_eq, hi_tw_eq]
            rw [ht_eq, htw_comm] at hst
            obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hst
            simp [hrm_tw]
        · rw [hrts]
          have hne_tr : t' ≠ TxID.tn (s.cls cl).clSn cl := ht'
          simp [hne_tr]
  · rw [isViewUpdate_iff]
    exact ⟨rfl, fun cl' _ => by rw [hviews_eq]⟩

private theorem refMap_step_clWriteInvoke {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {kvMap : Key → Option Val}
    (htr : eppTr s (.clWriteInvoke cl kvMap) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨_, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clWriteInvoke_iff).mp htr
  ext : 1
  · simp only [refMapEPP_kvs]
    exact kvsOf_eq_of_svrs_eq hsvrs hrts hord
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts fun cl' => by
      rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]

private theorem refMap_step_prepareWrite {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {v : Val}
    (h : EPPInv initVal s) (htr : eppTr s (.prepareWrite cl sn k v) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨kvMap, hcl, _, rfl, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_prepareWrite_iff).mp htr
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  have htw_not_mem : tw ∉ s.ctsOrder k := fun hmem => by
    have hsome := (h.ctsOrder_mem k tw hmem).1
    have hnone := (h.cl_wprep_inv cl kvMap hcl).2.1
    rw [show tw = TxID.tn (s.cls cl).clSn cl from rfl, hnone] at hsome
    simp at hsome
  ext : 1
  · simp only [refMapEPP_kvs]
    apply kvsOf_eq_of_extract_eq hord
    intro k' t ht
    have hst_eq : (s'.svrs k').svrState t = (s.svrs k').svrState t := by
      rcases Classical.em (k' = k) with rfl | hk'
      · have hne : t ≠ tw := fun heq => htw_not_mem (heq ▸ ht)
        rw [hsvrs.at_key]; exact Function.update_of_ne hne _ _
      · rw [hsvrs.of_ne k' hk']
    cases hst : (s.svrs k').svrState t with
    | noVer => rw [extractVersion_of_noVer (hst_eq.trans hst), extractVersion_of_noVer hst]
    | reg => rw [extractVersion_of_reg (hst_eq.trans hst), extractVersion_of_reg hst]
    | prep _ _ _ => rw [extractVersion_of_prep (hst_eq.trans hst), extractVersion_of_prep hst]
    | commit _ _ _ _ _ =>
      rw [extractVersion_of_commit (hst_eq.trans hst), extractVersion_of_commit hst, hrts]
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts (fun _ => by rw [hcls])

private theorem refMap_step_clWriteCommit_ordered {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {kvMap : Key → Option Val} {cts sn : ℕ} {u : View Key} {clk : ℕ}
    (h : EPPInv initVal s)
    (htr : eppTr s (.clWriteCommit cl kvMap cts sn u clk) s')
    (hord_comm : IsOrderedCommit s cl sn cts) :
    absTCCvTr (refMapEPP initVal s) (.commit cl sn u (writeFingerprint kvMap))
      (refMapEPP initVal s') := by
  have h' : EPPInv initVal s' :=
    eppInv_step initVal s _ s' ((epp_tr initVal s s' _).mpr htr) h
  obtain ⟨hcl, _, hall_prep, _, hle_cts, rfl, hu, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  have hnone_tw : s.wtxnCts tw = none := (h.cl_wprep_inv cl kvMap hcl).2.1
  have htw_not_mem : ∀ k, tw ∉ s.ctsOrder k := fun k hmem => by
    have hsome := (h.ctsOrder_mem k tw hmem).1
    rw [show tw = TxID.tn (s.cls cl).clSn cl from rfl, hnone_tw] at hsome
    simp at hsome
  have hord_app : ∀ k, s'.ctsOrder k =
      if (kvMap k).isSome then s.ctsOrder k ++ [tw] else s.ctsOrder k := fun k => by
    rw [hord]
    exact extendCtsOrder_eq_append_of_ordered hord_comm htw_not_mem k
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hext_eq : ∀ k t, extractVersion initVal s' k t = extractVersion initVal s k t := by
    intro k t
    cases hst : (s.svrs k).svrState t with
    | noVer => rw [extractVersion_of_noVer (hsvrs ▸ hst), extractVersion_of_noVer hst]
    | reg => rw [extractVersion_of_reg (hsvrs ▸ hst), extractVersion_of_reg hst]
    | prep _ _ _ => rw [extractVersion_of_prep (hsvrs ▸ hst), extractVersion_of_prep hst]
    | commit _ _ _ _ _ =>
      rw [extractVersion_of_commit (hsvrs ▸ hst), extractVersion_of_commit hst, hrts]
  rw [absTCCvTr_commit_iff]
  simp only [refMapEPP_kvs, refMapEPP_views]
  refine ⟨viewsOf s' cl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; exact viewLe_refl _
  · rw [hu]; exact h.views_closed cl _
  · rw [viewLe_iff]
    intro k i hi
    rw [hu] at hi
    obtain ⟨hidx, hgv⟩ := mem_viewsOf_iff.mp hi
    obtain ⟨hmem, hvis⟩ := mem_getView_iff.mp hgv
    have hne : (s.ctsOrder k)[i] ≠ tw := fun heq => htw_not_mem k (heq ▸ hmem)
    have hidx' : i < (s'.ctsOrder k).length := by
      rw [hord_app k]; split_ifs
      · simp; omega
      · exact hidx
    have hget' : (s'.ctsOrder k)[i]'hidx' = (s.ctsOrder k)[i] := by
      simp only [hord_app k]
      split_ifs
      · exact List.getElem_append_left hidx
      · rfl
    refine mem_viewsOf_iff.mpr ⟨hidx', mem_getView_iff.mpr ⟨List.getElem_mem hidx', ?_⟩⟩
    rw [hget', hgst_eq, hwcts]
    rcases hvis with ⟨c, hc, hle⟩ | hwr
    · exact Or.inl ⟨c, by rw [Function.update_of_ne hne]; exact hc, hle⟩
    · exact Or.inr hwr
  · exact h'.views_ryw cl _
  · exact lww_writeFingerprint _ _ _
  · rw [hu]; exact h.views_wf cl
  · exact h'.views_wf cl
  · rw [mem_nextTxids_iff]
    refine ⟨(s.cls cl).clSn, rfl, fun k ver hver => ?_⟩
    obtain ⟨t, ht_mem, rfl⟩ := mem_kvsOf_iff.mp hver
    refine ⟨fun sn' hwr => ?_, fun sn' hrd => ?_⟩
    · simp only [extractVersion_writer] at hwr
      subst hwr
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h.ctsOrder_mem k _ ht_mem).1
      have hle := (h.wtxnCts_inv sn' cl c hc).2.1
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [show TxID.tn (s.cls cl).clSn cl = tw from rfl, hnone_tw] at hc; cases hc
      · exact hlt
    · cases hst : (s.svrs k).svrState t with
      | noVer => rw [extractVersion_of_noVer hst] at hrd; exact hrd.elim
      | reg => rw [extractVersion_of_reg hst] at hrd; exact hrd.elim
      | prep _ _ _ => rw [extractVersion_of_prep hst] at hrd; exact hrd.elim
      | commit _ _ _ _ rm =>
        rw [extractVersion_of_commit hst] at hrd
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrd.2
        exact (h.rtxnRts_inv sn' cl r hr).1
  · rw [isUpdateKV_writeFingerprint_iff]
    intro k
    cases hkv : kvMap k with
    | none =>
      have hk_ord : s'.ctsOrder k = s.ctsOrder k := by simp [hord_app k, hkv]
      apply List.ext_getElem
      · simp [length_kvsOf, hk_ord]
      · intro i hi₁ hi₂
        have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi₂
        rw [getElem_kvsOf, getElem_kvsOf]
        have hget : (s'.ctsOrder k)[i]'(by simpa [hk_ord] using hi_ord) = (s.ctsOrder k)[i] := by
          simp [hk_ord]
        rw [hget]
        exact hext_eq k _
    | some v =>
      have hk_some : (kvMap k).isSome := by rw [hkv]; rfl
      have hk_ord : s'.ctsOrder k = s.ctsOrder k ++ [tw] := by simp [hord_app k, hk_some]
      obtain ⟨pend, prep, v', hst⟩ := verState_isPrepared_iff.mp (hall_prep k hk_some)
      obtain ⟨sn', cl', htw_eq, _, _, _, _, hcases⟩ := h.svr_prep_inv k tw pend prep v' hst
      obtain ⟨rfl, rfl⟩ := TxID.tn.inj htw_eq
      have hv_eq : v' = v := by
        rcases hcases with ⟨kv', hst_cl, hkv', _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩
        · rw [hcl] at hst_cl; cases hst_cl; rw [hkv] at hkv'; cases hkv'; rfl
        · rw [hcl] at hst_cl; cases hst_cl
      subst hv_eq
      apply List.ext_getElem
      · simp [length_kvsOf, hk_ord]
      · intro i hi₁ hi₂
        have hi₁' : i < (s.ctsOrder k).length + 1 := by simpa [length_kvsOf, hk_ord] using hi₁
        rw [getElem_kvsOf]
        by_cases hlt : i < (s.ctsOrder k).length
        · have hget : (s'.ctsOrder k)[i]'(by simpa [length_kvsOf] using hi₁) =
              (s.ctsOrder k)[i] := by
            simp only [hk_ord]; exact List.getElem_append_left hlt
          rw [hget, hext_eq k _, List.getElem_append_left (by simpa [length_kvsOf] using hlt),
            getElem_kvsOf]
        · have hi_eq : i = (s.ctsOrder k).length := by omega
          have hget : (s'.ctsOrder k)[i]'(by simpa [length_kvsOf] using hi₁) = tw := by
            simp [hk_ord, hi_eq]
          rw [hget, hext_eq k _, extractVersion_of_prep hst,
            List.getElem_append_right (by simpa [length_kvsOf] using hi_eq.ge)]
          simp [length_kvsOf, hi_eq]
  · rw [isViewUpdate_iff]
    refine ⟨rfl, fun cl' hne => ?_⟩
    funext k
    ext i
    simp only [mem_viewsOf_iff, mem_getView_iff, hgst_eq, hwcts]
    constructor
    · rintro ⟨hi', _, hvis⟩
      have hi_lt : i < (s.ctsOrder k).length := by
        by_contra hge
        have hk_some : (kvMap k).isSome := by
          by_contra hnot
          have hk_ord : s'.ctsOrder k = s.ctsOrder k := by simp [hord_app k, hnot]
          exact hge (hk_ord ▸ hi')
        have hk_ord : s'.ctsOrder k = s.ctsOrder k ++ [tw] := by simp [hord_app k, hk_some]
        have hi_eq : i = (s.ctsOrder k).length := by
          have : i < (s.ctsOrder k).length + 1 := by simpa [hk_ord] using hi'
          omega
        have hget : (s'.ctsOrder k)[i]'hi' = tw := by simp [hk_ord, hi_eq]
        rw [hget] at hvis
        obtain ⟨pend, prep, v', hst⟩ := verState_isPrepared_iff.mp (hall_prep k hk_some)
        have hprep_le : prep ≤ cts := hle_cts k prep hk_some (by simp [hst])
        have hgst_lt : (s.cls cl').gst < cts := h.gst_lt_cts_of_prep hst hprep_le
        rcases hvis with ⟨c, hc, hle⟩ | hwr
        · rw [Function.update_self] at hc; cases hc; omega
        · simp [tw, isWriter_tn] at hwr; exact hne hwr.symm
      have hget : (s'.ctsOrder k)[i]'hi' = (s.ctsOrder k)[i] := by
        simp only [hord_app k]
        split_ifs
        · exact List.getElem_append_left hi_lt
        · rfl
      have hne_tw : (s.ctsOrder k)[i] ≠ TxID.tn (s.cls cl).clSn cl := fun heq =>
        htw_not_mem k (by
          rw [show tw = TxID.tn (s.cls cl).clSn cl from rfl, ← heq]
          exact List.getElem_mem hi_lt)
      refine ⟨hi_lt, List.getElem_mem hi_lt, ?_⟩
      rw [hget] at hvis
      simpa [hne_tw] using hvis
    · rintro ⟨hi, hmem, hvis⟩
      have hne_tw : (s.ctsOrder k)[i] ≠ TxID.tn (s.cls cl).clSn cl := fun heq =>
        htw_not_mem k (by
          rw [show tw = TxID.tn (s.cls cl).clSn cl from rfl, ← heq]
          exact hmem)
      have hi' : i < (s'.ctsOrder k).length := by
        rw [hord_app k]; split_ifs
        · simp; omega
        · exact hi
      have hget : (s'.ctsOrder k)[i]'hi' = (s.ctsOrder k)[i] := by
        simp only [hord_app k]
        split_ifs
        · exact List.getElem_append_left hi
        · rfl
      refine ⟨hi', List.getElem_mem hi', ?_⟩
      rw [hget]
      simpa [hne_tw] using hvis

private theorem refMap_step_commitWrite {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key}
    (htr : eppTr s (.commitWrite cl sn k) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨cts, kvMap, pendTs, prepTs, v, lst', _, _, rfl, hprep, _,
    hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_commitWrite_iff).mp htr
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  ext : 1
  · simp only [refMapEPP_kvs]
    apply kvsOf_eq_of_extract_eq hord
    intro k' t _
    rcases Classical.em (k' = k) with rfl | hk'
    · by_cases htw_eq : t = tw
      · rw [htw_eq]
        have hst' : (s'.svrs k').svrState tw =
            .commit cts lst' (max (s.svrs k').svrClock (s.cls cl).clClock + 1)
              v (fun _ => none) := by
          rw [hsvrs.at_key]; exact Function.update_self _ _ _
        rw [extractVersion_of_commit hst', extractVersion_of_prep hprep]
        refine AbsVersion.ext rfl rfl ?_
        ext t'; simp
      · have hst_eq : (s'.svrs k').svrState t = (s.svrs k').svrState t := by
          rw [hsvrs.at_key]; exact Function.update_of_ne htw_eq _ _
        cases hst : (s.svrs k').svrState t with
        | noVer => rw [extractVersion_of_noVer (hst_eq.trans hst), extractVersion_of_noVer hst]
        | reg => rw [extractVersion_of_reg (hst_eq.trans hst), extractVersion_of_reg hst]
        | prep _ _ _ => rw [extractVersion_of_prep (hst_eq.trans hst), extractVersion_of_prep hst]
        | commit _ _ _ _ _ =>
          rw [extractVersion_of_commit (hst_eq.trans hst), extractVersion_of_commit hst, hrts]
    · have hst_eq : (s'.svrs k').svrState t = (s.svrs k').svrState t := by
        rw [hsvrs.of_ne k' hk']
      cases hst : (s.svrs k').svrState t with
      | noVer => rw [extractVersion_of_noVer (hst_eq.trans hst), extractVersion_of_noVer hst]
      | reg => rw [extractVersion_of_reg (hst_eq.trans hst), extractVersion_of_reg hst]
      | prep _ _ _ => rw [extractVersion_of_prep (hst_eq.trans hst), extractVersion_of_prep hst]
      | commit _ _ _ _ _ =>
        rw [extractVersion_of_commit (hst_eq.trans hst), extractVersion_of_commit hst, hrts]
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts (fun _ => by rw [hcls])

private theorem refMap_step_clWriteDone {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ}
    (htr : eppTr s (.clWriteDone cl sn) s') :
    refMapEPP initVal s' = refMapEPP initVal s := by
  obtain ⟨_, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clWriteDone_iff).mp htr
  ext : 1
  · simp only [refMapEPP_kvs]
    exact kvsOf_eq_of_svrs_eq hsvrs hrts hord
  · simp only [refMapEPP_views]
    exact viewsOf_eq_of_eq hord hwcts fun cl' => by
      rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]

/-- The restricted Eiger-PORT+ protocol `EPP_hat` refines the TCCv abstract transaction model
`I_TCCv` under `(refMapEPP, eventMapEPP)` strengthened by `EPPInv` (Section 4.4). -/
theorem eppOrdered_refines_absTCCv (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).RefinesWithInv
      (EPPInv initVal) (refMapEPP initVal) eventMapEPP (absTCCv initVal) where
  inv_init := fun s hs => by
    simp only [eppOrdered_init, Set.mem_singleton_iff] at hs
    exact hs ▸ eppInv_init initVal
  inv_step := eppInv_step_ordered initVal
  init_map := fun s hs => by
    simp only [eppOrdered_init, Set.mem_singleton_iff] at hs
    simp only [absTCCv_init, Set.mem_singleton_iff]
    rw [hs]
    exact refMapEPP_init initVal
  step_map := fun s e s' hinv htr => by
    obtain ⟨htr_epp, hord_guard⟩ := (eppOrderedTr_iff).mp ((eppOrdered_tr initVal s s' e).mp htr)
    rw [absTCCv_tr]
    cases e with
    | skip =>
      rw [eventMapEPP_skip, absTCCvTr_skip_iff]
      exact congrArg (refMapEPP initVal) ((eppTr_skip_iff).mp htr_epp)
    | clReadInvoke _ _ _ =>
      rw [eventMapEPP_clReadInvoke]
      exact refMap_step_clReadInvoke hinv htr_epp
    | registerRead _ _ _ _ =>
      rw [eventMapEPP_registerRead, absTCCvTr_skip_iff]
      exact refMap_step_registerRead hinv htr_epp
    | clRead _ _ _ _ _ _ _ =>
      rw [eventMapEPP_clRead, absTCCvTr_skip_iff]
      exact refMap_step_clRead htr_epp
    | clReadDone _ _ _ _ =>
      rw [eventMapEPP_clReadDone]
      exact refMap_step_clReadDone hinv htr_epp
    | clWriteInvoke _ _ =>
      rw [eventMapEPP_clWriteInvoke, absTCCvTr_skip_iff]
      exact refMap_step_clWriteInvoke htr_epp
    | prepareWrite _ _ _ _ =>
      rw [eventMapEPP_prepareWrite, absTCCvTr_skip_iff]
      exact refMap_step_prepareWrite hinv htr_epp
    | clWriteCommit _ _ _ _ _ _ =>
      rw [eventMapEPP_clWriteCommit]
      exact refMap_step_clWriteCommit_ordered hinv htr_epp hord_guard
    | commitWrite _ _ _ =>
      rw [eventMapEPP_commitWrite, absTCCvTr_skip_iff]
      exact refMap_step_commitWrite htr_epp
    | clWriteDone _ _ =>
      rw [eventMapEPP_clWriteDone, absTCCvTr_skip_iff]
      exact refMap_step_clWriteDone htr_epp

/-- **Lemma 2 (`lem:epp-refinement`, Section 4.4)**:
`r_EPP (reach EPP_hat) ⊆ reach I_TCCv`. -/
theorem epp_refinement (initVal : Key → Val) :
    refMapEPP initVal '' (eppOrdered (ClientID := ClientID) initVal).reach ⊆
      (absTCCv (ClientID := ClientID) initVal).reach :=
  TransitionSystem.reach_subset_of_refinesWithInv (eppOrdered_refines_absTCCv initVal)

end StepRefinement

end Papers.arxiv_2411_07049
