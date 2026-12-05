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

public import Papers.arxiv_2411_07049.InvariantDefs
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Eiger-PORT+ Invariant Preservation: Read-Only Transaction Events

Proves preservation of `EPPInv` under the four read-only transaction events of Eiger-PORT+:
`clReadInvoke`, `registerRead`, `clRead`, and `clReadDone`.

## Main results

* `eppInv_step_clReadInvoke`: Preservation under `cl_read_invoke`.
* `eppInv_step_registerRead`: Preservation under `register_read`.
* `eppInv_step_clRead`: Preservation under `cl_read`.
* `eppInv_step_clReadDone`: Preservation under `cl_read_done`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID] {initVal : Key → Val}

/-- Preservation of `EPPInv` under `clReadInvoke`. -/
theorem eppInv_step_clReadInvoke {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {keys : Finset Key} {u : View Key}
    (h : EPPInv initVal s) (htr : eppTr s (.clReadInvoke cl keys u) s') :
    EPPInv initVal s' := by
  obtain ⟨hidle, hkeys, hcls, hsvrs, hrts, hwcts, hord, _⟩ := (eppTr_clReadInvoke_iff).mp htr
  set gst' := Finset.univ.inf' Finset.univ_nonempty (s.cls cl).lstMap
  have hgst_le : (s.cls cl).gst ≤ gst' :=
    Finset.le_inf' Finset.univ_nonempty _ fun k _ => (h.ts_chain cl k).1
  have hgst'_le : ∀ k, gst' ≤ (s.cls cl).lstMap k :=
    fun k => Finset.inf'_le (s.cls cl).lstMap (Finset.mem_univ k)
  have hsn_eq : ∀ cl', (s'.cls cl').clSn = (s.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hclk_eq : ∀ cl', (s'.cls cl').clClock = (s.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hlstMap_eq : ∀ cl', (s'.cls cl').lstMap = (s.cls cl').lstMap := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgst_mono : ∀ cl', (s.cls cl').gst ≤ (s'.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl
    · subst hEq; simpa using hgst_le
    · simp [hEq]
  have hne_cl_of_sn_eq : ∀ {cl' : ClientID},
      ((∃ k, (s.svrs k).svrState (.tn (s.cls cl').clSn cl') ≠ .noVer) ∨
       (s.wtxnCts (.tn (s.cls cl').clSn cl')).isSome) → cl' ≠ cl := by
    intro cl' hne hEq
    subst hEq
    obtain ⟨hnone, hnoVer⟩ := h.cl_idle_inv cl' hidle
    rcases hne with ⟨k, hk⟩ | hsome
    · exact hk (hnoVer k)
    · simp [hnone] at hsome
  refine
    { ts_chain := fun cl' k => by
        rw [hsvrs, hlstMap_eq]
        refine ⟨?_, (h.ts_chain cl' k).2.1, (h.ts_chain cl' k).2.2⟩
        rw [hcls]; by_cases hEq : cl' = cl
        · subst hEq; simpa using hgst'_le k
        · simp [hEq, (h.ts_chain cl' k).1]
      svr_t0 := by simpa [hsvrs] using h.svr_t0
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k sn cl' hlt => by
        rw [hsvrs]; exact h.future_noVer k sn cl' (hsn_eq cl' ▸ hlt)
      wtxnCts_inv := fun sn cl' c hc => by
        rw [hwcts] at hc
        obtain ⟨h1, hle, heq_sn, hlt_sn, hmem, hnr⟩ := h.wtxnCts_inv sn cl' c hc
        refine ⟨h1, by rwa [hsn_eq], ?_, ?_,
          by simpa [hord] using hmem, by simpa [hrts] using hnr⟩
        · intro hsn
          rw [hsn_eq] at hsn
          have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inr (by rw [← hsn, hc]; rfl))
          rw [hcls, Function.update_of_ne hne]
          exact heq_sn hsn
        · intro hlt
          rw [hclk_eq]; exact hlt_sn (hsn_eq cl' ▸ hlt)
      rtxnRts_inv := fun sn cl' r hr => by
        rw [hrts] at hr
        obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn cl' r hr
        exact ⟨by rwa [hsn_eq], by rwa [hclk_eq], le_trans hgst (hgst_mono cl')⟩
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k sn cl' hreg => by
        rw [hsvrs] at hreg
        obtain ⟨hle, heq_sn, hnone⟩ := h.svr_reg_inv k sn cl' hreg
        refine ⟨by rwa [hsn_eq], ?_, by simpa [hwcts] using hnone⟩
        intro hsn
        rw [hsn_eq] at hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k, by rw [← hsn, hreg]; simp⟩)
        rw [hcls, Function.update_of_ne hne]
        exact heq_sn hsn
      svr_prep_inv := fun k t pend prep v hst => by
        rw [hsvrs] at hst
        obtain ⟨sn, cl', rfl, hsn, h1, h2, h3, hcases⟩ := h.svr_prep_inv k t pend prep v hst
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k, by rw [← hsn, hst]; simp⟩)
        refine ⟨sn, cl', rfl, by rwa [hsn_eq], h1, by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        rw [hcls, Function.update_of_ne hne, hwcts]
        exact hcases
      svr_commit_inv := fun k t cts lc cc v rm hst => by
        rw [hsvrs] at hst
        obtain ⟨hc, hmem, hlc, hcc, hsn_eq'⟩ := h.svr_commit_inv k t cts lc cc v rm hst
        refine ⟨by simpa [hwcts] using hc, by simpa [hord] using hmem,
          by simpa [hsvrs] using hlc, by simpa [hsvrs] using hcc, ?_⟩
        intro sn cl' ht hsn
        rw [hsn_eq] at hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k, by rw [← hsn, ← ht, hst]; simp⟩)
        rw [hcls, Function.update_of_ne hne]
        exact hsn_eq' sn cl' ht hsn
      readermap_inv := fun k tw cts lc cc v rm tr ls cs hst hrm => by
        rw [hsvrs] at hst
        obtain ⟨sn, cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
          h.readermap_inv k tw cts lc cc v rm tr ls cs hst hrm
        refine ⟨sn, cl', rfl, by simpa [hsvrs] using hreg, by rwa [hsn_eq],
          by simpa [hsvrs] using hls, by simpa [hsvrs] using hcs,
          by simpa [hsvrs] using huniq, hown, ?_, ?_⟩
        · intro sn' cl'' htw hne_c
          refine ⟨?_, by simpa [hrts] using (hnonown sn' cl'' htw hne_c).2⟩
          intro hsn
          rw [hsn_eq] at hsn
          exact le_trans ((hnonown sn' cl'' htw hne_c).1 hsn) (hgst_mono cl')
        · intro hsn
          rw [hsn_eq] at hsn
          have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k, by rw [← hsn, hreg]; simp⟩)
          have hget : getView s' cl' k = getView s cl' k := by
            ext x; simp [mem_getView_iff, hord, hwcts, hcls, Function.update_of_ne hne]
          rw [hcls, Function.update_of_ne hne, hget, hwcts]
          exact hact hsn
      cl_idle_inv := fun cl' hst => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hst
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_idle_inv cl' hst
      cl_rtxn_inv := fun cl' clk' keys' kv' hst => by
        by_cases hEq : cl' = cl
        · subst hEq
          simp only [hcls, Function.update_self, TxnState.rtxnInProg.injEq] at hst
          obtain ⟨rfl, rfl, rfl⟩ := hst
          refine ⟨hkeys, ?_, fun k v hkv => by simp at hkv⟩
          simpa [hcls, hwcts] using (h.cl_idle_inv cl' hidle).1
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using
            h.cl_rtxn_inv cl' clk' keys' kv' hst
      cl_wprep_inv := fun cl' kv' hst => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hst
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_wprep_inv cl' kv' hst
      cl_wcommit_inv := fun cl' cts' kv' hst => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hst
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs, hord] using
            h.cl_wcommit_inv cl' cts' kv' hst
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := by simpa [hord, hwcts, hsvrs] using h.ctsOrder_mem
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

/-- Preservation of `EPPInv` under `registerRead`. -/
theorem eppInv_step_registerRead {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {tw : TxID ClientID}
    (h : EPPInv initVal s) (htr : eppTr s (.registerRead cl sn k tw) s') :
    EPPInv initVal s' := by
  classical
  obtain ⟨clk, keys, kvMap, cts, lc, cc, v, rm, hcl, hk_in, rfl, hnoVer, htw_comm,
    htw_vis, htw_max, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_registerRead_iff).mp htr
  let tr : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  let cs : ℕ := max (s.svrs k).svrClock clk + 1
  let ls : ℕ := (s.svrs k).lst
  have htr_ne_t0 : TxID.tn (s.cls cl).clSn cl ≠ .t0 := by intro heq; cases heq
  have hcs_gt : (s.svrs k).svrClock < cs := Nat.lt_succ_of_le (le_max_left _ _)
  have hsvr_k : (s'.svrs k).svrState = Function.update
      (Function.update (s.svrs k).svrState tw
        (.commit cts lc cc v (Function.update rm tr (some (ls, cs)))))
      tr .reg := by
    rw [hsvrs.at_key]
  have hsvr_clk_k : (s'.svrs k).svrClock = cs := by rw [hsvrs.at_key]
  have hsvr_lst_k : (s'.svrs k).lst = ls := by rw [hsvrs.at_key]
  have hlst_eq : ∀ k', (s'.svrs k').lst = (s.svrs k').lst := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; exact hsvr_lst_k
    · rw [hsvrs.of_ne k' hk']
  have hclk_mono : ∀ k', (s.svrs k').svrClock ≤ (s'.svrs k').svrClock := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; rw [hsvr_clk_k]; exact hcs_gt.le
    · rw [hsvrs.of_ne k' hk']
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hcls]
  have htw_max_view : ∀ t' ∈ getView s cl k,
      uniqueTSOf s.wtxnCts t' ≤ uniqueTSOf s.wtxnCts tw := by
    intro t' ht'
    obtain ⟨c', l', cc', v', rm', hst', hc', hvis'⟩ := h.getView_committed_of_rtxn hcl ht'
    have htw_c := (h.svr_commit_inv k tw cts lc cc v rm htw_comm).1
    have hle := htw_max t' c' l' cc' v' rm' hst' hvis'
    have hut_t' : uniqueTSOf s.wtxnCts t' = txUniqueTS t' c' := by
      cases t' with
      | t0 => simp
      | tn _ _ => exact uniqueTSOf_tn_of_some hc'
    have hut_tw : uniqueTSOf s.wtxnCts tw = txUniqueTS tw cts := by
      cases tw with
      | t0 => simp
      | tn _ _ => exact uniqueTSOf_tn_of_some htw_c
    rw [hut_t', hut_tw]
    exact hle
  have htr_not_rm : ∀ tw' c' l' cc' v' rm',
      (s.svrs k).svrState tw' = .commit c' l' cc' v' rm' → rm' tr = none := by
    intro tw' c' l' cc' v' rm' hst'
    cases hrm' : rm' tr with
    | none => rfl
    | some p =>
      obtain ⟨_, _, _, hreg, _⟩ := h.readermap_inv k tw' c' l' cc' v' rm' tr p.1 p.2 hst' hrm'
      rw [hnoVer] at hreg; cases hreg
  refine
    { ts_chain := fun cl' k' => by
        rw [hcls, hlst_eq]
        exact ⟨(h.ts_chain cl' k').1, (h.ts_chain cl' k').2.1,
          le_trans (h.ts_chain cl' k').2.2 (hclk_mono k')⟩
      svr_t0 := fun k' => by
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k, Function.update_of_ne htr_ne_t0.symm]
          by_cases ht0 : .t0 = tw
          · subst ht0
            obtain ⟨rm0, hrm0⟩ := h.svr_t0 k'
            rw [hrm0] at htw_comm
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj htw_comm
            exact ⟨Function.update rm0 tr (some (ls, cs)), Function.update_self _ _ _⟩
          · rw [Function.update_of_ne ht0]
            exact h.svr_t0 k'
        · rw [hsvrs.of_ne k' hk']; exact h.svr_t0 k'
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k' sn' cl' hlt => by
        rw [hcls] at hlt
        by_cases hk' : k' = k
        · subst hk'
          have hne_tr : TxID.tn sn' cl' ≠ tr := fun heq => by
            obtain ⟨rfl, rfl⟩ := TxID.tn.inj heq
            exact Nat.lt_irrefl _ hlt
          have hne_tw : TxID.tn sn' cl' ≠ tw := fun heq => by
            subst heq
            have hnv := h.future_noVer k' sn' cl' hlt
            rw [hnv] at htw_comm; cases htw_comm
          rw [hsvr_k, Function.update_of_ne hne_tr, Function.update_of_ne hne_tw]
          exact h.future_noVer k' sn' cl' hlt
        · rw [hsvrs.of_ne k' hk']; exact h.future_noVer k' sn' cl' hlt
      wtxnCts_inv := by simpa [hcls, hwcts, hrts, hord] using h.wtxnCts_inv
      rtxnRts_inv := by simpa [hcls, hrts] using h.rtxnRts_inv
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hcls, hwcts]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hreg
          by_cases htr' : TxID.tn sn' cl' = tr
          · obtain ⟨rfl, rfl⟩ := TxID.tn.inj htr'
            refine ⟨le_rfl, fun _ => ⟨clk, keys, kvMap, hcl, hk_in⟩,
              (h.cl_rtxn_inv cl' clk keys kvMap hcl).2.1⟩
          · rw [Function.update_of_ne htr'] at hreg
            by_cases htw' : TxID.tn sn' cl' = tw
            · rw [htw', Function.update_self] at hreg; cases hreg
            · rw [Function.update_of_ne htw'] at hreg
              exact h.svr_reg_inv k' sn' cl' hreg
        · rw [hsvrs.of_ne k' hk'] at hreg
          exact h.svr_reg_inv k' sn' cl' hreg
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hcls, hwcts, hlst_eq]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          by_cases htr' : t = tr
          · rw [htr', Function.update_self] at hst; cases hst
          · rw [Function.update_of_ne htr'] at hst
            by_cases htw' : t = tw
            · rw [htw', Function.update_self] at hst; cases hst
            · rw [Function.update_of_ne htw'] at hst
              obtain ⟨sn', cl', rfl, h1, h2, h3, h4, h5⟩ := h.svr_prep_inv k' t pend prep v' hst
              exact ⟨sn', cl', rfl, h1, h2, le_trans h3 (hclk_mono k'), h4, h5⟩
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨sn', cl', rfl, h1, h2, h3, h4, h5⟩ := h.svr_prep_inv k' t pend prep v' hst
          exact ⟨sn', cl', rfl, h1, h2, le_trans h3 (hclk_mono k'), h4, h5⟩
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hcls, hwcts, hord, hlst_eq]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          by_cases htr' : t = tr
          · rw [htr', Function.update_self] at hst; cases hst
          · rw [Function.update_of_ne htr'] at hst
            by_cases htw' : t = tw
            · subst htw'
              rw [Function.update_self] at hst
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hst
              obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t cts lc cc v rm htw_comm
              exact ⟨h1, h2, h3, le_trans h4 (hclk_mono k'), h5⟩
            · rw [Function.update_of_ne htw'] at hst
              obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
              exact ⟨h1, h2, h3, le_trans h4 (hclk_mono k'), h5⟩
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
          exact ⟨h1, h2, h3, le_trans h4 (hclk_mono k'), h5⟩
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm => by
        rw [hcls, hrts, hwcts, hlst_eq]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          have htr_ne_tw' : tw' ≠ tr := fun heq => by
            rw [heq, Function.update_self] at hst; cases hst
          rw [Function.update_of_ne htr_ne_tw'] at hst
          by_cases htw_eq : tw' = tw
          · subst htw_eq
            rw [Function.update_self] at hst
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hst
            by_cases htr_eq : tr' = tr
            · subst htr_eq
              rw [Function.update_self] at hrm
              have hp : (ls, cs) = (ls', cs') := Option.some.inj hrm
              have hls_eq : ls = ls' := congrArg Prod.fst hp
              have hcs_eq : cs = cs' := congrArg Prod.snd hp
              subst hls_eq; subst hcs_eq
              refine ⟨(s.cls cl).clSn, cl, rfl, by rw [hsvr_k, Function.update_self],
                le_rfl, le_rfl, by rw [hsvr_clk_k], ?_, ?_, ?_, ?_⟩
              · intro tw'' c'' l'' cc'' v'' rm'' hst'' hsome
                rw [hsvr_k] at hst''
                have hne1 : tw'' ≠ tr := fun heq => by
                  rw [heq, Function.update_self] at hst''; cases hst''
                rw [Function.update_of_ne hne1] at hst''
                by_contra hne2
                rw [Function.update_of_ne hne2] at hst''
                rw [htr_not_rm tw'' c'' l'' cc'' v'' rm'' hst''] at hsome
                simp at hsome
              · intro sn' htw_tn
                have hc := (h.svr_commit_inv k' tw' cts lc cc v rm htw_comm).1
                rw [htw_tn] at hc
                obtain ⟨_, hle, heq_sn, _, _, _⟩ := h.wtxnCts_inv sn' cl cts hc
                rcases eq_or_lt_of_le hle with hEq | hlt
                · obtain ⟨kv', hst_cl, _⟩ := heq_sn hEq
                  rw [hcl] at hst_cl; cases hst_cl
                · exact hlt
              · intro sn' cl'' htw_tn hne_c
                have hle_gst : cts ≤ (s.cls cl).gst := by
                  rcases htw_vis with hle | hwr
                  · exact hle
                  · rw [htw_tn, isWriter_tn] at hwr; exact absurd hwr hne_c
                refine ⟨fun _ => hle_gst, fun rts hrts' => ?_⟩
                exact absurd (h.rtxnRts_inv (s.cls cl).clSn cl rts hrts').1 (Nat.lt_irrefl _)
              · intro _
                have hchain := h.ts_chain cl k'
                refine ⟨le_trans hchain.1 hchain.2.1,
                  lt_of_le_of_lt (le_trans hchain.1 (le_trans hchain.2.1 hchain.2.2)) hcs_gt, ?_⟩
                intro t' ht'
                rw [hgetView_eq] at ht'
                exact htw_max_view t' ht'
            · rw [Function.update_of_ne htr_eq] at hrm
              obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
                h.readermap_inv k' tw' cts lc cc v rm tr' ls' cs' htw_comm hrm
              have hreg' : (s'.svrs k').svrState (.tn sn' cl') = .reg := by
                rw [hsvr_k, Function.update_of_ne htr_eq]
                have hne_tw : TxID.tn sn' cl' ≠ tw' := fun heq => by
                  rw [heq, htw_comm] at hreg; cases hreg
                rw [Function.update_of_ne hne_tw]
                exact hreg
              refine ⟨sn', cl', rfl, hreg', hle, hls, le_trans hcs (hclk_mono k'), ?_, hown,
                hnonown, fun hsn => by
                  obtain ⟨a, b, c⟩ := hact hsn
                  exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
              intro tw'' c'' l'' cc'' v'' rm'' hst'' hsome
              rw [hsvr_k] at hst''
              have hne1 : tw'' ≠ tr := fun heq => by
                rw [heq, Function.update_self] at hst''; cases hst''
              rw [Function.update_of_ne hne1] at hst''
              by_cases hEq2 : tw'' = tw'
              · exact hEq2
              · rw [Function.update_of_ne hEq2] at hst''
                exact huniq tw'' c'' l'' cc'' v'' rm'' hst'' hsome
          · rw [Function.update_of_ne htw_eq] at hst
            obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
              h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm
            have htr_ne : TxID.tn sn' cl' ≠ tr := fun heq => by
              rw [heq, hnoVer] at hreg; cases hreg
            have hreg' : (s'.svrs k').svrState (.tn sn' cl') = .reg := by
              rw [hsvr_k, Function.update_of_ne htr_ne]
              have hne_tw : TxID.tn sn' cl' ≠ tw := fun heq => by
                rw [heq, htw_comm] at hreg; cases hreg
              rw [Function.update_of_ne hne_tw]; exact hreg
            refine ⟨sn', cl', rfl, hreg', hle, hls, le_trans hcs (hclk_mono k'), ?_, hown,
              hnonown, fun hsn => by
                obtain ⟨a, b, c⟩ := hact hsn
                exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
            intro tw'' c'' l'' cc'' v'' rm'' hst'' hsome
            rw [hsvr_k] at hst''
            have hne1 : tw'' ≠ tr := fun heq => by
              rw [heq, Function.update_self] at hst''; cases hst''
            rw [Function.update_of_ne hne1] at hst''
            by_cases hEq2 : tw'' = tw
            · subst hEq2
              rw [Function.update_self] at hst''
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hst''
              rw [Function.update_of_ne htr_ne] at hsome
              exact huniq tw'' cts lc cc v rm htw_comm hsome
            · rw [Function.update_of_ne hEq2] at hst''
              exact huniq tw'' c'' l'' cc'' v'' rm'' hst'' hsome
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
            h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm
          refine ⟨sn', cl', rfl, by rw [hsvrs.of_ne k' hk']; exact hreg, hle, hls,
            le_trans hcs (hclk_mono k'), by simpa [hsvrs.of_ne k' hk'] using huniq, hown, hnonown,
            fun hsn => by
              obtain ⟨a, b, c⟩ := hact hsn
              exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
      cl_idle_inv := fun cl' hidle => by
        rw [hcls] at hidle
        obtain ⟨hnone, hnv⟩ := h.cl_idle_inv cl' hidle
        refine ⟨by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hidle; cases hidle
        have hne_tr : TxID.tn (s.cls cl').clSn cl' ≠ tr := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        by_cases hk' : k' = k
        · subst hk'
          have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq => by
            rw [← heq, hnv k'] at htw_comm; cases htw_comm
          rw [hsvr_k, Function.update_of_ne hne_tr, Function.update_of_ne hne_tw]
          exact hnv k'
        · rw [hsvrs.of_ne k' hk']; exact hnv k'
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        rw [hcls] at hrtxn
        obtain ⟨hkeys', hnone, hkv⟩ := h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
        refine ⟨hkeys', by rwa [hcls, hwcts], fun k' v' hkv' => ?_⟩
        obtain ⟨hk_in', hgst_lt, tw', c', l', cc', rm', ls', cs', hst', hrm'⟩ := hkv k' v' hkv'
        refine ⟨hk_in', by rwa [hcls], ?_⟩
        by_cases hk' : k' = k
        · subst hk'
          have hne1 : tw' ≠ tr := fun heq => by rw [heq, hnoVer] at hst'; cases hst'
          by_cases hEq2 : tw' = tw
          · subst hEq2
            rw [htw_comm] at hst'
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hst'
            have htr_ne : TxID.tn (s.cls cl').clSn cl' ≠ tr := fun heq => by
              rw [heq, htr_not_rm tw' cts lc cc v rm htw_comm] at hrm'; cases hrm'
            refine ⟨tw', cts, lc, cc, Function.update rm tr (some (ls, cs)), ls', cs', ?_, ?_⟩
            · rw [hsvr_k, Function.update_of_ne hne1, Function.update_self]
            · rw [hcls, Function.update_of_ne htr_ne]; exact hrm'
          · refine ⟨tw', c', l', cc', rm', ls', cs', ?_, by rwa [hcls]⟩
            rw [hsvr_k, Function.update_of_ne hne1, Function.update_of_ne hEq2]; exact hst'
        · exact ⟨tw', c', l', cc', rm', ls', cs',
            by rw [hsvrs.of_ne k' hk']; exact hst', by rwa [hcls]⟩
      cl_wprep_inv := fun cl' kv' hwprep => by
        rw [hcls] at hwprep
        obtain ⟨hne_kv, hnone, hst_k⟩ := h.cl_wprep_inv cl' kv' hwprep
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hwprep; cases hwprep
        have hne_tr : TxID.tn (s.cls cl').clSn cl' ≠ tr := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨hne_kv, by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        by_cases hk' : k' = k
        · subst hk'
          have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
            (hst_k k').2 (verState_isCommitted_iff.mpr ⟨_, _, _, _, _, heq ▸ htw_comm⟩)
          rw [hsvr_k, Function.update_of_ne hne_tr, Function.update_of_ne hne_tw]
          exact hst_k k'
        · rw [hsvrs.of_ne k' hk']; exact hst_k k'
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        rw [hcls] at hwcomm
        obtain ⟨hne_kv, hc, hclk_eq, hsome, hnone⟩ := h.cl_wcommit_inv cl' cts' kv' hwcomm
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hwcomm; cases hwcomm
        have hne_tr : TxID.tn (s.cls cl').clSn cl' ≠ tr := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨hne_kv, by rwa [hcls, hwcts], by rwa [hcls], fun k' v' hkv' => ?_,
          fun k' hkv' => ?_⟩
        · obtain ⟨hmem, hst'⟩ := hsome k' v' hkv'
          refine ⟨by rwa [hcls, hord], ?_⟩
          rw [hcls]
          by_cases hk' : k' = k
          · subst hk'
            rw [hsvr_k, Function.update_of_ne hne_tr]
            by_cases hEq2 : TxID.tn (s.cls cl').clSn cl' = tw
            · rw [hEq2, Function.update_self]
              rcases hst' with ⟨p, q, hprep, _⟩ | ⟨lc', cc', rm', hcomm'⟩
              · rw [hEq2, htw_comm] at hprep; cases hprep
              · rw [hEq2, htw_comm] at hcomm'
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hcomm'
                exact Or.inr ⟨lc, cc, Function.update rm tr (some (ls, cs)), rfl⟩
            · rw [Function.update_of_ne hEq2]; exact hst'
          · rw [hsvrs.of_ne k' hk']; exact hst'
        · rw [hcls]
          have hnv := hnone k' hkv'
          by_cases hk' : k' = k
          · subst hk'
            have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq => by
              rw [← heq, hnv] at htw_comm; cases htw_comm
            rw [hsvr_k, Function.update_of_ne hne_tr, Function.update_of_ne hne_tw]; exact hnv
          · rw [hsvrs.of_ne k' hk']; exact hnv
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := fun k' t ht => by
        rw [hord] at ht
        obtain ⟨hsome, hpc⟩ := h.ctsOrder_mem k' t ht
        refine ⟨by rwa [hwcts], ?_⟩
        by_cases hk' : k' = k
        · subst hk'
          have hne_tr : t ≠ tr := fun heq => by
            subst heq
            have hn := (h.cl_rtxn_inv cl clk keys kvMap hcl).2.1
            rw [show tr = TxID.tn (s.cls cl).clSn cl from rfl, hn] at hsome
            simp at hsome
          rw [hsvr_k, Function.update_of_ne hne_tr]
          by_cases hEq2 : t = tw
          · rw [hEq2, Function.update_self]; exact Or.inr (by simp)
          · rw [Function.update_of_ne hEq2]; exact hpc
        · rw [hsvrs.of_ne k' hk']; exact hpc
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

/-- Preservation of `EPPInv` under `clRead`. -/
theorem eppInv_step_clRead {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {tw : TxID ClientID} {v : Val} {ls cs : ℕ}
    (h : EPPInv initVal s) (htr : eppTr s (.clRead cl sn k tw v ls cs) s') :
    EPPInv initVal s' := by
  classical
  obtain ⟨clk, keys, kvMap, kvMap', lstMap', cts, lc, cc, rm, hcl, hk_in, _, rfl, _, htw_comm,
    hrm, hkv', hlst', hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clRead_iff).mp htr
  obtain ⟨sn', cl', htr_eq, _, _, hls_le, _, _, _, _, hact⟩ :=
    h.readermap_inv k tw cts lc cc v rm (.tn (s.cls cl).clSn cl) ls cs htw_comm hrm
  obtain ⟨rfl, rfl⟩ := TxID.tn.inj htr_eq
  obtain ⟨hgst_le_ls, hgst_lt_cs, _⟩ := hact rfl
  have hsn_eq : ∀ cl', (s'.cls cl').clSn = (s.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hclk_mono : ∀ cl', (s.cls cl').clClock ≤ (s'.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl
    · subst hEq; simp; omega
    · simp [hEq]
  have hclk_gt_cs : cs < (s'.cls cl).clClock := by
    rw [hcls, Function.update_self]; simp; omega
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hgst_eq]
  have hne_cl_of_wtxn : ∀ {cl' : ClientID},
      ((∃ kv, (s.cls cl').clState = .wtxnPrep kv) ∨
       (∃ c kv, (s.cls cl').clState = .wtxnCommit c kv)) → cl' ≠ cl := by
    intro cl' hw hEq; subst hEq
    rcases hw with ⟨_, hst⟩ | ⟨_, _, hst⟩ <;> rw [hcl] at hst <;> cases hst
  refine
    { ts_chain := fun cl' k' => by
        rw [hsvrs, hgst_eq]
        by_cases hEq : cl' = cl
        · subst hEq
          rw [hcls, Function.update_self]
          dsimp only
          by_cases hk' : k' = k
          · subst hk'
            rw [hlst'.at_key]
            exact ⟨hgst_le_ls, hls_le, (h.ts_chain cl' k').2.2⟩
          · rw [hlst'.of_ne k' hk']
            exact h.ts_chain cl' k'
        · rw [hcls, Function.update_of_ne hEq]
          exact h.ts_chain cl' k'
      svr_t0 := by simpa [hsvrs] using h.svr_t0
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k' sn' cl' hlt => by
        rw [hsvrs]; exact h.future_noVer k' sn' cl' (hsn_eq cl' ▸ hlt)
      wtxnCts_inv := fun sn' cl' c hc => by
        rw [hwcts] at hc
        obtain ⟨h1, hle, heq_sn, hlt_sn, hmem, hnr⟩ := h.wtxnCts_inv sn' cl' c hc
        refine ⟨h1, by rwa [hsn_eq], ?_, ?_,
          by simpa [hord] using hmem, by simpa [hrts] using hnr⟩
        · intro hsn
          rw [hsn_eq] at hsn
          obtain ⟨kv, hst_cl, hclk_eq⟩ := heq_sn hsn
          have hne : cl' ≠ cl := hne_cl_of_wtxn (Or.inr ⟨c, kv, hst_cl⟩)
          rw [hcls, Function.update_of_ne hne]
          exact ⟨kv, hst_cl, hclk_eq⟩
        · intro hlt
          exact lt_of_lt_of_le (hlt_sn (hsn_eq cl' ▸ hlt)) (hclk_mono cl')
      rtxnRts_inv := fun sn' cl' r hr => by
        rw [hrts] at hr
        obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn' cl' r hr
        exact ⟨by rwa [hsn_eq], lt_of_lt_of_le hclk (hclk_mono cl'), by rwa [hgst_eq]⟩
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hsvrs] at hreg
        obtain ⟨hle, heq_sn, hnone⟩ := h.svr_reg_inv k' sn' cl' hreg
        refine ⟨by rwa [hsn_eq], ?_, by simpa [hwcts] using hnone⟩
        intro hsn
        rw [hsn_eq] at hsn
        by_cases hEq : cl' = cl
        · subst hEq
          obtain ⟨clk', keys', kv', hst_cl, hk_in'⟩ := heq_sn hsn
          rw [hcl] at hst_cl
          obtain ⟨rfl, rfl, rfl⟩ := TxnState.rtxnInProg.inj hst_cl
          rw [hcls, Function.update_self]
          exact ⟨clk, keys, kvMap', rfl, hk_in'⟩
        · rw [hcls, Function.update_of_ne hEq]
          exact heq_sn hsn
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hsn, h1, h2, h3, hcases⟩ := h.svr_prep_inv k' t pend prep v' hst
        have hne : cl' ≠ cl := by
          rcases hcases with ⟨kv, hst_cl, _, _, _⟩ | ⟨cts', kv, hst_cl, _, _, _, _⟩
          · exact hne_cl_of_wtxn (Or.inl ⟨kv, hst_cl⟩)
          · exact hne_cl_of_wtxn (Or.inr ⟨cts', kv, hst_cl⟩)
        refine ⟨sn', cl', rfl, by rwa [hsn_eq], h1, by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        rw [hcls, Function.update_of_ne hne, hwcts]; exact hcases
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hsvrs] at hst
        obtain ⟨hc, hmem, hlc, hcc, hsn_eq'⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
        refine ⟨by simpa [hwcts] using hc, by simpa [hord] using hmem,
          by simpa [hsvrs] using hlc, by simpa [hsvrs] using hcc, ?_⟩
        intro sn' cl' ht hsn
        rw [hsn_eq] at hsn
        obtain ⟨kv, hst_cl, hkv_eq, hlm⟩ := hsn_eq' sn' cl' ht hsn
        have hne : cl' ≠ cl := hne_cl_of_wtxn (Or.inr ⟨c', kv, hst_cl⟩)
        rw [hcls, Function.update_of_ne hne]
        exact ⟨kv, hst_cl, hkv_eq, hlm⟩
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact'⟩ :=
          h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
        refine ⟨sn', cl', rfl, by simpa [hsvrs] using hreg, by rwa [hsn_eq],
          by simpa [hsvrs] using hls, by simpa [hsvrs] using hcs,
          by simpa [hsvrs] using huniq, hown, ?_, ?_⟩
        · intro sn'' cl'' htw_tn hne_c
          refine ⟨fun hsn => by
              rw [hgst_eq]; exact (hnonown sn'' cl'' htw_tn hne_c).1 (hsn_eq cl' ▸ hsn),
            by simpa [hrts] using (hnonown sn'' cl'' htw_tn hne_c).2⟩
        · intro hsn
          rw [hgst_eq, hwcts]
          obtain ⟨a, b, c⟩ := hact' (hsn_eq cl' ▸ hsn)
          exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩
      cl_idle_inv := fun cl' hidle => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hidle
        · rw [hcls, Function.update_of_ne hEq] at hidle
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_idle_inv cl' hidle
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        by_cases hEq : cl' = cl
        · subst hEq
          simp only [hcls, Function.update_self, TxnState.rtxnInProg.injEq] at hrtxn
          obtain ⟨rfl, rfl, rfl⟩ := hrtxn
          obtain ⟨hkeys', hnone, hkv_old⟩ := h.cl_rtxn_inv cl' clk keys kvMap hcl
          refine ⟨hkeys', by simpa [hcls, hwcts] using hnone, fun k' v' hkv_eq => ?_⟩
          by_cases hk' : k' = k
          · subst hk'
            rw [hkv'.at_key] at hkv_eq; cases hkv_eq
            refine ⟨hk_in, by rw [hgst_eq]; exact lt_trans hgst_lt_cs hclk_gt_cs,
              tw, cts, lc, cc, rm, ls, cs, by rwa [hsvrs], by rwa [hsn_eq]⟩
          · rw [hkv'.of_ne k' hk'] at hkv_eq
            obtain ⟨hk_in', hgst_lt, rest⟩ := hkv_old k' v' hkv_eq
            refine ⟨hk_in', by rw [hgst_eq]; exact lt_of_lt_of_le hgst_lt (hclk_mono cl'), ?_⟩
            simpa [hsvrs, hsn_eq] using rest
        · rw [hcls, Function.update_of_ne hEq] at hrtxn
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using
            h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
      cl_wprep_inv := fun cl' kv' hwprep => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hwprep
        · rw [hcls, Function.update_of_ne hEq] at hwprep
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_wprep_inv cl' kv' hwprep
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hwcomm
        · rw [hcls, Function.update_of_ne hEq] at hwcomm
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs, hord] using
            h.cl_wcommit_inv cl' cts' kv' hwcomm
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := by simpa [hord, hwcts, hsvrs] using h.ctsOrder_mem
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

/-- Preservation of `EPPInv` under `clReadDone`. -/
theorem eppInv_step_clReadDone {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {u : View Key} {kvMap : Key → Option Val}
    (h : EPPInv initVal s) (htr : eppTr s (.clReadDone cl sn u kvMap) s') :
    EPPInv initVal s' := by
  obtain ⟨clk, keys, hcl, hdom, rfl, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_clReadDone_iff).mp htr
  obtain ⟨hkeys_ne, hnone_w, hkv_inv⟩ := h.cl_rtxn_inv cl clk keys kvMap hcl
  obtain ⟨k0, hk0⟩ := hkeys_ne
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp ((hdom k0).mp hk0)
  have hgst_lt_clk : (s.cls cl).gst < (s.cls cl).clClock := (hkv_inv k0 v0 hv0).2.1
  have hclk_eq : ∀ cl', (s'.cls cl').clClock = (s.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hlstMap_eq : ∀ cl', (s'.cls cl').lstMap = (s.cls cl').lstMap := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hsn_mono : ∀ cl', (s.cls cl').clSn ≤ (s'.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hgst_eq]
  have hne_cl_of_sn_eq : ∀ {cl' : ClientID} {sn' : ℕ},
      sn' = (s'.cls cl').clSn →
      ((∃ k, (s.svrs k).svrState (.tn sn' cl') ≠ .noVer) ∨
       (s.wtxnCts (.tn sn' cl')).isSome) → cl' ≠ cl := by
    intro cl' sn' hsn hne hEq
    subst hEq
    simp only [hcls, Function.update_self] at hsn
    rcases hne with ⟨k, hk⟩ | hsome
    · exact hk (h.future_noVer k sn' cl' (by omega))
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      exact absurd (h.wtxnCts_inv sn' cl' c hc).2.1 (by omega)
  refine
    { ts_chain := fun cl' k' => by
        rw [hsvrs, hgst_eq, hlstMap_eq]; exact h.ts_chain cl' k'
      svr_t0 := by simpa [hsvrs] using h.svr_t0
      hist_t0 := ⟨by simpa [hwcts] using h.hist_t0.1, by
        rw [hrts, Function.update_of_ne (by intro heq; cases heq)]; exact h.hist_t0.2⟩
      future_noVer := fun k' sn' cl' hlt => by
        rw [hsvrs]; exact h.future_noVer k' sn' cl' (lt_of_le_of_lt (hsn_mono cl') hlt)
      wtxnCts_inv := fun sn' cl' c hc => by
        rw [hwcts] at hc
        obtain ⟨h1, hle, heq_sn, hlt_sn, hmem, hnr⟩ := h.wtxnCts_inv sn' cl' c hc
        have hne_tr : TxID.tn sn' cl' ≠ .tn (s.cls cl).clSn cl := fun heq => by
          obtain ⟨rfl, rfl⟩ := TxID.tn.inj heq
          rw [hnone_w] at hc; cases hc
        refine ⟨h1, le_trans hle (hsn_mono cl'), ?_, ?_, by simpa [hord] using hmem,
          by rw [hrts, Function.update_of_ne hne_tr]; exact hnr⟩
        · intro hsn
          have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inr (by rw [hc]; rfl))
          rw [hcls, Function.update_of_ne hne] at hsn ⊢
          exact heq_sn hsn
        · intro hlt
          rw [hclk_eq]
          by_cases hEq : cl' = cl
          · subst hEq
            have hlt' : sn' < (s.cls cl').clSn := by
              rcases eq_or_lt_of_le hle with rfl | hlt'
              · rw [hnone_w] at hc; cases hc
              · exact hlt'
            exact hlt_sn hlt'
          · rw [hcls, Function.update_of_ne hEq] at hlt
            exact hlt_sn hlt
      rtxnRts_inv := fun sn' cl' r hr => by
        rw [hrts] at hr
        by_cases hEq : TxID.tn sn' cl' = .tn (s.cls cl).clSn cl
        · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq
          rw [Function.update_self] at hr; cases hr
          rw [hcls, Function.update_self]
          exact ⟨Nat.lt_succ_self _, hgst_lt_clk, le_rfl⟩
        · rw [Function.update_of_ne hEq] at hr
          obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn' cl' r hr
          exact ⟨lt_of_lt_of_le hlt (hsn_mono cl'), by rwa [hclk_eq], by rwa [hgst_eq]⟩
      past_so_ts := fun cl' sn₁ sn₂ c₂ hlt hc₂ => by
        rw [hwcts] at hc₂
        refine ⟨by simpa [hwcts] using (h.past_so_ts cl' sn₁ sn₂ c₂ hlt hc₂).1, fun r₁ hr₁ => ?_⟩
        rw [hrts] at hr₁
        by_cases hEq : TxID.tn sn₁ cl' = .tn (s.cls cl).clSn cl
        · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq
          have hle2 := (h.wtxnCts_inv sn₂ cl' c₂ hc₂).2.1
          omega
        · rw [Function.update_of_ne hEq] at hr₁
          exact (h.past_so_ts cl' sn₁ sn₂ c₂ hlt hc₂).2 r₁ hr₁
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hsvrs] at hreg
        obtain ⟨hle, heq_sn, hnone⟩ := h.svr_reg_inv k' sn' cl' hreg
        refine ⟨le_trans hle (hsn_mono cl'), ?_, by simpa [hwcts] using hnone⟩
        intro hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inl ⟨k', by rw [hreg]; simp⟩)
        rw [hcls, Function.update_of_ne hne] at hsn ⊢
        exact heq_sn hsn
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hsn, h1, h2, h3, hcases⟩ := h.svr_prep_inv k' t pend prep v' hst
        have hne : cl' ≠ cl := fun hEq => by
          subst hEq
          rcases hcases with ⟨_, hst_cl, _, _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩ <;>
            rw [hcl] at hst_cl <;> cases hst_cl
        refine ⟨sn', cl', rfl, ?_, h1, by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        · rw [hcls, Function.update_of_ne hne]; exact hsn
        · rw [hcls, Function.update_of_ne hne, hwcts]; exact hcases
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hsvrs] at hst
        obtain ⟨hc, hmem, hlc, hcc, hsn_eq'⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
        refine ⟨by simpa [hwcts] using hc, by simpa [hord] using hmem,
          by simpa [hsvrs] using hlc, by simpa [hsvrs] using hcc, ?_⟩
        intro sn' cl' ht hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inl ⟨k', by rw [← ht, hst]; simp⟩)
        rw [hcls, Function.update_of_ne hne] at hsn ⊢
        exact hsn_eq' sn' cl' ht hsn
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
          h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
        refine ⟨sn', cl', rfl, by simpa [hsvrs] using hreg, le_trans hle (hsn_mono cl'),
          by simpa [hsvrs] using hls, by simpa [hsvrs] using hcs,
          by simpa [hsvrs] using huniq, hown, ?_, ?_⟩
        · intro sn'' cl'' htw_tn hne_c
          refine ⟨fun hsn => ?_, fun rts hrts' => ?_⟩
          · have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inl ⟨k', by rw [hreg]; simp⟩)
            rw [hcls, Function.update_of_ne hne] at hsn ⊢
            exact (hnonown sn'' cl'' htw_tn hne_c).1 hsn
          · rw [hrts] at hrts'
            by_cases hEq : TxID.tn sn' cl' = .tn (s.cls cl).clSn cl
            · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq
              rw [Function.update_self] at hrts'; cases hrts'
              exact (hnonown sn'' cl'' htw_tn hne_c).1 rfl
            · rw [Function.update_of_ne hEq] at hrts'
              exact (hnonown sn'' cl'' htw_tn hne_c).2 rts hrts'
        · intro hsn
          have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inl ⟨k', by rw [hreg]; simp⟩)
          rw [hcls, Function.update_of_ne hne] at hsn ⊢
          rw [hwcts]
          obtain ⟨a, b, c⟩ := hact hsn
          exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩
      cl_idle_inv := fun cl' hidle => by
        by_cases hEq : cl' = cl
        · subst hEq
          simp only [hcls, Function.update_self, hwcts, hsvrs]
          refine ⟨?_, fun k' => h.future_noVer k' ((s.cls cl').clSn + 1) cl' (Nat.lt_succ_self _)⟩
          cases hwc : s.wtxnCts (.tn ((s.cls cl').clSn + 1) cl') with
          | none => rfl
          | some c => exact absurd (h.wtxnCts_inv _ cl' c hwc).2.1 (by omega)
        · rw [hcls, Function.update_of_ne hEq] at hidle
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_idle_inv cl' hidle
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hrtxn
        · rw [hcls, Function.update_of_ne hEq] at hrtxn
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using
            h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
      cl_wprep_inv := fun cl' kv' hwprep => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hwprep
        · rw [hcls, Function.update_of_ne hEq] at hwprep
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_wprep_inv cl' kv' hwprep
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hwcomm
        · rw [hcls, Function.update_of_ne hEq] at hwcomm
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs, hord] using
            h.cl_wcommit_inv cl' cts' kv' hwcomm
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := by simpa [hord, hwcts, hsvrs] using h.ctsOrder_mem
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

end Papers.arxiv_2411_07049
