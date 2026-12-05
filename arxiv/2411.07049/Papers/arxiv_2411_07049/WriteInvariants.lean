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
# Eiger-PORT+ Invariant Preservation: Write-Only Transaction Events

Proves preservation of `EPPInv` under the five write-only transaction events of Eiger-PORT+:
`clWriteInvoke`, `prepareWrite`, `clWriteCommit`, `commitWrite`, and `clWriteDone`.

## Main results

* `eppInv_step_clWriteInvoke`: Preservation under `cl_write_invoke`.
* `eppInv_step_prepareWrite`: Preservation under `prepare_write`.
* `eppInv_step_clWriteCommit`: Preservation under `cl_write_commit`.
* `eppInv_step_commitWrite`: Preservation under `commit_write`.
* `eppInv_step_clWriteDone`: Preservation under `cl_write_done`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID] {initVal : Key → Val}

/-- Preservation of `EPPInv` under `clWriteInvoke`. -/
theorem eppInv_step_clWriteInvoke {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {kvMap : Key → Option Val}
    (h : EPPInv initVal s) (htr : eppTr s (.clWriteInvoke cl kvMap) s') :
    EPPInv initVal s' := by
  obtain ⟨hidle, hne_kv, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clWriteInvoke_iff).mp htr
  have hsn_eq : ∀ cl', (s'.cls cl').clSn = (s.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hclk_eq : ∀ cl', (s'.cls cl').clClock = (s.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hlstMap_eq : ∀ cl', (s'.cls cl').lstMap = (s.cls cl').lstMap := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hgst_eq]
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
    { ts_chain := fun cl' k' => by
        rw [hsvrs, hgst_eq, hlstMap_eq]; exact h.ts_chain cl' k'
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
          have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inr (by rw [← hsn, hc]; rfl))
          rw [hcls, Function.update_of_ne hne]; exact heq_sn hsn
        · intro hlt; rw [hclk_eq]; exact hlt_sn (hsn_eq cl' ▸ hlt)
      rtxnRts_inv := fun sn' cl' r hr => by
        rw [hrts] at hr
        obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn' cl' r hr
        exact ⟨by rwa [hsn_eq], by rwa [hclk_eq], by rwa [hgst_eq]⟩
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hsvrs] at hreg
        obtain ⟨hle, heq_sn, hnone⟩ := h.svr_reg_inv k' sn' cl' hreg
        refine ⟨by rwa [hsn_eq], ?_, by simpa [hwcts] using hnone⟩
        intro hsn
        rw [hsn_eq] at hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k', by rw [← hsn, hreg]; simp⟩)
        rw [hcls, Function.update_of_ne hne]; exact heq_sn hsn
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hsn, h1, h2, h3, hcases⟩ := h.svr_prep_inv k' t pend prep v' hst
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k', by rw [← hsn, hst]; simp⟩)
        refine ⟨sn', cl', rfl, by rwa [hsn_eq], h1, by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        rw [hcls, Function.update_of_ne hne, hwcts]; exact hcases
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hsvrs] at hst
        obtain ⟨hc, hmem, hlc, hcc, hsn_eq'⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
        refine ⟨by simpa [hwcts] using hc, by simpa [hord] using hmem,
          by simpa [hsvrs] using hlc, by simpa [hsvrs] using hcc, ?_⟩
        intro sn' cl' ht hsn
        rw [hsn_eq] at hsn
        have hne : cl' ≠ cl := hne_cl_of_sn_eq (Or.inl ⟨k', by rw [← hsn, ← ht, hst]; simp⟩)
        rw [hcls, Function.update_of_ne hne]; exact hsn_eq' sn' cl' ht hsn
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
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
          obtain ⟨a, b, c⟩ := hact (hsn_eq cl' ▸ hsn)
          exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩
      cl_idle_inv := fun cl' hst => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hst
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using h.cl_idle_inv cl' hst
      cl_rtxn_inv := fun cl' clk' keys' kv' hst => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hst
        · rw [hcls, Function.update_of_ne hEq] at hst
          simpa [hcls, Function.update_of_ne hEq, hwcts, hsvrs] using
            h.cl_rtxn_inv cl' clk' keys' kv' hst
      cl_wprep_inv := fun cl' kv' hst => by
        by_cases hEq : cl' = cl
        · subst hEq
          simp only [hcls, Function.update_self, TxnState.wtxnPrep.injEq] at hst
          subst hst
          obtain ⟨hnone, hnv⟩ := h.cl_idle_inv cl' hidle
          refine ⟨hne_kv, by simpa [hcls, hwcts] using hnone, fun k' => ?_⟩
          simp [hcls, hsvrs, hnv k']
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

/-- Preservation of `EPPInv` under `prepareWrite`. -/
theorem eppInv_step_prepareWrite {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {v : Val}
    (h : EPPInv initVal s) (htr : eppTr s (.prepareWrite cl sn k v) s') :
    EPPInv initVal s' := by
  classical
  obtain ⟨kvMap, hcl, hkv_k, rfl, hnoVer, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_prepareWrite_iff).mp htr
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  let pendTs : ℕ := (s.svrs k).svrClock
  let prepTs : ℕ := max (s.svrs k).svrClock (s.cls cl).clClock + 1
  have htw_ne_t0 : tw ≠ .t0 := by simp [tw]
  have hpend_lt : pendTs < prepTs := Nat.lt_succ_of_le (le_max_left _ _)
  have hcl_lt : (s.cls cl).clClock < prepTs := Nat.lt_succ_of_le (le_max_right _ _)
  have hnone_tw : s.wtxnCts tw = none := (h.cl_wprep_inv cl kvMap hcl).2.1
  have hsvr_k : (s'.svrs k).svrState =
      Function.update (s.svrs k).svrState tw (.prep pendTs prepTs v) := by
    rw [hsvrs.at_key]
  have hlst_eq : ∀ k', (s'.svrs k').lst = (s.svrs k').lst := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; rw [hsvrs.at_key]
    · rw [hsvrs.of_ne k' hk']
  have hclk_mono : ∀ k', (s.svrs k').svrClock ≤ (s'.svrs k').svrClock := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; rw [hsvrs.at_key]; exact hpend_lt.le
    · rw [hsvrs.of_ne k' hk']
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hcls]
  refine
    { ts_chain := fun cl' k' => by
        rw [hcls, hlst_eq]
        exact ⟨(h.ts_chain cl' k').1, (h.ts_chain cl' k').2.1,
          le_trans (h.ts_chain cl' k').2.2 (hclk_mono k')⟩
      svr_t0 := fun k' => by
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne htw_ne_t0.symm]; exact h.svr_t0 k'
        · rw [hsvrs.of_ne k' hk']; exact h.svr_t0 k'
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k' sn' cl' hlt => by
        rw [hcls] at hlt
        by_cases hk' : k' = k
        · subst hk'
          have hne : TxID.tn sn' cl' ≠ tw := fun heq => by
            obtain ⟨rfl, rfl⟩ := TxID.tn.inj heq
            exact Nat.lt_irrefl _ hlt
          rw [hsvr_k, Function.update_of_ne hne]; exact h.future_noVer k' sn' cl' hlt
        · rw [hsvrs.of_ne k' hk']; exact h.future_noVer k' sn' cl' hlt
      wtxnCts_inv := by simpa [hcls, hwcts, hrts, hord] using h.wtxnCts_inv
      rtxnRts_inv := by simpa [hcls, hrts] using h.rtxnRts_inv
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hcls, hwcts]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hreg
          by_cases hEq : TxID.tn sn' cl' = tw
          · rw [hEq, Function.update_self] at hreg; cases hreg
          · rw [Function.update_of_ne hEq] at hreg; exact h.svr_reg_inv k' sn' cl' hreg
        · rw [hsvrs.of_ne k' hk'] at hreg; exact h.svr_reg_inv k' sn' cl' hreg
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hcls, hwcts, hlst_eq]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          by_cases hEq : t = tw
          · subst hEq
            rw [Function.update_self] at hst
            obtain ⟨rfl, rfl, rfl⟩ := VerState.prep.inj hst
            refine ⟨(s.cls cl).clSn, cl, rfl, rfl, hpend_lt, by rw [hsvrs.at_key],
              (h.ts_chain cl k').2.2, Or.inl ⟨kvMap, hcl, hkv_k, hcl_lt, hnone_tw⟩⟩
          · rw [Function.update_of_ne hEq] at hst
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
          have hne : t ≠ tw := fun heq => by rw [heq, Function.update_self] at hst; cases hst
          rw [Function.update_of_ne hne] at hst
          obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
          exact ⟨h1, h2, h3, le_trans h4 (hclk_mono k'), h5⟩
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
          exact ⟨h1, h2, h3, le_trans h4 (hclk_mono k'), h5⟩
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hcls, hrts, hwcts, hlst_eq]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          have hne : tw' ≠ tw := fun heq => by rw [heq, Function.update_self] at hst; cases hst
          rw [Function.update_of_ne hne] at hst
          obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
            h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
          have htr_ne : TxID.tn sn' cl' ≠ tw := fun heq => by rw [heq, hnoVer] at hreg; cases hreg
          refine ⟨sn', cl', rfl, by rw [hsvr_k, Function.update_of_ne htr_ne]; exact hreg,
            hle, hls, le_trans hcs (hclk_mono k'), ?_, hown, hnonown, fun hsn => by
              obtain ⟨a, b, c⟩ := hact hsn
              exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
          intro tw'' c'' l'' cc'' v'' rm'' hst'' hsome
          rw [hsvr_k] at hst''
          have hne2 : tw'' ≠ tw := fun heq => by
            rw [heq, Function.update_self] at hst''; cases hst''
          rw [Function.update_of_ne hne2] at hst''
          exact huniq tw'' c'' l'' cc'' v'' rm'' hst'' hsome
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
            h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
          refine ⟨sn', cl', rfl, by rw [hsvrs.of_ne k' hk']; exact hreg, hle, hls,
            le_trans hcs (hclk_mono k'), by simpa [hsvrs.of_ne k' hk'] using huniq, hown, hnonown,
            fun hsn => by
              obtain ⟨a, b, c⟩ := hact hsn
              exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
      cl_idle_inv := fun cl' hidle => by
        rw [hcls] at hidle
        obtain ⟨hnone, hnv⟩ := h.cl_idle_inv cl' hidle
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hidle; cases hidle
        have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne hne_tw]; exact hnv k'
        · rw [hsvrs.of_ne k' hk']; exact hnv k'
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        rw [hcls] at hrtxn
        obtain ⟨hkeys', hnone, hkv⟩ := h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
        refine ⟨hkeys', by rwa [hcls, hwcts], fun k' v' hkv' => ?_⟩
        obtain ⟨hk_in', hgst_lt, tw', c', l', cc', rm', ls', cs', hst', hrm'⟩ := hkv k' v' hkv'
        refine ⟨hk_in', by rwa [hcls], tw', c', l', cc', rm', ls', cs', ?_, by rwa [hcls]⟩
        by_cases hk' : k' = k
        · subst hk'
          have hne : tw' ≠ tw := fun heq => by rw [heq, hnoVer] at hst'; cases hst'
          rw [hsvr_k, Function.update_of_ne hne]; exact hst'
        · rw [hsvrs.of_ne k' hk']; exact hst'
      cl_wprep_inv := fun cl' kv' hwprep => by
        rw [hcls] at hwprep
        obtain ⟨hne_kv, hnone, hst_k⟩ := h.cl_wprep_inv cl' kv' hwprep
        refine ⟨hne_kv, by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        by_cases hk' : k' = k
        · subst hk'
          by_cases hEq : TxID.tn (s.cls cl').clSn cl' = tw
          · rw [hsvr_k, hEq, Function.update_self]; simp
          · rw [hsvr_k, Function.update_of_ne hEq]; exact hst_k k'
        · rw [hsvrs.of_ne k' hk']; exact hst_k k'
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        rw [hcls] at hwcomm
        obtain ⟨hne_kv, hc, hclk_eq, hsome, hnone⟩ := h.cl_wcommit_inv cl' cts' kv' hwcomm
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hwcomm; cases hwcomm
        have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨hne_kv, by rwa [hcls, hwcts], by rwa [hcls], fun k' v' hkv' => ?_,
          fun k' hkv' => ?_⟩
        · obtain ⟨hmem, hst'⟩ := hsome k' v' hkv'
          refine ⟨by rwa [hcls, hord], ?_⟩
          rw [hcls]
          by_cases hk' : k' = k
          · subst hk'; rw [hsvr_k, Function.update_of_ne hne_tw]; exact hst'
          · rw [hsvrs.of_ne k' hk']; exact hst'
        · rw [hcls]
          by_cases hk' : k' = k
          · subst hk'; rw [hsvr_k, Function.update_of_ne hne_tw]; exact hnone k' hkv'
          · rw [hsvrs.of_ne k' hk']; exact hnone k' hkv'
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := fun k' t ht => by
        rw [hord] at ht
        obtain ⟨hsome, hpc⟩ := h.ctsOrder_mem k' t ht
        refine ⟨by rwa [hwcts], ?_⟩
        have hne : t ≠ tw := fun heq => by
          rw [heq, hnone_tw] at hsome; simp at hsome
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne hne]; exact hpc
        · rw [hsvrs.of_ne k' hk']; exact hpc
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

/-- Preservation of `EPPInv` under `clWriteCommit`. -/
theorem eppInv_step_clWriteCommit {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {kvMap : Key → Option Val} {cts sn : ℕ} {u : View Key} {clk : ℕ}
    (h : EPPInv initVal s) (htr : eppTr s (.clWriteCommit cl kvMap cts sn u clk) s') :
    EPPInv initVal s' := by
  obtain ⟨hcl, hne_kv, hall_prep, ⟨kmax, hkmax_some, hkmax_prep⟩, hle_cts, rfl, _, rfl,
    hcls, hsvrs, hrts, hwcts, hord⟩ := (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  have htw_ne_t0 : tw ≠ .t0 := by simp [tw]
  have hnone_tw : s.wtxnCts tw = none := (h.cl_wprep_inv cl kvMap hcl).2.1
  obtain ⟨pend_m, vm, hst_m⟩ := verState_prepTs_eq_some_iff.mp hkmax_prep
  obtain ⟨sn_m, cl_m, htw_m, _, hpend_lt_cts, _, _, hcases_m⟩ :=
    h.svr_prep_inv kmax tw pend_m cts vm hst_m
  obtain ⟨_, hcl_m⟩ := TxID.tn.inj htw_m
  subst hcl_m
  have hcl_lt_cts : (s.cls cl).clClock < cts := by
    rcases hcases_m with ⟨_, _, _, hlt, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩
    · exact hlt
    · rw [hcl] at hst_cl; cases hst_cl
  have hcts_pos : 1 ≤ cts := by omega
  have hsn_eq : ∀ cl', (s'.cls cl').clSn = (s.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hlstMap_eq : ∀ cl', (s'.cls cl').lstMap = (s.cls cl').lstMap := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hclk_mono : ∀ cl', (s.cls cl').clClock ≤ (s'.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl
    · subst hEq; simp; omega
    · simp [hEq]
  have htw_not_mem : ∀ k', tw ∉ s.ctsOrder k' := fun k' hmem => by
    have hsome := (h.ctsOrder_mem k' tw hmem).1
    rw [hnone_tw] at hsome; simp at hsome
  have hut_congr : ∀ {t : TxID ClientID}, t ≠ tw →
      uniqueTSOf s'.wtxnCts t = uniqueTSOf s.wtxnCts t := by
    intro t hne
    cases t with
    | t0 => simp
    | tn sn' cl' =>
      cases hc : s.wtxnCts (.tn sn' cl') with
      | none =>
        have hc' : s'.wtxnCts (.tn sn' cl') = none := by
          rw [hwcts, Function.update_of_ne hne]; exact hc
        rw [uniqueTSOf_tn_of_none hc', uniqueTSOf_tn_of_none hc]
      | some c =>
        have hc' : s'.wtxnCts (.tn sn' cl') = some c := by
          rw [hwcts, Function.update_of_ne hne]; exact hc
        rw [uniqueTSOf_tn_of_some hc', uniqueTSOf_tn_of_some hc]
  have hut_ne_tw : ∀ k', ∀ x ∈ s.ctsOrder k',
      uniqueTSOf s'.wtxnCts x ≠ uniqueTSOf s'.wtxnCts tw := by
    intro k' x hx
    have hne : x ≠ tw := fun heq => htw_not_mem k' (heq ▸ hx)
    rw [hut_congr hne, hwcts, uniqueTSOf_tn_of_some (Function.update_self _ _ _)]
    cases x with
    | t0 => rw [uniqueTSOf_t0]; exact ne_of_lt (bot_lt_txUniqueTS_tn _ _ _)
    | tn sn' cl' =>
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (h.ctsOrder_mem k' (.tn sn' cl') hx).1
      rw [uniqueTSOf_tn_of_some hc']
      intro heq
      obtain ⟨hc_eq, hcl_eq⟩ := txUniqueTS_tn_inj heq
      subst hcl_eq
      obtain ⟨_, hle_sn, _, hlt_sn, _, _⟩ := h.wtxnCts_inv sn' cl' c' hc'
      rcases eq_or_lt_of_le hle_sn with rfl | hlt
      · exact hne rfl
      · have := hlt_sn hlt; omega
  have hmem_ord_iff : ∀ k' t, t ∈ s'.ctsOrder k' ↔
      (t = tw ∧ (kvMap k').isSome) ∨ t ∈ s.ctsOrder k' := fun k' t => by
    rw [hord, extendCtsOrder_apply]
    split_ifs with hk'
    · rw [mem_insertByUT]; simp [hk', tw]
    · simp [hk']
  have hgetView_ne : ∀ cl' k', cl' ≠ cl → getView s' cl' k' = getView s cl' k' := by
    intro cl' k' hne_c
    ext t
    simp only [mem_getView_iff, hmem_ord_iff, hgst_eq, hwcts]
    constructor
    · rintro ⟨(⟨rfl, hk'⟩ | hmem), hvis⟩
      · exfalso
        obtain ⟨pend, prep, v', hst⟩ := verState_isPrepared_iff.mp (hall_prep k' hk')
        have hprep_le : prep ≤ cts := hle_cts k' prep hk' (by simp [hst])
        have hgst_lt : (s.cls cl').gst < cts := h.gst_lt_cts_of_prep hst hprep_le
        rcases hvis with ⟨c, hc, hle⟩ | hwr
        · rw [Function.update_self] at hc; cases hc; omega
        · simp [tw, isWriter_tn] at hwr; exact hne_c hwr.symm
      · have hne : t ≠ tw := fun heq => htw_not_mem k' (heq ▸ hmem)
        refine ⟨hmem, ?_⟩
        simpa [tw, Function.update_of_ne hne] using hvis
    · rintro ⟨hmem, hvis⟩
      have hne : t ≠ tw := fun heq => htw_not_mem k' (heq ▸ hmem)
      exact ⟨Or.inr hmem, by simpa [tw, Function.update_of_ne hne] using hvis⟩
  refine
    { ts_chain := fun cl' k' => by
        rw [hsvrs, hgst_eq, hlstMap_eq]; exact h.ts_chain cl' k'
      svr_t0 := by simpa [hsvrs] using h.svr_t0
      hist_t0 := ⟨by rw [hwcts, Function.update_of_ne htw_ne_t0.symm]; exact h.hist_t0.1,
        by simpa [hrts] using h.hist_t0.2⟩
      future_noVer := fun k' sn' cl' hlt => by
        rw [hsvrs]; exact h.future_noVer k' sn' cl' (hsn_eq cl' ▸ hlt)
      wtxnCts_inv := fun sn' cl' c hc => by
        rw [hwcts] at hc
        by_cases hEq : TxID.tn sn' cl' = tw
        · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq
          rw [Function.update_self] at hc; cases hc
          refine ⟨hcts_pos, by rw [hsn_eq], fun _ => ⟨kvMap, by rw [hcls, Function.update_self],
            by rw [hcls, Function.update_self]⟩, fun hlt => by rw [hsn_eq] at hlt; omega,
            ⟨kmax, (hmem_ord_iff kmax tw).mpr (Or.inl ⟨rfl, hkmax_some⟩)⟩, ?_⟩
          rw [hrts]
          cases hr : s.rtxnRts tw with
          | none => rfl
          | some r => exact absurd (h.rtxnRts_inv _ cl' r hr).1 (Nat.lt_irrefl _)
        · rw [Function.update_of_ne hEq] at hc
          obtain ⟨h1, hle, heq_sn, hlt_sn, ⟨k0, hk0⟩, hnr⟩ := h.wtxnCts_inv sn' cl' c hc
          refine ⟨h1, by rwa [hsn_eq], ?_, ?_, ⟨k0, (hmem_ord_iff k0 _).mpr (Or.inr hk0)⟩,
            by simpa [hrts] using hnr⟩
          · intro hsn
            rw [hsn_eq] at hsn
            have hne_c : cl' ≠ cl := fun hEq' => by subst hEq'; exact hEq (by rw [hsn])
            rw [hcls, Function.update_of_ne hne_c]; exact heq_sn hsn
          · intro hlt
            exact lt_of_lt_of_le (hlt_sn (hsn_eq cl' ▸ hlt)) (hclk_mono cl')
      rtxnRts_inv := fun sn' cl' r hr => by
        rw [hrts] at hr
        obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn' cl' r hr
        exact ⟨by rwa [hsn_eq], lt_of_lt_of_le hclk (hclk_mono cl'), by rwa [hgst_eq]⟩
      past_so_ts := fun cl' sn₁ sn₂ c₂ hlt hc₂ => by
        rw [hwcts] at hc₂
        by_cases hEq2 : TxID.tn sn₂ cl' = tw
        · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq2
          rw [Function.update_self] at hc₂; cases hc₂
          refine ⟨fun c₁ hc₁ => ?_, fun r₁ hr₁ => ?_⟩
          · have hne1 : TxID.tn sn₁ cl' ≠ tw := fun heq => by
              obtain ⟨rfl, _⟩ := TxID.tn.inj heq; omega
            rw [hwcts, Function.update_of_ne hne1] at hc₁
            exact lt_trans ((h.wtxnCts_inv sn₁ cl' c₁ hc₁).2.2.2.1 hlt) hcl_lt_cts
          · rw [hrts] at hr₁
            exact lt_trans (h.rtxnRts_inv sn₁ cl' r₁ hr₁).2.1 hcl_lt_cts
        · rw [Function.update_of_ne hEq2] at hc₂
          refine ⟨fun c₁ hc₁ => ?_,
            by simpa [hrts] using (h.past_so_ts cl' sn₁ sn₂ c₂ hlt hc₂).2⟩
          rw [hwcts] at hc₁
          by_cases hEq1 : TxID.tn sn₁ cl' = tw
          · obtain ⟨rfl, rfl⟩ := TxID.tn.inj hEq1
            have hle2 := (h.wtxnCts_inv sn₂ cl' c₂ hc₂).2.1
            omega
          · rw [Function.update_of_ne hEq1] at hc₁
            exact (h.past_so_ts cl' sn₁ sn₂ c₂ hlt hc₂).1 c₁ hc₁
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hsvrs] at hreg
        obtain ⟨hle, heq_sn, hnone⟩ := h.svr_reg_inv k' sn' cl' hreg
        have hne_tw : TxID.tn sn' cl' ≠ tw := fun heq => by
          obtain ⟨rfl, rfl⟩ := TxID.tn.inj heq
          exact (h.cl_wprep_inv cl' kvMap hcl).2.2 k' |>.1 hreg
        refine ⟨by rwa [hsn_eq], ?_, by rw [hwcts, Function.update_of_ne hne_tw]; exact hnone⟩
        intro hsn
        rw [hsn_eq] at hsn
        have hne_c : cl' ≠ cl := fun hEq => by subst hEq; exact hne_tw (by rw [hsn])
        rw [hcls, Function.update_of_ne hne_c]; exact heq_sn hsn
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hsn, h1, h2, h3, hcases⟩ := h.svr_prep_inv k' t pend prep v' hst
        refine ⟨sn', cl', rfl, by rwa [hsn_eq], h1, by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        by_cases hEq : cl' = cl
        · subst hEq
          have htw_eq : TxID.tn sn' cl' = tw := by rw [hsn]
          rcases hcases with ⟨kv', hst_cl, hkv_k', _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩
          · rw [hcl] at hst_cl; cases hst_cl
            have hprep_le : prep ≤ cts :=
              hle_cts k' prep (by rw [hkv_k']; rfl) (by rw [← hsn, hst]; simp)
            refine Or.inr ⟨cts, kvMap, by rw [hcls, Function.update_self], hkv_k', hprep_le,
              by rw [hwcts, htw_eq, Function.update_self], by rw [hcls, Function.update_self]⟩
          · rw [hcl] at hst_cl; cases hst_cl
        · have hne : TxID.tn sn' cl' ≠ tw := fun heq => hEq (TxID.tn.inj heq).2
          rw [hcls, Function.update_of_ne hEq, hwcts, Function.update_of_ne hne]; exact hcases
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hsvrs] at hst
        obtain ⟨hc, hmem, hlc, hcc, hsn_eq'⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
        have hne : t ≠ tw := fun heq => by rw [heq, hnone_tw] at hc; cases hc
        refine ⟨by rw [hwcts, Function.update_of_ne hne]; exact hc,
          (hmem_ord_iff k' t).mpr (Or.inr hmem), by rwa [hsvrs], by rwa [hsvrs], ?_⟩
        intro sn' cl' ht hsn
        rw [hsn_eq] at hsn
        have hne_c : cl' ≠ cl := fun hEq => by subst hEq; exact hne (by rw [ht, hsn])
        rw [hcls, Function.update_of_ne hne_c]; exact hsn_eq' sn' cl' ht hsn
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hsvrs] at hst
        obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
          h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
        refine ⟨sn', cl', rfl, by simpa [hsvrs] using hreg, by rwa [hsn_eq],
          by simpa [hsvrs] using hls, by simpa [hsvrs] using hcs,
          by simpa [hsvrs] using huniq, hown, ?_, ?_⟩
        · intro sn'' cl'' htw_tn hne_c
          refine ⟨fun hsn => by
              rw [hgst_eq]; exact (hnonown sn'' cl'' htw_tn hne_c).1 (hsn_eq cl' ▸ hsn),
            by simpa [hrts] using (hnonown sn'' cl'' htw_tn hne_c).2⟩
        · intro hsn
          rw [hsn_eq] at hsn
          have hne_c : cl' ≠ cl := fun hEq => by
            subst hEq
            obtain ⟨_, _, _, hst_cl, _⟩ := (h.svr_reg_inv k' sn' cl' hreg).2.1 hsn
            rw [hcl] at hst_cl; cases hst_cl
          rw [hgst_eq, hgetView_ne cl' k' hne_c]
          obtain ⟨a, b, c⟩ := hact hsn
          refine ⟨a, b, fun t' ht' => ?_⟩
          have hne_t' : t' ≠ tw := fun heq => htw_not_mem k' (heq ▸ (mem_getView_iff.mp ht').1)
          have hne_tw' : tw' ≠ tw := fun heq =>
            htw_not_mem k' (heq ▸ (h.svr_commit_inv k' tw' c' l' cc' v' rm' hst).2.1)
          rw [hut_congr hne_t', hut_congr hne_tw']
          exact c t' ht'
      cl_idle_inv := fun cl' hidle => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hidle
        · rw [hcls, Function.update_of_ne hEq] at hidle
          have hne : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
            hEq (TxID.tn.inj heq).2
          simpa [hcls, Function.update_of_ne hEq, hwcts, tw, Function.update_of_ne hne, hsvrs]
            using h.cl_idle_inv cl' hidle
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hrtxn
        · rw [hcls, Function.update_of_ne hEq] at hrtxn
          have hne : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
            hEq (TxID.tn.inj heq).2
          simpa [hcls, Function.update_of_ne hEq, hwcts, tw, Function.update_of_ne hne, hsvrs]
            using h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
      cl_wprep_inv := fun cl' kv' hwprep => by
        by_cases hEq : cl' = cl
        · subst hEq; simp [hcls] at hwprep
        · rw [hcls, Function.update_of_ne hEq] at hwprep
          have hne : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
            hEq (TxID.tn.inj heq).2
          simpa [hcls, Function.update_of_ne hEq, hwcts, tw, Function.update_of_ne hne, hsvrs]
            using h.cl_wprep_inv cl' kv' hwprep
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        by_cases hEq : cl' = cl
        · subst hEq
          simp only [hcls, Function.update_self, TxnState.wtxnCommit.injEq] at hwcomm
          obtain ⟨rfl, rfl⟩ := hwcomm
          refine ⟨hne_kv, by simp [hcls, hwcts], by simp [hcls], fun k' v' hkv' => ?_,
            fun k' hkv' => ?_⟩
          · have hk'_some : (kvMap k').isSome := by rw [hkv']; rfl
            obtain ⟨pend, prep, v'', hst⟩ := verState_isPrepared_iff.mp (hall_prep k' hk'_some)
            obtain ⟨sn_p, cl_p, htw_p, _, _, _, _, hcases⟩ :=
              h.svr_prep_inv k' tw pend prep v'' hst
            obtain ⟨_, hcl_p⟩ := TxID.tn.inj htw_p
            subst hcl_p
            have hv_eq : v'' = v' := by
              rcases hcases with ⟨kv'', hst_cl, hkv'', _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩
              · rw [hcl] at hst_cl; cases hst_cl; rw [hkv'] at hkv''; cases hkv''; rfl
              · rw [hcl] at hst_cl; cases hst_cl
            subst hv_eq
            have hprep_le : prep ≤ cts := hle_cts k' prep hk'_some (by simp [hst])
            refine ⟨?_, Or.inl ⟨pend, prep, by simpa [hcls, hsvrs] using hst, hprep_le⟩⟩
            simp only [hcls, Function.update_self]
            exact (hmem_ord_iff k' tw).mpr (Or.inl ⟨rfl, hk'_some⟩)
          · simp only [hcls, Function.update_self, hsvrs]
            cases hst : (s.svrs k').svrState tw with
            | noVer => rfl
            | reg => exact absurd hst ((h.cl_wprep_inv cl' kvMap hcl).2.2 k').1
            | prep p q v'' =>
              obtain ⟨sn_p, cl_p, htw_p, _, _, _, _, hcases⟩ :=
                h.svr_prep_inv k' tw p q v'' hst
              obtain ⟨_, hcl_p⟩ := TxID.tn.inj htw_p
              subst hcl_p
              rcases hcases with ⟨kv'', hst_cl, hkv'', _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩
              · rw [hcl] at hst_cl; cases hst_cl; rw [hkv'] at hkv''; cases hkv''
              · rw [hcl] at hst_cl; cases hst_cl
            | commit _ _ _ _ _ =>
              exact absurd (verState_isCommitted_iff.mpr ⟨_, _, _, _, _, hst⟩)
                ((h.cl_wprep_inv cl' kvMap hcl).2.2 k').2
        · rw [hcls, Function.update_of_ne hEq] at hwcomm
          have hne : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
            hEq (TxID.tn.inj heq).2
          obtain ⟨h1, h2, h3, hsome, hnone⟩ := h.cl_wcommit_inv cl' cts' kv' hwcomm
          refine ⟨h1, by simpa [hcls, Function.update_of_ne hEq, hwcts, tw,
            Function.update_of_ne hne] using h2,
            by simpa [hcls, Function.update_of_ne hEq] using h3, fun k' v' hkv' => ?_,
            fun k' hkv' => by simpa [hcls, Function.update_of_ne hEq, hsvrs] using hnone k' hkv'⟩
          obtain ⟨hmem, hst'⟩ := hsome k' v' hkv'
          exact ⟨by simpa [hcls, Function.update_of_ne hEq] using
            (hmem_ord_iff k' _).mpr (Or.inr hmem),
            by simpa [hcls, Function.update_of_ne hEq, hsvrs] using hst'⟩
      ctsOrder_t0 := fun k' => (hmem_ord_iff k' .t0).mpr (Or.inr (h.ctsOrder_t0 k'))
      ctsOrder_mem := fun k' t ht => by
        rcases (hmem_ord_iff k' t).mp ht with ⟨rfl, hk'⟩ | hmem
        · exact ⟨by simp [hwcts, tw], Or.inl (by simpa [hsvrs] using hall_prep k' hk')⟩
        · have hne : t ≠ tw := fun heq => htw_not_mem k' (heq ▸ hmem)
          obtain ⟨hsome, hpc⟩ := h.ctsOrder_mem k' t hmem
          exact ⟨by rw [hwcts, Function.update_of_ne hne]; exact hsome, by rwa [hsvrs]⟩
      ctsOrder_sorted := fun k' => by
        rw [hord, extendCtsOrder_apply]
        have hpw_s' : (s.ctsOrder k').Pairwise
            (fun a b => uniqueTSOf s'.wtxnCts a < uniqueTSOf s'.wtxnCts b) := by
          refine (h.ctsOrder_sorted k').imp_of_mem ?_
          intro a b ha hb hlt
          have hna : a ≠ tw := fun heq => htw_not_mem k' (heq ▸ ha)
          have hnb : b ≠ tw := fun heq => htw_not_mem k' (heq ▸ hb)
          rwa [hut_congr hna, hut_congr hnb]
        split_ifs with hk'
        · rw [← hwcts]
          exact pairwise_insertByUT hpw_s' (hut_ne_tw k')
        · exact hpw_s' }

/-- Preservation of `EPPInv` under `commitWrite`. -/
theorem eppInv_step_commitWrite {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key}
    (h : EPPInv initVal s) (htr : eppTr s (.commitWrite cl sn k) s') :
    EPPInv initVal s' := by
  classical
  obtain ⟨cts, kvMap, pendTs, prepTs, v, lst', hcl, hk_some, rfl, hprep, hnext,
    hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_commitWrite_iff).mp htr
  let tw : TxID ClientID := TxID.tn (s.cls cl).clSn cl
  let svrClock' : ℕ := max (s.svrs k).svrClock (s.cls cl).clClock + 1
  have htw_ne_t0 : tw ≠ .t0 := by simp [tw]
  have hclk_gt : (s.svrs k).svrClock < svrClock' := Nat.lt_succ_of_le (le_max_left _ _)
  have hlst_le_lst' : (s.svrs k).lst ≤ lst' := by
    rcases hnext.min_or_clock with ⟨t', _, prep', v', _, hst', rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨_, _, _, _, _, _, hlst_le, _⟩ := h.svr_prep_inv k t' lst' prep' v' hst'
      exact hlst_le
    · exact le_trans (h.ts_chain cl k).2.2 hclk_gt.le
  have hlst'_le_clk' : lst' ≤ svrClock' := by
    rcases hnext.min_or_clock with ⟨t', _, prep', v', _, hst', rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨_, _, _, _, hp_lt, hq_le, _, _⟩ := h.svr_prep_inv k t' lst' prep' v' hst'
      omega
    · exact le_rfl
  obtain ⟨_, htw_cts, _, hwc_some, _⟩ := h.cl_wcommit_inv cl cts kvMap hcl
  obtain ⟨v_kv, hv_kv⟩ := Option.isSome_iff_exists.mp hk_some
  obtain ⟨htw_mem, hwc_k⟩ := hwc_some k v_kv hv_kv
  have hv_eq : v = v_kv := by
    rcases hwc_k with ⟨p, q, hst, _⟩ | ⟨_, _, _, hst⟩
    · rw [hprep] at hst; cases hst; rfl
    · rw [hprep] at hst; cases hst
  subst hv_eq
  have hsvr_k : (s'.svrs k).svrState =
      Function.update (s.svrs k).svrState tw (.commit cts lst' svrClock' v (fun _ => none)) := by
    rw [hsvrs.at_key]
  have hlst_mono : ∀ k', (s.svrs k').lst ≤ (s'.svrs k').lst := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; rw [hsvrs.at_key]; exact hlst_le_lst'
    · rw [hsvrs.of_ne k' hk']
  have hclk_mono : ∀ k', (s.svrs k').svrClock ≤ (s'.svrs k').svrClock := fun k' => by
    by_cases hk' : k' = k
    · subst hk'; rw [hsvrs.at_key]; exact hclk_gt.le
    · rw [hsvrs.of_ne k' hk']
  have hgetView_eq : ∀ cl' k', getView s' cl' k' = getView s cl' k' := fun cl' k' => by
    ext x; simp [mem_getView_iff, hord, hwcts, hcls]
  refine
    { ts_chain := fun cl' k' => by
        rw [hcls]
        refine ⟨(h.ts_chain cl' k').1, le_trans (h.ts_chain cl' k').2.1 (hlst_mono k'), ?_⟩
        by_cases hk' : k' = k
        · subst hk'; rw [hsvrs.at_key]; exact hlst'_le_clk'
        · rw [hsvrs.of_ne k' hk']; exact (h.ts_chain cl' k').2.2
      svr_t0 := fun k' => by
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne htw_ne_t0.symm]; exact h.svr_t0 k'
        · rw [hsvrs.of_ne k' hk']; exact h.svr_t0 k'
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k' sn' cl' hlt => by
        rw [hcls] at hlt
        by_cases hk' : k' = k
        · subst hk'
          have hne : TxID.tn sn' cl' ≠ tw := fun heq => by
            obtain ⟨rfl, rfl⟩ := TxID.tn.inj heq
            exact Nat.lt_irrefl _ hlt
          rw [hsvr_k, Function.update_of_ne hne]; exact h.future_noVer k' sn' cl' hlt
        · rw [hsvrs.of_ne k' hk']; exact h.future_noVer k' sn' cl' hlt
      wtxnCts_inv := by simpa [hcls, hwcts, hrts, hord] using h.wtxnCts_inv
      rtxnRts_inv := by simpa [hcls, hrts] using h.rtxnRts_inv
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
      svr_reg_inv := fun k' sn' cl' hreg => by
        rw [hcls, hwcts]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hreg
          have hne : TxID.tn sn' cl' ≠ tw := fun heq => by
            rw [heq, Function.update_self] at hreg; cases hreg
          rw [Function.update_of_ne hne] at hreg
          exact h.svr_reg_inv k' sn' cl' hreg
        · rw [hsvrs.of_ne k' hk'] at hreg; exact h.svr_reg_inv k' sn' cl' hreg
      svr_prep_inv := fun k' t pend prep v' hst => by
        rw [hcls, hwcts]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          have hne : t ≠ tw := fun heq => by rw [heq, Function.update_self] at hst; cases hst
          rw [Function.update_of_ne hne] at hst
          obtain ⟨sn', cl', rfl, h1, h2, h3, _, h5⟩ := h.svr_prep_inv k' t pend prep v' hst
          refine ⟨sn', cl', rfl, h1, h2, le_trans h3 (hclk_mono k'), ?_, h5⟩
          rw [hsvrs.at_key]
          exact hnext.le_pending _ pend prep v' hne hst
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨sn', cl', rfl, h1, h2, h3, h4, h5⟩ := h.svr_prep_inv k' t pend prep v' hst
          exact ⟨sn', cl', rfl, h1, h2, le_trans h3 (hclk_mono k'),
            by rw [hsvrs.of_ne k' hk']; exact h4, h5⟩
      svr_commit_inv := fun k' t c' l' cc' v' rm' hst => by
        rw [hcls, hwcts, hord]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          by_cases hEq : t = tw
          · subst hEq
            rw [Function.update_self] at hst
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hst
            refine ⟨htw_cts, htw_mem, by rw [hsvrs.at_key], by rw [hsvrs.at_key], ?_⟩
            intro sn' cl' ht _
            obtain ⟨rfl, rfl⟩ := TxID.tn.inj ht
            exact ⟨kvMap, hcl, hv_kv, le_trans (h.ts_chain cl k').2.1 hlst_le_lst'⟩
          · rw [Function.update_of_ne hEq] at hst
            obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
            exact ⟨h1, h2, le_trans h3 (hlst_mono k'), le_trans h4 (hclk_mono k'), h5⟩
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨h1, h2, h3, h4, h5⟩ := h.svr_commit_inv k' t c' l' cc' v' rm' hst
          exact ⟨h1, h2, le_trans h3 (hlst_mono k'), le_trans h4 (hclk_mono k'), h5⟩
      readermap_inv := fun k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm' => by
        rw [hcls, hrts, hwcts]
        by_cases hk' : k' = k
        · subst hk'
          rw [hsvr_k] at hst
          by_cases hEq : tw' = tw
          · rw [hEq, Function.update_self] at hst
            obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hst
            simp at hrm'
          · rw [Function.update_of_ne hEq] at hst
            obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
              h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
            have htr_ne : TxID.tn sn' cl' ≠ tw := fun heq => by rw [heq, hprep] at hreg; cases hreg
            refine ⟨sn', cl', rfl, by rw [hsvr_k, Function.update_of_ne htr_ne]; exact hreg,
              hle, le_trans hls (hlst_mono k'), le_trans hcs (hclk_mono k'), ?_, hown, hnonown,
              fun hsn => by
                obtain ⟨a, b, c⟩ := hact hsn
                exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
            intro tw'' c'' l'' cc'' v'' rm'' hst'' hsome
            rw [hsvr_k] at hst''
            by_cases hEq2 : tw'' = tw
            · rw [hEq2, Function.update_self] at hst''
              obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hst''
              simp at hsome
            · rw [Function.update_of_ne hEq2] at hst''
              exact huniq tw'' c'' l'' cc'' v'' rm'' hst'' hsome
        · rw [hsvrs.of_ne k' hk'] at hst
          obtain ⟨sn', cl', rfl, hreg, hle, hls, hcs, huniq, hown, hnonown, hact⟩ :=
            h.readermap_inv k' tw' c' l' cc' v' rm' tr' ls' cs' hst hrm'
          refine ⟨sn', cl', rfl, by rw [hsvrs.of_ne k' hk']; exact hreg, hle,
            le_trans hls (hlst_mono k'), le_trans hcs (hclk_mono k'),
            by simpa [hsvrs.of_ne k' hk'] using huniq, hown, hnonown, fun hsn => by
              obtain ⟨a, b, c⟩ := hact hsn
              exact ⟨a, b, fun t' ht' => c t' (hgetView_eq cl' k' ▸ ht')⟩⟩
      cl_idle_inv := fun cl' hidle => by
        rw [hcls] at hidle
        obtain ⟨hnone, hnv⟩ := h.cl_idle_inv cl' hidle
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hidle; cases hidle
        have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne hne_tw]; exact hnv k'
        · rw [hsvrs.of_ne k' hk']; exact hnv k'
      cl_rtxn_inv := fun cl' clk' keys' kv' hrtxn => by
        rw [hcls] at hrtxn
        obtain ⟨hkeys', hnone, hkv⟩ := h.cl_rtxn_inv cl' clk' keys' kv' hrtxn
        refine ⟨hkeys', by rwa [hcls, hwcts], fun k' v' hkv' => ?_⟩
        obtain ⟨hk_in', hgst_lt, tw', c', l', cc', rm', ls', cs', hst', hrm'⟩ := hkv k' v' hkv'
        refine ⟨hk_in', by rwa [hcls], tw', c', l', cc', rm', ls', cs', ?_, by rwa [hcls]⟩
        by_cases hk' : k' = k
        · subst hk'
          have hne : tw' ≠ tw := fun heq => by rw [heq, hprep] at hst'; cases hst'
          rw [hsvr_k, Function.update_of_ne hne]; exact hst'
        · rw [hsvrs.of_ne k' hk']; exact hst'
      cl_wprep_inv := fun cl' kv' hwprep => by
        rw [hcls] at hwprep
        obtain ⟨hne_kv, hnone, hst_k⟩ := h.cl_wprep_inv cl' kv' hwprep
        have hne_cl : cl' ≠ cl := fun hEq => by subst hEq; rw [hcl] at hwprep; cases hwprep
        have hne_tw : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq =>
          hne_cl (TxID.tn.inj heq).2
        refine ⟨hne_kv, by rwa [hcls, hwcts], fun k' => ?_⟩
        rw [hcls]
        by_cases hk' : k' = k
        · subst hk'; rw [hsvr_k, Function.update_of_ne hne_tw]; exact hst_k k'
        · rw [hsvrs.of_ne k' hk']; exact hst_k k'
      cl_wcommit_inv := fun cl' cts' kv' hwcomm => by
        rw [hcls] at hwcomm
        obtain ⟨hne_kv, hc, hclk_eq, hsome, hnone⟩ := h.cl_wcommit_inv cl' cts' kv' hwcomm
        refine ⟨hne_kv, by rwa [hcls, hwcts], by rwa [hcls], fun k' v' hkv' => ?_,
          fun k' hkv' => ?_⟩
        · obtain ⟨hmem, hst'⟩ := hsome k' v' hkv'
          refine ⟨by rwa [hcls, hord], ?_⟩
          rw [hcls]
          by_cases hk' : k' = k
          · subst hk'
            by_cases hEq : TxID.tn (s.cls cl').clSn cl' = tw
            · rw [hsvr_k, hEq, Function.update_self]
              have hcl_eq : cl' = cl := (TxID.tn.inj hEq).2
              subst hcl_eq
              rw [hcl] at hwcomm
              obtain ⟨rfl, rfl⟩ := TxnState.wtxnCommit.inj hwcomm
              rw [hv_kv] at hkv'; cases hkv'
              exact Or.inr ⟨lst', svrClock', fun _ => none, rfl⟩
            · rw [hsvr_k, Function.update_of_ne hEq]; exact hst'
          · rw [hsvrs.of_ne k' hk']; exact hst'
        · rw [hcls]
          have hnv := hnone k' hkv'
          by_cases hk' : k' = k
          · subst hk'
            have hne : TxID.tn (s.cls cl').clSn cl' ≠ tw := fun heq => by
              rw [heq, hprep] at hnv; cases hnv
            rw [hsvr_k, Function.update_of_ne hne]; exact hnv
          · rw [hsvrs.of_ne k' hk']; exact hnv
      ctsOrder_t0 := by simpa [hord] using h.ctsOrder_t0
      ctsOrder_mem := fun k' t ht => by
        rw [hord] at ht
        obtain ⟨hsome, hpc⟩ := h.ctsOrder_mem k' t ht
        refine ⟨by rwa [hwcts], ?_⟩
        by_cases hk' : k' = k
        · subst hk'
          by_cases hEq : t = tw
          · rw [hsvr_k, hEq, Function.update_self]; exact Or.inr (by simp)
          · rw [hsvr_k, Function.update_of_ne hEq]; exact hpc
        · rw [hsvrs.of_ne k' hk']; exact hpc
      ctsOrder_sorted := by simpa [hord, hwcts] using h.ctsOrder_sorted }

/-- Preservation of `EPPInv` under `clWriteDone`. -/
theorem eppInv_step_clWriteDone {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ}
    (h : EPPInv initVal s) (htr : eppTr s (.clWriteDone cl sn) s') :
    EPPInv initVal s' := by
  obtain ⟨cts, kvMap, hcl, rfl, hall_comm, hcls, hsvrs, hrts, hwcts, hord⟩ :=
    (eppTr_clWriteDone_iff).mp htr
  obtain ⟨_, htw_cts, htw_clk, _, _⟩ := h.cl_wcommit_inv cl cts kvMap hcl
  have hgst_eq : ∀ cl', (s'.cls cl').gst = (s.cls cl').gst := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hsn_mono : ∀ cl', (s.cls cl').clSn ≤ (s'.cls cl').clSn := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl <;> simp [hEq]
  have hclk_mono : ∀ cl', (s.cls cl').clClock ≤ (s'.cls cl').clClock := fun cl' => by
    rw [hcls]; by_cases hEq : cl' = cl
    · subst hEq; simp; omega
    · simp [hEq]
  have hclk_gt : (s.cls cl).clClock < (s'.cls cl).clClock := by
    rw [hcls, Function.update_self]; simp; omega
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
        rw [hsvrs, hgst_eq]
        by_cases hEq : cl' = cl
        · subst hEq
          rw [hcls, Function.update_self]
          dsimp only
          cases hkv : kvMap k' with
          | none => exact h.ts_chain cl' k'
          | some v' =>
            obtain ⟨c', lc', cc', v'', rm', hst'⟩ :=
              verState_isCommitted_iff.mp (hall_comm k' (by rw [hkv]; rfl))
            rw [hst']
            obtain ⟨_, _, hlc_le, _, hsn_eq'⟩ := h.svr_commit_inv k' _ c' lc' cc' v'' rm' hst'
            obtain ⟨_, _, _, hlm_le⟩ := hsn_eq' _ cl' rfl rfl
            exact ⟨le_trans (h.ts_chain cl' k').1 hlm_le, hlc_le, (h.ts_chain cl' k').2.2⟩
        · rw [hcls, Function.update_of_ne hEq]; exact h.ts_chain cl' k'
      svr_t0 := by simpa [hsvrs] using h.svr_t0
      hist_t0 := by simpa [hwcts, hrts] using h.hist_t0
      future_noVer := fun k' sn' cl' hlt => by
        rw [hsvrs]; exact h.future_noVer k' sn' cl' (lt_of_le_of_lt (hsn_mono cl') hlt)
      wtxnCts_inv := fun sn' cl' c hc => by
        rw [hwcts] at hc
        obtain ⟨h1, hle, heq_sn, hlt_sn, hmem, hnr⟩ := h.wtxnCts_inv sn' cl' c hc
        refine ⟨h1, le_trans hle (hsn_mono cl'), ?_, ?_, by simpa [hord] using hmem,
          by simpa [hrts] using hnr⟩
        · intro hsn
          have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inr (by rw [hc]; rfl))
          rw [hcls, Function.update_of_ne hne] at hsn ⊢
          exact heq_sn hsn
        · intro hlt
          by_cases hEq : cl' = cl
          · subst hEq
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · rw [htw_cts] at hc; cases hc; omega
            · exact lt_of_lt_of_le (hlt_sn hlt') (hclk_mono cl')
          · rw [hcls, Function.update_of_ne hEq] at hlt ⊢
            exact hlt_sn hlt
      rtxnRts_inv := fun sn' cl' r hr => by
        rw [hrts] at hr
        obtain ⟨hlt, hclk, hgst⟩ := h.rtxnRts_inv sn' cl' r hr
        exact ⟨lt_of_lt_of_le hlt (hsn_mono cl'), lt_of_lt_of_le hclk (hclk_mono cl'),
          by rwa [hgst_eq]⟩
      past_so_ts := by simpa [hwcts, hrts] using h.past_so_ts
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
          rcases hcases with ⟨_, hst_cl, _, _, _⟩ | ⟨_, kv', hst_cl, hkv', _, _, _⟩
          · rw [hcl] at hst_cl; cases hst_cl
          · rw [hcl] at hst_cl; cases hst_cl
            have hcomm := hall_comm k' (by rw [hkv']; rfl)
            obtain ⟨_, _, _, _, _, hst_c⟩ := verState_isCommitted_iff.mp hcomm
            rw [← hsn, hst] at hst_c; cases hst_c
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
          refine ⟨fun hsn => ?_, by simpa [hrts] using (hnonown sn'' cl'' htw_tn hne_c).2⟩
          have hne : cl' ≠ cl := hne_cl_of_sn_eq hsn (Or.inl ⟨k', by rw [hreg]; simp⟩)
          rw [hcls, Function.update_of_ne hne] at hsn ⊢
          exact (hnonown sn'' cl'' htw_tn hne_c).1 hsn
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
