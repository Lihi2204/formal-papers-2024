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

public import Papers.arxiv_2411_07049.Protocol

/-!
# Eiger-PORT+ Invariant Definitions, Base Case, and Causal View Closedness

Defines the inductive invariant `EPPInv` covering all five invariant categories of Section 4.4
(`subsubsec:invariants-ep+`) of `arXiv:2411.07049`, proves the initial-state base case
`eppInv_init`, and derives the view well-formedness (`viewWf`), read-your-writes (`RYW`),
and causal closedness (`canCommitTCCv`, Equation `eq:closedness`) consequences from `EPPInv`.

## Main definitions

* `EPPInv`: Inductive state invariant for `EPP`.

## Main results

* `eppInv_init`: `EPPInv` holds on `eppInitConfig`.
* `EPPInv.views_wf`: Every client's reconstructed view is well-formed (in-bounds and atomic).
* `EPPInv.views_ryw`: Every client's reconstructed view satisfies read-your-writes.
* `EPPInv.causal_path_from_write`: Causal path characterization along `(SO ∪ WR_K)⁺`.
* `EPPInv.views_closed`: Every client's reconstructed view satisfies `canCommitTCCv`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Inductive invariant of the Eiger-PORT+ protocol `EPP`, unifying the five invariant categories
of Section 4.4 (`subsubsec:invariants-ep+`). -/
structure EPPInv [LinearOrder ClientID] (initVal : Key → Val)
    (s : GlobalConf Key Val ClientID) : Prop where
  /-- Timestamp chain invariant: `gst ≤ lst_map ≤ lst ≤ svr_clock`. -/
  ts_chain : ∀ cl k,
    (s.cls cl).gst ≤ (s.cls cl).lstMap k ∧
    (s.cls cl).lstMap k ≤ (s.svrs k).lst ∧
    (s.svrs k).lst ≤ (s.svrs k).svrClock
  /-- The initial transaction `t0` remains committed with value `initVal k` on every server. -/
  svr_t0 : ∀ k, ∃ rm, (s.svrs k).svrState .t0 = .commit 0 0 0 (initVal k) rm
  /-- History-variable boundary conditions at `t0`. -/
  hist_t0 : s.wtxnCts .t0 = some 0 ∧ s.rtxnRts .t0 = none
  /-- Future transactions strictly beyond `clSn` are untouched (`noVer`) on every server. -/
  future_noVer : ∀ k sn cl, (s.cls cl).clSn < sn → (s.svrs k).svrState (.tn sn cl) = .noVer
  /-- Invariants on client-committed write transactions in `wtxnCts`. -/
  wtxnCts_inv : ∀ sn cl c, s.wtxnCts (.tn sn cl) = some c →
    1 ≤ c ∧
    sn ≤ (s.cls cl).clSn ∧
    (sn = (s.cls cl).clSn →
      ∃ kv, (s.cls cl).clState = .wtxnCommit c kv ∧ (s.cls cl).clClock = c + 1) ∧
    (sn < (s.cls cl).clSn → c < (s.cls cl).clClock) ∧
    (∃ k, TxID.tn sn cl ∈ s.ctsOrder k) ∧
    s.rtxnRts (.tn sn cl) = none
  /-- Invariants on committed read-only transactions in `rtxnRts`. -/
  rtxnRts_inv : ∀ sn cl r, s.rtxnRts (.tn sn cl) = some r →
    sn < (s.cls cl).clSn ∧
    r < (s.cls cl).clClock ∧
    r ≤ (s.cls cl).gst
  /-- Session-order timestamp monotonicity into committed writes (`SO` edges). -/
  past_so_ts : ∀ cl sn₁ sn₂ c₂, sn₁ < sn₂ → s.wtxnCts (.tn sn₂ cl) = some c₂ →
    (∀ c₁, s.wtxnCts (.tn sn₁ cl) = some c₁ → c₁ < c₂) ∧
    (∀ r₁, s.rtxnRts (.tn sn₁ cl) = some r₁ → r₁ < c₂)
  /-- Registered read states on servers belong to active or past non-write transactions. -/
  svr_reg_inv : ∀ k sn cl, (s.svrs k).svrState (.tn sn cl) = .reg →
    sn ≤ (s.cls cl).clSn ∧
    (sn = (s.cls cl).clSn →
      ∃ clk keys kv, (s.cls cl).clState = .rtxnInProg clk keys kv ∧ k ∈ keys) ∧
    s.wtxnCts (.tn sn cl) = none
  /-- Prepared write states on servers belong to active write transactions with bounded timestamps.
  -/
  svr_prep_inv : ∀ k t pend prep v, (s.svrs k).svrState t = .prep pend prep v →
    ∃ sn cl,
      t = .tn sn cl ∧
      sn = (s.cls cl).clSn ∧
      pend < prep ∧
      prep ≤ (s.svrs k).svrClock ∧
      (s.svrs k).lst ≤ pend ∧
      ((∃ kv, (s.cls cl).clState = .wtxnPrep kv ∧ kv k = some v ∧
          (s.cls cl).clClock < prep ∧ s.wtxnCts t = none) ∨
       (∃ cts kv, (s.cls cl).clState = .wtxnCommit cts kv ∧ kv k = some v ∧
          prep ≤ cts ∧ s.wtxnCts t = some cts ∧ (s.cls cl).clClock = cts + 1))
  /-- Committed write states on servers agree with `wtxnCts`, `ctsOrder`, and server timestamps. -/
  svr_commit_inv : ∀ k t cts lc cc v rm, (s.svrs k).svrState t = .commit cts lc cc v rm →
    s.wtxnCts t = some cts ∧
    t ∈ s.ctsOrder k ∧
    lc ≤ (s.svrs k).lst ∧
    cc ≤ (s.svrs k).svrClock ∧
    (∀ sn cl, t = .tn sn cl → sn = (s.cls cl).clSn →
      ∃ kv, (s.cls cl).clState = .wtxnCommit cts kv ∧ kv k = some v ∧
        (s.cls cl).lstMap k ≤ lc)
  /-- Readermap consistency: unique read version per `(k, tr)`, causal timestamp bounds, and
  maximality in `getView` while the read transaction is active. -/
  readermap_inv : ∀ k tw cts lc cc v rm tr ls cs,
    (s.svrs k).svrState tw = .commit cts lc cc v rm →
    rm tr = some (ls, cs) →
    ∃ sn cl,
      tr = .tn sn cl ∧
      (s.svrs k).svrState tr = .reg ∧
      sn ≤ (s.cls cl).clSn ∧
      ls ≤ (s.svrs k).lst ∧
      cs ≤ (s.svrs k).svrClock ∧
      (∀ tw' c' l' cc' v' rm',
        (s.svrs k).svrState tw' = .commit c' l' cc' v' rm' →
        (rm' tr).isSome → tw' = tw) ∧
      (∀ sn', tw = .tn sn' cl → sn' < sn) ∧
      (∀ sn' cl', tw = .tn sn' cl' → cl' ≠ cl →
        (sn = (s.cls cl).clSn → cts ≤ (s.cls cl).gst) ∧
        (∀ rts, s.rtxnRts tr = some rts → cts ≤ rts)) ∧
      (sn = (s.cls cl).clSn →
        (s.cls cl).gst ≤ ls ∧
        (s.cls cl).gst < cs ∧
        ∀ t' ∈ getView s cl k, uniqueTSOf s.wtxnCts t' ≤ uniqueTSOf s.wtxnCts tw)
  /-- Client control-state consistency for `idle`. -/
  cl_idle_inv : ∀ cl, (s.cls cl).clState = .idle →
    s.wtxnCts (.tn (s.cls cl).clSn cl) = none ∧
    ∀ k, (s.svrs k).svrState (.tn (s.cls cl).clSn cl) = .noVer
  /-- Client control-state consistency for `rtxnInProg`. -/
  cl_rtxn_inv : ∀ cl clk keys kv, (s.cls cl).clState = .rtxnInProg clk keys kv →
    keys.Nonempty ∧
    s.wtxnCts (.tn (s.cls cl).clSn cl) = none ∧
    ∀ k v, kv k = some v →
      k ∈ keys ∧
      (s.cls cl).gst < (s.cls cl).clClock ∧
      ∃ tw cts lc cc rm ls cs,
        (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
        rm (.tn (s.cls cl).clSn cl) = some (ls, cs)
  /-- Client control-state consistency for `wtxnPrep`. -/
  cl_wprep_inv : ∀ cl kv, (s.cls cl).clState = .wtxnPrep kv →
    (∃ k, (kv k).isSome) ∧
    s.wtxnCts (.tn (s.cls cl).clSn cl) = none ∧
    ∀ k, (s.svrs k).svrState (.tn (s.cls cl).clSn cl) ≠ .reg ∧
      ¬ ((s.svrs k).svrState (.tn (s.cls cl).clSn cl)).isCommitted
  /-- Client control-state consistency for `wtxnCommit`. -/
  cl_wcommit_inv : ∀ cl cts kv, (s.cls cl).clState = .wtxnCommit cts kv →
    (∃ k, (kv k).isSome) ∧
    s.wtxnCts (.tn (s.cls cl).clSn cl) = some cts ∧
    (s.cls cl).clClock = cts + 1 ∧
    (∀ k v, kv k = some v →
      TxID.tn (s.cls cl).clSn cl ∈ s.ctsOrder k ∧
      ((∃ p q, (s.svrs k).svrState (.tn (s.cls cl).clSn cl) = .prep p q v ∧ q ≤ cts) ∨
       (∃ lc cc rm, (s.svrs k).svrState (.tn (s.cls cl).clSn cl) = .commit cts lc cc v rm))) ∧
    (∀ k, kv k = none → (s.svrs k).svrState (.tn (s.cls cl).clSn cl) = .noVer)
  /-- `t0` always appears in `ctsOrder k`. -/
  ctsOrder_t0 : ∀ k, TxID.t0 ∈ s.ctsOrder k
  /-- Every entry in `ctsOrder k` has a commit timestamp in `wtxnCts` and is prepared or committed
  on server `k`. -/
  ctsOrder_mem : ∀ k t, t ∈ s.ctsOrder k →
    (s.wtxnCts t).isSome ∧
    (((s.svrs k).svrState t).isPrepared ∨ ((s.svrs k).svrState t).isCommitted)
  /-- `ctsOrder k` is strictly sorted by `uniqueTSOf s.wtxnCts`. -/
  ctsOrder_sorted : ∀ k,
    (s.ctsOrder k).Pairwise (fun a b => uniqueTSOf s.wtxnCts a < uniqueTSOf s.wtxnCts b)

section BasicConsequences

variable [LinearOrder ClientID] {initVal : Key → Val} {s : GlobalConf Key Val ClientID}

/-- `EPPInv` holds on the initial configuration `eppInitConfig initVal`. -/
theorem eppInv_init (initVal : Key → Val) :
    EPPInv initVal (eppInitConfig (ClientID := ClientID) initVal) where
  ts_chain := fun _ _ => ⟨by simp, by simp, by simp⟩
  svr_t0 := fun k => ⟨fun _ => none, by simp⟩
  hist_t0 := by simp
  future_noVer := fun _ _ _ _ => by simp
  wtxnCts_inv := fun _ _ _ h => by simp at h
  rtxnRts_inv := fun _ _ _ h => by simp at h
  past_so_ts := fun _ _ _ _ _ h => by simp at h
  svr_reg_inv := fun _ _ _ h => by simp at h
  svr_prep_inv := fun k t _ _ _ h => by
    cases t <;> simp at h
  svr_commit_inv := fun k t cts lc cc v rm h => by
    cases t with
    | t0 =>
      simp only [eppInitConfig_svrs, ↓reduceIte, VerState.commit.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨by simp, by simp, by simp, by simp, fun _ _ ht _ => by cases ht⟩
    | tn _ _ => simp at h
  readermap_inv := fun k t _ _ _ _ rm _ _ _ h hrm => by
    cases t with
    | t0 =>
      simp only [eppInitConfig_svrs, ↓reduceIte, VerState.commit.injEq] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      simp at hrm
    | tn _ _ => simp at h
  cl_idle_inv := fun _ _ => ⟨by simp, fun _ => by simp⟩
  cl_rtxn_inv := fun _ _ _ _ h => by simp at h
  cl_wprep_inv := fun _ _ h => by simp at h
  cl_wcommit_inv := fun _ _ _ h => by simp at h
  ctsOrder_t0 := fun _ => by simp
  ctsOrder_mem := fun k t ht => by
    simp only [eppInitConfig_ctsOrder, List.mem_singleton] at ht
    subst ht
    exact ⟨by simp, Or.inr (by simp)⟩
  ctsOrder_sorted := fun _ => by simp

/-- In any `EPPInv` state, `ctsOrder k` has no duplicate transaction IDs. -/
theorem EPPInv.ctsOrder_nodup (h : EPPInv initVal s) (k : Key) :
    (s.ctsOrder k).Nodup :=
  (h.ctsOrder_sorted k).imp fun {a b} hlt (heq : a = b) => ne_of_lt hlt (heq ▸ rfl)

/-- In any `EPPInv` state, index `0` of `ctsOrder k` is `t0` (and `ctsOrder k` is nonempty). -/
theorem EPPInv.ctsOrder_getElem_zero (h : EPPInv initVal s) (k : Key) :
    ∃ hlen : 0 < (s.ctsOrder k).length, (s.ctsOrder k)[0] = .t0 := by
  have ht0 := h.ctsOrder_t0 k
  cases hlist : s.ctsOrder k with
  | nil => simp [hlist] at ht0
  | cons x xs =>
    refine ⟨by simp, ?_⟩
    rcases List.mem_cons.mp (hlist ▸ ht0) with rfl | hxs
    · rfl
    · have hpw := hlist ▸ h.ctsOrder_sorted k
      rw [List.pairwise_cons] at hpw
      have hlt := hpw.1 .t0 hxs
      rw [uniqueTSOf_t0] at hlt
      exact absurd hlt (not_lt_bot)

/-- In any `EPPInv` state, `uniqueTSOf s.wtxnCts` is strictly order-preserving along indices of
`ctsOrder k`. -/
theorem EPPInv.ctsOrder_ut_strictMono (h : EPPInv initVal s) (k : Key)
    {i j : ℕ} (hi : i < (s.ctsOrder k).length) (hj : j < (s.ctsOrder k).length) (hij : i < j) :
    uniqueTSOf s.wtxnCts (s.ctsOrder k)[i] < uniqueTSOf s.wtxnCts (s.ctsOrder k)[j] :=
  List.pairwise_iff_getElem.mp (h.ctsOrder_sorted k) i j hi hj hij

/-- In any `EPPInv` state, `uniqueTSOf s.wtxnCts` is monotone along indices of `ctsOrder k`. -/
theorem EPPInv.ctsOrder_ut_le_iff (h : EPPInv initVal s) (k : Key)
    {i j : ℕ} (hi : i < (s.ctsOrder k).length) (hj : j < (s.ctsOrder k).length) :
    uniqueTSOf s.wtxnCts (s.ctsOrder k)[i] ≤ uniqueTSOf s.wtxnCts (s.ctsOrder k)[j] ↔ i ≤ j := by
  constructor
  · intro hle
    by_contra hgt
    exact not_le_of_gt (h.ctsOrder_ut_strictMono k hj hi (Nat.lt_of_not_ge hgt)) hle
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h.ctsOrder_ut_strictMono k hi hj hlt).le

/-- In any `EPPInv` state, every transaction in `getView s cl k` is already committed on server `k`
when `cl` is in `rtxnInProg`. -/
theorem EPPInv.getView_committed_of_rtxn (h : EPPInv initVal s)
    {cl : ClientID} {clk : ℕ} {keys : Finset Key} {kv : Key → Option Val}
    (hcl : (s.cls cl).clState = .rtxnInProg clk keys kv)
    {k : Key} {t : TxID ClientID} (ht : t ∈ getView s cl k) :
    ∃ c l cc v rm, (s.svrs k).svrState t = .commit c l cc v rm ∧
      s.wtxnCts t = some c ∧ (c ≤ (s.cls cl).gst ∨ isWriter cl t) := by
  obtain ⟨hmem, hvis⟩ := mem_getView_iff.mp ht
  obtain ⟨_, hpc⟩ := h.ctsOrder_mem k t hmem
  rcases hpc with hprep | hcomm
  · exfalso
    obtain ⟨pend, prep, v, hst⟩ := verState_isPrepared_iff.mp hprep
    obtain ⟨sn, cl', rfl, hsn, hpend_lt, _, hlst_le, hcases⟩ := h.svr_prep_inv k t pend prep v hst
    rcases hvis with ⟨c, hc, hle⟩ | hwr
    · rcases hcases with ⟨_, _, _, _, hnone⟩ | ⟨cts, _, _, _, hprep_le, hcts, _⟩
      · rw [hnone] at hc; cases hc
      · rw [hcts] at hc; cases hc
        have hchain := h.ts_chain cl k
        omega
    · simp only [isWriter_tn] at hwr
      subst hwr
      rcases hcases with ⟨_, hst_cl, _, _, _⟩ | ⟨_, _, hst_cl, _, _, _, _⟩ <;>
        rw [hcl] at hst_cl <;> cases hst_cl
  · obtain ⟨c, l, cc, v, rm, hst⟩ := verState_isCommitted_iff.mp hcomm
    obtain ⟨hc, _, _, _, _⟩ := h.svr_commit_inv k t c l cc v rm hst
    refine ⟨c, l, cc, v, rm, hst, hc, ?_⟩
    rcases hvis with ⟨c', hc', hle⟩ | hwr
    · rw [hc] at hc'; cases hc'; exact Or.inl hle
    · exact Or.inr hwr

/-- In any `EPPInv` state, if `t = tn sn cl'` is prepared on `k` with `prep ≤ cts`, then
`gst cl < cts` for every client `cl`. -/
theorem EPPInv.gst_lt_cts_of_prep (h : EPPInv initVal s) {cl cl' : ClientID} {sn : ℕ}
    {k : Key} {pend prep : ℕ} {v : Val} {cts : ℕ}
    (hst : (s.svrs k).svrState (.tn sn cl') = .prep pend prep v)
    (hprep_le : prep ≤ cts) :
    (s.cls cl).gst < cts := by
  obtain ⟨_, _, _, _, hpend_lt, _, hlst_le, _⟩ := h.svr_prep_inv k (.tn sn cl') pend prep v hst
  have hchain := h.ts_chain cl k
  omega

/-- Two distinct transactions in `dom s.wtxnCts` have distinct `uniqueTSOf s.wtxnCts`. -/
theorem EPPInv.uniqueTS_ne_of_ne (h : EPPInv initVal s) {t₁ t₂ : TxID ClientID}
    {c₁ c₂ : ℕ} (h₁ : s.wtxnCts t₁ = some c₁) (h₂ : s.wtxnCts t₂ = some c₂) (hne : t₁ ≠ t₂) :
    uniqueTSOf s.wtxnCts t₁ ≠ uniqueTSOf s.wtxnCts t₂ := by
  cases t₁ with
  | t0 =>
    cases t₂ with
    | t0 => exact absurd rfl hne
    | tn sn₂ cl₂ =>
      rw [uniqueTSOf_t0, uniqueTSOf_tn_of_some h₂]
      exact ne_of_lt (bot_lt_txUniqueTS_tn sn₂ c₂ cl₂)
  | tn sn₁ cl₁ =>
    cases t₂ with
    | t0 =>
      rw [uniqueTSOf_t0, uniqueTSOf_tn_of_some h₁]
      exact ne_of_gt (bot_lt_txUniqueTS_tn sn₁ c₁ cl₁)
    | tn sn₂ cl₂ =>
      rw [uniqueTSOf_tn_of_some h₁, uniqueTSOf_tn_of_some h₂]
      intro heq
      obtain ⟨hc, hcl⟩ := txUniqueTS_tn_inj heq
      subst hcl
      have hsn_ne : sn₁ ≠ sn₂ := fun hsn => hne (by subst hsn; rfl)
      rcases lt_or_gt_of_ne hsn_ne with hlt | hgt
      · exact ne_of_lt ((h.past_so_ts cl₁ sn₁ sn₂ c₂ hlt h₂).1 c₁ h₁) hc
      · exact ne_of_gt ((h.past_so_ts cl₁ sn₂ sn₁ c₁ hgt h₁).1 c₂ h₂) hc

/-- Reconstructed client views are well-formed (`viewWf`) in every `EPPInv` state. -/
theorem EPPInv.views_wf (h : EPPInv initVal s) (cl : ClientID) :
    viewWf (kvsOf initVal s) (viewsOf s cl) := by
  rw [viewWf_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k i hi
    obtain ⟨hidx, _⟩ := mem_viewsOf_iff.mp hi
    simpa [length_kvsOf] using hidx
  · intro k
    obtain ⟨hlen, h0⟩ := h.ctsOrder_getElem_zero k
    refine mem_viewsOf_iff.mpr ⟨hlen, h0 ▸ mem_getView_iff.mpr ?_⟩
    exact ⟨h.ctsOrder_t0 k, Or.inl ⟨0, h.hist_t0.1, Nat.zero_le _⟩⟩
  · intro t ht k i hi hwr
    obtain ⟨k₁, i₁, hi₁, hi₁_mem, hwr₁⟩ := mem_visTx_iff.mp ht
    rw [getElem_kvsOf, extractVersion_writer] at hwr₁
    obtain ⟨hidx₁, hgv₁⟩ := mem_viewsOf_iff.mp hi₁_mem
    have hgv₁' := mem_getView_iff.mp hgv₁
    have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi
    rw [getElem_kvsOf, extractVersion_writer] at hwr
    refine mem_viewsOf_iff.mpr ⟨hi_ord, mem_getView_iff.mpr ?_⟩
    refine ⟨List.getElem_mem hi_ord, ?_⟩
    rw [hwr, ← hwr₁]
    exact hgv₁'.2

/-- Reconstructed client views satisfy read-your-writes (`RYW`) in every `EPPInv` state. -/
theorem EPPInv.views_ryw (_h : EPPInv initVal s) (cl : ClientID)
    (kvs₀ : AbsKVS Key Val ClientID) :
    RYW cl kvs₀ (kvsOf initVal s) (viewsOf s cl) := by
  rw [ryw_iff]
  intro k i hi sn hwr
  have hi_ord : i < (s.ctsOrder k).length := by simpa [length_kvsOf] using hi
  rw [getElem_kvsOf, extractVersion_writer] at hwr
  refine mem_viewsOf_iff.mpr ⟨hi_ord, mem_getView_iff.mpr ?_⟩
  exact ⟨List.getElem_mem hi_ord, Or.inr (by rw [hwr]; simp)⟩

/-- Helper: characterizing `WR (kvsOf initVal s)` in terms of server readermaps and `rtxnRts`. -/
theorem EPPInv.wr_kvsOf_props (h : EPPInv initVal s) {t₁ t₂ : TxID ClientID}
    (hwr : WR (kvsOf initVal s) t₁ t₂) :
    (s.wtxnCts t₁).isSome ∧
    (∃ sn₂ cl₂ r₂, t₂ = .tn sn₂ cl₂ ∧ s.rtxnRts t₂ = some r₂ ∧
      (∀ sn₁, t₁ = .tn sn₁ cl₂ → sn₁ < sn₂) ∧
      (∀ sn₁ cl₁ c₁, t₁ = .tn sn₁ cl₁ → cl₁ ≠ cl₂ → s.wtxnCts t₁ = some c₁ → c₁ ≤ r₂)) := by
  obtain ⟨k, ver, hver_mem, hwriter, hreader⟩ := wr_iff.mp hwr
  obtain ⟨t, ht_mem, rfl⟩ := mem_kvsOf_iff.mp hver_mem
  simp only [extractVersion_writer] at hwriter
  subst hwriter
  have hwc := (h.ctsOrder_mem k t ht_mem).1
  refine ⟨hwc, ?_⟩
  cases hst : (s.svrs k).svrState t with
  | noVer => rw [extractVersion_of_noVer hst] at hreader; exact hreader.elim
  | reg => rw [extractVersion_of_reg hst] at hreader; exact hreader.elim
  | prep _ _ _ => rw [extractVersion_of_prep hst] at hreader; exact hreader.elim
  | commit c l cc v rm =>
    rw [extractVersion_of_commit hst] at hreader
    obtain ⟨hrm_some, hrts_some⟩ := hreader
    obtain ⟨⟨ls, cs⟩, hrm_eq⟩ := Option.isSome_iff_exists.mp hrm_some
    obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.mp hrts_some
    obtain ⟨sn₂, cl₂, rfl, _, _, _, _, _, hown, hnonown, _⟩ :=
      h.readermap_inv k t c l cc v rm t₂ ls cs hst hrm_eq
    have hc_eq := (h.svr_commit_inv k t c l cc v rm hst).1
    refine ⟨sn₂, cl₂, r₂, rfl, hr₂, hown, fun sn₁ cl₁ c₁ ht₁ hne hc₁ => ?_⟩
    rw [ht₁] at hc_eq hc₁
    rw [hc₁] at hc_eq; cases hc_eq
    exact (hnonown sn₁ cl₁ ht₁ hne).2 r₂ hr₂

/-- Helper: a transaction not in `rdonly (kvsOf initVal s)` has a commit timestamp in `wtxnCts`. -/
theorem EPPInv.not_rdonly_iff_wtxnCts [Nonempty Key] (h : EPPInv initVal s) {t : TxID ClientID} :
    t ∉ rdonly (kvsOf initVal s) ↔ (s.wtxnCts t).isSome := by
  constructor
  · intro hnro
    rw [mem_rdonly_iff] at hnro
    push Not at hnro
    obtain ⟨k, ver, hver_mem, hwr⟩ := hnro
    obtain ⟨t', ht'_mem, rfl⟩ := mem_kvsOf_iff.mp hver_mem
    simp only [extractVersion_writer] at hwr
    subst hwr
    exact (h.ctsOrder_mem k t' ht'_mem).1
  · intro hsome hro
    rw [mem_rdonly_iff] at hro
    cases t with
    | t0 =>
      obtain ⟨k⟩ := ‹Nonempty Key›
      have hm : extractVersion initVal s k TxID.t0 ∈ kvsOf initVal s k :=
        mem_kvsOf_iff.mpr ⟨TxID.t0, h.ctsOrder_t0 k, rfl⟩
      exact hro k _ hm (extractVersion_writer _ _ _ _)
    | tn sn cl =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨k, hk⟩ := (h.wtxnCts_inv sn cl c hc).2.2.2.2.1
      have hm : extractVersion initVal s k (TxID.tn sn cl) ∈ kvsOf initVal s k :=
        mem_kvsOf_iff.mpr ⟨TxID.tn sn cl, hk, rfl⟩
      exact hro k _ hm (extractVersion_writer _ _ _ _)

/-- Key causal path lemma: following `(SO ∪ WR_K)⁺` forward from a client-committed write
`t₁ = tn sn₁ cl₁` with commit timestamp `c₁` reaches `t₂ = tn sn₂ cl₂` satisfying either
same-session precedence (`cl₁ = cl₂ ∧ sn₁ < sn₂`) or a committed read in `cl₂`'s session at
sequence number `sn_r ≤ sn₂` with `c₁ ≤ rtxnRts(tn sn_r cl₂)`. -/
theorem EPPInv.causal_path_from_write (h : EPPInv initVal s) {t₁ t₂ : TxID ClientID}
    (hpath : Relation.TransGen (causalStep (kvsOf initVal s)) t₁ t₂)
    {sn₁ : ℕ} {cl₁ : ClientID} {c₁ : ℕ}
    (ht₁ : t₁ = .tn sn₁ cl₁) (hc₁ : s.wtxnCts t₁ = some c₁) :
    ∃ sn₂ cl₂, t₂ = .tn sn₂ cl₂ ∧
      ((cl₁ = cl₂ ∧ sn₁ < sn₂) ∨
       (∃ sn_r r, sn_r ≤ sn₂ ∧ s.rtxnRts (.tn sn_r cl₂) = some r ∧ c₁ ≤ r)) := by
  induction hpath with
  | single hstep =>
    rcases causalStep_iff.mp hstep with hso | hwr
    · obtain ⟨cl, s1, s2, ha', hb', hlt⟩ := so_iff.mp hso
      rw [ht₁] at ha'; cases ha'
      exact ⟨s2, cl₁, hb', Or.inl ⟨rfl, hlt⟩⟩
    · obtain ⟨_, sn₂, cl₂, r₂, hb', hr₂, hown, hnonown⟩ := h.wr_kvsOf_props hwr
      refine ⟨sn₂, cl₂, hb', ?_⟩
      by_cases hEq : cl₁ = cl₂
      · subst hEq; exact Or.inl ⟨rfl, hown sn₁ ht₁⟩
      · exact Or.inr ⟨sn₂, r₂, le_rfl, hb' ▸ hr₂, hnonown sn₁ cl₁ c₁ ht₁ hEq hc₁⟩
  | @tail b c _ hstep ih =>
    obtain ⟨sn_b, cl_b, hb, hdisj⟩ := ih
    rcases causalStep_iff.mp hstep with hso | hwr
    · obtain ⟨cl, s_b, s_c, hb', hc', hlt_bc⟩ := so_iff.mp hso
      rw [hb] at hb'; cases hb'
      refine ⟨s_c, cl_b, hc', ?_⟩
      rcases hdisj with ⟨rfl, hlt⟩ | ⟨sn_r, r, hle, hr, hc_le⟩
      · exact Or.inl ⟨rfl, lt_trans hlt hlt_bc⟩
      · exact Or.inr ⟨sn_r, r, le_trans hle hlt_bc.le, hr, hc_le⟩
    · obtain ⟨hwc_b, sn_c, cl_c, r_c, hc', hr_c, hown, hnonown⟩ := h.wr_kvsOf_props hwr
      obtain ⟨c_b, hc_b⟩ := Option.isSome_iff_exists.mp hwc_b
      refine ⟨sn_c, cl_c, hc', ?_⟩
      by_cases hEq : cl_b = cl_c
      · subst hEq
        have hlt_bc : sn_b < sn_c := hown sn_b hb
        rcases hdisj with ⟨rfl, hlt⟩ | ⟨sn_r, r, hle, hr, hc_le⟩
        · exact Or.inl ⟨rfl, lt_trans hlt hlt_bc⟩
        · exact Or.inr ⟨sn_r, r, le_trans hle hlt_bc.le, hr, hc_le⟩
      · have hcb_le_rc : c_b ≤ r_c := hnonown sn_b cl_b c_b hb hEq hc_b
        have hc₁_lt_cb : c₁ < c_b := by
          rcases hdisj with ⟨rfl, hlt⟩ | ⟨sn_r, r, hle, hr, hc_le⟩
          · exact (h.past_so_ts cl₁ sn₁ sn_b c_b hlt (hb ▸ hc_b)).1 c₁ (ht₁ ▸ hc₁)
          · have hnr := (h.wtxnCts_inv sn_b cl_b c_b (hb ▸ hc_b)).2.2.2.2.2
            have hlt_rb : sn_r < sn_b := by
              rcases eq_or_lt_of_le hle with rfl | hlt
              · rw [hnr] at hr; cases hr
              · exact hlt
            exact lt_of_le_of_lt hc_le
              ((h.past_so_ts cl_b sn_r sn_b c_b hlt_rb (hb ▸ hc_b)).2 r hr)
        exact Or.inr ⟨sn_c, r_c, le_rfl, hc' ▸ hr_c, le_trans hc₁_lt_cb.le hcb_le_rc⟩

/-- Reconstructed client views are causally closed under `(SO ∪ WR_K)⁻¹⁺` up to `rdonly`,
establishing `canCommitTCCv` (Equation `eq:closedness`) on every `EPPInv` state. -/
theorem EPPInv.views_closed [Nonempty Key] (h : EPPInv initVal s) (cl : ClientID)
    (fp : Fingerprint Key Val) :
    canCommitTCCv (kvsOf initVal s) (viewsOf s cl) fp := by
  rw [canCommitTCCv_iff]
  intro t₁ t₂ ht₂ hpath
  by_cases hro : t₁ ∈ rdonly (kvsOf initVal s)
  · exact Or.inr hro
  · left
    have hwc₁ : (s.wtxnCts t₁).isSome := (h.not_rdonly_iff_wtxnCts).mp hro
    cases t₁ with
    | t0 =>
      obtain ⟨k⟩ := ‹Nonempty Key›
      obtain ⟨hlen, h0⟩ := h.ctsOrder_getElem_zero k
      refine mem_visTx_iff.mpr ⟨k, 0, by simpa [length_kvsOf] using hlen,
        (viewWf_iff.mp (h.views_wf cl)).2.1 k, ?_⟩
      rw [getElem_kvsOf, extractVersion_writer, h0]
    | tn sn₁ cl₁ =>
      obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hwc₁
      obtain ⟨k₁, hk₁⟩ := (h.wtxnCts_inv sn₁ cl₁ c₁ hc₁).2.2.2.2.1
      obtain ⟨sn₂, cl₂, ht₂_eq, hdisj⟩ := h.causal_path_from_write hpath rfl hc₁
      obtain ⟨k₂, i₂, hi₂, hi₂_mem, hwr₂⟩ := mem_visTx_iff.mp ht₂
      rw [getElem_kvsOf, extractVersion_writer] at hwr₂
      obtain ⟨hidx₂, hgv₂⟩ := mem_viewsOf_iff.mp hi₂_mem
      have hgv₂' := mem_getView_iff.mp hgv₂
      rw [hwr₂] at hgv₂'
      have hvis₁ : (∃ c, s.wtxnCts (.tn sn₁ cl₁) = some c ∧ c ≤ (s.cls cl).gst) ∨
          isWriter cl (.tn sn₁ cl₁) := by
        rcases hgv₂'.2 with ⟨c₂, hc₂, hle₂⟩ | hwr_cl
        · left
          refine ⟨c₁, hc₁, ?_⟩
          rcases hdisj with ⟨rfl, hlt⟩ | ⟨sn_r, r, hle_r, hr, hc_le⟩
          · exact le_trans ((h.past_so_ts cl₁ sn₁ sn₂ c₂ hlt (ht₂_eq ▸ hc₂)).1 c₁ hc₁).le hle₂
          · have hnr := (h.wtxnCts_inv sn₂ cl₂ c₂ (ht₂_eq ▸ hc₂)).2.2.2.2.2
            have hlt_r : sn_r < sn₂ := by
              rcases eq_or_lt_of_le hle_r with rfl | hlt
              · rw [hnr] at hr; cases hr
              · exact hlt
            exact le_trans (le_trans hc_le
              ((h.past_so_ts cl₂ sn_r sn₂ c₂ hlt_r (ht₂_eq ▸ hc₂)).2 r hr).le) hle₂
        · rw [ht₂_eq, isWriter_tn] at hwr_cl
          subst hwr_cl
          rcases hdisj with ⟨rfl, _⟩ | ⟨sn_r, r, _, hr, hc_le⟩
          · exact Or.inr (by simp)
          · exact Or.inl ⟨c₁, hc₁, le_trans hc_le (h.rtxnRts_inv sn_r cl₂ r hr).2.2⟩
      obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.mp hk₁
      refine mem_visTx_iff.mpr ⟨k₁, i₁, by simpa [length_kvsOf] using hi₁,
        mem_viewsOf_iff.mpr ⟨hi₁, hi₁_eq ▸ mem_getView_iff.mpr ⟨hk₁, hvis₁⟩⟩, ?_⟩
      rw [getElem_kvsOf, extractVersion_writer, hi₁_eq]

end BasicConsequences

end Papers.arxiv_2411_07049
