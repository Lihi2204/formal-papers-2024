module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassos Hadzilacos, Myles Thiessen, Sam
   Toueg, "Generalized Compare and Swap", arXiv:2410.19102, https://arxiv.org/abs/2410.19102.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19102.BasicFacts
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Section 6: Proof of Linearizability

Formalizes all Section 6 lemmas, corollaries, and the main linearizability theorem
(`theorem:linearizable`) of *Generalized Compare and Swap* (`arXiv:2410.19102`), culminating in
`Papers.arxiv_2410_19102.universalSystem_isLinearizable` directly targeting the canonical
Herlihy–Wing / Sela–Herlihy–Petrank predicate
`Cslib.Distributed.ConcurrentObjects.IsLinearizable`.

## Main definitions

* `Papers.arxiv_2410_19102.IsLinStep`: step `k` executes `line:g_r_cas` and returns `true`.
* `Papers.arxiv_2410_19102.linStepsUpTo`: the strictly increasing finite sequence `Seq` of
  successful `line:g_r_cas` steps strictly before horizon `N` (Lemma `lemma:sequence_is_unique`).
* `Papers.arxiv_2410_19102.LinRecord`: record `(step, id, op, res)` witnessing the linearization
  point of a real operation execution.

## Main results

* `Papers.arxiv_2410_19102.done_implies_respObj_ne_null`
  (Lemma `lemma:done_implies_help_struct_form`)
* `Papers.arxiv_2410_19102.double_execution_implies_concurrent`
  (Lemma `lemma:double_execution_implies_concurrent`)
* `Papers.arxiv_2410_19102.stateCASSucc_seq_unique`
  (Lemma `lemma:sequence_is_unique`)
* `Papers.arxiv_2410_19102.linearized_once_implies_never_again`
  (Lemma `lemma:linearized_once_implies_never_again`)
* `Papers.arxiv_2410_19102.linearized_at_most_once`
  (Corollary `corollary:linearized_at_most_once`)
* `Papers.arxiv_2410_19102.complete_implies_linearized`
  (Lemma `lemma:complete_implies_linearized`)
* `Papers.arxiv_2410_19102.complete_implies_linearized_exactly_once`
  (Corollary `corollary:complete_implies_linearized_exactly_once`)
* `Papers.arxiv_2410_19102.response_is_from_linearization`
  (Lemma `lemma:response_is_from_linearization`)
* `Papers.arxiv_2410_19102.trace_linearizable`
  (Theorem `theorem:linearizable`, trace-prefix form with explicit linearization points)
* `Papers.arxiv_2410_19102.universalSystem_isLinearizable`
  (Theorem `theorem:linearizable` for every reachable configuration of `universalSystem`)
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

universe u

section TraceLinearizability

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

/-! ### Helper extraction for successful `line:g_r_cas` steps -/

/-- Step `k` in trace `tr` is a successful execution of `line:g_r_cas`. -/
@[expose]
def IsLinStep (tr : Trace (P := P) T hApply) (k : ℕ) : Prop :=
  ∃ p st ann ns nr, IsStateCASSuccStep tr k p st ann ns nr

/-- The finite sequence `Seq` of all successful executions of `line:g_r_cas` strictly before time
`N` (Lemma `lemma:sequence_is_unique`). -/
noncomputable def linStepsUpTo (tr : Trace (P := P) T hApply) (N : ℕ) : List ℕ :=
  (List.range N).filter fun k ↦ @decide (IsLinStep tr k) (Classical.propDecidable _)

/-- Record pairing a successful `line:g_r_cas` step with its linearized operation execution,
invoked operation, and computed response. -/
@[ext]
structure LinRecord (P Op Resp : Type u) where
  /-- Trace step index at which `line:g_r_cas` returned `true`. -/
  step : ℕ
  /-- Real operation execution linearized at `step`. -/
  id : OpId P
  /-- Invoked operation argument of `id`. -/
  op : Op
  /-- Response computed by `apply_T` and written into `S` at `step`. -/
  res : Resp
  deriving @[expose] DecidableEq

/-- A successful `line:g_r_cas` step at `k` writes `S` for `o` at time `k + 1`. -/
private theorem storedInState_after_stateCASSucc {tr : Trace (P := P) T hApply} {k : ℕ}
    {o : OpExec P} {r : RespVal Resp} (hsucc : StateCASSuccFor tr k o r) :
    StoredInState tr o (k + 1) := by
  rw [stateCASSuccFor_iff] at hsucc
  obtain ⟨p, st, ann, ns, ⟨⟨⟨_, hs⟩, _, _, hth⟩, hst⟩, ht, hptr, hne⟩ := hsucc
  have hS1 : (tr.states (k + 1)).stateObj = ⟨ann.time, ns, r, ann.roptr⟩ := by
    rw [trace_exec_eq hs, stepFn_stateCAS hApply hth]
    simp only [hst, ↓reduceIte]
  exact (storedInState_iff tr o (k + 1)).mpr (by rw [hS1]; exact ⟨ht, hptr, hne⟩)

/-- Every successful `line:g_r_cas` step uniquely determines a real operation `id`, its invoked
operation `op`, its computed response `r`, and a valid `T.delta` transition of `S.state`. -/
private theorem isStateCASSuccStep_extract {tr : Trace (P := P) T hApply} {k : ℕ} {p : P}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P} {ns : Q} {nr : RespVal Resp}
    (hsc : IsStateCASSuccStep tr k p st ann ns nr) :
    ∃ (id : OpId P) (op : Op) (r : Resp),
      opTime tr (.real id) = (ann.time : WithTop ℕ) ∧
      ann.op = some op ∧
      ann.roptr = .proc id.proc ∧
      nr = .val r ∧
      (∃ k_inv < k, IsInvokeStep tr k_inv id op) ∧
      T.delta (tr.states k).stateObj.state op (tr.states (k + 1)).stateObj.state r ∧
      StateCASSuccFor tr k (.real id) (.val r) := by
  have hsc_orig := hsc
  obtain ⟨⟨⟨_, hs⟩, _, _, hth⟩, hst⟩ := hsc
  have hph := validPhase_stateCAS ((traceInv_holds tr k).phase_valid p) hth
  obtain ⟨_, ⟨_, _, k_ra, k_rh, _, _, hkra, hkrh, _, _, _, _, _, _, hva, _, _⟩,
    op', r', hop', hnr', happly⟩ := hph
  rcases hva with hnoop | ⟨id, op, htime, hop, hptr, ⟨k_inv, hkinv, hinv⟩, _⟩
  · rw [hnoop] at hop'; nomatch hop'
  · have hop_eq : op' = op := Option.some.inj (hop'.symm.trans hop)
    subst hop_eq; subst hnr'
    have hS1 : (tr.states (k + 1)).stateObj = ⟨ann.time, ns, .val r', ann.roptr⟩ := by
      rw [trace_exec_eq hs, stepFn_stateCAS hApply hth]
      simp only [hst, ↓reduceIte]
    have hdel : T.delta (tr.states k).stateObj.state op' (tr.states (k + 1)).stateObj.state r' := by
      rw [hst, hS1]
      have hmem := hApply.apply_mem op' st.state
      rw [happly] at hmem
      exact hmem
    refine ⟨id, op', r', htime, hop, hptr, rfl,
      ⟨k_inv, Nat.lt_trans hkinv (Nat.lt_trans hkra hkrh), hinv⟩, hdel, ?_⟩
    exact (stateCASSuccFor_iff tr k (.real id) (.val r')).mpr
      ⟨p, st, ann, ns, hsc_orig, htime, hptr, fun h ↦ nomatch h⟩

/-- A single step `k` has at most one `StateCASSuccFor` operation and response. -/
private theorem stateCASSuccFor_step_unique {tr : Trace (P := P) T hApply} {k : ℕ}
    {o₁ o₂ : OpExec P} {r₁ r₂ : RespVal Resp}
    (h1 : StateCASSuccFor tr k o₁ r₁) (h2 : StateCASSuccFor tr k o₂ r₂) :
    o₁ = o₂ ∧ r₁ = r₂ := by
  rw [stateCASSuccFor_iff] at h1 h2
  obtain ⟨p₁, st₁, ann₁, ns₁, ⟨⟨⟨d₁, hs₁⟩, _, _, hth₁⟩, _⟩, ht₁, _, _⟩ := h1
  obtain ⟨p₂, st₂, ann₂, ns₂, ⟨⟨⟨d₂, hs₂⟩, _, _, hth₂⟩, _⟩, ht₂, _, _⟩ := h2
  have hlbl : StepLabel.exec p₁ d₁ = StepLabel.exec p₂ d₂ := Option.some.inj (hs₁.symm.trans hs₂)
  have hp : p₁ = p₂ := by injection hlbl
  subst hp
  have hth : ProcPhase.stateCAS _ _ st₁ ann₁ ns₁ r₁ = ProcPhase.stateCAS _ _ st₂ ann₂ ns₂ r₂ :=
    hth₁.symm.trans hth₂
  have hann : ann₁ = ann₂ := by injection hth
  have hr : r₁ = r₂ := by injection hth
  subst hann hr
  exact ⟨opTime_injective ht₁ ht₂, rfl⟩

/-- `StateCASSuccFor` is never satisfied by `NOOP`. -/
private theorem not_stateCASSuccFor_noop {tr : Trace (P := P) T hApply} {k : ℕ}
    {r : RespVal Resp} (h : StateCASSuccFor tr k .noop r) : False := by
  have h_orig := h
  rw [stateCASSuccFor_iff] at h
  obtain ⟨p, st, ann, ns, hsc, _, _, _⟩ := h
  obtain ⟨id, _, r', _, _, _, _, _, _, hreal⟩ := isStateCASSuccStep_extract hsc
  have heq := (stateCASSuccFor_step_unique h_orig hreal).1
  nomatch heq

/-- Any nonempty bounded subset of `[a, b)` contains a largest element. -/
private theorem exists_last_in_range {Qpred : ℕ → Prop} {a b : ℕ}
    (hex : ∃ k, a ≤ k ∧ k < b ∧ Qpred k) :
    ∃ k, a ≤ k ∧ k < b ∧ Qpred k ∧ ∀ j, k < j → j < b → ¬ Qpred j := by
  induction b with
  | zero => obtain ⟨k, _, hk, _⟩ := hex; omega
  | succ m ih =>
    by_cases hm : a ≤ m ∧ Qpred m
    · exact ⟨m, hm.1, Nat.lt_succ_self m, hm.2, fun j hj1 hj2 ↦ by omega⟩
    · have hex' : ∃ k, a ≤ k ∧ k < m ∧ Qpred k := by
        obtain ⟨k, h1, h2, hk⟩ := hex
        by_cases hkm : k = m
        · subst hkm; exact absurd ⟨h1, hk⟩ hm
        · exact ⟨k, h1, by omega, hk⟩
      obtain ⟨k, h1, h2, hk, hlast⟩ := ih hex'
      refine ⟨k, h1, Nat.lt_succ_of_lt h2, hk, fun j hj1 hj2 hj ↦ ?_⟩
      by_cases hjm : j = m
      · subst hjm; exact hm ⟨by omega, hj⟩
      · exact hlast j hj1 (by omega) hj

/-- Membership characterization for `linStepsUpTo`. -/
theorem mem_linStepsUpTo_iff (tr : Trace (P := P) T hApply) (N k : ℕ) :
    k ∈ linStepsUpTo tr N ↔ k < N ∧ IsLinStep tr k := by
  simp only [linStepsUpTo, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- `linStepsUpTo tr N` is strictly increasing. -/
theorem linStepsUpTo_pairwise_lt (tr : Trace (P := P) T hApply) (N : ℕ) :
    (linStepsUpTo tr N).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem pairwise_lt_getElem {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  (List.pairwise_iff_getElem.mp hpw) i j hi hj hij

private theorem pairwise_lt_idx_lt {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hlt : l[i] < l[j]) :
    i < j := by
  by_contra hge
  have hle : j ≤ i := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with rfl | hji
  · exact Nat.lt_irrefl _ hlt
  · have := pairwise_lt_getElem hpw hj hi hji
    omega

/-! ### Section 6 Lemmas and Corollaries -/

/-- **Lemma (`lemma:done_implies_help_struct_form`)**: If an operation `o` is done at time `t`,
then for all times `t' ≥ t`, `h(o) ≠ (t(o), NULL)` at `t'`. -/
theorem done_implies_respObj_ne_null (tr : Trace (P := P) T hApply) {o : OpExec P}
    {t t' ts : ℕ} (hd : DoneAt tr o t) (hle : t ≤ t')
    (htime : opTime tr o = (ts : WithTop ℕ)) :
    (tr.states t').readRespPtr (opRespPtr o) ≠ ⟨ts, .null⟩ := by
  rw [doneAt_iff] at hd
  obtain ⟨tStar, htStar, ts₀, r, ht₀, hread, hrne⟩ := hd
  have hts : ts₀ = ts := WithTop.coe_injective (ht₀.symm.trans htime)
  subst hts
  cases o with
  | noop =>
    simp only [opRespPtr_noop, Config.readRespPtr_noop]
    intro heq; injection heq with _ hr; nomatch hr
  | real id =>
    simp only [opRespPtr_real, Config.readRespPtr_proc] at hread ⊢
    have hle' : tStar ≤ t' := Nat.le_trans htStar hle
    have hmono := respObj_time_mono tr id.proc hle'
    rw [hread] at hmono
    dsimp only at hmono
    intro heq
    have ht_eq : ((tr.states t').respObj id.proc).time = ts₀ := congrArg RespEntry.time heq
    have hr_eq := respObj_fixed_of_non_null tr hread hrne hle' ht_eq
    have hr_null : ((tr.states t').respObj id.proc).resp = .null := congrArg RespEntry.resp heq
    exact hrne (hr_eq.symm.trans hr_null)

/-- **Lemma (`lemma:double_execution_implies_concurrent`)**: If step `k` executes `line:g_r_cas`
for `o` and returns `true`, and a later step `k' > k` also executes `line:g_r_cas` for `o`
during an iteration of `p'`'s loop, then `p'` executed `line:g_r_query` in that iteration at
some time `k_rs < k` (reading the expected state snapshot `st'`). -/
theorem double_execution_implies_concurrent (tr : Trace (P := P) T hApply)
    {k k' : ℕ} {o : OpExec P} {r : RespVal Resp}
    {p' : P} {st' : StateEntry Q Resp P} {ann' : AnnounceEntry Op P}
    {ns' : Q} {nr' : RespVal Resp}
    (hsucc : StateCASSuccFor tr k o r)
    (hcas : IsStateCASStep tr k' p' st' ann' ns' nr')
    (ht' : opTime tr o = (ann'.time : WithTop ℕ))
    (hptr' : ann'.roptr = opRespPtr o)
    (hlt : k < k') :
    ∃ k_rs < k, IsReadStateStep tr k_rs p' ∧ (tr.states k_rs).stateObj = st' := by
  obtain ⟨⟨_, _⟩, _, _, hth'⟩ := hcas
  have hph := validPhase_stateCAS ((traceInv_holds tr k').phase_valid p') hth'
  obtain ⟨_, ⟨k_rs, k_cp, k_ra, k_rh, h1, h2, h3, _, hrs, hst_rs, _, hcp, _, _, _, _, hnull⟩, _⟩ :=
    hph
  refine ⟨k_rs, ?_, hrs, hst_rs⟩
  by_contra hge
  have hk_le : k ≤ k_rs := Nat.le_of_not_lt hge
  have hk_ne : k_rs ≠ k := by
    intro heq
    subst heq
    rw [stateCASSuccFor_iff] at hsucc
    obtain ⟨p, _, _, _, ⟨⟨⟨d₁, hs₁⟩, _, _, hth₁⟩, _⟩, _, _, _⟩ := hsucc
    obtain ⟨⟨d₂, hs₂⟩, _, _, hth₂⟩ := hrs
    have hlbl : StepLabel.exec p d₁ = StepLabel.exec p' d₂ := Option.some.inj (hs₁.symm.trans hs₂)
    have hp : p = p' := by injection hlbl
    subst hp
    have := hth₁.symm.trans hth₂
    nomatch this
  have hk1_le : k + 1 ≤ k_rs := by omega
  have hS_k1 : StoredInState tr o (k + 1) := storedInState_after_stateCASSucc hsucc
  have hdone_rh : DoneAt tr o k_rh := by
    by_cases hstore : StoredInState tr o k_rs
    · rw [storedInState_iff] at hstore
      have hcp_for : CopyRespFor tr k_cp o := (copyRespFor_iff tr k_cp o).mpr
        ⟨p', st', hcp, hst_rs ▸ hstore.1, hst_rs ▸ hstore.2.1, hst_rs ▸ hstore.2.2⟩
      exact doneAt_mono (copyResp_implies_done tr hcp_for) (by omega)
    · obtain ⟨o', hS_o'⟩ := state_well_formed tr k_rs
      have hne : o ≠ o' := fun heq ↦ hstore (heq ▸ hS_o')
      have hk1_lt : k + 1 < k_rs := by
        rcases Nat.eq_or_lt_of_le hk1_le with heq | hlt'
        · exact absurd (heq ▸ hS_k1) hstore
        · exact hlt'
      exact doneAt_mono (state_change_implies_done tr hS_k1 hS_o' hk1_lt hne) (by omega)
  have hne_null := done_implies_respObj_ne_null tr hdone_rh le_rfl ht'
  rw [← hptr'] at hne_null
  exact hne_null hnull

/-- **Lemma (`lemma:sequence_is_unique`)**: Let `Seq = linStepsUpTo tr N` be the finite sequence of
all executions of `line:g_r_cas` that returned `true` strictly before time `N`. For all indices
`j < i < Seq.length`, `Seq[j]` and `Seq[i]` are for different operations. -/
theorem stateCASSucc_seq_unique (tr : Trace (P := P) T hApply) (N : ℕ) :
    ∀ (i : ℕ) (hi : i < (linStepsUpTo tr N).length) (j : ℕ) (hj : j < i)
      {o₁ o₂ : OpExec P} {r₁ r₂ : RespVal Resp},
      StateCASSuccFor tr (linStepsUpTo tr N)[j] o₁ r₁ →
      StateCASSuccFor tr (linStepsUpTo tr N)[i] o₂ r₂ →
      o₁ ≠ o₂ := by
  let Seq := linStepsUpTo tr N
  have hpw : Seq.Pairwise (· < ·) := linStepsUpTo_pairwise_lt tr N
  have hmem_idx : ∀ k < N, IsLinStep tr k → ∃ idx, ∃ hidx : idx < Seq.length, Seq[idx] = k := by
    intro k hk hlin
    have hm : k ∈ Seq := (mem_linStepsUpTo_iff tr N k).mpr ⟨hk, hlin⟩
    exact List.getElem_of_mem hm
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi j hj o₁ o₂ r₁ r₂ hsucc_j hsucc_i heq
    subst heq
    have hj_len : j < Seq.length := Nat.lt_trans hj hi
    have hTj_lt_Ti : Seq[j] < Seq[i] := pairwise_lt_getElem hpw hj_len hi hj
    have hTi_lt_N : Seq[i] < N := ((mem_linStepsUpTo_iff tr N Seq[i]).mp (List.getElem_mem hi)).1
    rw [stateCASSuccFor_iff] at hsucc_i
    obtain ⟨p, st, ann, ns, hsc_i, ht_i, hptr_i, hne_i⟩ := hsucc_i
    have hsucc_i' : StateCASSuccFor tr Seq[i] o₁ r₂ := (stateCASSuccFor_iff tr Seq[i] o₁ r₂).mpr
      ⟨p, st, ann, ns, hsc_i, ht_i, hptr_i, hne_i⟩
    obtain ⟨T₁, hT₁_lt_Tj, _, hS_T₁⟩ :=
      double_execution_implies_concurrent tr hsucc_j hsc_i.1 ht_i hptr_i hTj_lt_Ti
    obtain ⟨o', hS_o'_T₁⟩ := state_well_formed tr T₁
    -- Helper: any real op stored in `S` at `T₁` had a successful `line:g_r_cas` before `T₁`.
    have hex_before_T₁ : ∀ id₁ : OpId P, StoredInState tr (.real id₁) T₁ →
        ∃ j₀, ∃ hj₀ : j₀ < j, ∃ r₀, StateCASSuccFor tr Seq[j₀] (.real id₁) r₀ := by
      intro id₁ hst₁
      rw [storedInState_iff] at hst₁
      rcases (traceInv_holds tr T₁).state_valid with hnoop |
        ⟨id', _, r', p', stP', ann', k₀, hk₀, hsc₀, ht₀, _, hptr₀, hann₀, _⟩
      · rw [hnoop] at hst₁
        have hpos := opTime_pos_of_real hst₁.1
        dsimp only at hpos
        omega
      · have hid_eq : id' = id₁ := by
          have := opTime_injective ht₀ hst₁.1; injection this
        subst hid_eq
        have hk₀_lt_N : k₀ < N := Nat.lt_trans hk₀ (Nat.lt_trans hT₁_lt_Tj (Nat.lt_trans hTj_lt_Ti
          hTi_lt_N))
        obtain ⟨j₀, hj₀_len, hSeq_j₀⟩ := hmem_idx k₀ hk₀_lt_N ⟨p', stP', ann', _, .val r', hsc₀⟩
        have hj₀_lt_j : j₀ < j := pairwise_lt_idx_lt hpw hj₀_len hj_len
          (hSeq_j₀.symm ▸ Nat.lt_trans hk₀ hT₁_lt_Tj)
        refine ⟨j₀, hj₀_lt_j, .val r', ?_⟩
        rw [hSeq_j₀]
        exact (stateCASSuccFor_iff tr k₀ (.real id') (.val r')).mpr
          ⟨p', stP', ann', (tr.states T₁).stateObj.state, hsc₀,
            by rw [hann₀]; exact ht₀, by rw [hann₀]; rfl, fun h ↦ nomatch h⟩
    -- Step 1: Show `o' ≠ o₁`.
    have ho'_ne : o' ≠ o₁ := by
      cases o' with
      | noop =>
        intro heq; subst heq; exact not_stateCASSuccFor_noop hsucc_i'
      | real id₁ =>
        obtain ⟨j₀, hj₀, r₀, hsucc_j₀⟩ := hex_before_T₁ id₁ hS_o'_T₁
        exact ih j hj hj_len j₀ hj₀ hsucc_j₀ hsucc_j
    -- Step 2: `o'` is stored in `S` at `Seq[i]` (since `S(Seq[i]) = st = S(T₁)`),
    -- while `o₁` is stored in `S` at `Seq[j] + 1`.
    have hS_o'_Ti : StoredInState tr o' Seq[i] := by
      rw [storedInState_iff] at hS_o'_T₁ ⊢
      rw [hsc_i.2, ← hS_T₁]
      exact hS_o'_T₁
    have hS_o₁_Tj1 : StoredInState tr o₁ (Seq[j] + 1) := storedInState_after_stateCASSucc hsucc_j
    have hTj1_lt_Ti : Seq[j] + 1 < Seq[i] := by
      have hle : Seq[j] + 1 ≤ Seq[i] := hTj_lt_Ti
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hS_o₁_Tj1
        rw [storedInState_iff] at hS_o₁_Tj1 hS_o'_Ti
        exact absurd (opTime_injective hS_o'_Ti.1 hS_o₁_Tj1.1) ho'_ne
      · exact hlt
    -- Step 3: There must be a last successful `line:g_r_cas` in `[Seq[j] + 1, Seq[i])`,
    -- which necessarily writes `o'`.
    have hex_mid : ∃ k, Seq[j] + 1 ≤ k ∧ k < Seq[i] ∧ IsLinStep tr k := by
      by_contra hno
      push Not at hno
      have hsame := stateObj_eq_of_no_stateCASSucc tr (Nat.le_of_lt hTj1_lt_Ti) fun k h1 h2
        p' st' ann' ns' nr' hsc' ↦ hno k h1 h2 ⟨p', st', ann', ns', nr', hsc'⟩
      rw [storedInState_iff] at hS_o₁_Tj1 hS_o'_Ti
      rw [hsame] at hS_o'_Ti
      exact ho'_ne (opTime_injective hS_o'_Ti.1 hS_o₁_Tj1.1)
    obtain ⟨k', hk'_ge, hk'_lt, ⟨p', st', ann', ns', nr', hsc'⟩, hlast⟩ :=
      exists_last_in_range hex_mid
    obtain ⟨id', _, r', _, _, _, _, _, _, hsucc_k'⟩ := isStateCASSuccStep_extract hsc'
    have hS_id'_k'1 : StoredInState tr (.real id') (k' + 1) :=
      storedInState_after_stateCASSucc hsucc_k'
    have hS_eq_Ti : (tr.states Seq[i]).stateObj = (tr.states (k' + 1)).stateObj := by
      apply stateObj_eq_of_no_stateCASSucc tr (by omega : k' + 1 ≤ Seq[i])
      intro u hu1 hu2 pu stu annu nsu nru hscu
      exact hlast u (by omega) hu2 ⟨pu, stu, annu, nsu, nru, hscu⟩
    have ho'_eq : o' = .real id' := by
      rw [storedInState_iff] at hS_o'_Ti hS_id'_k'1
      rw [hS_eq_Ti] at hS_o'_Ti
      exact opTime_injective hS_o'_Ti.1 hS_id'_k'1.1
    subst ho'_eq
    -- Step 4: Now `o' = .real id'` has two distinct successful `line:g_r_cas` steps
    -- `Seq[j₀] < T₁ < Seq[j] < k' = Seq[j'] < Seq[i]`, contradicting IH at `j' < i`.
    obtain ⟨j₀, hj₀_lt_j, r₀, hsucc_j₀⟩ := hex_before_T₁ id' hS_o'_T₁
    obtain ⟨j', hj'_len, hSeq_j'⟩ :=
      hmem_idx k' (Nat.lt_trans hk'_lt hTi_lt_N) ⟨p', st', ann', ns', nr', hsc'⟩
    have hj'_lt_i : j' < i := pairwise_lt_idx_lt hpw hj'_len hi (hSeq_j'.symm ▸ hk'_lt)
    have hj_lt_j' : j < j' := pairwise_lt_idx_lt hpw hj_len hj'_len (hSeq_j'.symm ▸ by omega)
    have hj₀_lt_j' : j₀ < j' := Nat.lt_trans hj₀_lt_j hj_lt_j'
    exact ih j' hj'_lt_i hj'_len j₀ hj₀_lt_j' hsucc_j₀ (hSeq_j'.symm ▸ hsucc_k') rfl

/-- **Lemma (`lemma:linearized_once_implies_never_again`)**: If `line:g_r_cas` is executed for
operation `o` and returns `true` at step `k`, then every execution of `line:g_r_cas` for `o` at
any later step `k' > k` returns `false` (i.e. `(tr.states k').stateObj ≠ st'`). -/
theorem linearized_once_implies_never_again (tr : Trace (P := P) T hApply)
    {k k' : ℕ} {o : OpExec P} {r : RespVal Resp}
    {p' : P} {st' : StateEntry Q Resp P} {ann' : AnnounceEntry Op P}
    {ns' : Q} {nr' : RespVal Resp}
    (hsucc : StateCASSuccFor tr k o r)
    (hcas : IsStateCASStep tr k' p' st' ann' ns' nr')
    (ht' : opTime tr o = (ann'.time : WithTop ℕ))
    (hptr' : ann'.roptr = opRespPtr o)
    (hne' : nr' ≠ .null)
    (hlt : k < k') :
    (tr.states k').stateObj ≠ st' := by
  intro heq
  have hsc' : IsStateCASSuccStep tr k' p' st' ann' ns' nr' := ⟨hcas, heq⟩
  have hsucc' : StateCASSuccFor tr k' o nr' :=
    (stateCASSuccFor_iff tr k' o nr').mpr ⟨p', st', ann', ns', hsc', ht', hptr', hne'⟩
  have hlin_k : IsLinStep tr k := by
    rw [stateCASSuccFor_iff] at hsucc
    obtain ⟨p, st, ann, ns, hsc, _, _, _⟩ := hsucc
    exact ⟨p, st, ann, ns, r, hsc⟩
  have hlin_k' : IsLinStep tr k' := ⟨p', st', ann', ns', nr', hsc'⟩
  let N := k' + 1
  obtain ⟨j, hj, hSeq_j⟩ :=
    List.getElem_of_mem ((mem_linStepsUpTo_iff tr N k).mpr ⟨by omega, hlin_k⟩)
  obtain ⟨i, hi, hSeq_i⟩ :=
    List.getElem_of_mem ((mem_linStepsUpTo_iff tr N k').mpr ⟨Nat.lt_succ_self k', hlin_k'⟩)
  have hj_lt_i : j < i :=
    pairwise_lt_idx_lt (linStepsUpTo_pairwise_lt tr N) hj hi (by rw [hSeq_j, hSeq_i]; exact hlt)
  exact stateCASSucc_seq_unique tr N i hi j hj_lt_i
    (hSeq_j.symm ▸ hsucc) (hSeq_i.symm ▸ hsucc') rfl

/-- **Corollary (`corollary:linearized_at_most_once`)**: For every operation `o`, `line:g_r_cas`
is executed for `o` and returns `true` at most once (and hence its written response is unique). -/
theorem linearized_at_most_once (tr : Trace (P := P) T hApply) {k₁ k₂ : ℕ} {o : OpExec P}
    {r₁ r₂ : RespVal Resp}
    (h1 : StateCASSuccFor tr k₁ o r₁) (h2 : StateCASSuccFor tr k₂ o r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have hk : k₁ = k₂ := by
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · rw [stateCASSuccFor_iff] at h2
      obtain ⟨p₂, st₂, ann₂, ns₂, ⟨hcas₂, heq₂⟩, ht₂, hptr₂, hne₂⟩ := h2
      exact absurd heq₂
        (linearized_once_implies_never_again tr h1 hcas₂ ht₂ hptr₂ hne₂ hlt)
    · exact heq
    · rw [stateCASSuccFor_iff] at h1
      obtain ⟨p₁, st₁, ann₁, ns₁, ⟨hcas₁, heq₁⟩, ht₁, hptr₁, hne₁⟩ := h1
      exact absurd heq₁
        (linearized_once_implies_never_again tr h2 hcas₁ ht₁ hptr₁ hne₁ hgt)
  subst hk
  exact ⟨rfl, (stateCASSuccFor_step_unique h1 h2).2⟩

/-- **Lemma (`lemma:complete_implies_linearized`)**: If process `p(o)` executes `line:op_done`
returning `r` at step `k` during `DoOp(o)`, then `line:g_r_cas` was executed for `o` and returned
`true` (writing `.val r`) at some earlier step `k' < k`. -/
theorem complete_implies_linearized (tr : Trace (P := P) T hApply) {k : ℕ} {id : OpId P}
    {r : Resp} (hd : IsOpDoneStep tr k id r) :
    ∃ k' < k, StateCASSuccFor tr k' (.real id) (.val r) := by
  obtain ⟨_, hcc, _, ts, hth⟩ := hd
  have hph := validPhase_returnResp ((traceInv_holds tr k).phase_valid id.proc) hth
  obtain ⟨hl, k_lc, hklc, _, hro⟩ := hph
  have htime : opTime tr (.real id) = (ts : WithTop ℕ) := by simpa only [hcc] using hl.2.1
  have hvr := (traceInv_holds tr k_lc).respObj_valid id.proc
  have hval := hvr.2.2.2.2 r (by rw [hro])
  obtain ⟨_, st, k_cp, hkcp, _, hst_t, hst_ptr, hst_r, hvs⟩ := hval
  rw [hro] at hst_t
  dsimp only at hst_t
  rcases hvs with hnoop | ⟨id', _, r', p', stP', ann', k_sc, hksc, hsc, ht', hr', hptr', hann', _⟩
  · rw [hnoop] at hst_r; nomatch hst_r
  · have hr_eq : r' = r := by
      have : RespVal.val r' = RespVal.val r := hr'.symm.trans hst_r
      injection this
    subst hr_eq
    have hid_eq : id' = id := by
      have : OpExec.real id' = OpExec.real id := opTime_injective ht' (hst_t.symm ▸ htime)
      injection this
    subst hid_eq
    refine ⟨k_sc, Nat.lt_trans hksc (Nat.lt_trans hkcp hklc), ?_⟩
    exact (stateCASSuccFor_iff tr k_sc (.real id') (.val r')).mpr
      ⟨p', stP', ann', st.state, hsc, by rw [hann']; exact ht', by rw [hann']; rfl,
        fun h ↦ nomatch h⟩

/-- **Corollary (`corollary:complete_implies_linearized_exactly_once`)**: If operation `o` is
complete at time `t`, then there is a unique step `k` at which `line:g_r_cas` is executed for `o`
and returns `true`. -/
theorem complete_implies_linearized_exactly_once (tr : Trace (P := P) T hApply) {o : OpExec P}
    {t : ℕ} (hc : CompleteAt tr o t) :
    ∃! k, ∃ r, StateCASSuccFor tr k o r := by
  cases o with
  | noop => exact absurd hc (not_completeAt_noop tr t)
  | real id =>
    rw [completeAt_real_iff] at hc
    obtain ⟨k_d, _, r, hd⟩ := hc
    obtain ⟨k_lin, _, hsucc⟩ := complete_implies_linearized tr hd
    refine ⟨k_lin, ⟨.val r, hsucc⟩, ?_⟩
    rintro k' ⟨r', hsucc'⟩
    exact (linearized_at_most_once tr hsucc' hsucc).1

/-- **Lemma (`lemma:response_is_from_linearization`)**: If operation `id` completes with response
`r_ret` (`line:op_done`), and step `k_lin` executes `line:g_r_cas` for `id` returning `true` with
response `r_lin`, then `r_lin = .val r_ret`. -/
theorem response_is_from_linearization (tr : Trace (P := P) T hApply) {k_done k_lin : ℕ}
    {id : OpId P} {r_ret : Resp} {r_lin : RespVal Resp}
    (hd : IsOpDoneStep tr k_done id r_ret)
    (hsucc : StateCASSuccFor tr k_lin (.real id) r_lin) :
    r_lin = .val r_ret := by
  obtain ⟨_, _, hsucc'⟩ := complete_implies_linearized tr hd
  exact (linearized_at_most_once tr hsucc hsucc').2

/-! ### Trace-to-History bridges for Theorem `theorem:linearizable` -/

/-- State-transition chain conformance for a list of completed calls ending at state `q'`. -/
private def evalRelTo (T : ObjectType Q Op Resp) :
    Q → List (OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)) → Q → Prop
  | q, [], q' => q = q'
  | q, c :: cs, q' => ∃ q₁, T.delta q c.op q₁ c.res ∧ evalRelTo T q₁ cs q'

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Op] [DecidableEq Resp] in
private theorem evalRelTo_append {T : ObjectType Q Op Resp}
    {cs : List (OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp))}
    {c : OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)} {q₀ q₁ q₂ : Q}
    (h1 : evalRelTo T q₀ cs q₁) (h2 : T.delta q₁ c.op q₂ c.res) :
    evalRelTo T q₀ (cs ++ [c]) q₂ := by
  induction cs generalizing q₀ with
  | nil => subst h1; exact ⟨q₂, h2, rfl⟩
  | cons a rest ih =>
    obtain ⟨qa, ha, hrest⟩ := h1
    exact ⟨qa, ha, ih hrest⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Op] [DecidableEq Resp] in
private theorem evalRel_of_evalRelTo {T : ObjectType Q Op Resp}
    {cs : List (OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp))} {q₀ q₁ : Q}
    (h : evalRelTo T q₀ cs q₁) :
    T.evalRel q₀ (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing q₀ with
  | nil => trivial
  | cons c rest ih =>
    cases c with
    | mk p u op res =>
      cases u
      obtain ⟨qm, hdel, hrest⟩ := h
      exact ⟨rfl, qm, hdel, ih hrest⟩

/-- Convert a `LinRecord` to its `OpCall` on the single implemented object `()`. -/
private def LinRecord.toCall (rec : LinRecord P Op Resp) :
    OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) :=
  ⟨rec.id.proc, (), rec.op, rec.res⟩

/-- Construct the strictly ordered list of `LinRecord`s for all successful `line:g_r_cas` steps
strictly before horizon `N`, maintaining state-chain conformance up to `(tr.states N).stateObj`. -/
private theorem exists_linRecords (tr : Trace (P := P) T hApply) (N : ℕ) :
    ∃ recs : List (LinRecord P Op Resp),
      recs.Pairwise (fun a b ↦ a.step < b.step) ∧
      (∀ rec ∈ recs, rec.step < N ∧
        StateCASSuccFor tr rec.step (.real rec.id) (.val rec.res) ∧
        ∃ k_inv < rec.step, IsInvokeStep tr k_inv rec.id rec.op) ∧
      (∀ k < N, ∀ o r, StateCASSuccFor tr k o r →
        ∃ rec ∈ recs, rec.step = k ∧ o = .real rec.id ∧ r = .val rec.res) ∧
      evalRelTo T T.init (recs.map LinRecord.toCall) (tr.states N).stateObj.state := by
  induction N with
  | zero =>
    refine ⟨[], .nil, fun _ hm ↦ False.elim (List.not_mem_nil hm), fun _ hk ↦ by omega, ?_⟩
    rw [tr.states_zero]; rfl
  | succ m ih =>
    obtain ⟨recs, hpw, hmem, hcomp, heval⟩ := ih
    by_cases hlin : IsLinStep tr m
    · obtain ⟨p, st, ann, ns, nr, hsc⟩ := hlin
      obtain ⟨id, op, r, _, _, _, _, hinv, hdel, hsucc⟩ := isStateCASSuccStep_extract hsc
      let recNew : LinRecord P Op Resp := ⟨m, id, op, r⟩
      refine ⟨recs ++ [recNew], ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        exact (hmem a ha).1
      · intro rec hrec
        rcases List.mem_append.mp hrec with h1 | h2
        · obtain ⟨hlt, hs, hi⟩ := hmem rec h1
          exact ⟨Nat.lt_succ_of_lt hlt, hs, hi⟩
        · rw [List.mem_singleton.mp h2]
          exact ⟨Nat.lt_succ_self m, hsucc, hinv⟩
      · intro k hk o r' hsucc'
        by_cases hkm : k < m
        · obtain ⟨rec, hrec, hst, ho, hr⟩ := hcomp k hkm o r' hsucc'
          exact ⟨rec, List.mem_append_left _ hrec, hst, ho, hr⟩
        · have hkeq : k = m := by omega
          subst hkeq
          obtain ⟨ho, hr⟩ := stateCASSuccFor_step_unique hsucc' hsucc
          exact ⟨recNew, List.mem_append_right _ (List.mem_singleton_self recNew), rfl, ho, hr⟩
      · rw [List.map_append, List.map_singleton]
        exact evalRelTo_append heval hdel
    · have hS_eq : (tr.states (m + 1)).stateObj = (tr.states m).stateObj := by
        apply stateObj_eq_of_no_stateCASSucc tr (Nat.le_succ m)
        intro k hk1 hk2 p st ann ns nr hsc
        have hkm : k = m := by omega
        subst hkm
        exact hlin ⟨p, st, ann, ns, nr, hsc⟩
      refine ⟨recs, hpw, ?_, ?_, by rw [hS_eq]; exact heval⟩
      · intro rec hrec
        obtain ⟨hlt, hs, hi⟩ := hmem rec hrec
        exact ⟨Nat.lt_succ_of_lt hlt, hs, hi⟩
      · intro k hk o r' hsucc'
        by_cases hkm : k < m
        · exact hcomp k hkm o r' hsucc'
        · have hkeq : k = m := by omega
          subst hkeq
          rw [stateCASSuccFor_iff] at hsucc'
          obtain ⟨p, st, ann, ns, hsc, _, _, _⟩ := hsucc'
          exact False.elim (hlin ⟨p, st, ann, ns, r', hsc⟩)

/-- Every non-`idle` phase other than `returnResp` transitions to a non-`idle` phase and leaves
`history` and `completedCount` unchanged. -/
private theorem stepFn_other_phase_props (s : Config P Q Op Resp) {p : P}
    (hni : s.threads p ≠ .idle) (hnr : ∀ op ts r, s.threads p ≠ .returnResp op ts r) :
    ((stepFn hApply s p).1.threads p ≠ .idle) ∧
    (stepFn hApply s p).1.completedCount p = s.completedCount p ∧
    (stepFn hApply s p).1.history = s.history := by
  obtain ⟨hcc, hhist, hfalse⟩ := stepFn_of_ne_returnResp hApply s p hnr
  exact ⟨(universalSystem P T hApply).active_after_step_false hni hfalse,
    congrFun hcc p, hhist⟩

/-- At any non-`p` step, `threads p` and `completedCount p` are unchanged. -/
private theorem stepFn_frame_other' (s : Config P Q Op Resp) {p q : P} (hpq : p ≠ q) :
    (stepFn hApply s q).1.threads p = s.threads p ∧
      (stepFn hApply s q).1.completedCount p = s.completedCount p :=
  ⟨stepFn_threads_of_ne hApply s hpq, stepFn_completedCount_of_ne hApply s hpq⟩

/-- At any non-`p` step, `history | p` is unchanged. -/
private theorem procSubhistory_step_other {s : Config P Q Op Resp} {p q : P} (hpq : p ≠ q) :
    History.procSubhistory (stepFn hApply s q).1.history p =
      History.procSubhistory s.history p := by
  cases hth : s.threads q with
  | returnResp op ts r =>
    rw [stepFn_returnResp hApply hth]
    simp only [History.procSubhistory_append, History.procSubhistory_cons,
      Event.proc_resp, History.procSubhistory_nil, Ne.symm hpq, ↓reduceIte, List.append_nil]
  | _ =>
    rw [(stepFn_of_ne_returnResp hApply s q
      (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)).2.1]

/-- Exact per-process decomposition of `(tr.states N).history | p` into its completed `OpCall`s
plus an optional trailing pending invocation. -/
private theorem exists_procCalls_of_trace (tr : Trace (P := P) T hApply) (N : ℕ) (p : P) :
    ∃ cs : List (OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)),
      cs.length = (tr.states N).completedCount p ∧
      (∀ (j : ℕ) (hj : j < cs.length),
        cs[j].proc = p ∧
        (∃ k_inv < N, IsInvokeStep tr k_inv ⟨p, j⟩ cs[j].op) ∧
        (∃ k_done < N, IsOpDoneStep tr k_done ⟨p, j⟩ cs[j].res)) ∧
      (((tr.states N).threads p = .idle ∧
          History.procSubhistory (tr.states N).history p = cs.flatMap OpCall.toEvents) ∨
        ∃ op_p, (tr.states N).threads p ≠ .idle ∧
          (∃ k_inv < N, IsInvokeStep tr k_inv ⟨p, cs.length⟩ op_p) ∧
          History.procSubhistory (tr.states N).history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op_p]) := by
  induction N with
  | zero =>
    refine ⟨[], by rw [tr.states_zero]; rfl, fun _ hj ↦ by simp at hj, Or.inl ?_⟩
    rw [tr.states_zero]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨cs, hlen, hcs, hbranch⟩ := ih
    have hcs_lift : ∀ (j : ℕ) (hj : j < cs.length),
        cs[j].proc = p ∧
        (∃ k_inv < m + 1, IsInvokeStep tr k_inv ⟨p, j⟩ cs[j].op) ∧
        (∃ k_done < m + 1, IsOpDoneStep tr k_done ⟨p, j⟩ cs[j].res) := by
      intro j hj
      obtain ⟨hp, ⟨ki, hki, hi⟩, ⟨kd, hkd, hd⟩⟩ := hcs j hj
      exact ⟨hp, ⟨ki, Nat.lt_succ_of_lt hki, hi⟩, ⟨kd, Nat.lt_succ_of_lt hkd, hd⟩⟩
    have hv := tr.valid m
    cases hs : tr.steps m with
    | none =>
      rw [hs] at hv
      refine ⟨cs, by rw [hv]; exact hlen, hcs_lift, ?_⟩
      rcases hbranch with ⟨hidle, hsub⟩ | ⟨op_p, hni, ⟨ki, hki, hi⟩, hsub⟩
      · exact Or.inl ⟨by rw [hv]; exact hidle, by rw [hv]; exact hsub⟩
      · exact Or.inr ⟨op_p, by rw [hv]; exact hni, ⟨ki, Nat.lt_succ_of_lt hki, hi⟩,
          by rw [hv]; exact hsub⟩
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q =>
        obtain ⟨hq_idle, op, hst⟩ := hv
        by_cases hpq : p = q
        · subst hpq
          rcases hbranch with ⟨_, hsub⟩ | ⟨_, hni, _, _⟩
          · refine ⟨cs, by rw [hst]; exact hlen, hcs_lift, Or.inr ⟨op, ?_, ?_, ?_⟩⟩
            · rw [hst]; simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
            · exact ⟨m, Nat.lt_succ_self m, hs, hlen.symm,
                by rw [hst]; simp only [Function.update_self]⟩
            · rw [hst]
              simp only [History.procSubhistory_append, History.procSubhistory_cons,
                Event.proc_inv, History.procSubhistory_nil, ↓reduceIte, hsub]
          · exact absurd hq_idle hni
        · have hsub_eq : History.procSubhistory (tr.states (m + 1)).history p =
              History.procSubhistory (tr.states m).history p := by
            rw [hst]
            simp only [History.procSubhistory_append, History.procSubhistory_cons,
              Event.proc_inv, History.procSubhistory_nil, Ne.symm hpq, ↓reduceIte, List.append_nil]
          have hth_eq : (tr.states (m + 1)).threads p = (tr.states m).threads p := by
            rw [hst]; simp only [Function.update_of_ne hpq]
          refine ⟨cs, by rw [hst]; exact hlen, hcs_lift, ?_⟩
          rcases hbranch with ⟨hidle, hsub⟩ | ⟨op_p, hni, ⟨ki, hki, hi⟩, hsub⟩
          · exact Or.inl ⟨hth_eq.trans hidle, hsub_eq.trans hsub⟩
          · exact Or.inr ⟨op_p, hth_eq ▸ hni, ⟨ki, Nat.lt_succ_of_lt hki, hi⟩,
              hsub_eq.trans hsub⟩
      | exec q done =>
        by_cases hpq : p = q
        · subst hpq
          cases hth : (tr.states m).threads p with
          | idle =>
            have hst : tr.states (m + 1) = tr.states m := by
              rw [trace_exec_eq hs, stepFn_idle hApply hth]
            refine ⟨cs, by rw [hst]; exact hlen, hcs_lift, ?_⟩
            rcases hbranch with ⟨hidle, hsub⟩ | ⟨_, hni, _, _⟩
            · exact Or.inl ⟨by rw [hst]; exact hidle, by rw [hst]; exact hsub⟩
            · exact absurd hth hni
          | returnResp op ts r =>
            rcases hbranch with ⟨hidle, _⟩ | ⟨op_p, _, ⟨ki_p, hki_p, hi_p⟩, hsub⟩
            · rw [hth] at hidle; nomatch hidle
            · have hdone : done = true := by
                have hd := trace_exec_done_eq hs; rw [stepFn_returnResp hApply hth] at hd; exact hd
              subst hdone
              have hph := validPhase_returnResp ((traceInv_holds tr m).phase_valid p) hth
              obtain ⟨⟨⟨ki', hki', hi'⟩, _, _, _, _⟩, _⟩ := hph
              rw [← hlen] at hi'
              have hop_eq : op_p = op := (isInvokeStep_unique hi_p hi').2
              subst hop_eq
              let cNew : OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) := ⟨p, (), op_p, r⟩
              refine ⟨cs ++ [cNew], ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
              · rw [List.length_append, List.length_singleton, trace_exec_eq hs,
                  stepFn_returnResp hApply hth]
                simp only [Function.update_self, hlen]
              · intro j hj
                rw [List.length_append, List.length_singleton] at hj
                by_cases hjl : j < cs.length
                · simp only [List.getElem_append_left hjl]
                  exact hcs_lift j hjl
                · have hjeq : j = cs.length := by omega
                  subst hjeq
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_singleton]
                  exact ⟨rfl, ⟨ki_p, Nat.lt_succ_of_lt hki_p, hi_p⟩,
                    ⟨m, Nat.lt_succ_self m, hs, hlen.symm, op_p, ts, hth⟩⟩
              · rw [trace_exec_eq hs, stepFn_returnResp hApply hth]
                simp only [Function.update_self]
              · rw [trace_exec_eq hs, stepFn_returnResp hApply hth]
                simp only [History.procSubhistory_append, History.procSubhistory_cons,
                  Event.proc_resp, History.procSubhistory_nil, ↓reduceIte, hsub,
                  List.flatMap_append, List.flatMap_singleton, OpCall.toEvents, List.append_assoc,
                  List.singleton_append, cNew]
          | _ =>
            rcases hbranch with ⟨hidle, _⟩ | ⟨op_p, _, ⟨ki_p, hki_p, hi_p⟩, hsub⟩
            · rw [hth] at hidle; nomatch hidle
            · obtain ⟨hni', hcc', hhist'⟩ := stepFn_other_phase_props (hApply := hApply)
                (tr.states m) (by rw [hth]; exact fun h ↦ nomatch h)
                (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)
              rw [← trace_exec_eq hs] at hni' hcc' hhist'
              refine ⟨cs, hlen.trans hcc'.symm, hcs_lift, Or.inr ⟨op_p, hni',
                ⟨ki_p, Nat.lt_succ_of_lt hki_p, hi_p⟩, by rw [hhist']; exact hsub⟩⟩
        · obtain ⟨hth_eq, hcc_eq⟩ := stepFn_frame_other' (hApply := hApply) (tr.states m) hpq
          have hsub_eq := procSubhistory_step_other (hApply := hApply) (s := tr.states m) hpq
          rw [← trace_exec_eq hs] at hth_eq hcc_eq hsub_eq
          refine ⟨cs, hlen.trans hcc_eq.symm, hcs_lift, ?_⟩
          rcases hbranch with ⟨hidle, hsub⟩ | ⟨op_p, hni, ⟨ki, hki, hi⟩, hsub⟩
          · exact Or.inl ⟨hth_eq.trans hidle, hsub_eq.trans hsub⟩
          · exact Or.inr ⟨op_p, hth_eq ▸ hni, ⟨ki, Nat.lt_succ_of_lt hki, hi⟩,
              hsub_eq.trans hsub⟩

/-- A list whose `f`-values are strictly increasing and cover `[base, base + n)` maps under `f`
to `List.range' base n`. -/
private theorem pairwise_lt_map_range' {α : Type*} (f : α → ℕ) (l : List α) (base n : ℕ)
    (hpw : l.Pairwise (fun a b ↦ f a < f b))
    (hmem : ∀ a ∈ l, base ≤ f a ∧ f a < base + n)
    (hsurj : ∀ j, base ≤ j → j < base + n → ∃ a ∈ l, f a = j) :
    l.map f = List.range' base n := by
  induction n generalizing l base with
  | zero =>
    cases l with
    | nil => rfl
    | cons x xs =>
      have := hmem x List.mem_cons_self
      omega
  | succ n' ih =>
    obtain ⟨a, ha, hfa⟩ := hsurj base le_rfl (by omega)
    cases l with
    | nil => exact False.elim (List.not_mem_nil ha)
    | cons x xs =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨hxl, hpw_xs⟩ := hpw
      have hfx : f x = base := by
        rcases List.mem_cons.mp ha with rfl | haxs
        · exact hfa
        · have hle := (hmem x List.mem_cons_self).1
          have hlt := hxl a haxs
          omega
      have ih_xs := ih xs (base + 1) hpw_xs
        (fun y hy ↦
          ⟨by have := hxl y hy; omega, by have := (hmem y (List.mem_cons_of_mem _ hy)).2; omega⟩)
        (fun j hj1 hj2 ↦ by
          obtain ⟨b, hb, hfb⟩ := hsurj j (by omega) (by omega)
          rcases List.mem_cons.mp hb with rfl | hbxs
          · omega
          · exact ⟨b, hbxs, hfb⟩)
      simp only [List.map_cons, hfx, ih_xs, List.range'_succ]

/-- Every invocation event in `(tr.states N).history` at `invPos = some pos` originated from an
`IsInvokeStep` at some step `k < N` where `(tr.states k).history.length = pos`. -/
private theorem history_length_mono (tr : Trace (P := P) T hApply) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (tr.states t₁).history.length ≤ (tr.states t₂).history.length := by
  induction t₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hstep : (tr.states m).history.length ≤ (tr.states (m + 1)).history.length := by
      have hv := tr.valid m
      cases hs : tr.steps m with
      | none => rw [hs] at hv; rw [hv]
      | some lbl =>
        rw [hs] at hv
        cases lbl with
        | invoke q =>
          obtain ⟨_, _, hst⟩ := hv; rw [hst, List.length_append, List.length_singleton]; omega
        | exec q _ =>
          rw [trace_exec_eq hs]
          cases hth : (tr.states m).threads q with
          | returnResp _ _ _ =>
            rw [stepFn_returnResp hApply hth, List.length_append, List.length_singleton]; omega
          | _ =>
            rw [(stepFn_of_ne_returnResp hApply (tr.states m) q
              (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)).2.1]
    exact Nat.le_trans ih hstep

omit [DecidableEq Op] [DecidableEq Resp] in
/-- If `nthProcPos p (H ++ [ev]) n = some pos` with `pos ≥ H.length`, then `pos = H.length`,
`ev.proc = p`, and `n = (H | p).length`. -/
private theorem nthProcPos_append_singleton_eq
    {H : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)}
    {ev : Event P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)} {p : P} {n pos : ℕ}
    (h : History.nthProcPos p (H ++ [ev]) n = some pos) (hge : ¬ pos < H.length) :
    pos = H.length ∧ ev.proc = p ∧ n = (History.procSubhistory H p).length := by
  obtain ⟨hlt_app, hget⟩ := History.nthProcPos_lt_length h
  rw [List.length_append, List.length_singleton] at hlt_app
  have hpos : pos = H.length := by omega
  subst hpos
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_singleton,
    ↓reduceIte, Option.map_some, Option.some.injEq] at hget
  have hge_idx : (History.procSubhistory H p).length ≤ n := by
    by_contra hlt_n
    rw [History.nthProcPos_append_left [ev] (Nat.lt_of_not_ge hlt_n)] at h
    exact hge (History.nthProcPos_lt_length h).1
  rw [History.nthProcPos_append_right H [ev] hge_idx] at h
  have hsub0 : n - (History.procSubhistory H p).length = 0 := by
    by_contra hne
    have hnone : History.nthProcPos p [ev] (n - (History.procSubhistory H p).length) = none := by
      have hlen1 : (History.procSubhistory [ev] p).length ≤ 1 := by
        simp only [History.procSubhistory_cons, History.procSubhistory_nil, hget, ↓reduceIte,
          List.length_singleton, le_refl]
      exact Option.eq_none_iff_forall_ne_some.mpr fun x hx ↦ by
        have := (History.nthProcPos_isSome_iff p [ev] _).mp (by rw [hx]; rfl)
        omega
    rw [hnone] at h; nomatch h
  exact ⟨rfl, hget, by omega⟩

private theorem history_eq_of_exec_ne_returnResp (tr : Trace (P := P) T hApply) {m : ℕ} {q : P}
    {done : Bool} (hs : tr.steps m = some (.exec q done))
    (hnr : ∀ op ts r, (tr.states m).threads q ≠ .returnResp op ts r) :
    (tr.states (m + 1)).history = (tr.states m).history := by
  rw [trace_exec_eq hs]
  exact (stepFn_of_ne_returnResp hApply (tr.states m) q hnr).2.1

/-- Every invocation event in `(tr.states N).history` at `invPos = some pos` originated from an
`IsInvokeStep` at some step `k < N` where `(tr.states k).history.length = pos`. -/
private theorem history_invPos_step (tr : Trace (P := P) T hApply) (N : ℕ) {e : OpId P}
    {pos : ℕ} (hinv : History.invPos (tr.states N).history e = some pos) :
    ∃ k < N, ∃ op, IsInvokeStep tr k e op ∧ (tr.states k).history.length = pos := by
  induction N with
  | zero =>
    rw [tr.states_zero, initConfig_history] at hinv
    simp only [History.invPos, History.nthProcPos, List.nthFilterPos] at hinv
    nomatch hinv
  | succ m ih =>
    have hv := tr.valid m
    cases hs : tr.steps m with
    | none =>
      rw [hs] at hv; rw [hv] at hinv
      obtain ⟨k, hk, op, hi, hl⟩ := ih hinv
      exact ⟨k, Nat.lt_succ_of_lt hk, op, hi, hl⟩
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q =>
        obtain ⟨hq_idle, op, hst⟩ := hv
        rw [hst] at hinv
        by_cases hlt : pos < (tr.states m).history.length
        · obtain ⟨k, hk, op', hi, hl⟩ := ih (History.nthProcPos_of_append_lt hinv hlt)
          exact ⟨k, Nat.lt_succ_of_lt hk, op', hi, hl⟩
        · obtain ⟨hpos, hp_eq, hn_eq⟩ := nthProcPos_append_singleton_eq hinv hlt
          dsimp only [Event.proc] at hp_eq
          have hlen_m := (traceInv_holds tr m).history_len e.proc
          rw [← hp_eq, hq_idle] at hlen_m
          simp only [↓reduceIte] at hlen_m
          rw [hp_eq] at hlen_m
          refine ⟨m, Nat.lt_succ_self m, op, ⟨?_, by omega, ?_⟩, hpos.symm⟩
          · rw [← hp_eq]; exact hs
          · rw [hst, ← hp_eq]; simp only [Function.update_self]
      | exec q _ =>
        cases hth : (tr.states m).threads q with
        | returnResp op ts r =>
          have hhist : (tr.states (m + 1)).history = (tr.states m).history ++ [.resp q () r] := by
            rw [trace_exec_eq hs, stepFn_returnResp hApply hth]
          rw [hhist] at hinv
          by_cases hlt : pos < (tr.states m).history.length
          · obtain ⟨k, hk, op', hi, hl⟩ := ih (History.nthProcPos_of_append_lt hinv hlt)
            exact ⟨k, Nat.lt_succ_of_lt hk, op', hi, hl⟩
          · obtain ⟨_, hp_eq, hn_eq⟩ := nthProcPos_append_singleton_eq hinv hlt
            dsimp only [Event.proc] at hp_eq
            have hlen_m := (traceInv_holds tr m).history_len e.proc
            rw [← hp_eq, hth] at hlen_m
            simp only [reduceCtorEq, ↓reduceIte] at hlen_m
            rw [hp_eq] at hlen_m
            omega
        | _ =>
          have hhist := history_eq_of_exec_ne_returnResp tr hs
            (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)
          rw [hhist] at hinv
          obtain ⟨k, hk, op', hi, hl⟩ := ih hinv
          exact ⟨k, Nat.lt_succ_of_lt hk, op', hi, hl⟩

/-- Every response event in `(tr.states N).history` at `respPos = some pos` originated from an
`IsOpDoneStep` at some step `k < N` where `(tr.states k).history.length = pos`. -/
private theorem history_respPos_step (tr : Trace (P := P) T hApply) (N : ℕ) {e : OpId P}
    {pos : ℕ} (hresp : History.respPos (tr.states N).history e = some pos) :
    ∃ k < N, ∃ r, IsOpDoneStep tr k e r ∧ (tr.states k).history.length = pos := by
  induction N with
  | zero =>
    rw [tr.states_zero, initConfig_history] at hresp
    simp only [History.respPos, History.nthProcPos, List.nthFilterPos] at hresp
    nomatch hresp
  | succ m ih =>
    have hv := tr.valid m
    cases hs : tr.steps m with
    | none =>
      rw [hs] at hv; rw [hv] at hresp
      obtain ⟨k, hk, r, hd, hl⟩ := ih hresp
      exact ⟨k, Nat.lt_succ_of_lt hk, r, hd, hl⟩
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q =>
        obtain ⟨hq_idle, op, hst⟩ := hv
        rw [hst] at hresp
        by_cases hlt : pos < (tr.states m).history.length
        · obtain ⟨k, hk, r, hd, hl⟩ := ih (History.nthProcPos_of_append_lt hresp hlt)
          exact ⟨k, Nat.lt_succ_of_lt hk, r, hd, hl⟩
        · obtain ⟨_, hp_eq, hn_eq⟩ := nthProcPos_append_singleton_eq hresp hlt
          dsimp only [Event.proc] at hp_eq
          have hlen_m := (traceInv_holds tr m).history_len e.proc
          rw [← hp_eq, hq_idle] at hlen_m
          simp only [↓reduceIte] at hlen_m
          rw [hp_eq] at hlen_m
          omega
      | exec q done =>
        cases hth : (tr.states m).threads q with
        | returnResp op ts r =>
          have hdone : done = true := by
            have hd := trace_exec_done_eq hs; rw [stepFn_returnResp hApply hth] at hd; exact hd
          subst hdone
          have hhist : (tr.states (m + 1)).history = (tr.states m).history ++ [.resp q () r] := by
            rw [trace_exec_eq hs, stepFn_returnResp hApply hth]
          rw [hhist] at hresp
          by_cases hlt : pos < (tr.states m).history.length
          · obtain ⟨k, hk, r', hd, hl⟩ := ih (History.nthProcPos_of_append_lt hresp hlt)
            exact ⟨k, Nat.lt_succ_of_lt hk, r', hd, hl⟩
          · obtain ⟨hpos, hp_eq, hn_eq⟩ := nthProcPos_append_singleton_eq hresp hlt
            dsimp only [Event.proc] at hp_eq
            have hlen_m := (traceInv_holds tr m).history_len e.proc
            rw [← hp_eq, hth] at hlen_m
            simp only [reduceCtorEq, ↓reduceIte] at hlen_m
            rw [hp_eq] at hlen_m
            refine ⟨m, Nat.lt_succ_self m, r, ⟨?_, by omega, op, ts, ?_⟩, hpos.symm⟩
            · rw [← hp_eq]; exact hs
            · rw [← hp_eq]; exact hth
        | _ =>
          have hhist := history_eq_of_exec_ne_returnResp tr hs
            (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)
          rw [hhist] at hresp
          obtain ⟨k, hk, r', hd, hl⟩ := ih hresp
          exact ⟨k, Nat.lt_succ_of_lt hk, r', hd, hl⟩

/-! ### Main Linearizability Theorems (`theorem:linearizable`) -/

/-- **Theorem (`theorem:linearizable`, trace-prefix form)**: For every trace `tr` of Algorithm 1
and every finite horizon `N`, the external history `(tr.states N).history` is linearizable with
respect to `T.toSeqSpec`. -/
theorem trace_linearizable (tr : Trace (P := P) T hApply) (N : ℕ) :
    IsLinearizable (fun _ : Unit ↦ T.toSeqSpec (P := P)) (tr.states N).history := by
  let H := (tr.states N).history
  obtain ⟨recs, hpw_step, hmem_rec, hcomp_rec, heval⟩ := exists_linRecords tr N
  -- Distinct operation ids in `recs`.
  have hpw_id : recs.Pairwise (fun a b ↦ a.id ≠ b.id) := by
    refine hpw_step.imp_of_mem fun {a b} ha hb hlt heq ↦ ?_
    have h1 := (hmem_rec a ha).2.1
    have h2 := (hmem_rec b hb).2.1
    rw [heq] at h1
    have hst := (linearized_at_most_once tr h1 h2).1
    omega
  -- For any `rec ∈ recs`, `rec.id.idx ≤ completedCount`, and equality implies active thread.
  have hrec_bound : ∀ rec ∈ recs,
      rec.id.idx ≤ (tr.states N).completedCount rec.id.proc ∧
      (rec.id.idx = (tr.states N).completedCount rec.id.proc →
        (tr.states N).threads rec.id.proc ≠ .idle) := by
    intro rec hrec
    obtain ⟨hltN, _, k_inv, hkinv, hinv⟩ := hmem_rec rec hrec
    have hk_lt_N : k_inv < N := Nat.lt_trans hkinv hltN
    have hmono := completedCount_mono tr (Nat.le_of_lt hk_lt_N) rec.id.proc
    rw [hinv.2.1] at hmono
    refine ⟨hmono, fun heq hidle ↦ ?_⟩
    have hv := tr.valid k_inv; rw [hinv.1] at hv
    obtain ⟨_, _, hst⟩ := hv
    have hcc1 : (tr.states (k_inv + 1)).completedCount rec.id.proc = rec.id.idx := by
      rw [hst]; exact hinv.2.1
    have hactive : ∀ t, k_inv + 1 ≤ t → t ≤ N →
        (tr.states t).threads rec.id.proc ≠ .idle := by
      intro t h1 h2
      induction t, h1 using Nat.le_induction with
      | base => rw [hinv.2.2]; exact fun h ↦ nomatch h
      | succ m hm ih =>
        have hni_m := ih (Nat.le_of_lt h2)
        have hcc_m : (tr.states m).completedCount rec.id.proc = rec.id.idx := by
          have ha := completedCount_mono tr hm rec.id.proc
          have hb := completedCount_mono tr (Nat.le_of_lt h2) rec.id.proc
          omega
        have hvm := tr.valid m
        cases hsm : tr.steps m with
        | none => rw [hsm] at hvm; rw [hvm]; exact hni_m
        | some lbl =>
          rw [hsm] at hvm
          cases lbl with
          | invoke q =>
            obtain ⟨hq, _, hstm⟩ := hvm
            by_cases hpq : rec.id.proc = q
            · subst hpq; exact absurd hq hni_m
            · rw [hstm]; simp only [Function.update_of_ne hpq]; exact hni_m
          | exec q done =>
            by_cases hpq : rec.id.proc = q
            · subst hpq
              cases hthm : (tr.states m).threads rec.id.proc with
              | idle => exact absurd hthm hni_m
              | returnResp _ _ _ =>
                have hcc_next :
                    (tr.states (m + 1)).completedCount rec.id.proc = rec.id.idx + 1 := by
                  rw [trace_exec_eq hsm, stepFn_returnResp hApply hthm]
                  simp only [Function.update_self, hcc_m]
                have hmono' := completedCount_mono tr h2 rec.id.proc
                omega
              | _ =>
                have hprops := stepFn_other_phase_props (hApply := hApply) (tr.states m) hni_m
                  (fun _ _ _ h ↦ by rw [hthm] at h; nomatch h)
                rw [trace_exec_eq hsm]; exact hprops.1
            · rw [trace_exec_eq hsm]
              rw [(stepFn_frame_other' (hApply := hApply) (tr.states m) hpq).1]
              exact hni_m
    exact hactive N (by omega) le_rfl hidle
  -- Helper: if `id` has `id.idx < completedCount id.proc` at time `t`, it completed before `t`.
  have hex_done_of_lt : ∀ (t : ℕ) (id : OpId P),
      id.idx < (tr.states t).completedCount id.proc →
      ∃ k_d < t, ∃ r, IsOpDoneStep tr k_d id r := by
    intro t id
    induction t with
    | zero => rw [tr.states_zero, initConfig_completedCount]; omega
    | succ j ih =>
      intro hlt
      rcases completedCount_step_cases tr j id.proc with heq | ⟨r, hdone, hsucc⟩
      · rw [heq] at hlt
        obtain ⟨kd, hkd, r, hd⟩ := ih hlt
        exact ⟨kd, Nat.lt_succ_of_lt hkd, r, hd⟩
      · by_cases hcur : (tr.states j).completedCount id.proc = id.idx
        · exact ⟨j, Nat.lt_succ_self j, r, by simpa only [hcur] using hdone⟩
        · obtain ⟨kd, hkd, r', hd'⟩ := ih (by omega)
          exact ⟨kd, Nat.lt_succ_of_lt hkd, r', hd'⟩
  -- For any fixed process `p`, `recs.filter (·.id.proc = p)` is strictly increasing in `id.idx`.
  have hpw_proc_idx : ∀ p : P,
      (recs.filter fun rec ↦ decide (rec.id.proc = p)).Pairwise
        (fun a b ↦ a.id.idx < b.id.idx) := by
    intro p
    refine (hpw_step.filter _).imp_of_mem fun {a b} ha hb hstep ↦ ?_
    obtain ⟨ha_mem, ha_p⟩ := List.mem_filter.mp ha
    obtain ⟨hb_mem, hb_p⟩ := List.mem_filter.mp hb
    have hap : a.id.proc = p := of_decide_eq_true ha_p
    have hbp : b.id.proc = p := of_decide_eq_true hb_p
    have hne_id : a.id ≠ b.id := by
      intro heq
      have h1 := (hmem_rec a ha_mem).2.1
      have h2 := (hmem_rec b hb_mem).2.1
      rw [heq] at h1
      have := (linearized_at_most_once tr h1 h2).1
      omega
    have hne_idx : a.id.idx ≠ b.id.idx :=
      fun heq ↦ hne_id (OpId.ext (hap.trans hbp.symm) heq)
    by_contra hge
    have hlt_idx : b.id.idx < a.id.idx := by omega
    obtain ⟨_, _, k_inv_a, hka, hinv_a⟩ := hmem_rec a ha_mem
    have hlt_cc : b.id.idx < (tr.states k_inv_a).completedCount b.id.proc := by
      rw [hbp, ← hap, hinv_a.2.1]; exact hlt_idx
    obtain ⟨k_d_b, hkd_b, r_b, hd_b⟩ := hex_done_of_lt k_inv_a b.id hlt_cc
    obtain ⟨k_lin_b, hkl_b, hsucc_b⟩ := complete_implies_linearized tr hd_b
    have hb_eq := (linearized_at_most_once tr hsucc_b (hmem_rec b hb_mem).2.1).1
    omega
  -- Exact range characterization of `recs_p.map (·.id.idx)` for each process `p`.
  let pendingLin := recs.filter fun rec ↦
    decide (rec.id.idx = (tr.states N).completedCount rec.id.proc)
  have hpending_sub : ∀ p : P,
      (pendingLin.filter fun rec ↦ decide (rec.id.proc = p)).length ≤ 1 := by
    intro p
    have hpw_pend : (pendingLin.filter fun rec ↦ decide (rec.id.proc = p)).Pairwise
        (fun a b ↦ a.id ≠ b.id) := (hpw_id.filter _).filter _
    cases hfl : pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
        rw [hfl, List.pairwise_cons] at hpw_pend
        have ha_mem : a ∈ pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) :=
          hfl ▸ List.mem_cons_self
        have hb_mem : b ∈ pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) :=
          hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha_mem
        obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb_mem
        have hap : a.id.proc = p := of_decide_eq_true ha2
        have hbp : b.id.proc = p := of_decide_eq_true hb2
        have hai : a.id.idx = (tr.states N).completedCount p :=
          hap ▸ of_decide_eq_true (List.mem_filter.mp ha1).2
        have hbi : b.id.idx = (tr.states N).completedCount p :=
          hbp ▸ of_decide_eq_true (List.mem_filter.mp hb1).2
        exact absurd (OpId.ext (hap.trans hbp.symm) (hai.trans hbi.symm))
          (hpw_pend.1 b List.mem_cons_self)
  -- Construct response extension `R`, extended history `H'`, and sequential history `S`.
  let R : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) :=
    pendingLin.map fun rec ↦ Event.resp rec.id.proc () rec.res
  let H' := H ++ R
  let calls := recs.map LinRecord.toCall
  let S := calls.flatMap OpCall.toEvents
  -- Prove per-process properties: `R | p`, `IsSequential (H' | p)`, `complete (H' | p) = S | p`,
  -- and `recs_p.map (·.id.idx) = List.range recs_p.length`.
  have hproc_all : ∀ p : P,
      History.IsSequential (History.procSubhistory H' p) ∧
      History.complete (History.procSubhistory H' p) = History.procSubhistory S p ∧
      (recs.filter fun rec ↦ decide (rec.id.proc = p)).map (fun rec ↦ rec.id.idx) =
        List.range (recs.filter fun rec ↦ decide (rec.id.proc = p)).length := by
    intro p
    obtain ⟨cs, hcs_len, hcs_spec, hbranch⟩ := exists_procCalls_of_trace tr N p
    let recs_p := recs.filter fun rec ↦ decide (rec.id.proc = p)
    have hR_p : History.procSubhistory R p =
        (pendingLin.filter fun rec ↦ decide (rec.id.proc = p)).map
          (fun rec ↦ Event.resp rec.id.proc () rec.res) := by
      simp only [R, History.procSubhistory, List.filter_map]
      rfl
    have hS_p : History.procSubhistory S p =
        (recs_p.map LinRecord.toCall).flatMap OpCall.toEvents := by
      simp only [S, calls, History.procSubhistory_flatMap_toEvents, List.filter_map]
      rfl
    have hsurj_comp : ∀ j < cs.length, ∃ rec ∈ recs_p, rec.id.idx = j := by
      intro j hj
      obtain ⟨_, _, k_d, hkd, hd⟩ := hcs_spec j hj
      obtain ⟨k_lin, hkl, hsucc⟩ := complete_implies_linearized tr hd
      obtain ⟨rec, hrec, _, ho, _⟩ := hcomp_rec k_lin (Nat.lt_trans hkl hkd) _ _ hsucc
      have hid : rec.id = ⟨p, j⟩ := by injection ho.symm
      exact ⟨rec, List.mem_filter.mpr ⟨hrec, decide_eq_true (congrArg OpId.proc hid)⟩,
        congrArg OpId.idx hid⟩
    have hpw_p := hpw_proc_idx p
    cases hfl : pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) with
    | nil =>
      -- No pending linearized op for `p`: `R | p = []`, `recs_p` covers `[0, cs.length)`.
      have hmap_range : recs_p.map (fun rec ↦ rec.id.idx) = List.range cs.length := by
        rw [List.range_eq_range']
        apply pairwise_lt_map_range' (fun rec ↦ rec.id.idx) recs_p 0 cs.length hpw_p
        · intro a ha
          obtain ⟨ha_mem, ha_p⟩ := List.mem_filter.mp ha
          have hap : a.id.proc = p := of_decide_eq_true ha_p
          have hle := (hrec_bound a ha_mem).1
          rw [hap, ← hcs_len] at hle
          have hne : a.id.idx ≠ cs.length := by
            intro heq
            have ha_pend : a ∈ pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr
                ⟨ha_mem, decide_eq_true (by rw [hap, ← hcs_len, heq])⟩, decide_eq_true hap⟩
            rw [hfl] at ha_pend
            exact List.not_mem_nil ha_pend
          exact ⟨Nat.zero_le _, by omega⟩
        · intro j _ hj; exact hsurj_comp j (by omega)
      have hlen_rp : recs_p.length = cs.length := by
        have := congrArg List.length hmap_range
        simpa only [List.length_map, List.length_range] using this
      have hcalls_eq : recs_p.map LinRecord.toCall = cs := by
        apply List.ext_getElem (by rw [List.length_map, hlen_rp])
        intro j h1 h2
        have hj : j < recs_p.length := by simpa only [List.length_map] using h1
        have hmem_j : recs_p[j] ∈ recs_p := List.getElem_mem hj
        obtain ⟨hrec_j, hp_j⟩ := List.mem_filter.mp hmem_j
        have hp_eq : recs_p[j].id.proc = p := of_decide_eq_true hp_j
        have hidx_eq : recs_p[j].id.idx = j := by
          have := congrArg (fun l ↦ l[j]?) hmap_range
          simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range h2,
            Option.map_some, Option.some.injEq] at this
          exact this
        have hid_eq : recs_p[j].id = ⟨p, j⟩ := OpId.ext hp_eq hidx_eq
        obtain ⟨_, hsucc_j, k_inv_r, _, hinv_r⟩ := hmem_rec recs_p[j] hrec_j
        obtain ⟨hc_p, ⟨_, _, hinv_c⟩, ⟨_, _, hdone_c⟩⟩ := hcs_spec j h2
        rw [hid_eq] at hinv_r hsucc_j
        have hop_eq : recs_p[j].op = cs[j].op := (isInvokeStep_unique hinv_r hinv_c).2
        have hres_eq : recs_p[j].res = cs[j].res := by
          have := response_is_from_linearization tr hdone_c hsucc_j
          injection this
        simp only [List.getElem_map, LinRecord.toCall]
        cases hc : cs[j] with
        | mk cp cu cop cres =>
          cases cu
          simp only [hc] at hc_p hop_eq hres_eq
          cases (hp_eq.trans hc_p.symm); cases hop_eq; cases hres_eq; rfl
      have hH'_p : History.procSubhistory H' p = History.procSubhistory H p := by
        rw [History.procSubhistory_append, hR_p, hfl, List.map_nil, List.append_nil]
      refine ⟨hH'_p ▸ (traceInv_holds tr N).history_wf p, ?_, hlen_rp.symm ▸ hmap_range⟩
      rw [hH'_p, hS_p, hcalls_eq]
      rcases hbranch with ⟨_, hsub⟩ | ⟨op_p, _, _, hsub⟩
      · rw [hsub, History.complete_eq_self_of_isSequential_even
          (History.isSequential_flatMap_toEvents cs)
          (by rw [History.length_flatMap_toEvents]; omega)]
      · rw [hsub, History.complete_flatMap_append_inv]
    | cons recP rest =>
      have hrest : rest = [] := by
        have hle1 := hpending_sub p
        rw [hfl, List.length_cons] at hle1
        cases rest with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hle1; omega
      subst hrest
      have hrecP_mem_fl : recP ∈ pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) :=
        hfl ▸ List.mem_cons_self
      obtain ⟨hrecP_pend, hrecP_p⟩ := List.mem_filter.mp hrecP_mem_fl
      obtain ⟨hrecP_recs, hrecP_idx⟩ := List.mem_filter.mp hrecP_pend
      have hp_P : recP.id.proc = p := of_decide_eq_true hrecP_p
      have hidx_P : recP.id.idx = cs.length := by
        rw [hcs_len, ← hp_P]; exact of_decide_eq_true hrecP_idx
      have hni_P : (tr.states N).threads p ≠ .idle :=
        hp_P ▸ (hrec_bound recP hrecP_recs).2 (of_decide_eq_true hrecP_idx)
      rcases hbranch with ⟨hidle, _⟩ | ⟨op_p, _, ⟨_, _, hinv_p⟩, hsub⟩
      · exact absurd hidle hni_P
      · have hmap_range : recs_p.map (fun rec ↦ rec.id.idx) = List.range (cs.length + 1) := by
          rw [List.range_eq_range']
          apply pairwise_lt_map_range' (fun rec ↦ rec.id.idx) recs_p 0 (cs.length + 1) hpw_p
          · intro a ha
            obtain ⟨ha_mem, ha_p⟩ := List.mem_filter.mp ha
            have hap : a.id.proc = p := of_decide_eq_true ha_p
            have hle := (hrec_bound a ha_mem).1
            rw [hap, ← hcs_len] at hle
            exact ⟨Nat.zero_le _, by omega⟩
          · intro j _ hj
            by_cases hjl : j < cs.length
            · exact hsurj_comp j hjl
            · have hjeq : j = cs.length := by omega
              exact ⟨recP, List.mem_filter.mpr ⟨hrecP_recs, decide_eq_true hp_P⟩,
                hidx_P.trans hjeq.symm⟩
        have hlen_rp : recs_p.length = cs.length + 1 := by
          have := congrArg List.length hmap_range
          simpa only [List.length_map, List.length_range] using this
        have hop_P : recP.op = op_p := by
          obtain ⟨_, _, _, _, hinv_P⟩ := hmem_rec recP hrecP_recs
          have hid_P : recP.id = ⟨p, cs.length⟩ := OpId.ext hp_P hidx_P
          rw [hid_P] at hinv_P
          exact (isInvokeStep_unique hinv_P hinv_p).2
        let cP : OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) := ⟨p, (), op_p, recP.res⟩
        have hcalls_eq : recs_p.map LinRecord.toCall = cs ++ [cP] := by
          apply List.ext_getElem
            (by rw [List.length_map, hlen_rp, List.length_append, List.length_singleton])
          intro j h1 h2
          have hj : j < recs_p.length := by simpa only [List.length_map] using h1
          have hmem_j : recs_p[j] ∈ recs_p := List.getElem_mem hj
          obtain ⟨hrec_j, hp_j⟩ := List.mem_filter.mp hmem_j
          have hp_eq : recs_p[j].id.proc = p := of_decide_eq_true hp_j
          have hidx_eq : recs_p[j].id.idx = j := by
            have hj' : j < cs.length + 1 := by omega
            have := congrArg (fun l ↦ l[j]?) hmap_range
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range hj',
              Option.map_some, Option.some.injEq] at this
            exact this
          have hid_eq : recs_p[j].id = ⟨p, j⟩ := OpId.ext hp_eq hidx_eq
          by_cases hjl : j < cs.length
          · simp only [List.getElem_append_left hjl, List.getElem_map, LinRecord.toCall]
            obtain ⟨_, hsucc_j, _, _, hinv_r⟩ := hmem_rec recs_p[j] hrec_j
            obtain ⟨hc_p, ⟨_, _, hinv_c⟩, ⟨_, _, hdone_c⟩⟩ := hcs_spec j hjl
            rw [hid_eq] at hinv_r hsucc_j
            have hop_eq : recs_p[j].op = cs[j].op := (isInvokeStep_unique hinv_r hinv_c).2
            have hres_eq : recs_p[j].res = cs[j].res := by
              have := response_is_from_linearization tr hdone_c hsucc_j
              injection this
            cases hc : cs[j] with
            | mk cp cu cop cres =>
              cases cu
              simp only [hc] at hc_p hop_eq hres_eq
              cases (hp_eq.trans hc_p.symm); cases hop_eq; cases hres_eq; rfl
          · have hjeq : j = cs.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
              List.getElem_map, LinRecord.toCall]
            have hrec_eq : recs_p[cs.length] = recP := by
              have hmem_pend : recs_p[cs.length] ∈
                  pendingLin.filter (fun rec ↦ decide (rec.id.proc = p)) :=
                List.mem_filter.mpr ⟨List.mem_filter.mpr
                  ⟨hrec_j, decide_eq_true (by rw [hp_eq, ← hcs_len, hidx_eq])⟩,
                  decide_eq_true hp_eq⟩
              rw [hfl, List.mem_singleton] at hmem_pend
              exact hmem_pend
            rw [hrec_eq, hp_P, hop_P]
        have hH'_p : History.procSubhistory H' p = (cs ++ [cP]).flatMap OpCall.toEvents := by
          rw [History.procSubhistory_append, hsub, hR_p, hfl, List.map_singleton, hp_P,
            List.flatMap_append, List.flatMap_singleton, OpCall.toEvents, List.append_assoc,
            List.singleton_append]
        refine ⟨hH'_p ▸ History.isSequential_flatMap_toEvents (cs ++ [cP]), ?_,
          hlen_rp.symm ▸ hmap_range⟩
        rw [hH'_p, hS_p, hcalls_eq]
        exact History.complete_eq_self_of_isSequential_even
          (History.isSequential_flatMap_toEvents _)
          (by rw [History.length_flatMap_toEvents]; omega)
  -- Assemble `IsExtension`, `IsSequential`, `IsLegal`, `Equivalent`, and L2 precedence!
  have hwf_H' : History.WellFormed H' := fun p ↦ (hproc_all p).1
  have hExt : History.IsExtension H H' :=
    ⟨R, fun e he ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      rfl, rfl, hwf_H'⟩
  have hSeq_S : History.IsSequential S := History.isSequential_flatMap_toEvents calls
  have hLeg_S : History.IsLegal (fun _ : Unit ↦ T.toSeqSpec (P := P)) S := by
    intro u
    cases u
    rw [History.objSubhistory_eq_self_of_forall_obj (fun e _ ↦ Subsingleton.elim _ _)]
    exact (ObjectType.mem_toSeqSpec_allowed T S).mpr (evalRel_of_evalRelTo heval)
  have hEquiv : History.Equivalent (History.complete H') S := by
    intro p
    rw [History.procSubhistory_complete]
    exact (hproc_all p).2.1
  -- Key bridge: `opIdAt calls j hj = recs[j].id` for every `j < calls.length`.
  have hopIdAt_eq : ∀ (j : ℕ) (hj : j < calls.length),
      opIdAt calls j hj = (recs[j]'(by simpa only [calls, List.length_map] using hj)).id := by
    intro j hj
    have hj_r : j < recs.length := by simpa only [calls, List.length_map] using hj
    let p := recs[j].id.proc
    have hsplit : recs = recs.take j ++ recs[j] :: recs.drop (j + 1) := by
      rw [← List.drop_eq_getElem_cons hj_r, List.take_append_drop]
    let pred : LinRecord P Op Resp → Bool := fun rec ↦ decide (rec.id.proc = p)
    have hfl_split : recs.filter pred =
        (recs.take j).filter pred ++ recs[j] :: (recs.drop (j + 1)).filter pred := by
      conv_lhs => rw [hsplit]
      rw [List.filter_append,
        List.filter_cons_of_pos (show pred recs[j] = true from decide_eq_true rfl)]
    let idx := ((recs.take j).filter pred).length
    have hidx_lt : idx < (recs.filter pred).length := by
      rw [hfl_split, List.length_append, List.length_cons]; omega
    have hget_fl : (recs.filter pred)[idx] = recs[j] := by
      simp only [hfl_split, idx, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
    have hrange : (recs.filter pred).map (fun rec ↦ rec.id.idx) =
        List.range (recs.filter pred).length := (hproc_all p).2.2
    have hidx_val : recs[j].id.idx = idx := by
      have := congrArg (fun l ↦ l[idx]?) hrange
      simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_lt, List.getElem?_range hidx_lt,
        Option.map_some, Option.some.injEq, hget_fl] at this
      exact this
    have hcount_eq : countProcCalls p (calls.take j) = idx := by
      simp only [countProcCalls, calls, ← List.map_take, List.filter_map, List.length_map, idx]
      rfl
    apply OpId.ext
    · simp only [opIdAt, calls, List.getElem_map, LinRecord.toCall]
    · simp only [opIdAt, calls, List.getElem_map, LinRecord.toCall]
      exact hcount_eq.trans hidx_val.symm
  -- Real-time precedence L2: completed operations preserve `<_H` in `<_S`.
  refine ⟨H', hExt, S, hSeq_S, hLeg_S, hEquiv, ?_⟩
  intro e₀ e₁ hc₀ hc₁ hprec
  obtain ⟨pos_r, pos_i, hr₀, hi₁, hpos_lt⟩ := hprec
  obtain ⟨k_done₀, _, r₀, hdone₀, hlen_r₀⟩ := history_respPos_step tr N hr₀
  obtain ⟨k_inv₁, _, op₁, hinv₁, hlen_i₁⟩ := history_invPos_step tr N hi₁
  have hk_done_lt_inv : k_done₀ < k_inv₁ := by
    by_contra hge
    have hmono := history_length_mono tr (Nat.le_of_not_lt hge)
    omega
  -- Locate indices `j₀, j₁ < calls.length` with `opIdAt calls j₀ = e₀` and `opIdAt calls j₁ = e₁`.
  have hlt_calls : ∀ e, History.IsCompletedOp H' e → e.idx < countProcCalls e.proc calls := by
    intro e hce
    have hce' : History.IsCompletedOp S e :=
      (hEquiv.isCompletedOp_iff e).mp ((History.isCompletedOp_complete_iff hwf_H' e).mpr hce)
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_flatMap_toEvents,
      History.length_flatMap_toEvents] at hce'
    dsimp only [countProcCalls]
    omega
  obtain ⟨j₀, hj₀, hid₀⟩ := exists_opIdAt_of_lt_countProcCalls calls e₀ (hlt_calls e₀ hc₀)
  obtain ⟨j₁, hj₁, hid₁⟩ := exists_opIdAt_of_lt_countProcCalls calls e₁ (hlt_calls e₁ hc₁)
  have hj₀_r : j₀ < recs.length := by simpa only [calls, List.length_map] using hj₀
  have hj₁_r : j₁ < recs.length := by simpa only [calls, List.length_map] using hj₁
  have hrec₀_id : recs[j₀].id = e₀ := (hopIdAt_eq j₀ hj₀).symm.trans hid₀
  have hrec₁_id : recs[j₁].id = e₁ := (hopIdAt_eq j₁ hj₁).symm.trans hid₁
  -- `recs[j₀].step < k_done₀`
  obtain ⟨k_lin₀, hkl₀, hsucc₀⟩ := complete_implies_linearized tr hdone₀
  have hrec₀_succ := (hmem_rec recs[j₀] (List.getElem_mem hj₀_r)).2.1
  rw [hrec₀_id] at hrec₀_succ
  have hstep₀_eq : recs[j₀].step = k_lin₀ := (linearized_at_most_once tr hrec₀_succ hsucc₀).1
  -- `k_inv₁ < recs[j₁].step`
  obtain ⟨k_inv₁', hkinv₁', hinv₁'⟩ := (hmem_rec recs[j₁] (List.getElem_mem hj₁_r)).2.2
  rw [hrec₁_id] at hinv₁'
  have hkinv₁_eq : k_inv₁' = k_inv₁ := (isInvokeStep_unique hinv₁' hinv₁).1
  -- Therefore `recs[j₀].step < recs[j₁].step`, hence `j₀ < j₁`, hence `History.prec S e₀ e₁`!
  have hstep_lt : recs[j₀].step < recs[j₁].step := by omega
  have hj_lt : j₀ < j₁ := by
    by_contra hge
    have hle : j₁ ≤ j₀ := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with rfl | hgt
    · omega
    · have := (List.pairwise_iff_getElem.mp hpw_step) j₁ j₀ hj₁_r hj₀_r hgt
      omega
  rw [← hid₀, ← hid₁]
  exact (prec_flatMap_toEvents_opIdAt_iff calls hj₀ hj₁).mpr hj_lt

end TraceLinearizability

/-- **Theorem (`theorem:linearizable`)**: Every reachable configuration of Algorithm 1
(`universalSystem P T hApply`) has a history that is linearizable with respect to `T.toSeqSpec`. -/
theorem universalSystem_isLinearizable (P : Type u) {Q Op Resp : Type u} [DecidableEq P]
    [DecidableEq Q] [DecidableEq Op] [DecidableEq Resp]
    (T : ObjectType Q Op Resp) (hApply : ApplySpec T)
    {s : Config P Q Op Resp} (hreach : (universalSystem P T hApply).Reachable s) :
    IsLinearizable (fun _ : Unit ↦ T.toSeqSpec (P := P)) s.history := by
  obtain ⟨tr, N, hN, _⟩ := Trace.exists_of_reachable hreach
  rw [← hN]
  exact trace_linearizable tr N

end Papers.arxiv_2410_19102
