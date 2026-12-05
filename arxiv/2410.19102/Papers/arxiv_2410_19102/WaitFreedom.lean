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
import Mathlib.Data.Finset.Max

/-!
# Section 5: Proof of Wait-Freedom

Formalizes Section 5 (*Proof of Wait-Freedom*) of *Generalized Compare and Swap*
(`arXiv:2410.19102`), proving that Algorithm 1 (`alg:wait-free-simple`) is wait-free for an
arbitrary (possibly infinite) process type `P : Type u` (`universalSystem_isWaitFree`, matching
`Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree`).

## Main definitions

* `Papers.arxiv_2410_19102.StuckOps` (Definition `def:stuck`)
* `Papers.arxiv_2410_19102.IsMinStuckOp` (Definition `def:omin`)
* `Papers.arxiv_2410_19102.OpsBelow` (Definition `def:less_than_omin`)

## Main results

* `Papers.arxiv_2410_19102.not_done_implies_respObj_fixed`
  (Lemma `lemma:not_done_implies_help_struct_fixed`)
* `Papers.arxiv_2410_19102.if_observed_done_wont_try_to_do`
  (Lemma `lemma:if_observed_done_wont_try_to_do`)
* `Papers.arxiv_2410_19102.stuck_implies_not_done`
  (Observation `observation:stuck_implies_not_done`)
* `Papers.arxiv_2410_19102.stuck_implies_done_of_announce_stable`
  (Claim `claim:stuck_implies_done`, with subclaims `claim:o_help_struct_fixed`,
  `claim:always_trytodo`, `claim:eventually_no_other_ops`, `claim:g_r_cas_true_implies_done`)
* `Papers.arxiv_2410_19102.opsBelow_eventually_inactive`
  (Observation `observation:crash_and_done`)
* `Papers.arxiv_2410_19102.o_min_eventually_always_in_announce`
  (Claim `claim:o_min_always`, with subclaims `claim:all_in_o_get_out`, `claim:o_min_writes`)
* `Papers.arxiv_2410_19102.trace_wait_free`,
  `Papers.arxiv_2410_19102.universalSystem_isWaitFree` (Theorem `theorem:wait_free`)
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

universe u

section TraceWaitFreedom

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

/-! ### Section 5 intermediate lemmas -/

/-- **Lemma (`lemma:not_done_implies_help_struct_fixed`)**: For all operations `o`, if
`h(o) = (t(o), NULL)` at time `t` and `o` is not done at `t' ≥ t`, then `h(o) = (t(o), NULL)`
throughout `[t, t']`. -/
theorem not_done_implies_respObj_fixed (tr : Trace (P := P) T hApply) {o : OpExec P}
    {t t' ts : ℕ} (htime : opTime tr o = (ts : WithTop ℕ))
    (hcur : (tr.states t).readRespPtr (opRespPtr o) = ⟨ts, .null⟩)
    (hnd : ¬ DoneAt tr o t') :
    ∀ u, t ≤ u → u ≤ t' → (tr.states u).readRespPtr (opRespPtr o) = ⟨ts, .null⟩ := by
  intro u htu hut'
  have htime_u : ((tr.states u).readRespPtr (opRespPtr o)).time = ts := by
    by_contra hne
    rcases Nat.eq_or_lt_of_le htu with rfl | hlt
    · exact hne (congrArg RespEntry.time hcur)
    · obtain ⟨t_star, ht_lt, hdone⟩ := respObj_time_change_implies_done tr htime
        (congrArg RespEntry.time hcur) rfl hne hlt
      exact hnd (doneAt_mono hdone (Nat.le_trans (Nat.le_of_lt ht_lt) hut'))
  have hresp_u : ((tr.states u).readRespPtr (opRespPtr o)).resp = .null := by
    by_contra hrne
    have hdone_u : DoneAt tr o u := (doneAt_iff tr o u).mpr
      ⟨u, le_rfl, ts, ((tr.states u).readRespPtr (opRespPtr o)).resp, htime,
        RespEntry.ext htime_u rfl, hrne⟩
    exact hnd (doneAt_mono hdone_u hut')
  exact RespEntry.ext htime_u hresp_u

/-- Auxiliary form of `lemma:done_implies_help_struct_form`: once `o` is done at `t`, `h(o)`
never equals `(t(o), NULL)` at any `t' ≥ t`. -/
private theorem respObj_ne_null_of_doneAt (tr : Trace (P := P) T hApply) {o : OpExec P}
    {t t' ts : ℕ} (htime : opTime tr o = (ts : WithTop ℕ))
    (hd : DoneAt tr o t) (hle : t ≤ t') :
    (tr.states t').readRespPtr (opRespPtr o) ≠ ⟨ts, .null⟩ := by
  cases o with
  | noop =>
    simp only [opRespPtr_noop, Config.readRespPtr_noop]
    intro h; injection h with _ hbn; exact nomatch hbn
  | real id =>
    rw [doneAt_iff] at hd
    obtain ⟨t₀, ht₀, ts₀, r, htime₀, hread₀, hrne⟩ := hd
    have hts_eq : ts₀ = ts := WithTop.coe_injective (htime₀.symm.trans htime)
    subst hts_eq
    simp only [opRespPtr_real, Config.readRespPtr_proc] at hread₀ ⊢
    have hm := respObj_time_mono tr id.proc (Nat.le_trans ht₀ hle)
    rw [hread₀] at hm; dsimp only at hm
    intro hnull
    have ht_eq : ((tr.states t').respObj id.proc).time = ts₀ := congrArg RespEntry.time hnull
    have hfix := respObj_fixed_of_non_null tr hread₀ hrne (Nat.le_trans ht₀ hle) ht_eq
    rw [hnull] at hfix
    exact hrne hfix.symm

/-- **Lemma (`lemma:if_observed_done_wont_try_to_do`)**: Suppose process `p` reads
`(t(o), o, h(o))` in `A` on `line:g_a_query` at `k_ra`, and `o` is done at `k_ra`. If `p`
subsequently executes `line:help` (`IsCheckHelpStep`) using that read, the condition of
`line:help` is false (`hr ≠ (t(o), NULL)`). -/
theorem if_observed_done_wont_try_to_do (tr : Trace (P := P) T hApply) {p : P} {o : OpExec P}
    {k_ra k_rh k_ch : ℕ} {ann : AnnounceEntry Op P} {hr : RespEntry Resp}
    (_hra : IsReadAnnounceStep tr k_ra p) (hsto : StoredInAnnounce tr o k_ra)
    (hd : DoneAt tr o k_ra) (hann : ann = (tr.states k_ra).announceObj)
    (_hch : IsCheckHelpStep tr k_ch p ann hr)
    (hle : k_ra ≤ k_rh) (hhr : hr = (tr.states k_rh).readRespPtr ann.roptr) :
    hr ≠ ⟨ann.time, .null⟩ := by
  rw [storedInAnnounce_iff] at hsto
  rw [hhr, hann, hsto.2]
  exact respObj_ne_null_of_doneAt tr hsto.1 hd hle

/-! ### Section 5 definitions (`def:stuck`, `def:omin`, `def:less_than_omin`) -/

/-- **Definition (`def:stuck`)**: The set `O` of real operation executions `id` whose owner takes
infinitely many implementation steps in `DoOp(id)` without ever completing `id`. -/
def StuckOps (tr : Trace (P := P) T hApply) : Set (OpId P) :=
  { id | (∀ M, ∃ k ≥ M, IsExecStepOf tr k id) ∧ ∀ t, ¬ CompleteAt tr (.real id) t }

/-- **Definition (`def:omin`)**: `id_min` is the stuck operation in `O` with minimum timestamp. -/
def IsMinStuckOp (tr : Trace (P := P) T hApply) (id_min : OpId P) : Prop :=
  id_min ∈ StuckOps tr ∧ ∀ id ∈ StuckOps tr, opTime tr (.real id_min) ≤ opTime tr (.real id)

/-- **Definition (`def:less_than_omin`)**: The set `O_<` of operation executions with timestamp
strictly smaller than `t(o_min)`. -/
def OpsBelow (tr : Trace (P := P) T hApply) (id_min : OpId P) : Set (OpExec P) :=
  { o | opTime tr o < opTime tr (.real id_min) }

/-! ### Stuck-operation progression helpers -/

private theorem stuck_completedCount_eq_of_ge {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) {k₀ t : ℕ} (hk₀ : IsExecStepOf tr k₀ id) (hle : k₀ ≤ t) :
    (tr.states t).completedCount id.proc = id.idx := by
  have hge : id.idx ≤ (tr.states t).completedCount id.proc := by
    rw [← hk₀.2]; exact completedCount_mono tr hle id.proc
  by_contra hne
  have hgt : id.idx < (tr.states t).completedCount id.proc := by omega
  have hgo : ∀ m, id.idx < (tr.states m).completedCount id.proc →
      ∃ k_d < m, ∃ r, IsOpDoneStep tr k_d id r := by
    intro m
    induction m with
    | zero => rw [tr.states_zero, initConfig_completedCount]; omega
    | succ j ih =>
      intro hg
      rcases completedCount_step_cases tr j id.proc with heq | ⟨r, hdone, _⟩
      · rw [heq] at hg
        obtain ⟨kd, hkd, r, hd⟩ := ih hg
        exact ⟨kd, Nat.lt_succ_of_lt hkd, r, hd⟩
      · by_cases hc : (tr.states j).completedCount id.proc = id.idx
        · exact ⟨j, Nat.lt_succ_self j, r, by simpa only [hc] using hdone⟩
        · obtain ⟨kd, hkd, r', hd'⟩ := ih (by omega)
          exact ⟨kd, Nat.lt_succ_of_lt hkd, r', hd'⟩
  obtain ⟨kd, hkd, r, hd⟩ := hgo t hgt
  exact hst.2 t ((completeAt_real_iff tr id t).mpr ⟨kd, hkd, r, hd⟩)

private theorem stuck_next_exec {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) {k₀ : ℕ} (hcc : (tr.states k₀).completedCount id.proc = id.idx)
    (hact : (tr.states k₀).threads id.proc ≠ .idle) :
    ∃ k ≥ k₀, IsExecStepOf tr k id ∧
      (tr.states k).threads id.proc = (tr.states k₀).threads id.proc := by
  classical
  have hex : ∃ k, k₀ ≤ k ∧ IsExecStepOf tr k id := hst.1 k₀
  let k := Nat.find hex
  obtain ⟨hkge, hkex⟩ := Nat.find_spec hex
  refine ⟨k, hkge, hkex, ?_⟩
  -- For all `m ∈ [k₀, k)`, `id.proc` takes no step, so `threads id.proc` is unchanged
  have hpres : ∀ m, k₀ ≤ m → m ≤ k →
      (tr.states m).threads id.proc = (tr.states k₀).threads id.proc := by
    intro m hm1 hm2
    induction m, hm1 using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hth_j := ih (Nat.le_of_lt hm2)
      have hjlt : j < k := hm2
      have hno_ex : ¬ IsExecStepOf tr j id := fun hex' ↦ Nat.find_min hex hjlt ⟨hj, hex'⟩
      have hcc_j : (tr.states j).completedCount id.proc = id.idx := by
        have hm := completedCount_mono tr hj id.proc
        have hm' := completedCount_mono tr (Nat.le_of_lt hjlt) id.proc
        rw [hcc] at hm; rw [hkex.2] at hm'; omega
      have hv := tr.valid j
      cases hs : tr.steps j with
      | none => rw [hs] at hv; rw [hv, hth_j]
      | some lbl =>
        rw [hs] at hv
        cases lbl with
        | invoke q =>
          obtain ⟨hq_idle, _, hst'⟩ := hv
          have hpq : id.proc ≠ q := fun heq ↦ by
            subst heq; exact hact (hth_j.symm.trans hq_idle)
          rw [hst']; simp only [Function.update_of_ne hpq, hth_j]
        | exec q done =>
          have hpq : id.proc ≠ q := fun heq ↦ by
            subst heq; exact hno_ex ⟨⟨done, hs⟩, hcc_j⟩
          rw [trace_exec_eq hs]
          exact (stepFn_threads_of_ne hApply (tr.states j) hpq).trans hth_j
  exact hpres k hkge le_rfl

private theorem stuck_not_returnResp {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) {k : ℕ} (hcc : (tr.states k).completedCount id.proc = id.idx)
    {op : Op} {ts : ℕ} {r : Resp} :
    (tr.states k).threads id.proc ≠ .returnResp op ts r := by
  intro hth
  obtain ⟨k', _, hkex, hth'⟩ := stuck_next_exec hst hcc (by rw [hth]; simp)
  rw [hth] at hth'
  obtain ⟨⟨done, hs⟩, hcc'⟩ := hkex
  have hd : done = true := by
    have := trace_exec_done_eq hs
    rw [stepFn_returnResp hApply hth'] at this
    exact this
  subst hd
  exact hst.2 (k' + 1) ((completeAt_real_iff tr id (k' + 1)).mpr
    ⟨k', Nat.lt_succ_self k', r, hs, hcc', op, ts, hth'⟩)

private theorem stuck_exists_resetHelp {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) :
    ∃ k_rst, IsResetHelpStep tr k_rst id ∧
      ∃ (op : Op) (ts : ℕ), opTime tr (.real id) = (ts : WithTop ℕ) ∧
        (tr.states (k_rst + 1)).threads id.proc = .loopCheck op ts ∧
        (tr.states (k_rst + 1)).completedCount id.proc = id.idx := by
  obtain ⟨k₀, _, hk₀⟩ := hst.1 0
  obtain ⟨⟨done₀, hs₀⟩, hcc₀⟩ := hk₀
  have hv₀ := tr.valid k₀; rw [hs₀] at hv₀
  have hact₀ : (tr.states k₀).threads id.proc ≠ .idle := hv₀.1
  -- Helper: from `.resetHelp`, next step finishes resetHelp
  have from_reset : ∀ {m : ℕ} {op : Op} {ts : ℕ},
      (tr.states m).completedCount id.proc = id.idx →
      (tr.states m).threads id.proc = .resetHelp op ts →
      ∃ k_rst, IsResetHelpStep tr k_rst id ∧
        ∃ (op' : Op) (ts' : ℕ), opTime tr (.real id) = (ts' : WithTop ℕ) ∧
          (tr.states (k_rst + 1)).threads id.proc = .loopCheck op' ts' ∧
          (tr.states (k_rst + 1)).completedCount id.proc = id.idx := by
    intro m op ts hccm hthm
    obtain ⟨k_r, _, ⟨⟨d, hsr⟩, hccr⟩, hthr⟩ := stuck_next_exec hst hccm (by rw [hthm]; simp)
    rw [hthm] at hthr
    have hphr := validPhase_resetHelp ((traceInv_holds tr k_r).phase_valid id.proc) hthr
    refine ⟨k_r, ⟨⟨⟨d, hsr⟩, hccr⟩, op, ts, hthr⟩, op, ts, by simpa only [hccr] using hphr.2.1,
      ?_, ?_⟩
    · rw [trace_exec_eq hsr, stepFn_resetHelp hApply hthr]; simp only [Function.update_self]
    · rw [trace_exec_eq hsr, stepFn_resetHelp hApply hthr]; exact hccr
  -- Helper: from an earlier `IsResetHelpStep`, extract `(op', ts')`
  have from_kr : ∀ {kr : ℕ}, IsResetHelpStep tr kr id →
      ∃ k_rst, IsResetHelpStep tr k_rst id ∧
        ∃ (op' : Op) (ts' : ℕ), opTime tr (.real id) = (ts' : WithTop ℕ) ∧
          (tr.states (k_rst + 1)).threads id.proc = .loopCheck op' ts' ∧
          (tr.states (k_rst + 1)).completedCount id.proc = id.idx := by
    intro kr hrst'
    obtain ⟨⟨⟨d, hsr⟩, hccr⟩, op', ts', hthr⟩ := hrst'.2 |> fun h ↦
      (⟨hrst'.1, h⟩ : IsResetHelpStep tr kr id)
    have hphr := validPhase_resetHelp ((traceInv_holds tr kr).phase_valid id.proc) hthr
    refine ⟨kr, hrst', op', ts', by simpa only [hccr] using hphr.2.1, ?_, ?_⟩
    · rw [trace_exec_eq hsr, stepFn_resetHelp hApply hthr]; simp only [Function.update_self]
    · rw [trace_exec_eq hsr, stepFn_resetHelp hApply hthr]; exact hccr
  cases hth₀ : (tr.states k₀).threads id.proc with
  | idle => exact absurd hth₀ hact₀
  | getTime op =>
    have hcc1 : (tr.states (k₀ + 1)).completedCount id.proc = id.idx := by
      rw [trace_exec_eq hs₀, stepFn_getTime hApply hth₀]; exact hcc₀
    have hth1 : (tr.states (k₀ + 1)).threads id.proc =
        .resetHelp op (tr.states k₀).clock := by
      rw [trace_exec_eq hs₀, stepFn_getTime hApply hth₀]; simp only [Function.update_self]
    exact from_reset hcc1 hth1
  | resetHelp op ts => exact from_reset hcc₀ hth₀
  | _ =>
    obtain ⟨kr, _, hrst⟩ := validPhase_exists_resetHelp ((traceInv_holds tr k₀).phase_valid id.proc)
      hact₀ (fun _ h ↦ by rw [hth₀] at h; nomatch h) (fun _ _ h ↦ by rw [hth₀] at h; nomatch h)
    exact from_kr (by simpa only [hcc₀] using hrst)

/-- Distance (in `exec` steps) from a loop phase to `.loopCheck`. -/
private def loopDist : ProcPhase Q Op Resp P → ℕ
  | .loopCheck _ _ => 0
  | .stateCAS _ _ _ _ _ _ => 1
  | .announceCAS _ _ _ => 1
  | .applyOp _ _ _ _ => 2
  | .checkHelp _ _ _ _ _ => 3
  | .readHelp _ _ _ _ => 4
  | .readAnnounce _ _ _ => 5
  | .announceGCAS _ _ _ => 6
  | .copyResp _ _ _ => 7
  | .readState _ _ => 8
  | _ => 9

/-- Predicate saying `ph` is one of the 10 active loop phases with `(op, ts)`. -/
private def IsInLoop (op : Op) (ts : ℕ) : ProcPhase Q Op Resp P → Prop
  | .loopCheck o t => o = op ∧ t = ts
  | .readState o t => o = op ∧ t = ts
  | .copyResp o t _ => o = op ∧ t = ts
  | .announceGCAS o t _ => o = op ∧ t = ts
  | .readAnnounce o t _ => o = op ∧ t = ts
  | .readHelp o t _ _ => o = op ∧ t = ts
  | .checkHelp o t _ _ _ => o = op ∧ t = ts
  | .applyOp o t _ _ => o = op ∧ t = ts
  | .stateCAS o t _ _ _ _ => o = op ∧ t = ts
  | .announceCAS o t _ => o = op ∧ t = ts
  | _ => False

private theorem isInLoop_ne_idle {P' Q' Op' Resp' : Type u} {op : Op'} {ts : ℕ}
    {ph : ProcPhase Q' Op' Resp' P'} (h : IsInLoop op ts ph) : ph ≠ .idle := by
  intro heq; rw [heq] at h; exact h

private theorem stuck_isInLoop_from {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) {k₀ : ℕ} {op : Op} {ts : ℕ}
    (hcc : (tr.states k₀).completedCount id.proc = id.idx)
    (hl : IsInLoop op ts ((tr.states k₀).threads id.proc)) :
    ∀ t ≥ k₀, IsInLoop op ts ((tr.states t).threads id.proc) ∧
      (tr.states t).completedCount id.proc = id.idx := by
  intro t hle
  induction t, hle using Nat.le_induction with
  | base => exact ⟨hl, hcc⟩
  | succ m hm ih =>
    obtain ⟨hlm, hccm⟩ := ih
    have hactm : (tr.states m).threads id.proc ≠ .idle := isInLoop_ne_idle hlm
    have hv := tr.valid m
    cases hs : tr.steps m with
    | none => rw [hs] at hv; rw [hv]; exact ⟨hlm, hccm⟩
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q =>
        obtain ⟨hq_idle, _, hst'⟩ := hv
        have hpq : id.proc ≠ q := fun heq ↦ by subst heq; exact hactm hq_idle
        rw [hst']; simp only [Function.update_of_ne hpq]; exact ⟨hlm, hccm⟩
      | exec q done =>
        by_cases hpq : id.proc = q
        · subst hpq
          have hcc_next : (tr.states (m + 1)).completedCount id.proc = id.idx :=
            stuck_completedCount_eq_of_ge hst ⟨⟨done, hs⟩, hccm⟩ (Nat.le_succ m)
          refine ⟨?_, hcc_next⟩
          rw [trace_exec_eq hs]
          cases hth : (tr.states m).threads id.proc with
          | idle | getTime _ | resetHelp _ _ | returnResp _ _ _ =>
            rw [hth] at hlm; exact False.elim hlm
          | loopCheck o t =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_loopCheck hApply hth]
            cases hro : ((tr.states m).respObj id.proc).resp with
            | val r =>
              have hret : (tr.states (m + 1)).threads id.proc = .returnResp o t r := by
                rw [trace_exec_eq hs, stepFn_loopCheck hApply hth, hro]
                simp only [Function.update_self]
              exact absurd hret (stuck_not_returnResp hst hcc_next)
            | null => simp only [Function.update_self]; exact ⟨rfl, rfl⟩
            | bot => simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | readState o t =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_readState hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | copyResp o t st =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_copyResp hApply hth]
            cases st.roptr <;> simp only [Function.update_self] <;> exact ⟨rfl, rfl⟩
          | announceGCAS o t st =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_announceGCAS hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | readAnnounce o t st =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_readAnnounce hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | readHelp o t st ann =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_readHelp hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | checkHelp o t st ann hr =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_checkHelp hApply hth]
            split_ifs <;> simp only [Function.update_self] <;> exact ⟨rfl, rfl⟩
          | applyOp o t st ann =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_applyOp hApply hth]
            cases ann.op <;> simp only [Function.update_self] <;> exact ⟨rfl, rfl⟩
          | stateCAS o t st ann ns nr =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_stateCAS hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
          | announceCAS o t ann =>
            rw [hth] at hlm; obtain ⟨rfl, rfl⟩ := hlm
            rw [stepFn_announceCAS hApply hth]; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
        · rw [trace_exec_eq hs, stepFn_threads_of_ne hApply (tr.states m) hpq,
            stepFn_completedCount_of_ne hApply (tr.states m) hpq]
          exact ⟨hlm, hccm⟩

private theorem stuck_hits_loopCheck {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) (M : ℕ) :
    ∃ k ≥ M, ∃ (op : Op) (ts : ℕ),
      IsLoopCheckStep tr k id ∧
      opTime tr (.real id) = (ts : WithTop ℕ) ∧
      (tr.states k).threads id.proc = .loopCheck op ts ∧
      (tr.states (k + 1)).threads id.proc = .readState op ts ∧
      (tr.states (k + 1)).completedCount id.proc = id.idx := by
  obtain ⟨k_rst, _, op, ts, htime, hlc0, hcc0⟩ := stuck_exists_resetHelp hst
  have hall := stuck_isInLoop_from hst hcc0 (by rw [hlc0]; exact ⟨rfl, rfl⟩)
  -- Induction on `loopDist ((tr.states t).threads id.proc)` starting from `t = max M (k_rst + 1)`
  have hreach : ∀ d t, k_rst + 1 ≤ t → loopDist ((tr.states t).threads id.proc) ≤ d →
      ∃ k ≥ t, IsLoopCheckStep tr k id ∧
        (tr.states k).threads id.proc = .loopCheck op ts ∧
        (tr.states (k + 1)).threads id.proc = .readState op ts ∧
        (tr.states (k + 1)).completedCount id.proc = id.idx := by
    intro d
    induction d with
    | zero =>
      intro t ht hle
      obtain ⟨hlt, hcct⟩ := hall t ht
      obtain ⟨k, hkt, hkex, hthk⟩ := stuck_next_exec hst hcct (isInLoop_ne_idle hlt)
      have hth_lc : (tr.states t).threads id.proc = .loopCheck op ts := by
        cases h : (tr.states t).threads id.proc <;> simp only [h, loopDist, IsInLoop] at hle hlt
        all_goals try omega
        obtain ⟨rfl, rfl⟩ := hlt; rfl
      rw [hth_lc] at hthk
      have hcc_next := (hall (k + 1) (by omega)).2
      have hnext_rs : (tr.states (k + 1)).threads id.proc = .readState op ts := by
        obtain ⟨⟨_, hs⟩, _⟩ := hkex
        rw [trace_exec_eq hs, stepFn_loopCheck hApply hthk]
        cases hro : ((tr.states k).respObj id.proc).resp with
        | val r =>
          have hret : (tr.states (k + 1)).threads id.proc = .returnResp op ts r := by
            rw [trace_exec_eq hs, stepFn_loopCheck hApply hthk, hro]
            simp only [Function.update_self]
          exact absurd hret (stuck_not_returnResp hst hcc_next)
        | null => simp only [Function.update_self]
        | bot => simp only [Function.update_self]
      exact ⟨k, hkt, ⟨hkex, op, ts, hthk⟩, hthk, hnext_rs, hcc_next⟩
    | succ d' ih =>
      intro t ht hle
      by_cases h0 : loopDist ((tr.states t).threads id.proc) = 0
      · exact ih t ht (by omega)
      · obtain ⟨hlt, hcct⟩ := hall t ht
        obtain ⟨k, hkt, hkex, hthk⟩ := stuck_next_exec hst hcct (isInLoop_ne_idle hlt)
        have hdist_dec : loopDist ((tr.states (k + 1)).threads id.proc) ≤ d' := by
          obtain ⟨⟨_, hs⟩, _⟩ := hkex
          rw [trace_exec_eq hs]
          cases h : (tr.states t).threads id.proc with
          | idle | getTime _ | resetHelp _ _ | returnResp _ _ _ =>
            rw [h] at hlt; exact False.elim hlt
          | loopCheck _ _ => exact False.elim (h0 (by simp only [h, loopDist]))
          | readState _ _ =>
            rw [h] at hthk hle; rw [stepFn_readState hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
          | copyResp _ _ st =>
            rw [h] at hthk hle; rw [stepFn_copyResp hApply hthk]
            cases st.roptr <;> (simp only [Function.update_self, loopDist] at hle ⊢; omega)
          | announceGCAS _ _ _ =>
            rw [h] at hthk hle; rw [stepFn_announceGCAS hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
          | readAnnounce _ _ _ =>
            rw [h] at hthk hle; rw [stepFn_readAnnounce hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
          | readHelp _ _ _ _ =>
            rw [h] at hthk hle; rw [stepFn_readHelp hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
          | checkHelp _ _ _ ann hr =>
            rw [h] at hthk hle; rw [stepFn_checkHelp hApply hthk]
            split_ifs <;> (simp only [Function.update_self, loopDist] at hle ⊢; omega)
          | applyOp _ _ _ ann =>
            rw [h] at hthk hle; rw [stepFn_applyOp hApply hthk]
            cases ann.op <;> (simp only [Function.update_self, loopDist] at hle ⊢; omega)
          | stateCAS _ _ _ _ _ _ =>
            rw [h] at hthk hle; rw [stepFn_stateCAS hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
          | announceCAS _ _ _ =>
            rw [h] at hthk hle; rw [stepFn_announceCAS hApply hthk]
            simp only [Function.update_self, loopDist] at hle ⊢; omega
        obtain ⟨k', hk', h1, h2, h3, h4⟩ := ih (k + 1) (by omega) hdist_dec
        exact ⟨k', by omega, h1, h2, h3, h4⟩
  have hdist_le9 : ∀ ph : ProcPhase Q Op Resp P, loopDist ph ≤ 9 := fun ph ↦ by
    cases ph <;> simp only [loopDist] <;> omega
  obtain ⟨k, hk, h1, h2, h3, h4⟩ :=
    hreach 9 (max M (k_rst + 1)) (Nat.le_max_right _ _) (hdist_le9 _)
  exact ⟨k, le_trans (Nat.le_max_left _ _) hk, op, ts, h1, htime, h2, h3, h4⟩

/-- Full loop-iteration trace for a stuck operation `id ∈ StuckOps tr` starting after `M`. -/
private theorem stuck_full_iteration {tr : Trace (P := P) T hApply} {id : OpId P}
    (hst : id ∈ StuckOps tr) (M : ℕ) :
    ∃ (op : Op) (ts : ℕ) (k_rs k_cp k_ag k_ra k_rh k_ch : ℕ),
      M ≤ k_rs ∧ k_rs < k_cp ∧ k_cp < k_ag ∧ k_ag < k_ra ∧ k_ra < k_rh ∧ k_rh < k_ch ∧
      opTime tr (.real id) = (ts : WithTop ℕ) ∧
      IsReadStateStep tr k_rs id.proc ∧
      IsCopyRespStep tr k_cp id.proc (tr.states k_rs).stateObj ∧
      IsAnnounceGCASStep tr k_ag id ∧
      (tr.states k_ag).threads id.proc = .announceGCAS op ts (tr.states k_rs).stateObj ∧
      IsReadAnnounceStep tr k_ra id.proc ∧
      IsReadHelpStep tr k_rh id.proc (tr.states k_ra).announceObj ∧
      IsCheckHelpStep tr k_ch id.proc (tr.states k_ra).announceObj
        ((tr.states k_rh).readRespPtr (tr.states k_ra).announceObj.roptr) ∧
      (tr.states k_ch).completedCount id.proc = id.idx ∧
      (tr.states k_ch).threads id.proc =
        .checkHelp op ts (tr.states k_rs).stateObj (tr.states k_ra).announceObj
          ((tr.states k_rh).readRespPtr (tr.states k_ra).announceObj.roptr) := by
  obtain ⟨k_lc, hklcM, op, ts, _, htime, _, hth_rs0, hcc_rs0⟩ := stuck_hits_loopCheck hst M
  -- Step 1: readState at `k_rs`
  obtain ⟨k_rs, hkrs_ge, ⟨⟨d_rs, hs_rs⟩, hcc_rs⟩, hth_rs⟩ :=
    stuck_next_exec hst hcc_rs0 (by rw [hth_rs0]; simp)
  rw [hth_rs0] at hth_rs
  have hcc_cp0 : (tr.states (k_rs + 1)).completedCount id.proc = id.idx := by
    rw [trace_exec_eq hs_rs, stepFn_readState hApply hth_rs]; exact hcc_rs
  have hth_cp0 : (tr.states (k_rs + 1)).threads id.proc =
      .copyResp op ts (tr.states k_rs).stateObj := by
    rw [trace_exec_eq hs_rs, stepFn_readState hApply hth_rs]; simp only [Function.update_self]
  -- Step 2: copyResp at `k_cp`
  obtain ⟨k_cp, hkcp_ge, ⟨⟨d_cp, hs_cp⟩, hcc_cp⟩, hth_cp⟩ :=
    stuck_next_exec hst hcc_cp0 (by rw [hth_cp0]; simp)
  rw [hth_cp0] at hth_cp
  have hcc_ag0 : (tr.states (k_cp + 1)).completedCount id.proc = id.idx := by
    rw [trace_exec_eq hs_cp, stepFn_copyResp hApply hth_cp]
    cases (tr.states k_rs).stateObj.roptr <;> exact hcc_cp
  have hth_ag0 : (tr.states (k_cp + 1)).threads id.proc =
      .announceGCAS op ts (tr.states k_rs).stateObj := by
    rw [trace_exec_eq hs_cp, stepFn_copyResp hApply hth_cp]
    cases (tr.states k_rs).stateObj.roptr <;> simp only [Function.update_self]
  -- Step 3: announceGCAS at `k_ag`
  obtain ⟨k_ag, hkag_ge, ⟨⟨d_ag, hs_ag⟩, hcc_ag⟩, hth_ag⟩ :=
    stuck_next_exec hst hcc_ag0 (by rw [hth_ag0]; simp)
  rw [hth_ag0] at hth_ag
  have hcc_ra0 : (tr.states (k_ag + 1)).completedCount id.proc = id.idx := by
    rw [trace_exec_eq hs_ag, stepFn_announceGCAS hApply hth_ag]; exact hcc_ag
  have hth_ra0 : (tr.states (k_ag + 1)).threads id.proc =
      .readAnnounce op ts (tr.states k_rs).stateObj := by
    rw [trace_exec_eq hs_ag, stepFn_announceGCAS hApply hth_ag]; simp only [Function.update_self]
  -- Step 4: readAnnounce at `k_ra`
  obtain ⟨k_ra, hkra_ge, ⟨⟨d_ra, hs_ra⟩, hcc_ra⟩, hth_ra⟩ :=
    stuck_next_exec hst hcc_ra0 (by rw [hth_ra0]; simp)
  rw [hth_ra0] at hth_ra
  have hcc_rh0 : (tr.states (k_ra + 1)).completedCount id.proc = id.idx := by
    rw [trace_exec_eq hs_ra, stepFn_readAnnounce hApply hth_ra]; exact hcc_ra
  have hth_rh0 : (tr.states (k_ra + 1)).threads id.proc =
      .readHelp op ts (tr.states k_rs).stateObj (tr.states k_ra).announceObj := by
    rw [trace_exec_eq hs_ra, stepFn_readAnnounce hApply hth_ra]; simp only [Function.update_self]
  -- Step 5: readHelp at `k_rh`
  obtain ⟨k_rh, hkrh_ge, ⟨⟨d_rh, hs_rh⟩, hcc_rh⟩, hth_rh⟩ :=
    stuck_next_exec hst hcc_rh0 (by rw [hth_rh0]; simp)
  rw [hth_rh0] at hth_rh
  have hcc_ch0 : (tr.states (k_rh + 1)).completedCount id.proc = id.idx := by
    rw [trace_exec_eq hs_rh, stepFn_readHelp hApply hth_rh]; exact hcc_rh
  have hth_ch0 : (tr.states (k_rh + 1)).threads id.proc =
      .checkHelp op ts (tr.states k_rs).stateObj (tr.states k_ra).announceObj
        ((tr.states k_rh).readRespPtr (tr.states k_ra).announceObj.roptr) := by
    rw [trace_exec_eq hs_rh, stepFn_readHelp hApply hth_rh]; simp only [Function.update_self]
  -- Step 6: checkHelp at `k_ch`
  obtain ⟨k_ch, hkch_ge, ⟨⟨d_ch, hs_ch⟩, hcc_ch⟩, hth_ch⟩ :=
    stuck_next_exec hst hcc_ch0 (by rw [hth_ch0]; simp)
  rw [hth_ch0] at hth_ch
  exact ⟨op, ts, k_rs, k_cp, k_ag, k_ra, k_rh, k_ch, by omega, by omega, by omega, by omega,
    by omega, by omega, htime, ⟨⟨d_rs, hs_rs⟩, op, ts, hth_rs⟩,
    ⟨⟨d_cp, hs_cp⟩, op, ts, hth_cp⟩, ⟨⟨⟨d_ag, hs_ag⟩, hcc_ag⟩, op, ts, _, hth_ag⟩, hth_ag,
    ⟨⟨d_ra, hs_ra⟩, op, ts, _, hth_ra⟩, ⟨⟨d_rh, hs_rh⟩, op, ts, _, hth_rh⟩,
    ⟨⟨d_ch, hs_ch⟩, op, ts, _, hth_ch⟩, hcc_ch, hth_ch⟩

/-! ### Observation `observation:stuck_implies_not_done` -/

/-- **Observation (`observation:stuck_implies_not_done`)**: No operation in `O` (`StuckOps tr`) is
ever done. -/
theorem stuck_implies_not_done (tr : Trace (P := P) T hApply) {id : OpId P}
    (hst : id ∈ StuckOps tr) : ∀ t, ¬ DoneAt tr (.real id) t := by
  intro t hd
  obtain ⟨k, hkt, op, ts, hlc, htime, hth_lc, _, _⟩ := stuck_hits_loopCheck hst t
  have hph := validPhase_loopCheck ((traceInv_holds tr k).phase_valid id.proc) hth_lc
  have hne_null := respObj_ne_null_of_doneAt tr htime hd hkt
  simp only [opRespPtr_real, Config.readRespPtr_proc] at hne_null
  have hrt : ((tr.states k).respObj id.proc).time = ts := hph.2.2.2.2
  have hnb : ((tr.states k).respObj id.proc).resp ≠ .bot :=
    (traceInv_holds tr k).respObj_valid id.proc |>.2.1
  cases hro : ((tr.states k).respObj id.proc).resp with
  | null => exact hne_null (RespEntry.ext hrt hro)
  | bot => exact hnb hro
  | val r =>
    have hcck : (tr.states k).completedCount id.proc = id.idx := hlc.1.2
    obtain ⟨⟨⟨_, hs⟩, _⟩, _, _, _⟩ := hlc
    have hret : (tr.states (k + 1)).threads id.proc = .returnResp op ts r := by
      rw [trace_exec_eq hs, stepFn_loopCheck hApply hth_lc, hro]; simp only [Function.update_self]
    have hcc1 : (tr.states (k + 1)).completedCount id.proc = id.idx := by
      rw [trace_exec_eq hs, stepFn_loopCheck hApply hth_lc, hro]; exact hcck
    exact stuck_not_returnResp hst hcc1 hret

/-! ### Claim `claim:stuck_implies_done` and its subclaims (`claim:o_help_struct_fixed` to
`claim:g_r_cas_true_implies_done`) -/

/-- **Claim (`claim:o_help_struct_fixed`, Claim 19.1.1)**: If `o` is stored in `A` from time `t`
onwards and `o` is never done, then `h(o) = (t(o), NULL)` from time `t` onwards. -/
theorem o_help_struct_fixed (tr : Trace (P := P) T hApply) {o : OpExec P} {t : ℕ}
    (hsto : ∀ t' ≥ t, StoredInAnnounce tr o t') (hnd : ∀ t', ¬ DoneAt tr o t') :
    ∃ ts : ℕ, opTime tr o = (ts : WithTop ℕ) ∧
      ∀ t' ≥ t, (tr.states t').readRespPtr (opRespPtr o) = ⟨ts, .null⟩ := by
  have hsto_t := hsto t le_rfl
  rw [storedInAnnounce_iff] at hsto_t
  cases o with
  | noop => exact absurd (doneAt_noop tr t) (hnd t)
  | real id =>
    rcases (traceInv_holds tr t).announce_valid with hnoop | ⟨id_a, _, ht_a, _, _, _,
      ⟨k_rst, hkrst, hrst⟩⟩
    · rw [hnoop] at hsto_t
      have hpos := opTime_pos_of_real hsto_t.1
      dsimp only at hpos; omega
    · have hid_eq : id_a = id := by
        have := opTime_injective ht_a hsto_t.1
        injection this
      subst hid_eq
      obtain ⟨⟨⟨_, hs⟩, hc⟩, _, ts, hth⟩ := hrst
      have hph := validPhase_resetHelp ((traceInv_holds tr k_rst).phase_valid id_a.proc) hth
      have htime : opTime tr (.real id_a) = (ts : WithTop ℕ) := by
        simpa only [hc] using hph.2.1
      have hcur : (tr.states (k_rst + 1)).readRespPtr (opRespPtr (.real id_a)) = ⟨ts, .null⟩ := by
        simp only [opRespPtr_real, Config.readRespPtr_proc]
        rw [trace_exec_eq hs, stepFn_resetHelp hApply hth]
        simp only [Function.update_self]
      refine ⟨ts, htime, fun t' ht' ↦ ?_⟩
      exact not_done_implies_respObj_fixed tr htime hcur (hnd t')
        t' (by omega) le_rfl

/-- **Claim (`claim:always_trytodo`, Claim 19.1.2)**: If `o` is stored in `A` from `t` onwards,
and a process executes `line:g_r_cas` at `k_sc` whose `line:g_a_query` occurred at `k_ra ≥ t`,
then that `line:g_r_cas` is for `o`. -/
theorem always_trytodo (tr : Trace (P := P) T hApply) {o : OpExec P} {t k_ra k_sc : ℕ}
    {p : P} {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P}
    {ns : Q} {nr : RespVal Resp}
    (hsto : ∀ t' ≥ t, StoredInAnnounce tr o t')
    (hkra : t ≤ k_ra) (hann : ann = (tr.states k_ra).announceObj)
    (hsc : IsStateCASStep tr k_sc p st ann ns nr) :
    StateCASFor tr k_sc o := by
  have hsto_ra := hsto k_ra hkra
  rw [storedInAnnounce_iff] at hsto_ra
  obtain ⟨_, _, _, hth⟩ := hsc.2 |> fun h ↦ (⟨hsc.1, h⟩ : IsStateCASStep tr k_sc p st ann ns nr)
  have hph := validPhase_stateCAS ((traceInv_holds tr k_sc).phase_valid p) hth
  obtain ⟨_, _, _, r', _, hnr', _⟩ := hph
  exact (stateCASFor_iff tr k_sc o).mpr
    ⟨p, st, ann, ns, nr, hsc, hann ▸ hsto_ra.1, hann ▸ hsto_ra.2,
      by rw [hnr']; exact fun h ↦ nomatch h⟩

/-- Phase predicate stating that a process does not hold a stale `ann ≠ ann₀` in any of the
post-`readAnnounce` phases. -/
private def CleanPhase (ann₀ : AnnounceEntry Op P) : ProcPhase Q Op Resp P → Prop
  | .readHelp _ _ _ ann => ann = ann₀
  | .checkHelp _ _ _ ann _ => ann = ann₀
  | .applyOp _ _ _ ann => ann = ann₀
  | .stateCAS _ _ _ ann _ _ => ann = ann₀
  | _ => True

private theorem cleanPhase_preserved {tr : Trace (P := P) T hApply} {t : ℕ}
    {ann₀ : AnnounceEntry Op P} (hann_all : ∀ u ≥ t, (tr.states u).announceObj = ann₀)
    {p : P} {m : ℕ} (hmt : t ≤ m) (hclean : CleanPhase ann₀ ((tr.states m).threads p)) :
    ∀ m' ≥ m, CleanPhase ann₀ ((tr.states m').threads p) := by
  intro m' hle
  induction m', hle using Nat.le_induction with
  | base => exact hclean
  | succ j hj ih =>
    have hv := tr.valid j
    cases hs : tr.steps j with
    | none => rw [hs] at hv; rw [hv]; exact ih
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q =>
        obtain ⟨_, _, hst⟩ := hv
        rw [hst]
        by_cases hpq : p = q
        · subst hpq; simp only [Function.update_self, CleanPhase]
        · simp only [Function.update_of_ne hpq]; exact ih
      | exec q done =>
        rw [trace_exec_eq hs]
        by_cases hpq : p = q
        · subst hpq
          cases hth : (tr.states j).threads p with
          | idle => rw [stepFn_idle hApply hth]; exact ih
          | getTime _ =>
            rw [stepFn_getTime hApply hth]; simp only [Function.update_self, CleanPhase]
          | resetHelp _ _ =>
            rw [stepFn_resetHelp hApply hth]; simp only [Function.update_self, CleanPhase]
          | readState _ _ =>
            rw [stepFn_readState hApply hth]; simp only [Function.update_self, CleanPhase]
          | announceGCAS _ _ _ =>
            rw [stepFn_announceGCAS hApply hth]; simp only [Function.update_self, CleanPhase]
          | stateCAS _ _ _ _ _ _ =>
            rw [stepFn_stateCAS hApply hth]; simp only [Function.update_self, CleanPhase]
          | announceCAS _ _ _ =>
            rw [stepFn_announceCAS hApply hth]; simp only [Function.update_self, CleanPhase]
          | returnResp _ _ _ =>
            rw [stepFn_returnResp hApply hth]; simp only [Function.update_self, CleanPhase]
          | loopCheck _ _ =>
            rw [stepFn_loopCheck hApply hth]
            cases ((tr.states j).respObj p).resp <;>
              simp only [Function.update_self, CleanPhase]
          | copyResp _ _ st =>
            rw [stepFn_copyResp hApply hth]
            cases st.roptr <;> simp only [Function.update_self, CleanPhase]
          | readAnnounce _ _ _ =>
            rw [stepFn_readAnnounce hApply hth]; simp only [Function.update_self, CleanPhase]
            exact hann_all j (by omega)
          | readHelp _ _ _ ann =>
            rw [hth] at ih
            rw [stepFn_readHelp hApply hth]; simp only [Function.update_self, CleanPhase]; exact ih
          | checkHelp _ _ _ ann hr =>
            rw [hth] at ih
            rw [stepFn_checkHelp hApply hth]
            by_cases hc : hr = ⟨ann.time, .null⟩
            · simp only [hc, ↓reduceIte, Function.update_self, CleanPhase]; exact ih
            · simp only [hc, ↓reduceIte, Function.update_self, CleanPhase]
          | applyOp _ _ _ ann =>
            rw [hth] at ih
            rw [stepFn_applyOp hApply hth]
            cases ann.op
            · simp only [Function.update_self, CleanPhase]
            · simp only [Function.update_self, CleanPhase]; exact ih
        · rw [stepFn_threads_of_ne hApply (tr.states j) hpq]
          exact ih

/-- **Claim (`claim:eventually_no_other_ops`, Claim 19.1.3)**: If `o` is stored in `A` from time
`t` onwards, then there exists `t₁ ≥ t` such that from `t₁` onwards every execution of
`line:g_r_cas` is for `o`. -/
theorem eventually_no_other_ops (tr : Trace (P := P) T hApply) {o : OpExec P} {t : ℕ}
    (hsto : ∀ t' ≥ t, StoredInAnnounce tr o t') :
    ∃ t₁ ≥ t, ∀ k ≥ t₁, ∀ o', StateCASFor tr k o' → o' = o := by
  let ann₀ := (tr.states t).announceObj
  have hann_all : ∀ u ≥ t, (tr.states u).announceObj = ann₀ := by
    intro u hu
    have h0 := (traceInv_holds tr t).announce_valid
    have hu_v := (traceInv_holds tr u).announce_valid
    have hs0 := (storedInAnnounce_iff tr o t).mp (hsto t le_rfl)
    have hsu := (storedInAnnounce_iff tr o u).mp (hsto u hu)
    have ht_eq : (tr.states u).announceObj.time = ann₀.time :=
      WithTop.coe_injective (hsu.1.symm.trans hs0.1)
    have hptr_eq : (tr.states u).announceObj.roptr = ann₀.roptr :=
      hsu.2.trans hs0.2.symm
    have hop_eq : (tr.states u).announceObj.op = ann₀.op := by
      dsimp only [ann₀] at ht_eq ⊢
      rcases h0 with h0n | ⟨id₀, op₀, ht₀, hop₀, _, ⟨ki₀, _, hinv₀⟩, _⟩ <;>
      rcases hu_v with hun | ⟨idᵤ, opᵤ, htᵤ, hopᵤ, _, ⟨kiᵤ, _, hinvᵤ⟩, _⟩
      · rw [hun, h0n]
      · rw [h0n] at ht_eq; dsimp only at ht_eq
        have := opTime_pos_of_real (ht_eq ▸ htᵤ); omega
      · rw [hun] at ht_eq; dsimp only at ht_eq
        have := opTime_pos_of_real (ht_eq.symm ▸ ht₀); omega
      · have hid_eq : idᵤ = id₀ := by
          have := opTime_injective htᵤ (ht_eq.symm ▸ ht₀)
          injection this
        subst hid_eq
        have hop' := (isInvokeStep_unique hinvᵤ hinv₀).2
        rw [hopᵤ, hop₀, hop']
    exact AnnounceEntry.ext ht_eq hop_eq hptr_eq
  -- Any process `p` not clean at `t` was invoked at some step `< t`, so there are finitely many
  let badAt (k : ℕ) : Prop := t ≤ k ∧ ∃ o', o' ≠ o ∧ StateCASFor tr k o'
  have hbad_proc : ∀ k, badAt k →
      ∃ p, (∃ done, tr.steps k = some (.exec p done)) ∧
        ¬ CleanPhase ann₀ ((tr.states t).threads p) ∧
        ∀ k' > k, ∀ done', tr.steps k' = some (.exec p done') →
          ∀ st ann ns nr, ¬ IsStateCASStep tr k' p st ann ns nr ∨ ann = ann₀ := by
    rintro k ⟨htk, o', hne, hsc⟩
    rw [stateCASFor_iff] at hsc
    obtain ⟨p, st, ann, ns, nr, hsc_step, ht', hptr', _⟩ := hsc
    have hann_ne : ann ≠ ann₀ := by
      intro heq
      have hs0 := (storedInAnnounce_iff tr o t).mp (hsto t le_rfl)
      exact hne (opTime_injective ht' (heq ▸ hs0.1))
    obtain ⟨⟨done, hs⟩, _, _, hth⟩ := hsc_step
    have hnot_clean_t : ¬ CleanPhase ann₀ ((tr.states t).threads p) := by
      intro hcl
      have hcl_k := cleanPhase_preserved hann_all le_rfl hcl k htk
      rw [hth] at hcl_k
      exact hann_ne hcl_k
    have hclean_next : CleanPhase ann₀ ((tr.states (k + 1)).threads p) := by
      rw [trace_exec_eq hs, stepFn_stateCAS hApply hth]
      simp only [Function.update_self, CleanPhase]
    refine ⟨p, ⟨done, hs⟩, hnot_clean_t, fun k' hk' _ _ st' ann' ns' nr' ↦ ?_⟩
    by_cases hsc' : IsStateCASStep tr k' p st' ann' ns' nr'
    · right
      have hcl' := cleanPhase_preserved hann_all (by omega : t ≤ k + 1) hclean_next k' hk'
      obtain ⟨_, _, _, hth'⟩ := hsc'
      rw [hth'] at hcl'
      exact hcl'
    · exact Or.inl hsc'
  -- Map each bad step `k` to an invocation step `f k < t` of its executing process `p`
  have hbad_inj_lt : ∀ k, badAt k → ∃ j < t, ∃ p,
      (∃ done, tr.steps k = some (.exec p done)) ∧ tr.steps j = some (.invoke p) := by
    intro k hbk
    obtain ⟨p, hexp, hnc, _⟩ := hbad_proc k hbk
    have hact : (tr.states t).threads p ≠ .idle := fun hi ↦ hnc (by rw [hi]; trivial)
    obtain ⟨j, hjt, _, hinv⟩ := validPhase_exists_invoke ((traceInv_holds tr t).phase_valid p) hact
    exact ⟨j, hjt, p, hexp, hinv.1⟩
  -- Hence `{k | badAt k}` injects into `Fin t`, so it is finite!
  classical
  have hfin : { k | badAt k }.Finite := by
    let f : { k // badAt k } → Fin t := fun ⟨k, hbk⟩ ↦
      ⟨Classical.choose (hbad_inj_lt k hbk), (Classical.choose_spec (hbad_inj_lt k hbk)).1⟩
    have hfin_dom : Finite { k // badAt k } := by
      refine Finite.of_injective f fun ⟨k₁, hb₁⟩ ⟨k₂, hb₂⟩ hfeq ↦ Subtype.ext ?_
      have hj_eq : Classical.choose (hbad_inj_lt k₁ hb₁) =
          Classical.choose (hbad_inj_lt k₂ hb₂) := congrArg Fin.val hfeq
      obtain ⟨_, p₁, ⟨d₁, hs₁⟩, hinv₁⟩ := Classical.choose_spec (hbad_inj_lt k₁ hb₁)
      obtain ⟨_, p₂, ⟨d₂, hs₂⟩, hinv₂⟩ := Classical.choose_spec (hbad_inj_lt k₂ hb₂)
      rw [hj_eq] at hinv₁
      have hp_eq : p₁ = p₂ := by
        have := Option.some.inj (hinv₁.symm.trans hinv₂); injection this
      rcases hp_eq with rfl
      -- `k₁` and `k₂` are both bad steps by the same process `p₁`, impossible if `k₁ ≠ k₂`
      by_contra hne
      have hcontra : ∀ {a b : ℕ} (hba : badAt a) (hbb : badAt b),
          a < b → (∃ da, tr.steps a = some (.exec p₁ da)) →
          (∃ db, tr.steps b = some (.exec p₁ db)) → False := by
        intro a b hba hbb hab ⟨da, hsa⟩ ⟨db, hsb⟩
        obtain ⟨pa, ⟨da', hsa'⟩, _, hforbid⟩ := hbad_proc a hba
        have hpa : pa = p₁ := by
          have := Option.some.inj (hsa'.symm.trans hsa); injection this
        rcases hpa with rfl
        obtain ⟨_, o', ho'_ne, hscb⟩ := hbb
        rw [stateCASFor_iff] at hscb
        obtain ⟨pb, stb, annb, nsb, nrb, hscb_step, htb', _, _⟩ := hscb
        obtain ⟨db', hsb'⟩ := hscb_step.1
        have hpb : pb = pa := by
          have := Option.some.inj (hsb'.symm.trans hsb); injection this
        rcases hpb with rfl
        rcases hforbid b hab db hsb stb annb nsb nrb with hnot | hann_eq
        · exact hnot hscb_step
        · have hs0 := (storedInAnnounce_iff tr o t).mp (hsto t le_rfl)
          exact ho'_ne (opTime_injective htb' (hann_eq ▸ hs0.1))
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra hb₁ hb₂ hlt ⟨d₁, hs₁⟩ ⟨d₂, hs₂⟩
      · exact hcontra hb₂ hb₁ hgt ⟨d₂, hs₂⟩ ⟨d₁, hs₁⟩
    exact Set.finite_coe_iff.mp hfin_dom
  let B : ℕ := hfin.toFinset.sup id
  refine ⟨max t (B + 1), Nat.le_max_left _ _, fun k hk o' hsc ↦ ?_⟩
  by_contra hne
  have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨le_trans (Nat.le_max_left _ _) hk, o',
    hne, hsc⟩
  have hleB : k ≤ B := Finset.le_sup (f := id) hmem
  have hgeB1 : B + 1 ≤ k := le_trans (Nat.le_max_right _ _) hk
  omega

/-- **Claim (`claim:g_r_cas_true_implies_done`, Claim 19.1.4)**: Assuming `id_min ∈ StuckOps tr`,
if `line:g_r_cas` is executed for `o` and returns `true` at step `k₂`, then `o` is done at some
time `t₃ > k₂`. -/
theorem g_r_cas_true_implies_done (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hst_min : id_min ∈ StuckOps tr) {k₂ : ℕ} {o : OpExec P} {r : RespVal Resp}
    (hsc : StateCASSuccFor tr k₂ o r) :
    ∃ t₃ > k₂, DoneAt tr o t₃ := by
  rw [stateCASSuccFor_iff] at hsc
  obtain ⟨p, st, ann, ns, ⟨⟨⟨_, hs⟩, _, _, hth⟩, hcond⟩, htime, hptr, hne⟩ := hsc
  have hsto_k2 : StoredInState tr o (k₂ + 1) := by
    rw [storedInState_iff]
    have hnext : (tr.states (k₂ + 1)).stateObj = ⟨ann.time, ns, r, ann.roptr⟩ := by
      rw [trace_exec_eq hs, stepFn_stateCAS hApply hth]
      simp only [hcond, ↓reduceIte]
    rw [hnext]
    exact ⟨htime, hptr, hne⟩
  -- Consider an iteration of `p(id_min)` starting at or after `k₂ + 1`
  obtain ⟨_, _, k_rs, k_cp, _, _, _, _, hkrs, hkcp, _, _, _, _, _, _, hcp_step, _, _, _, _, _,
    _, _⟩ := stuck_full_iteration hst_min (k₂ + 1)
  obtain ⟨o', hsto_rs⟩ := state_well_formed tr k_rs
  by_cases ho_eq : o' = o
  · subst ho_eq
    rw [storedInState_iff] at hsto_rs
    have hcp_for : CopyRespFor tr k_cp o' := (copyRespFor_iff tr k_cp o').mpr
      ⟨id_min.proc, (tr.states k_rs).stateObj, hcp_step, hsto_rs.1, hsto_rs.2.1, hsto_rs.2.2⟩
    exact ⟨k_cp + 1, by omega, copyResp_implies_done tr hcp_for⟩
  · have hlt : k₂ + 1 < k_rs := by
      rcases Nat.eq_or_lt_of_le hkrs with rfl | hlt
      · rw [storedInState_iff] at hsto_k2 hsto_rs
        exact absurd (opTime_injective hsto_rs.1 hsto_k2.1) ho_eq
      · exact hlt
    exact ⟨k_rs, by omega, state_change_implies_done tr hsto_k2 hsto_rs hlt (Ne.symm ho_eq)⟩

/-- **Claim (`claim:stuck_implies_done`, Claim 19.1)**: Assuming `id_min ∈ StuckOps tr`, if
operation `o` is stored in `A` at all times from `t` onwards, then `o` is eventually done. -/
theorem stuck_implies_done_of_announce_stable (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hst_min : id_min ∈ StuckOps tr) {o : OpExec P} {t : ℕ}
    (hsto : ∀ t' ≥ t, StoredInAnnounce tr o t') :
    ∃ t', DoneAt tr o t' := by
  by_contra hnd_all
  push Not at hnd_all
  obtain ⟨ts_o, htime_o, hfix_o⟩ := o_help_struct_fixed tr hsto hnd_all
  obtain ⟨t₁, ht₁, hno_other⟩ := eventually_no_other_ops tr hsto
  -- Take a full loop iteration of `p(id_min)` starting at or after `t₁`
  obtain ⟨op_m, ts_m, k_rs, k_cp, k_ag, k_ra, k_rh, k_ch, hkrs_ge, hk1, hk2, hk3, hk4, hk5,
    _, _, _, _, _, _, _, _, hcc_ch, hth_ch⟩ := stuck_full_iteration hst_min t₁
  have hsto_ra := (storedInAnnounce_iff tr o k_ra).mp (hsto k_ra (by omega))
  have hhr_eq : (tr.states k_rh).readRespPtr (tr.states k_ra).announceObj.roptr =
      ⟨(tr.states k_ra).announceObj.time, .null⟩ := by
    rw [hsto_ra.2]
    have ht_eq : (tr.states k_ra).announceObj.time = ts_o :=
      WithTop.coe_injective (hsto_ra.1.symm.trans htime_o)
    rw [ht_eq]
    exact hfix_o k_rh (by omega)
  -- Use `stuck_next_exec` directly on `k_ch` to step through `checkHelp`, `applyOp`, `stateCAS`
  obtain ⟨k_ch', hkch'_ge, ⟨⟨_, hs_ch'⟩, hcc_ch'⟩, hth_ch'⟩ :=
    stuck_next_exec hst_min hcc_ch (by rw [hth_ch]; simp)
  rw [hth_ch] at hth_ch'
  have hcc_ap0 : (tr.states (k_ch' + 1)).completedCount id_min.proc = id_min.idx := by
    rw [trace_exec_eq hs_ch', stepFn_checkHelp hApply hth_ch']
    simp only [hhr_eq, ↓reduceIte, hcc_ch']
  have hth_ap0 : (tr.states (k_ch' + 1)).threads id_min.proc =
      .applyOp op_m ts_m (tr.states k_rs).stateObj (tr.states k_ra).announceObj := by
    rw [trace_exec_eq hs_ch', stepFn_checkHelp hApply hth_ch']
    simp only [hhr_eq, ↓reduceIte, Function.update_self]
  obtain ⟨k_ap, hkap_ge, ⟨⟨_, hs_ap⟩, hcc_ap⟩, hth_ap⟩ :=
    stuck_next_exec hst_min hcc_ap0 (by rw [hth_ap0]; simp)
  rw [hth_ap0] at hth_ap
  -- `ann.op = some op'` since `o` is never done (`o ≠ NOOP`)
  have hva_ra := (traceInv_holds tr k_ra).announce_valid
  obtain ⟨op', hop'⟩ : ∃ op', (tr.states k_ra).announceObj.op = some op' := by
    rcases hva_ra with hnoop | ⟨_, op', _, hop', _, _, _⟩
    · rw [hnoop] at hsto_ra
      have ho_noop : o = .noop := opTime_injective hsto_ra.1 (opTime_noop tr)
      exact absurd (ho_noop ▸ doneAt_noop tr t) (hnd_all t)
    · exact ⟨op', hop'⟩
  have hcc_sc0 : (tr.states (k_ap + 1)).completedCount id_min.proc = id_min.idx := by
    rw [trace_exec_eq hs_ap, stepFn_applyOp hApply hth_ap, hop']; exact hcc_ap
  have hth_sc0 : (tr.states (k_ap + 1)).threads id_min.proc =
      .stateCAS op_m ts_m (tr.states k_rs).stateObj (tr.states k_ra).announceObj
        (hApply.apply op' (tr.states k_rs).stateObj.state).1
        (.val (hApply.apply op' (tr.states k_rs).stateObj.state).2) := by
    rw [trace_exec_eq hs_ap, stepFn_applyOp hApply hth_ap, hop']; simp only [Function.update_self]
  obtain ⟨k_sc, hksc_ge, ⟨⟨d_sc, hs_sc⟩, _⟩, hth_sc⟩ :=
    stuck_next_exec hst_min hcc_sc0 (by rw [hth_sc0]; simp)
  rw [hth_sc0] at hth_sc
  -- Case split on whether `p(id_min)`'s `line:g_r_cas` at `k_sc` succeeds or fails
  by_cases hcond : (tr.states k_sc).stateObj = (tr.states k_rs).stateObj
  · have hsucc : StateCASSuccFor tr k_sc o
        (.val (hApply.apply op' (tr.states k_rs).stateObj.state).2) :=
      (stateCASSuccFor_iff tr k_sc o _).mpr
        ⟨id_min.proc, (tr.states k_rs).stateObj, (tr.states k_ra).announceObj, _,
          ⟨⟨⟨d_sc, hs_sc⟩, op_m, ts_m, hth_sc⟩, hcond⟩, hsto_ra.1, hsto_ra.2,
          fun h ↦ nomatch h⟩
    obtain ⟨t₃, _, hdone⟩ := g_r_cas_true_implies_done tr hst_min hsucc
    exact hnd_all t₃ hdone
  · -- Failed: some successful `line:g_r_cas` occurred at `k₂ ∈ [k_rs, k_sc)`
    have hex_succ : ∃ k₂, k_rs ≤ k₂ ∧ k₂ < k_sc ∧
        ∃ p' st' ann' ns' nr', IsStateCASSuccStep tr k₂ p' st' ann' ns' nr' := by
      by_contra hno
      push Not at hno
      exact hcond (stateObj_eq_of_no_stateCASSucc tr (by omega : k_rs ≤ k_sc) hno)
    obtain ⟨k₂, hk₂_ge, hk₂_lt, p', st', ann', ns', nr', hsc₂⟩ := hex_succ
    -- Extract the operation `o'` of `k₂` from `ValidPhase` at `k₂`
    obtain ⟨⟨⟨d', hs'⟩, op₂, ts₂, hth₂⟩, hcond₂⟩ := hsc₂
    have hph₂ := validPhase_stateCAS ((traceInv_holds tr k₂).phase_valid p') hth₂
    obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hva₂, _, hnull₂⟩, _, r₂, _, hnr₂, _⟩ :=
      hph₂
    rcases hva₂ with hnoop | ⟨id₂, _, ht₂, _, hptr₂, _, _⟩
    · rw [hnoop] at hnull₂; simp only [Config.readRespPtr_noop] at hnull₂
      injection hnull₂ with _ hbn; exact nomatch hbn
    · have hsc_for' : StateCASFor tr k₂ (.real id₂) := (stateCASFor_iff tr k₂ (.real id₂)).mpr
        ⟨p', st', ann', ns', nr', ⟨⟨d', hs'⟩, op₂, ts₂, hth₂⟩, ht₂, hptr₂,
          by rw [hnr₂]; exact fun h ↦ nomatch h⟩
      have ho'_eq : OpExec.real id₂ = o := hno_other k₂ (by omega) (.real id₂) hsc_for'
      have hsucc_o : StateCASSuccFor tr k₂ o nr' := (stateCASSuccFor_iff tr k₂ o nr').mpr
        ⟨p', st', ann', ns', ⟨⟨⟨d', hs'⟩, op₂, ts₂, hth₂⟩, hcond₂⟩, ho'_eq ▸ ht₂,
          ho'_eq ▸ hptr₂, by rw [hnr₂]; exact fun h ↦ nomatch h⟩
      obtain ⟨t₃, _, hdone⟩ := g_r_cas_true_implies_done tr hst_min hsucc_o
      exact hnd_all t₃ hdone

/-! ### Observation `observation:crash_and_done` and Claim `claim:o_min_always` -/

/-- `O_<` (`OpsBelow tr id_min`) is finite because `opTime` maps it injectively into `{0, ...,
t(o_min) - 1}`. -/
theorem opsBelow_finite (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hmin : IsMinStuckOp tr id_min) : (OpsBelow tr id_min).Finite := by
  obtain ⟨_, _, _, ts_min, htime_min, _, _⟩ := stuck_exists_resetHelp hmin.1
  have hex_fin : ∀ o ∈ OpsBelow tr id_min, ∃ n : ℕ, opTime tr o = (n : WithTop ℕ) ∧ n < ts_min := by
    intro o ho
    have hlt : opTime tr o < (ts_min : WithTop ℕ) := by simpa [OpsBelow, htime_min] using ho
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hn] at hlt
    exact ⟨n, hn.symm, WithTop.coe_lt_coe.mp hlt⟩
  let f : { o // o ∈ OpsBelow tr id_min } → Fin ts_min := fun ⟨o, ho⟩ ↦
    ⟨Classical.choose (hex_fin o ho), (Classical.choose_spec (hex_fin o ho)).2⟩
  have hfin_dom : Finite { o // o ∈ OpsBelow tr id_min } := by
    refine Finite.of_injective f fun ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩ hfeq ↦ Subtype.ext ?_
    have hv : Classical.choose (hex_fin o₁ ho₁) = Classical.choose (hex_fin o₂ ho₂) :=
      congrArg Fin.val hfeq
    have ht1 := (Classical.choose_spec (hex_fin o₁ ho₁)).1
    have ht2 := (Classical.choose_spec (hex_fin o₂ ho₂)).1
    exact opTime_injective ht1 (hv ▸ ht2)
  exact Set.finite_coe_iff.mp hfin_dom

/-- **Observation (`observation:crash_and_done`)**: For every real operation `id` with
`.real id ∈ O_<`, there is a time after which `p(id)` takes no step during `DoOp(id)`. -/
theorem opsBelow_eventually_inactive (tr : Trace (P := P) T hApply) {id_min id : OpId P}
    (hmin : IsMinStuckOp tr id_min) (hmem : OpExec.real id ∈ OpsBelow tr id_min) :
    ∃ t, ∀ k ≥ t, ¬ IsExecStepOf tr k id := by
  by_contra hinf
  push Not at hinf
  by_cases hcomp : ∃ t, CompleteAt tr (.real id) t
  · obtain ⟨t, hc⟩ := hcomp
    rw [completeAt_real_iff] at hc
    obtain ⟨k_d, _, r, hdone⟩ := hc
    obtain ⟨k, hk, hex⟩ := hinf (k_d + 1)
    exact not_isExecStepOf_after_opDone hdone (by omega) hex
  · push Not at hcomp
    have hst : id ∈ StuckOps tr := ⟨hinf, hcomp⟩
    have hle := hmin.2 id hst
    exact not_lt_of_ge hle hmem

/-- If step `k` changes `A`, then it writes some real operation `id` whose owner takes an
execution step at `k`. -/
private theorem announce_change_step (tr : Trace (P := P) T hApply) {k : ℕ}
    (hchg : (tr.states (k + 1)).announceObj ≠ (tr.states k).announceObj) :
    ∃ (id : OpId P) (op : Op) (ts : ℕ),
      IsExecStepOf tr k id ∧
      opTime tr (.real id) = (ts : WithTop ℕ) ∧
      (tr.states (k + 1)).announceObj = ⟨ts, some op, .proc id.proc⟩ ∧
      ((IsAnnounceGCASStep tr k id ∧ ts < (tr.states k).announceObj.time) ∨
        IsAnnounceCASStep tr k id (tr.states k).announceObj) := by
  have hv := tr.valid k
  cases hs : tr.steps k with
  | none => rw [hs] at hv; exact absurd (congrArg Config.announceObj hv) hchg
  | some lbl =>
    rw [hs] at hv
    cases lbl with
    | invoke q => obtain ⟨_, _, hst⟩ := hv; exact absurd (by rw [hst]) hchg
    | exec q done =>
      have h1 := trace_exec_eq hs
      let id : OpId P := ⟨q, (tr.states k).completedCount q⟩
      have hex : IsExecStepOf tr k id := ⟨⟨done, hs⟩, rfl⟩
      cases hth : (tr.states k).threads q with
      | announceGCAS op ts st =>
        have hph := validPhase_announceGCAS ((traceInv_holds tr k).phase_valid q) hth
        have hlt : ts < (tr.states k).announceObj.time := by
          by_contra hle
          apply hchg
          rw [h1, stepFn_announceGCAS hApply hth]
          have hf : ¬ ((tr.states k).announceObj.time > ts) := by omega
          simp only [hf, ↓reduceIte]
        refine ⟨id, op, ts, hex, hph.1.2.1, ?_, Or.inl ⟨⟨hex, op, ts, st, hth⟩, hlt⟩⟩
        rw [h1, stepFn_announceGCAS hApply hth]
        simp only [hlt, ↓reduceIte]; rfl
      | announceCAS op ts ann =>
        have hph := validPhase_announceCAS ((traceInv_holds tr k).phase_valid q) hth
        have heq : (tr.states k).announceObj = ann := by
          by_contra hne
          apply hchg
          rw [h1, stepFn_announceCAS hApply hth]
          simp only [hne, ↓reduceIte]
        refine ⟨id, op, ts, hex, hph.1.2.1, ?_, Or.inr ⟨hex, op, ts, heq ▸ hth⟩⟩
        rw [h1, stepFn_announceCAS hApply hth]
        simp only [heq, ↓reduceIte]; rfl
      | _ =>
        exfalso; apply hchg; rw [h1]
        exact stepFn_announceObj_of_ne_announce hApply (tr.states k) q
          (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)
          (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)

/-- **Claim (`claim:all_in_o_get_out`, Claim 19.2.1)**: There is a time `t₁` after which no
operation in `O_<` is stored in `A`. -/
theorem all_in_o_get_out (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hmin : IsMinStuckOp tr id_min) :
    ∃ t₁, ∀ t' ≥ t₁, ∀ o ∈ OpsBelow tr id_min, ¬ StoredInAnnounce tr o t' := by
  -- Take a uniform upper bound `t_stop` after which no real op in `O_<` executes any step
  classical
  let S_fin : Finset (OpExec P) := (opsBelow_finite tr hmin).toFinset
  let stopTime : OpExec P → ℕ := fun o ↦
    match o with
    | .noop => 0
    | .real id =>
      if h : OpExec.real id ∈ OpsBelow tr id_min then
        Classical.choose (opsBelow_eventually_inactive tr hmin h)
      else 0
  let t_stop : ℕ := S_fin.sup stopTime
  have hno_step_below : ∀ (id : OpId P), OpExec.real id ∈ OpsBelow tr id_min →
      ∀ k ≥ t_stop, ¬ IsExecStepOf tr k id := by
    intro id hmem k hk
    have hmem_fin : OpExec.real id ∈ S_fin := (opsBelow_finite tr hmin).mem_toFinset.mpr hmem
    have hle_sup : stopTime (.real id) ≤ t_stop := Finset.le_sup hmem_fin
    have hspec := Classical.choose_spec (opsBelow_eventually_inactive tr hmin hmem)
    have hst_eq : stopTime (.real id) =
        Classical.choose (opsBelow_eventually_inactive tr hmin hmem) := by
      simp only [stopTime, hmem, ↓reduceDIte]
    exact hspec k (by omega)
  -- After `t_stop`, once `A` does not store any element of `O_<`, it can never store one again
  have hstay_out : ∀ {u : ℕ}, t_stop ≤ u →
      (∀ o ∈ OpsBelow tr id_min, ¬ StoredInAnnounce tr o u) →
      ∀ t' ≥ u, ∀ o ∈ OpsBelow tr id_min, ¬ StoredInAnnounce tr o t' := by
    intro u hu hout t' hle
    induction t', hle using Nat.le_induction with
    | base => exact hout
    | succ m hm ih =>
      intro o ho hsto
      by_cases hchg : (tr.states (m + 1)).announceObj = (tr.states m).announceObj
      · rw [storedInAnnounce_iff, hchg] at hsto
        exact ih o ho ((storedInAnnounce_iff tr o m).mpr hsto)
      · obtain ⟨id, _, ts, hex, htime, hnew, _⟩ := announce_change_step tr hchg
        rw [storedInAnnounce_iff, hnew] at hsto
        have ho_eq : o = .real id := opTime_injective hsto.1 htime
        subst ho_eq
        exact hno_step_below id ho m (by omega) hex
  -- Check whether `A` leaves `O_<` at some time `u ≥ t_stop`
  by_cases hex_out : ∃ u ≥ t_stop, ∀ o ∈ OpsBelow tr id_min, ¬ StoredInAnnounce tr o u
  · obtain ⟨u, hu, hout⟩ := hex_out
    exact ⟨u, hstay_out hu hout⟩
  · -- Otherwise, at `t_stop` `A` stores some `o₀ ∈ O_<`, and `A` can NEVER change after `t_stop`!
    push Not at hex_out
    obtain ⟨o₀, ho₀_mem, hsto₀⟩ := hex_out t_stop le_rfl
    have hconst : ∀ t' ≥ t_stop, StoredInAnnounce tr o₀ t' := by
      intro t' ht'
      induction t', ht' using Nat.le_induction with
      | base => exact hsto₀
      | succ m hm ih =>
        by_cases hchg : (tr.states (m + 1)).announceObj = (tr.states m).announceObj
        · rw [storedInAnnounce_iff] at ih ⊢; rw [hchg]; exact ih
        · obtain ⟨id, _, ts, hex, htime, hnew, _⟩ := announce_change_step tr hchg
          obtain ⟨o₁, ho₁_mem, hsto₁⟩ := hex_out (m + 1) (by omega)
          rw [storedInAnnounce_iff, hnew] at hsto₁
          have ho₁_eq : o₁ = .real id := opTime_injective hsto₁.1 htime
          subst ho₁_eq
          exact False.elim (hno_step_below id ho₁_mem m hm hex)
    -- By Claim 19.1 (`stuck_implies_done_of_announce_stable`), `o₀` is done at some time `D`
    obtain ⟨D, hD⟩ := stuck_implies_done_of_announce_stable tr hmin.1 hconst
    -- Take an iteration of `p(id_min)` after `max t_stop D`: it observes `o₀` done and runs
    -- `line:g_a_cas`, dislodging `o₀` from `A`!
    obtain ⟨op_m, ts_m, _, _, _, k_ra, k_rh, k_ch, hkrs_ge, hk1, hk2, hk3, hk4, hk5,
      htime_m, _, _, _, _, hra, _, hch, hcc_ch, hth_ch⟩ :=
      stuck_full_iteration hmin.1 (max t_stop D)
    have hdone_ra : DoneAt tr o₀ k_ra := doneAt_mono hD (by omega)
    have hsto_ra : StoredInAnnounce tr o₀ k_ra := hconst k_ra (by omega)
    have hcond_false := if_observed_done_wont_try_to_do tr hra hsto_ra hdone_ra rfl hch
      (by omega) rfl
    obtain ⟨k_ch', hkch'_ge, ⟨⟨_, hs_ch'⟩, hcc_ch'⟩, hth_ch'⟩ :=
      stuck_next_exec hmin.1 hcc_ch (by rw [hth_ch]; simp)
    rw [hth_ch] at hth_ch'
    have hcc_ac0 : (tr.states (k_ch' + 1)).completedCount id_min.proc = id_min.idx := by
      rw [trace_exec_eq hs_ch', stepFn_checkHelp hApply hth_ch']
      simp only [hcond_false, ↓reduceIte, hcc_ch']
    have hth_ac0 : (tr.states (k_ch' + 1)).threads id_min.proc =
        .announceCAS op_m ts_m (tr.states k_ra).announceObj := by
      rw [trace_exec_eq hs_ch', stepFn_checkHelp hApply hth_ch']
      simp only [hcond_false, ↓reduceIte, Function.update_self]
    obtain ⟨k_ac, hkac_ge, ⟨⟨_, hs_ac⟩, _⟩, hth_ac⟩ :=
      stuck_next_exec hmin.1 hcc_ac0 (by rw [hth_ac0]; simp)
    rw [hth_ac0] at hth_ac
    -- Since `A` stores `o₀` throughout `[k_ra, k_ac]`, `A` equals `ann` at `k_ac`
    have hann_eq : (tr.states k_ac).announceObj = (tr.states k_ra).announceObj := by
      have hsame_from : ∀ u, k_ra ≤ u →
          (tr.states u).announceObj = (tr.states k_ra).announceObj := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          by_contra hne
          rw [← ih] at hne
          obtain ⟨id, _, ts, hex, htime, hnew, _⟩ := announce_change_step tr hne
          have hsto_m1 := hconst (m + 1) (by omega)
          rw [storedInAnnounce_iff, hnew] at hsto_m1
          have ho₀_eq : o₀ = .real id := opTime_injective hsto_m1.1 htime
          subst ho₀_eq
          exact hno_step_below id ho₀_mem m (by omega) hex
      exact hsame_from k_ac (by omega)
    -- Therefore `line:g_a_cas` at `k_ac` SUCCEEDS, writing `id_min` into `A` at `k_ac + 1`!
    have hnew_A : (tr.states (k_ac + 1)).announceObj = ⟨ts_m, some op_m, .proc id_min.proc⟩ := by
      rw [trace_exec_eq hs_ac, stepFn_announceCAS hApply hth_ac]
      simp only [hann_eq, ↓reduceIte]
    have hsto_ac1 := hconst (k_ac + 1) (by omega)
    rw [storedInAnnounce_iff, hnew_A] at hsto_ac1
    have ho₀_eq_min : o₀ = .real id_min := opTime_injective hsto_ac1.1 htime_m
    rw [ho₀_eq_min] at ho₀_mem
    exact False.elim (by simp [OpsBelow] at ho₀_mem)

/-- **Claim (`claim:o_min_writes`, Claim 19.2.2)**: Given `t₁` from `all_in_o_get_out`, there
exists `t₂ ≥ t₁` at which `o_min` is stored in `A`. -/
theorem o_min_writes (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hmin : IsMinStuckOp tr id_min) {t₁ : ℕ}
    (hout : ∀ t' ≥ t₁, ∀ o ∈ OpsBelow tr id_min, ¬ StoredInAnnounce tr o t') :
    ∃ t₂ ≥ t₁, StoredInAnnounce tr (.real id_min) t₂ := by
  obtain ⟨op_m, ts_m, _, _, k_ag, _, _, _, hkrs, hk1, hk2, _, _, _, htime_m, _, _, hag, hth_ag,
    _, _, _, _, _⟩ := stuck_full_iteration hmin.1 t₁
  obtain ⟨⟨⟨_, hs_ag⟩, _⟩, _⟩ := hag
  by_cases hgt : (tr.states k_ag).announceObj.time > ts_m
  · refine ⟨k_ag + 1, by omega, (storedInAnnounce_iff tr (.real id_min) (k_ag + 1)).mpr ?_⟩
    have hnew : (tr.states (k_ag + 1)).announceObj = ⟨ts_m, some op_m, .proc id_min.proc⟩ := by
      rw [trace_exec_eq hs_ag, stepFn_announceGCAS hApply hth_ag]
      simp only [hgt, ↓reduceIte]
    rw [hnew]
    exact ⟨htime_m, rfl⟩
  · -- GCAS failed: current `A.time ≤ ts_m`, and by `hout` `A.time ≥ ts_m`, so `o = o_min`!
    obtain ⟨o, hsto_o⟩ := announce_well_formed tr k_ag
    have hnot_below : o ∉ OpsBelow tr id_min := fun hb ↦ hout k_ag (by omega) o hb hsto_o
    rw [storedInAnnounce_iff] at hsto_o
    have hge : opTime tr (.real id_min) ≤ opTime tr o := not_lt.mp hnot_below
    rw [htime_m, hsto_o.1] at hge
    have hle_ts : ts_m ≤ (tr.states k_ag).announceObj.time := WithTop.coe_le_coe.mp hge
    have heq_ts : (tr.states k_ag).announceObj.time = ts_m := by omega
    have ho_eq : o = .real id_min := opTime_injective hsto_o.1 (heq_ts ▸ htime_m)
    subst ho_eq
    exact ⟨k_ag, by omega, (storedInAnnounce_iff tr (.real id_min) k_ag).mpr hsto_o⟩

/-- **Claim (`claim:o_min_always`, Claim 19.2)**: There exists a time `t` such that for all
`t' ≥ t`, `o_min` is stored in `A` at `t'`. -/
theorem o_min_eventually_always_in_announce (tr : Trace (P := P) T hApply) {id_min : OpId P}
    (hmin : IsMinStuckOp tr id_min) :
    ∃ t, ∀ t' ≥ t, StoredInAnnounce tr (.real id_min) t' := by
  obtain ⟨t₁, hout⟩ := all_in_o_get_out tr hmin
  obtain ⟨t₂, ht₂, hsto₂⟩ := o_min_writes tr hmin hout
  refine ⟨t₂, ?_⟩
  by_contra hnot
  push Not at hnot
  -- Pick the first step `k ≥ t₂` at which `A` stops storing `o_min`
  have hex : ∃ k, t₂ ≤ k ∧ StoredInAnnounce tr (.real id_min) k ∧
      ¬ StoredInAnnounce tr (.real id_min) (k + 1) := by
    obtain ⟨t', ht', hnt'⟩ := hnot
    have hgo : ∀ m, t₂ ≤ m → ¬ StoredInAnnounce tr (.real id_min) m →
        ∃ k, t₂ ≤ k ∧ StoredInAnnounce tr (.real id_min) k ∧
          ¬ StoredInAnnounce tr (.real id_min) (k + 1) := by
      intro m hle
      induction m, hle using Nat.le_induction with
      | base => intro h; exact absurd hsto₂ h
      | succ j hj ih =>
        intro hnj
        by_cases hstj : StoredInAnnounce tr (.real id_min) j
        · exact ⟨j, hj, hstj, hnj⟩
        · exact ih hstj
    exact hgo t' ht' hnt'
  obtain ⟨k, hkt₂, hsto_k, hnot_k1⟩ := hex
  have hchg : (tr.states (k + 1)).announceObj ≠ (tr.states k).announceObj := by
    intro heq
    rw [storedInAnnounce_iff] at hsto_k
    exact hnot_k1 ((storedInAnnounce_iff tr (.real id_min) (k + 1)).mpr (heq.symm ▸ hsto_k))
  obtain ⟨id, op, ts, _, htime, hnew, hcas_or⟩ := announce_change_step tr hchg
  have hsto_k1 : StoredInAnnounce tr (.real id) (k + 1) :=
    (storedInAnnounce_iff tr (.real id) (k + 1)).mpr (by rw [hnew]; exact ⟨htime, rfl⟩)
  have hne_id : id ≠ id_min := fun heq ↦ hnot_k1 (heq ▸ hsto_k1)
  -- Since `k + 1 ≥ t₁`, `id ∉ O_<`, so `t(id) > t(id_min)`, ruling out `line:g_a_gcas`!
  have hnot_below : OpExec.real id ∉ OpsBelow tr id_min :=
    fun hb ↦ hout (k + 1) (by omega) (.real id) hb hsto_k1
  have hge : opTime tr (.real id_min) ≤ opTime tr (.real id) := not_lt.mp hnot_below
  obtain ⟨_, _, _, ts_min, htime_min, _, _⟩ := stuck_exists_resetHelp hmin.1
  have hne_time : opTime tr (.real id) ≠ opTime tr (.real id_min) :=
    (opTime_ne_iff tr (htime ▸ WithTop.coe_ne_top) (htime_min ▸ WithTop.coe_ne_top)).mp
      (fun h ↦ hne_id (by injection h))
  rw [htime, htime_min] at hge hne_time
  have hts_gt : ts_min < ts := by
    have hle' := WithTop.coe_le_coe.mp hge
    have hne' : ts ≠ ts_min := fun heq ↦ hne_time (congrArg _ heq)
    omega
  rw [storedInAnnounce_iff] at hsto_k
  have hk_time : (tr.states k).announceObj.time = ts_min :=
    WithTop.coe_injective (hsto_k.1.symm.trans htime_min)
  rcases hcas_or with ⟨_, hlt_gcas⟩ | hac
  · omega
  · -- Must be a successful `line:g_a_cas` on `(tr.states k).announceObj`!
    obtain ⟨_, _, _, hth_ac⟩ := hac
    have hph := validPhase_announceCAS ((traceInv_holds tr k).phase_valid id.proc) hth_ac
    obtain ⟨_, k_ra, k_rh, hkra_lt, _, _, _, hva, _, hne_null⟩ := hph
    -- From `ValidAnnounce tr k_ra ((tr.states k).announceObj)`, extract `k_rst < k_ra` for `id_min`
    rcases hva with hnoop | ⟨id_a, _, ht_a, _, _, _, ⟨k_rst, hkrst, hrst⟩⟩
    · rw [hnoop] at hk_time
      have hpos := opTime_pos_of_real htime_min
      dsimp only at hk_time; omega
    · have hid_a_eq : id_a = id_min := by
        have := opTime_injective ht_a (hk_time.symm ▸ htime_min)
        injection this
      rcases hid_a_eq with rfl
      rw [hsto_k.2, hk_time] at hne_null
      simp only [opRespPtr_real, Config.readRespPtr_proc] at hne_null
      -- Case split on `((tr.states k_rh).respObj id_a.proc).time = ts_min`
      by_cases ht_rh : ((tr.states k_rh).respObj id_a.proc).time = ts_min
      · have hr_ne : ((tr.states k_rh).respObj id_a.proc).resp ≠ .null :=
          fun hrn ↦ hne_null (RespEntry.ext ht_rh hrn)
        have hdone : DoneAt tr (.real id_a) k_rh := (doneAt_iff tr (.real id_a) k_rh).mpr
          ⟨k_rh, le_rfl, ts_min, ((tr.states k_rh).respObj id_a.proc).resp, htime_min,
            by simp only [opRespPtr_real, Config.readRespPtr_proc]; exact RespEntry.ext ht_rh rfl,
            hr_ne⟩
        exact stuck_implies_not_done tr hmin.1 k_rh hdone
      · -- At `k_rst + 1 < k_rh`, `R_{p(id_a)}.time = ts_min`; by Lemma 14 `id_a` is done!
        obtain ⟨⟨⟨_, hs_r⟩, hc_r⟩, _, ts_r, hth_r⟩ := hrst
        have hph_r := validPhase_resetHelp ((traceInv_holds tr k_rst).phase_valid id_a.proc) hth_r
        have ht_r : opTime tr (.real id_a) = (ts_r : WithTop ℕ) := by
          simpa only [hc_r] using hph_r.2.1
        have hts_r_eq : ts_r = ts_min := WithTop.coe_injective (ht_r.symm.trans htime_min)
        have ht_rst1 : ((tr.states (k_rst + 1)).readRespPtr (opRespPtr (.real id_a))).time =
            ts_min := by
          simp only [opRespPtr_real, Config.readRespPtr_proc]
          rw [trace_exec_eq hs_r, stepFn_resetHelp hApply hth_r]
          simp only [Function.update_self, hts_r_eq]
        obtain ⟨t_star, _, hdone⟩ := respObj_time_change_implies_done tr (t' := k_rh) htime_min
          ht_rst1 (by simp only [opRespPtr_real, Config.readRespPtr_proc]) ht_rh
          (by omega : k_rst + 1 < k_rh)
        exact stuck_implies_not_done tr hmin.1 t_star hdone

/-! ### Theorem `theorem:wait_free` -/

/-- **Theorem (`theorem:wait_free`, trace form)**: In any execution trace `tr` of Algorithm 1
over an arbitrary (possibly infinite) process type `P`, no operation execution takes infinitely
many steps without completing (`StuckOps tr = ∅`). -/
theorem trace_wait_free (tr : Trace (P := P) T hApply) : StuckOps tr = ∅ := by
  by_contra hne
  have hnonempty : (StuckOps tr).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  -- Every `id ∈ StuckOps tr` has a finite timestamp in `ℕ`; pick the minimum via `Nat.find`
  have hex_ts : ∃ ts : ℕ, ∃ id ∈ StuckOps tr, opTime tr (.real id) = (ts : WithTop ℕ) := by
    obtain ⟨id₀, hid₀⟩ := hnonempty
    obtain ⟨_, _, _, ts₀, htime₀, _, _⟩ := stuck_exists_resetHelp hid₀
    exact ⟨ts₀, id₀, hid₀, htime₀⟩
  classical
  let ts_min := Nat.find hex_ts
  obtain ⟨id_min, hid_min, htime_min⟩ := Nat.find_spec hex_ts
  have hmin : IsMinStuckOp tr id_min := by
    refine ⟨hid_min, fun id hid ↦ ?_⟩
    obtain ⟨_, _, _, ts, htime, _, _⟩ := stuck_exists_resetHelp hid
    rw [htime_min, htime]
    refine WithTop.coe_le_coe.mpr ?_
    by_contra hlt
    exact Nat.find_min hex_ts (Nat.lt_of_not_ge hlt) ⟨id, hid, htime⟩
  obtain ⟨t, hsto⟩ := o_min_eventually_always_in_announce tr hmin
  obtain ⟨t', hdone⟩ := stuck_implies_done_of_announce_stable tr hmin.1 hsto
  exact stuck_implies_not_done tr hmin.1 t' hdone

end TraceWaitFreedom

/-- **Theorem (`theorem:wait_free`, `ProgressSystem.IsWaitFree` form)**: Algorithm 1
(`universalSystem P T hApply`) is wait-free in the canonical
`Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree` sense for an arbitrary (possibly
infinite) arrival process type `P : Type u`. -/
theorem universalSystem_isWaitFree (P : Type u) {Q Op Resp : Type u} [DecidableEq P]
    [DecidableEq Q] [DecidableEq Op] [DecidableEq Resp]
    (T : ObjectType Q Op Resp) (hApply : ApplySpec T) :
    (universalSystem P T hApply).IsWaitFree := by
  intro exec p t₀ _ hinf
  by_contra hno_done
  push Not at hno_done
  obtain ⟨tr, K, hst_eq, hstep_eq⟩ := Trace.exists_of_infiniteExec exec
  let idx : ℕ := (exec.states t₀).completedCount p
  let id : OpId P := ⟨p, idx⟩
  -- For all `n ≥ t₀`, `completedCount p` remains `idx` because `exec.labels n ≠ .exec p true`
  have hcc_const : ∀ n ≥ t₀, (tr.states (K + n)).completedCount p = idx := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hst_eq t₀]
    | succ m hm ih =>
      rw [show K + (m + 1) = (K + m) + 1 by omega]
      rw [← ih]
      apply completedCount_step_eq_of_ne_opDone
      intro r hd
      have hs := hd.1
      rw [hstep_eq m] at hs
      exact hno_done m hm (Option.some.inj hs)
  -- `id` takes infinitely many execution steps in `tr`
  have hinf_tr : ∀ M, ∃ k ≥ M, IsExecStepOf tr k id := by
    intro M
    obtain ⟨n, hnge, hex_n, hproc_n⟩ := hinf (max t₀ M) (Nat.le_max_left _ _)
    have hlbl_eq : exec.labels n = .exec p false := by
      cases hlbl : exec.labels n with
      | invoke _ => rw [hlbl] at hex_n; cases hex_n
      | exec q done =>
        rw [hlbl] at hproc_n; subst hproc_n
        cases done
        · rfl
        · exact absurd hlbl (hno_done n (le_trans (Nat.le_max_left _ _) hnge))
    refine ⟨K + n, by omega, ⟨false, ?_⟩, hcc_const n (le_trans (Nat.le_max_left _ _) hnge)⟩
    rw [hstep_eq n, hlbl_eq]
  -- `id` never completes in `tr`
  have hnc_tr : ∀ t, ¬ CompleteAt tr (.real id) t := by
    intro t hc
    rw [completeAt_real_iff] at hc
    obtain ⟨k_d, _, r, hdone⟩ := hc
    by_cases hlt : k_d < K + t₀
    · have hgt := completedCount_gt_of_opDone hdone hlt
      rw [hst_eq t₀] at hgt
      exact lt_irrefl idx hgt
    · have hge : K + t₀ ≤ k_d := Nat.le_of_not_lt hlt
      let n := k_d - K
      have hkn : K + n = k_d := by omega
      have hs := hdone.1
      rw [← hkn, hstep_eq n] at hs
      exact hno_done n (by omega) (Option.some.inj hs)
  have hmem : id ∈ StuckOps tr := ⟨hinf_tr, hnc_tr⟩
  rw [trace_wait_free tr] at hmem
  exact hmem

end Papers.arxiv_2410_19102
