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

public import Papers.arxiv_2410_19102.Invariants

/-!
# Section 4: Observations and Basic Facts

Formalizes the Section 4 observations and lemmas of *Generalized Compare and Swap*
(`arXiv:2410.19102`) on top of the inductive trace invariants in `Invariants.lean`.

## Main results

* `Papers.arxiv_2410_19102.doneAt_mono` (Observation `observation:if_once_done_then_always_done`)
* `Papers.arxiv_2410_19102.announce_well_formed` (Observation `observation:g_a_is_well_formed`)
* `Papers.arxiv_2410_19102.state_well_formed` (Observation `observation:g_r_is_well_formed`)
* `Papers.arxiv_2410_19102.copyResp_well_formed`
  (Observation `observation:help_pointer_cas_is_well_formed`)
* `Papers.arxiv_2410_19102.respObj_time_reset_unique`,
  `Papers.arxiv_2410_19102.respObj_time_mono`
  (Observation `observation:only_owner_changes_times_of_help_struct`, parts 2–3)
* `Papers.arxiv_2410_19102.respObj_fixed_of_non_null`
  (Lemma `lemma:once_response_is_not_null_only_owner_sets_to_null`)
* `Papers.arxiv_2410_19102.completeAt_implies_doneAt_lt`
  (Lemma `lemma:complete_implies_done`)
* `Papers.arxiv_2410_19102.respObj_time_change_implies_done`
  (Lemma `lemma:help_struct_change_implies_done`)
* `Papers.arxiv_2410_19102.copyResp_implies_done`
  (Lemma `lemma:copy_help_struct_implies_done`)
* `Papers.arxiv_2410_19102.state_change_implies_done`
  (Lemma `lemma:non_null_help_struct_response`)
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

universe u

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

/-! ### Section 4 Observations -/

/-- **Observation (`observation:if_once_done_then_always_done`)**: If operation `o` is done at
time `t`, then for all `t' ≥ t`, `o` is done at `t'`. -/
theorem doneAt_mono {tr : Trace (P := P) T hApply} {o : OpExec P} {t t' : ℕ}
    (hd : DoneAt tr o t) (hle : t ≤ t') : DoneAt tr o t' := by
  rw [doneAt_iff] at hd ⊢
  obtain ⟨t₀, ht₀, ts, r, htime, hread, hrne⟩ := hd
  exact ⟨t₀, Nat.le_trans ht₀ hle, ts, r, htime, hread, hrne⟩

/-- **Observation (`observation:g_a_is_well_formed`)**: At every time `t`, there exists an
operation execution `o` stored in `A` (`A = (t(o), o, h(o))`). -/
theorem announce_well_formed (tr : Trace (P := P) T hApply) (t : ℕ) :
    ∃ o : OpExec P, StoredInAnnounce tr o t := by
  rcases (traceInv_holds tr t).announce_valid with hnoop | ⟨id, _, ht, _, hptr, _, _⟩
  · exact ⟨.noop, (storedInAnnounce_iff tr .noop t).mpr (by simp [hnoop])⟩
  · exact ⟨.real id, (storedInAnnounce_iff tr (.real id) t).mpr ⟨ht, hptr⟩⟩

/-- **Observation (`observation:g_r_is_well_formed`)**: At every time `t`, there exists an
operation execution `o` stored in `S` with a non-`NULL` response (`S = (t(o), -, r, h(o))`,
`r ≠ NULL`). -/
theorem state_well_formed (tr : Trace (P := P) T hApply) (t : ℕ) :
    ∃ o : OpExec P, StoredInState tr o t := by
  rcases (traceInv_holds tr t).state_valid with hnoop | ⟨id, _, r, _, _, _, _, _, _, ht, hr,
    hptr, _, _⟩
  · exact ⟨.noop, (storedInState_iff tr .noop t).mpr ⟨by simp [hnoop], by simp [hnoop],
      by rw [hnoop]; exact fun h ↦ nomatch h⟩⟩
  · exact ⟨.real id, (storedInState_iff tr (.real id) t).mpr
      ⟨ht, hptr, by rw [hr]; exact fun h ↦ nomatch h⟩⟩

/-- **Observation (`observation:help_pointer_cas_is_well_formed`)**: Every execution of
`line:help_pointer_cas` at step `k` is of the form
`GCAS(=, h(o), (t(o), NULL), (t(o), r))` for some operation `o` and response `r ≠ NULL`. -/
theorem copyResp_well_formed (tr : Trace (P := P) T hApply) {k : ℕ} {p : P}
    {st : StateEntry Q Resp P} (hcp : IsCopyRespStep tr k p st) :
    ∃ o : OpExec P, CopyRespFor tr k o := by
  obtain ⟨_, _, _, hth⟩ := hcp.2 |> fun h ↦ (⟨hcp.1, h⟩ : IsCopyRespStep tr k p st)
  have hph := validPhase_copyResp ((traceInv_holds tr k).phase_valid p) hth
  obtain ⟨_, _, _, _, _, hvs⟩ := hph
  rcases hvs with hnoop | ⟨id, _, r, _, _, _, _, _, _, ht, hr, hptr, _, _⟩
  · exact ⟨.noop, (copyRespFor_iff tr k .noop).mpr
      ⟨p, st, hcp, by simp [hnoop], by simp [hnoop], by rw [hnoop]; exact fun h ↦ nomatch h⟩⟩
  · exact ⟨.real id, (copyRespFor_iff tr k (.real id)).mpr
      ⟨p, st, hcp, ht, hptr, by rw [hr]; exact fun h ↦ nomatch h⟩⟩

/-- Every execution of `line:reset_help_struct` strictly increases `R_p.time`. -/
theorem respObj_time_strict_of_resetHelp (tr : Trace (P := P) T hApply) {k : ℕ} {id : OpId P}
    (hrst : IsResetHelpStep tr k id) :
    ((tr.states k).respObj id.proc).time < ((tr.states (k + 1)).respObj id.proc).time := by
  obtain ⟨⟨⟨_, hs⟩, _⟩, _, ts, hth⟩ := hrst
  have hph := validPhase_resetHelp ((traceInv_holds tr k).phase_valid id.proc) hth
  have hnext : ((tr.states (k + 1)).respObj id.proc).time = ts := by
    rw [trace_exec_eq hs, stepFn_resetHelp hApply hth]
    simp only [Function.update_self]
  rw [hnext]
  exact hph.2.2.2

/-- **Observation (`observation:only_owner_changes_times_of_help_struct`, part 3)**:
`R_p.time` is monotonically non-decreasing in time. -/
theorem respObj_time_mono (tr : Trace (P := P) T hApply) (p : P) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) :
    ((tr.states t₁).respObj p).time ≤ ((tr.states t₂).respObj p).time := by
  induction t₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    by_cases h : IsResetHelpStep tr m ⟨p, (tr.states m).completedCount p⟩
    · exact Nat.le_trans ih (Nat.le_of_lt (respObj_time_strict_of_resetHelp tr h))
    · rw [respObj_time_eq_of_ne_resetHelp tr m p h]
      exact ih

/-- **Observation (`observation:only_owner_changes_times_of_help_struct`, part 2)**:
Every execution of `line:reset_help_struct` by `p` sets `R_p.time` to a unique value. -/
theorem respObj_time_reset_unique (tr : Trace (P := P) T hApply) {k₁ k₂ : ℕ}
    {id₁ id₂ : OpId P} (hp : id₁.proc = id₂.proc)
    (h1 : IsResetHelpStep tr k₁ id₁) (h2 : IsResetHelpStep tr k₂ id₂) (hne : k₁ ≠ k₂) :
    ((tr.states (k₁ + 1)).respObj id₁.proc).time ≠
      ((tr.states (k₂ + 1)).respObj id₂.proc).time := by
  have hlt1 := respObj_time_strict_of_resetHelp tr h1
  have hlt2 := respObj_time_strict_of_resetHelp tr h2
  rw [← hp] at hlt2 ⊢
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle := respObj_time_mono tr id₁.proc (by omega : k₁ + 1 ≤ k₂)
    omega
  · have hle := respObj_time_mono tr id₁.proc (by omega : k₂ + 1 ≤ k₁)
    omega

/-! ### Section 4 Lemmas -/

/-- **Lemma (`lemma:once_response_is_not_null_only_owner_sets_to_null`)**:
Suppose `R_p = (ts, r)` at time `t` with `r ≠ NULL`. For all times `t' ≥ t`, if `R_p.time = ts`
at `t'`, then `R_p.resp = r` at `t'`. -/
theorem respObj_fixed_of_non_null (tr : Trace (P := P) T hApply) {p : P} {ts : ℕ}
    {r : RespVal Resp} {t t' : ℕ}
    (hcur : (tr.states t).respObj p = ⟨ts, r⟩) (hr : r ≠ .null)
    (hle : t ≤ t') (htime : ((tr.states t').respObj p).time = ts) :
    ((tr.states t').respObj p).resp = r := by
  have htime_all : ∀ u, t ≤ u → u ≤ t' → ((tr.states u).respObj p).time = ts := by
    intro u htu hut'
    have h1 := respObj_time_mono tr p htu
    have h2 := respObj_time_mono tr p hut'
    rw [hcur] at h1; rw [htime] at h2; dsimp only at h1; omega
  have hresp_all : ∀ u, t ≤ u → u ≤ t' → (tr.states u).respObj p = ⟨ts, r⟩ := by
    intro u htu hut'
    induction u, htu using Nat.le_induction with
    | base => exact hcur
    | succ m hm ih =>
      have hpm := ih (Nat.le_of_lt hut')
      have hno_rst : ¬ IsResetHelpStep tr m ⟨p, (tr.states m).completedCount p⟩ := by
        intro hrst
        have hlt : ((tr.states m).respObj p).time < ((tr.states (m + 1)).respObj p).time :=
          respObj_time_strict_of_resetHelp tr hrst
        have ht1 := htime_all m hm (Nat.le_of_lt hut')
        have ht2 := htime_all (m + 1) (Nat.le_succ_of_le hm) hut'
        omega
      have hv := tr.valid m
      cases hs : tr.steps m with
      | none => rw [hs] at hv; rw [hv, hpm]
      | some lbl =>
        rw [hs] at hv
        cases lbl with
        | invoke q => obtain ⟨_, _, hst⟩ := hv; rw [hst, hpm]
        | exec q done =>
          rw [trace_exec_eq hs]
          cases hth : (tr.states m).threads q with
          | resetHelp op ts' =>
            by_cases hpq : p = q
            · subst hpq; exact absurd ⟨⟨⟨done, hs⟩, rfl⟩, op, ts', hth⟩ hno_rst
            · rw [stepFn_resetHelp hApply hth]
              simp only [Function.update_of_ne hpq, hpm]
          | copyResp op ts' st =>
            rw [stepFn_copyResp hApply hth]
            cases hptr : st.roptr with
            | noop => exact hpm
            | proc target =>
              by_cases hpt : p = target
              · subst hpt
                dsimp only
                simp only [Function.update_self, hpm]
                have hne : (⟨ts, r⟩ : RespEntry Resp) ≠ ⟨st.time, .null⟩ := by
                  intro heq; injection heq with _ hrr; exact hr hrr
                simp only [hne, ↓reduceIte]
              · dsimp only
                simp only [Function.update_of_ne hpt, hpm]
          | _ =>
            rw [stepFn_respObj_of_ne_reset_copy hApply (tr.states m) q
              (fun _ _ h ↦ by rw [hth] at h; nomatch h)
              (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)]
            exact hpm
  rw [hresp_all t' hle le_rfl]

/-- **Lemma (`lemma:complete_implies_done`)**: If operation `o` is complete at time `t`, then `o`
is done at some time `t' < t`. -/
theorem completeAt_implies_doneAt_lt (tr : Trace (P := P) T hApply) {o : OpExec P} {t : ℕ}
    (hc : CompleteAt tr o t) : ∃ t' < t, DoneAt tr o t' := by
  cases o with
  | noop => exact absurd hc (not_completeAt_noop tr t)
  | real id =>
    rw [completeAt_real_iff] at hc
    obtain ⟨k, hkt, r, hdone⟩ := hc
    obtain ⟨_, hcc, _, ts, hth⟩ := hdone
    have hph := validPhase_returnResp ((traceInv_holds tr k).phase_valid id.proc) hth
    obtain ⟨hl, k_lc, hklc, _, hro⟩ := hph
    have ht_eq : opTime tr (.real id) = (ts : WithTop ℕ) := by
      simpa only [hcc] using hl.2.1
    refine ⟨k_lc, Nat.lt_trans hklc hkt, (doneAt_iff tr (.real id) k_lc).mpr ?_⟩
    exact ⟨k_lc, le_rfl, ts, .val r, ht_eq,
      by simpa only [opRespPtr_real, Config.readRespPtr_proc] using hro, fun h ↦ nomatch h⟩

/-- **Lemma (`lemma:help_struct_change_implies_done`)**: For all operations `o`, if
`h(o) = (t(o), -)` at time `t` and `h(o) = (ts', -)` with `ts' ≠ t(o)` at time `t' > t`, then
there exists `t* < t'` such that `o` is done at `t*`. -/
theorem respObj_time_change_implies_done (tr : Trace (P := P) T hApply) {o : OpExec P}
    {t t' ts ts' : ℕ} (htime : opTime tr o = (ts : WithTop ℕ))
    (h1 : ((tr.states t).readRespPtr (opRespPtr o)).time = ts)
    (h2 : ((tr.states t').readRespPtr (opRespPtr o)).time = ts')
    (hne : ts' ≠ ts) (hlt : t < t') :
    ∃ t_star < t', DoneAt tr o t_star := by
  cases o with
  | noop =>
    rw [opTime_noop] at htime
    have hts0 : ts = 0 := (WithTop.coe_injective htime).symm
    simp only [opRespPtr_noop, Config.readRespPtr_noop] at h2
    omega
  | real id =>
    simp only [opRespPtr_real, Config.readRespPtr_proc] at h1 h2
    have hmono := respObj_time_mono tr id.proc (Nat.le_of_lt hlt)
    have hlt_ts : ts < ts' := by omega
    have hpos_ts' : 0 < ts' := by omega
    have hvr := (traceInv_holds tr t').respObj_valid id.proc
    obtain ⟨id', hproc', htime', ⟨k_rst', hkrst', hrst'⟩, _⟩ := hvr.2.2.2.1 (h2 ▸ hpos_ts')
    have hne_id : id' ≠ id := by
      intro heq; subst heq; rw [htime] at htime'
      have := WithTop.coe_injective htime'; omega
    have hpos_ts : 0 < ts := opTime_pos_of_real htime
    have hvr1 := (traceInv_holds tr t).respObj_valid id.proc
    obtain ⟨id₁, _, htime₁, ⟨k_rst₁, hkrst₁, hrst₁⟩, _⟩ := hvr1.2.2.2.1 (h1 ▸ hpos_ts)
    have hid₁_eq : id₁ = id := by
      have heq := opTime_injective htime₁ (h1 ▸ htime)
      injection heq
    rcases hid₁_eq with rfl
    have hkr_lt : k_rst₁ < k_rst' := by
      by_contra hge
      have hle_k : k_rst' ≤ k_rst₁ := Nat.le_of_not_lt hge
      rcases Nat.eq_or_lt_of_le hle_k with rfl | hlt_k
      · obtain ⟨⟨_, hc1⟩, _, _, _⟩ := hrst₁
        obtain ⟨⟨_, hc2⟩, _, _, _⟩ := hrst'
        exact hne_id (OpId.ext hproc' (by rw [← hc2, ← hc1, hproc']))
      · have hm := respObj_time_mono tr id₁.proc (Nat.le_of_lt hkrst₁)
        obtain ⟨⟨⟨_, hs'⟩, hc'⟩, _, ts_k, hth'⟩ := hrst'
        have hph' := validPhase_resetHelp ((traceInv_holds tr k_rst').phase_valid id'.proc) hth'
        have ht_k : opTime tr (.real id') = (ts_k : WithTop ℕ) := by
          simpa only [hc'] using hph'.2.1
        have hts_k_eq : ts_k = ts' := WithTop.coe_injective (ht_k.symm.trans (h2 ▸ htime'))
        have hnxt : ((tr.states (k_rst' + 1)).respObj id₁.proc).time = ts' := by
          rw [← hproc', trace_exec_eq hs', stepFn_resetHelp hApply hth']
          simp only [Function.update_self, hts_k_eq]
        have hm2 := respObj_time_mono tr id₁.proc (by omega : k_rst' + 1 ≤ k_rst₁)
        have hm3 := Nat.le_trans hm2 hm
        rw [hnxt, h1] at hm3
        omega
    have hidx_lt : id₁.idx < (tr.states k_rst').completedCount id₁.proc := by
      have hm := completedCount_mono tr (Nat.le_of_lt hkr_lt) id₁.proc
      rw [hrst₁.1.2, ← hproc', hrst'.1.2] at hm
      have hne_idx : id₁.idx ≠ id'.idx := fun heq ↦ hne_id (OpId.ext hproc' heq.symm)
      rw [← hproc', hrst'.1.2]
      omega
    have hex_done : ∃ k_d < k_rst', ∃ r, IsOpDoneStep tr k_d id₁ r := by
      have hgo : ∀ m, (tr.states m).completedCount id₁.proc > id₁.idx →
          ∃ k_d < m, ∃ r, IsOpDoneStep tr k_d id₁ r := by
        intro m
        induction m with
        | zero => rw [tr.states_zero, initConfig_completedCount]; omega
        | succ j ih =>
          intro hgt
          rcases completedCount_step_cases tr j id₁.proc with heq | ⟨r, hdone, hsucc⟩
          · rw [heq] at hgt
            obtain ⟨kd, hkd, r, hd⟩ := ih hgt
            exact ⟨kd, Nat.lt_succ_of_lt hkd, r, hd⟩
          · by_cases hcur : (tr.states j).completedCount id₁.proc = id₁.idx
            · exact ⟨j, Nat.lt_succ_self j, r, by simpa only [hcur] using hdone⟩
            · obtain ⟨kd, hkd, r', hd'⟩ := ih (by omega)
              exact ⟨kd, Nat.lt_succ_of_lt hkd, r', hd'⟩
      exact hgo k_rst' hidx_lt
    obtain ⟨k_d, hkd, r, hdone⟩ := hex_done
    have hcomp : CompleteAt tr (.real id₁) k_rst' :=
      (completeAt_real_iff tr id₁ k_rst').mpr ⟨k_d, hkd, r, hdone⟩
    obtain ⟨t_star, ht_lt, hdone_star⟩ := completeAt_implies_doneAt_lt tr hcomp
    exact ⟨t_star, Nat.lt_trans ht_lt hkrst', hdone_star⟩

/-- **Lemma (`lemma:copy_help_struct_implies_done`)**: If a process executes `line:help_pointer_cas`
for operation `o` at step `k`, then `o` is done at time `k + 1` (immediately after step `k`). -/
theorem copyResp_implies_done (tr : Trace (P := P) T hApply) {k : ℕ} {o : OpExec P}
    (hcp : CopyRespFor tr k o) : DoneAt tr o (k + 1) := by
  cases o with
  | noop => exact doneAt_noop tr (k + 1)
  | real id =>
    rw [copyRespFor_iff] at hcp
    obtain ⟨p, st, hcp_step, htime, hptr, hne⟩ := hcp
    obtain ⟨⟨_, hs⟩, _, _, hth⟩ := hcp_step
    simp only [opRespPtr_real] at hptr
    by_cases hcond : (tr.states k).respObj id.proc = ⟨st.time, .null⟩
    · have hnext : (tr.states (k + 1)).respObj id.proc = ⟨st.time, st.resp⟩ := by
        rw [trace_exec_eq hs, stepFn_copyResp hApply hth, hptr]
        simp only [hcond, ↓reduceIte, Function.update_self]
      exact (doneAt_iff tr (.real id) (k + 1)).mpr ⟨k + 1, le_rfl, st.time, st.resp, htime,
        by simpa only [opRespPtr_real, Config.readRespPtr_proc] using hnext, hne⟩
    · by_cases hteq : ((tr.states k).respObj id.proc).time = st.time
      · have hrne : ((tr.states k).respObj id.proc).resp ≠ .null :=
          fun hrn ↦ hcond (RespEntry.ext hteq hrn)
        have hro_eq : (tr.states k).respObj id.proc =
            ⟨st.time, ((tr.states k).respObj id.proc).resp⟩ := RespEntry.ext hteq rfl
        exact (doneAt_iff tr (.real id) (k + 1)).mpr
          ⟨k, Nat.le_succ k, st.time, ((tr.states k).respObj id.proc).resp, htime,
            by simpa only [opRespPtr_real, Config.readRespPtr_proc] using hro_eq, hrne⟩
      · have hph := validPhase_copyResp ((traceInv_holds tr k).phase_valid p) hth
        obtain ⟨_, k_rs, hkrs, _, _, hvs⟩ := hph
        rcases hvs with hnoop | ⟨_, _, _, p', _, ann, k_sc, hksc, hsc, _, _, hsptr, hann, _⟩
        · rw [hnoop] at hptr; nomatch hptr
        · obtain ⟨⟨_, _, _, hth'⟩, _⟩ := hsc
          have hph' := validPhase_stateCAS ((traceInv_holds tr k_sc).phase_valid p') hth'
          obtain ⟨_, ⟨_, _, _, k_rh, _, _, _, hkrh, _, _, _, _, _, _, _, _, hnull⟩, _⟩ := hph'
          have hk_lt : k_rh < k := Nat.lt_trans hkrh (Nat.lt_trans hksc hkrs)
          have hread_rh : ((tr.states k_rh).readRespPtr (opRespPtr (.real id))).time = st.time := by
            have hptr_eq : ann.roptr = .proc id.proc := by rw [hann, ← hsptr, hptr]
            have ht_eq : ann.time = st.time := by rw [hann]
            rw [opRespPtr_real, ← hptr_eq, hnull, ht_eq]
          obtain ⟨t_star, ht_lt, hdone_star⟩ := respObj_time_change_implies_done tr htime hread_rh
            (by simp only [opRespPtr_real, Config.readRespPtr_proc]) hteq hk_lt
          exact doneAt_mono hdone_star (Nat.le_of_lt (Nat.lt_succ_of_lt ht_lt))

/-- If no successful `line:g_r_cas` occurs in `[t₁, t₂)`, then `S` is unchanged between `t₁` and
`t₂`. -/
theorem stateObj_eq_of_no_stateCASSucc (tr : Trace (P := P) T hApply) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂)
    (hno : ∀ k, t₁ ≤ k → k < t₂ →
      ∀ p st ann ns nr, ¬ IsStateCASSuccStep tr k p st ann ns nr) :
    (tr.states t₂).stateObj = (tr.states t₁).stateObj := by
  induction t₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hprev := ih (fun k h1 h2 ↦ hno k h1 (Nat.lt_succ_of_lt h2))
    rw [← hprev]
    have hv := tr.valid m
    cases hs : tr.steps m with
    | none => rw [hs] at hv; rw [hv]
    | some lbl =>
      rw [hs] at hv
      cases lbl with
      | invoke q => obtain ⟨_, _, hst⟩ := hv; rw [hst]
      | exec q done =>
        rw [trace_exec_eq hs]
        cases hth : (tr.states m).threads q with
        | stateCAS op ts st ann ns nr =>
          rw [stepFn_stateCAS hApply hth]
          by_cases hcond : (tr.states m).stateObj = st
          · exact absurd ⟨⟨⟨done, hs⟩, op, ts, hth⟩, hcond⟩
              (hno m hm (Nat.lt_succ_self m) q st ann ns nr)
          · simp only [hcond, ↓reduceIte]
        | _ =>
          exact stepFn_stateObj_of_ne_stateCAS hApply (tr.states m) q
            (fun _ _ _ _ _ _ h ↦ by rw [hth] at h; nomatch h)

/-- **Lemma (`lemma:non_null_help_struct_response`)**: Suppose `S` stores operations `o` and `o'`
at times `t` and `t' > t`, respectively. If `o ≠ o'`, then `o` is done at `t'`. -/
theorem state_change_implies_done (tr : Trace (P := P) T hApply) {o o' : OpExec P} {t t' : ℕ}
    (h1 : StoredInState tr o t) (h2 : StoredInState tr o' t') (hlt : t < t') (hne : o ≠ o') :
    DoneAt tr o t' := by
  rw [storedInState_iff] at h1 h2
  have hex : ∃ k, t ≤ k ∧ k < t' ∧
      ∃ p st ann ns nr, IsStateCASSuccStep tr k p st ann ns nr := by
    by_contra hno
    push Not at hno
    have hsame := stateObj_eq_of_no_stateCASSucc tr (Nat.le_of_lt hlt) hno
    have ht_eq : opTime tr o' = ((tr.states t).stateObj.time : WithTop ℕ) := by
      rw [h2.1, hsame]
    exact hne (opTime_injective h1.1 ht_eq)
  classical
  let k₁ := Nat.find hex
  obtain ⟨htk₁, hk₁t', p, st, ann, ns, nr, hsc⟩ := Nat.find_spec hex
  have hS_eq : (tr.states k₁).stateObj = (tr.states t).stateObj := by
    apply stateObj_eq_of_no_stateCASSucc tr htk₁
    intro j htj hjk₁ p' st' ann' ns' nr' hsc'
    exact Nat.find_min hex hjk₁ ⟨htj, Nat.lt_trans hjk₁ hk₁t', p', st', ann', ns', nr', hsc'⟩
  have hst_eq : st = (tr.states t).stateObj := hsc.2.symm.trans hS_eq
  obtain ⟨⟨_, _, _, hth⟩, _⟩ := hsc.1.2 |> fun h ↦ (⟨⟨hsc.1.1, h⟩, hsc.2⟩ :
    IsStateCASSuccStep tr k₁ p st ann ns nr)
  have hph := validPhase_stateCAS ((traceInv_holds tr k₁).phase_valid p) hth
  obtain ⟨_, ⟨_, k_cp, _, _, _, hk2, hk3, hk4, _, _, _, hcp, _, _, _, _, _⟩, _⟩ := hph
  have hcp_for : CopyRespFor tr k_cp o := (copyRespFor_iff tr k_cp o).mpr
    ⟨p, st, hcp, hst_eq ▸ h1.1, hst_eq ▸ h1.2.1, hst_eq ▸ h1.2.2⟩
  exact doneAt_mono (copyResp_implies_done tr hcp_for) (by omega)

end Papers.arxiv_2410_19102
