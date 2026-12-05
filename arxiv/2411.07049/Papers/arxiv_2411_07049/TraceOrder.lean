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

public import Papers.arxiv_2411_07049.Commutation

/-!
# Structured Traces and Lamport Clock Monotonicity for Eiger-PORT+

Defines structured finite execution traces `EPPTrace` of the Eiger-PORT+ protocol `EPP` and proves
Lamport-clock monotonicity along conflicting steps, used in the reduction proof of Lemma 1
(`lem:epp-reduction`, Section 4.4) of Ghasemirad et al., "Pushing the Limit: Verified
Performance-Optimal Causally-Consistent Database Transactions" (`arXiv:2411.07049`).

## Main definitions

* `EPPTrace`: Finite execution trace of length `n` starting from `eppInitConfig initVal`.
* `EPPTrace.time`: Lamport timestamp of step `i` in a trace.

## Main results

* `exists_eppTrace_of_reach`: Every state in `(epp initVal).reach` is the final state of a finite
  `EPPTrace`.
* `reach_eppOrdered_of_trace`: Any `EPPTrace` whose steps satisfy `eppOrderedTr` reaches its final
  state in `eppOrdered`.
* `eppTrace_conflict_time_le`: Along any valid `EPPTrace`, conflicting steps `i < m` satisfy
  `T.time i ≤ T.time m`, and strictly `T.time i < T.time m` whenever step `i` is a `clWriteCommit`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

section TraceDefinition

variable {Key : Type uK} {Val : Type uV}

/-- A finite execution trace of `EPP` of length `n` starting from `eppInitConfig initVal`. -/
structure EPPTrace (ClientID : Type uC) [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    (initVal : Key → Val) (n : ℕ) where
  /-- Configurations visited along the trace. -/
  state : Fin (n + 1) → GlobalConf Key Val ClientID
  /-- Events executed at each step. -/
  event : Fin n → EPPEvent Key Val ClientID
  /-- The trace starts at the initial Eiger-PORT+ configuration. -/
  init_eq : state 0 = eppInitConfig initVal
  /-- Each step is a valid `EPP` transition. -/
  step : ∀ i : Fin n, eppTr (state i.castSucc) (event i) (state i.succ)

end TraceDefinition

section TraceInfrastructure

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

/-- Lamport timestamp of step `i` in trace `T`. -/
def EPPTrace.time {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (i : Fin n) : ℕ :=
  stepLamportTime (T.state i.castSucc) (T.event i) (T.state i.succ)

/-- Evaluation lemma for `EPPTrace.time`. -/
theorem EPPTrace.time_eq {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (i : Fin n) :
    T.time i = stepLamportTime (T.state i.castSucc) (T.event i) (T.state i.succ) := by
  rfl

/-- Every state along an `EPPTrace` satisfies the inductive invariant `EPPInv`. -/
theorem EPPTrace.inv {initVal : Key → Val} {n : ℕ} (T : EPPTrace ClientID initVal n)
    (i : Fin (n + 1)) : EPPInv initVal (T.state i) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq]
    exact eppInv_init initVal
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n))
    have hstep := T.step ⟨m, hm_lt⟩
    exact eppInv_step initVal _ _ _ ((epp_tr initVal _ _ _).mpr hstep) hprev

private def EPPTrace.nil (initVal : Key → Val) : EPPTrace ClientID initVal 0 where
  state := fun _ => eppInitConfig initVal
  event := fun i => Fin.elim0 i
  init_eq := rfl
  step := fun i => Fin.elim0 i

private def EPPTrace.snoc {initVal : Key → Val} {n : ℕ} (T : EPPTrace ClientID initVal n)
    {e : EPPEvent Key Val ClientID} {s' : GlobalConf Key Val ClientID}
    (htr : eppTr (T.state (Fin.last n)) e s') : EPPTrace ClientID initVal (n + 1) where
  state := Fin.snoc T.state s'
  event := Fin.snoc T.event e
  init_eq := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, T.init_eq]
  step := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.snoc_last, Fin.snoc_castSucc] using htr
    · have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact T.step j

private theorem exists_eppTrace_of_mTr_from {initVal : Key → Val}
    {s₁ s₂ : GlobalConf Key Val ClientID} {μs : List (EPPEvent Key Val ClientID)}
    (hmtr : (epp initVal).lts.MTr s₁ μs s₂) :
    ∀ n, ∀ T : EPPTrace ClientID initVal n, T.state (Fin.last n) = s₁ →
      ∃ m, ∃ T' : EPPTrace ClientID initVal m, T'.state (Fin.last m) = s₂ := by
  induction hmtr with
  | refl =>
    intro n T hlast
    exact ⟨n, T, hlast⟩
  | stepL hstep _ ih =>
    intro n T hlast
    have htr_epp := hlast ▸ (epp_tr initVal _ _ _).mp hstep
    exact ih (n + 1) (T.snoc htr_epp) (by simp [EPPTrace.snoc])

/-- Every reachable state of `epp` is the final state of a finite `EPPTrace`. -/
theorem exists_eppTrace_of_reach {initVal : Key → Val} {s : GlobalConf Key Val ClientID}
    (h : s ∈ (epp initVal).reach) :
    ∃ n, ∃ T : EPPTrace ClientID initVal n, T.state (Fin.last n) = s := by
  obtain ⟨s₀, hs₀, μs, hmtr⟩ := (TransitionSystem.mem_reach_iff).mp h
  simp only [epp_init, Set.mem_singleton_iff] at hs₀
  subst hs₀
  exact exists_eppTrace_of_mTr_from hmtr 0 (EPPTrace.nil initVal) rfl

/-- Any `EPPTrace` whose steps satisfy `eppOrderedTr` reaches its final state in `eppOrdered`. -/
theorem reach_eppOrdered_of_trace {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n)
    (hord : ∀ i : Fin n, eppOrderedTr (T.state i.castSucc) (T.event i) (T.state i.succ)) :
    T.state (Fin.last n) ∈ (eppOrdered initVal).reach := by
  have hreach : ∀ k (hk : k ≤ n),
      T.state ⟨k, Nat.lt_succ_of_le hk⟩ ∈ (eppOrdered initVal).reach := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : T.state ⟨0, Nat.zero_lt_succ n⟩ = eppInitConfig initVal := T.init_eq
      rw [h0]
      exact TransitionSystem.init_subset_reach (eppOrdered (ClientID := ClientID) initVal)
        ((eppOrdered_init (ClientID := ClientID) initVal).symm ▸ Set.mem_singleton _)
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep := hord ⟨k, hk⟩
      exact TransitionSystem.reach_step hprev ((eppOrdered_tr initVal _ _ _).mpr hstep)
  exact hreach n (le_refl n)

end TraceInfrastructure

section LamportMonotonicity

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

private theorem epp_step_mono {initVal : Key → Val} {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} (hinv : EPPInv initVal s) (htr : eppTr s e s') :
    (∀ cl, (s.cls cl).clClock ≤ (s'.cls cl).clClock) ∧
    (∀ k, (s.svrs k).svrClock ≤ (s'.svrs k).svrClock) ∧
    (∀ cl, (s.cls cl).clSn ≤ (s'.cls cl).clSn) := by
  cases e with
  | skip =>
    have hEq := (eppTr_skip_iff).mp htr; subst hEq
    exact ⟨fun _ => le_refl _, fun _ => le_refl _, fun _ => le_refl _⟩
  | clReadInvoke cl _ _ =>
    obtain ⟨_, _, hcls, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
    refine ⟨fun c => ?_, fun k => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
  | registerRead _ _ k _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
      (eppTr_registerRead_iff).mp htr
    refine ⟨fun c => by rw [hcls], fun k' => ?_, fun c => by rw [hcls]⟩
    rcases Classical.em (k' = k) with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only; omega
    · rw [hsvrs.of_ne k' hk']
  | clRead cl _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
      (eppTr_clRead_iff).mp htr
    refine ⟨fun c => ?_, fun k => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl
      · subst hEq; rw [hcls, Function.update_self]; dsimp only; omega
      · rw [hcls, Function.update_of_ne hEq]
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
  | clReadDone cl _ _ _ =>
    obtain ⟨_, _, _, _, rfl, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
    refine ⟨fun c => ?_, fun k => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
    · by_cases hEq : c = cl
      · subst hEq; rw [hcls, Function.update_self]; dsimp only; omega
      · rw [hcls, Function.update_of_ne hEq]
  | clWriteInvoke cl _ =>
    obtain ⟨_, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
    refine ⟨fun c => ?_, fun k => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
  | prepareWrite _ _ k _ =>
    obtain ⟨_, _, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
    refine ⟨fun c => by rw [hcls], fun k' => ?_, fun c => by rw [hcls]⟩
    rcases Classical.em (k' = k) with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only; omega
    · rw [hsvrs.of_ne k' hk']
  | clWriteCommit cl kvMap cts sn u clk =>
    obtain ⟨hcl_st, _, _, ⟨k, _, hpt⟩, _, rfl, _, rfl, hcls, hsvrs, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
    obtain ⟨pend, v, hprep⟩ := verState_prepTs_eq_some_iff.mp hpt
    obtain ⟨_, _, htw_eq, _, _, _, _, hcases⟩ := hinv.svr_prep_inv k _ pend cts v hprep
    obtain ⟨rfl, rfl⟩ := TxID.tn.inj htw_eq
    have hclk_lt : (s.cls cl).clClock < cts := by
      rcases hcases with ⟨_, _, _, hlt, _⟩ | ⟨_, _, hst, _, _, _, _⟩
      · exact hlt
      · rw [hcl_st] at hst; cases hst
    refine ⟨fun c => ?_, fun k' => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl
      · subst hEq; rw [hcls, Function.update_self]; dsimp only; omega
      · rw [hcls, Function.update_of_ne hEq]
    · by_cases hEq : c = cl <;> simp [hcls, hEq]
  | commitWrite _ _ k =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_commitWrite_iff).mp htr
    refine ⟨fun c => by rw [hcls], fun k' => ?_, fun c => by rw [hcls]⟩
    rcases Classical.em (k' = k) with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only; omega
    · rw [hsvrs.of_ne k' hk']
  | clWriteDone cl _ =>
    obtain ⟨_, _, _, rfl, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
    refine ⟨fun c => ?_, fun k => by rw [hsvrs], fun c => ?_⟩
    · by_cases hEq : c = cl
      · subst hEq; rw [hcls, Function.update_self]; dsimp only; omega
      · rw [hcls, Function.update_of_ne hEq]
    · by_cases hEq : c = cl
      · subst hEq; rw [hcls, Function.update_self]; dsimp only; omega
      · rw [hcls, Function.update_of_ne hEq]

private theorem trace_persist {initVal : Key → Val} {n : ℕ} (T : EPPTrace ClientID initVal n)
    {P : GlobalConf Key Val ClientID → Prop}
    (hstep : ∀ s e s', EPPInv initVal s → eppTr s e s' → P s → P s')
    {i j : Fin (n + 1)} (hij : i.val ≤ j.val) (hi : P (T.state i)) : P (T.state j) := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  dsimp only at hij
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hij
    subst ha0; exact hi
  | succ b ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hi
    · have hb_lt : b < n := Nat.lt_of_succ_lt_succ hb
      exact hstep _ _ _ (T.inv ⟨b, Nat.lt_trans hb_lt (Nat.lt_succ_self n)⟩) (T.step ⟨b, hb_lt⟩)
        (ih (Nat.lt_trans hb_lt (Nat.lt_succ_self n)) (Nat.lt_succ_iff.mp hlt))

private theorem trace_clClock_mono {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (cl : ClientID) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    ((T.state i).cls cl).clClock ≤ ((T.state j).cls cl).clClock :=
  trace_persist T (P := fun s => ((T.state i).cls cl).clClock ≤ (s.cls cl).clClock)
    (fun _ _ _ hinv htr h => le_trans h ((epp_step_mono hinv htr).1 cl)) hij (le_refl _)

private theorem trace_svrClock_mono {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (k : Key) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    ((T.state i).svrs k).svrClock ≤ ((T.state j).svrs k).svrClock :=
  trace_persist T (P := fun s => ((T.state i).svrs k).svrClock ≤ (s.svrs k).svrClock)
    (fun _ _ _ hinv htr h => le_trans h ((epp_step_mono hinv htr).2.1 k)) hij (le_refl _)

private theorem stepLamportTime_client_bounds {initVal : Key → Val}
    {s s' : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID} {cl : ClientID}
    (hinv : EPPInv initVal s) (hc : isClientEvent e) (hcl : eventClient? e = some cl)
    (htr : eppTr s e s') :
    (s.cls cl).clClock ≤ stepLamportTime s e s' ∧
    stepLamportTime s e s' ≤ (s'.cls cl).clClock := by
  have hcl_cases := (eventClient_eq_some_iff).mp hcl
  rcases (isClientEvent_iff).mp hc with
    ⟨c, ks, u, rfl⟩ | ⟨c, sn, k, tw, v, ls, cs, rfl⟩ | ⟨c, sn, u, kv, rfl⟩ |
    ⟨c, kv, rfl⟩ | ⟨c, kv, cts, sn, u, clk, rfl⟩ | ⟨c, sn, rfl⟩
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    obtain ⟨_, _, hcls, _, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
    simp [hcls]
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    rw [stepLamportTime_clRead]
    exact ⟨(epp_step_mono hinv htr).1 c, le_refl _⟩
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    rw [stepLamportTime_clReadDone]
    exact ⟨(epp_step_mono hinv htr).1 c, le_refl _⟩
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    rw [stepLamportTime_clWriteInvoke]
    exact ⟨(epp_step_mono hinv htr).1 c, le_refl _⟩
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    obtain ⟨hcl_st, _, _, ⟨k, _, hpt⟩, _, rfl, _, rfl, hcls, _, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
    obtain ⟨pend, v, hprep⟩ := verState_prepTs_eq_some_iff.mp hpt
    obtain ⟨_, _, htw_eq, _, _, _, _, hcases⟩ := hinv.svr_prep_inv k _ pend cts v hprep
    obtain ⟨rfl, rfl⟩ := TxID.tn.inj htw_eq
    have hlt : (s.cls c).clClock < cts := by
      rcases hcases with ⟨_, _, _, hlt, _⟩ | ⟨_, _, hst, _, _, _, _⟩
      · exact hlt
      · rw [hcl_st] at hst; cases hst
    rw [stepLamportTime_clWriteCommit]
    refine ⟨hlt.le, ?_⟩
    rw [hcls, Function.update_self]
    dsimp only; omega
  · have hEq : c = cl := by
      rcases hcl_cases with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    subst hEq
    rw [stepLamportTime_clWriteDone]
    exact ⟨(epp_step_mono hinv htr).1 c, le_refl _⟩

private theorem stepLamportTime_clWriteCommit_lt_post {s s' : GlobalConf Key Val ClientID}
    {cl : ClientID} {kvMap : Key → Option Val} {cts sn : ℕ} {u : View Key} {clk : ℕ}
    (htr : eppTr s (.clWriteCommit cl kvMap cts sn u clk) s') :
    stepLamportTime s (.clWriteCommit cl kvMap cts sn u clk) s' < (s'.cls cl).clClock := by
  obtain ⟨_, _, _, _, _, _, _, rfl, hcls, _, _, _, _⟩ :=
    (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
  rw [stepLamportTime_clWriteCommit, hcls, Function.update_self]
  dsimp only; omega

private theorem stepLamportTime_server_bounds {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {k : Key}
    (hk : eventKey? e = some k) (htr : eppTr s e s') :
    (s.svrs k).svrClock < stepLamportTime s e s' ∧
    stepLamportTime s e s' = (s'.svrs k).svrClock := by
  rcases (eventKey_eq_some_iff).mp hk with ⟨cl, sn, tw, rfl⟩ | ⟨cl, sn, v, rfl⟩ | ⟨cl, sn, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsvrs, _, _, _⟩ :=
      (eppTr_registerRead_iff).mp htr
    rw [stepLamportTime_registerRead]
    exact ⟨by rw [hsvrs.at_key]; dsimp only; omega, rfl⟩
  · obtain ⟨_, _, _, _, _, _, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
    rw [stepLamportTime_prepareWrite]
    exact ⟨by rw [hsvrs.at_key]; dsimp only; omega, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsvrs, _, _, _⟩ := (eppTr_commitWrite_iff).mp htr
    rw [stepLamportTime_commitWrite]
    exact ⟨by rw [hsvrs.at_key]; dsimp only; omega, rfl⟩

private theorem svrState_reg_persists {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {k : Key} {tr : TxID ClientID}
    (hreg : (s.svrs k).svrState tr = .reg) (htr : eppTr s e s') :
    (s'.svrs k).svrState tr = .reg := by
  cases e with
  | skip => exact ((eppTr_skip_iff).mp htr) ▸ hreg
  | clReadInvoke _ _ _ =>
    obtain ⟨_, _, _, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr; exact hsvrs ▸ hreg
  | clRead _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsvrs, _, _, _⟩ :=
      (eppTr_clRead_iff).mp htr; exact hsvrs ▸ hreg
  | clReadDone _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
    exact hsvrs ▸ hreg
  | clWriteInvoke _ _ =>
    obtain ⟨_, _, _, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr; exact hsvrs ▸ hreg
  | clWriteCommit _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hsvrs, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr); exact hsvrs ▸ hreg
  | clWriteDone _ _ =>
    obtain ⟨_, _, _, _, _, _, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr; exact hsvrs ▸ hreg
  | registerRead cl sn k' tw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hno, hcomm, _, _, _, hsvrs, _, _, _⟩ :=
      (eppTr_registerRead_iff).mp htr
    rcases Classical.em (k = k') with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only
      have hne₁ : tr ≠ .tn sn cl := fun heq => by rw [heq, hno] at hreg; cases hreg
      have hne₂ : tr ≠ tw := fun heq => by rw [heq, hcomm] at hreg; cases hreg
      rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂]; exact hreg
    · rw [hsvrs.of_ne k hk']; exact hreg
  | prepareWrite cl sn k' _ =>
    obtain ⟨_, _, _, _, hno, _, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
    rcases Classical.em (k = k') with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only
      have hne : tr ≠ .tn sn cl := fun heq => by rw [heq, hno] at hreg; cases hreg
      rw [Function.update_of_ne hne]; exact hreg
    · rw [hsvrs.of_ne k hk']; exact hreg
  | commitWrite cl sn k' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hprep, _, _, hsvrs, _, _, _⟩ :=
      (eppTr_commitWrite_iff).mp htr
    rcases Classical.em (k = k') with rfl | hk'
    · rw [hsvrs.at_key]; dsimp only
      have hne : tr ≠ .tn sn cl := fun heq => by rw [heq, hprep] at hreg; cases hreg
      rw [Function.update_of_ne hne]; exact hreg
    · rw [hsvrs.of_ne k hk']; exact hreg

private theorem trace_svrState_reg_persists {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) {k : Key} {tr : TxID ClientID} {i j : Fin (n + 1)}
    (hij : i.val ≤ j.val) (hreg : ((T.state i).svrs k).svrState tr = .reg) :
    ((T.state j).svrs k).svrState tr = .reg :=
  trace_persist T (P := fun s => (s.svrs k).svrState tr = .reg)
    (fun _ _ _ _ htr h => svrState_reg_persists h htr) hij hreg

private theorem exists_clReadInvoke_of_rtxnInProg {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) {cl : ClientID} {clk : ℕ} {keys : Finset Key}
    {kvMap : Key → Option Val} {t : Fin (n + 1)}
    (hst : ((T.state t).cls cl).clState = .rtxnInProg clk keys kvMap) :
    ∃ r : Fin n, r.val < t.val ∧
      (∃ u, T.event r = .clReadInvoke cl keys u) ∧
      ((T.state r.castSucc).cls cl).clClock = clk ∧
      (∀ u : Fin n, r.val < u.val → u.val < t.val →
        isClientEvent (T.event u) → eventClient? (T.event u) = some cl →
        ∃ k' tw' v' ls' cs', T.event u =
          .clRead cl ((T.state t).cls cl).clSn k' tw' v' ls' cs') := by
  have eventClient_eq_of_eq : ∀ {e : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID},
      eventClient? e = some cl₁ → eventClient? e = some cl₂ → cl₁ = cl₂ :=
    fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
  rcases t with ⟨m, hm⟩
  induction m generalizing kvMap with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq, eppInitConfig_cls] at hst
    cases hst
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt_succ hm
    let idx : Fin n := ⟨m, hm_lt⟩
    have hsucc_eq : (⟨m + 1, hm⟩ : Fin (n + 1)) = idx.succ := rfl
    rw [hsucc_eq] at hst ⊢
    have hstep := T.step idx
    cases hev : T.event idx with
    | clReadInvoke cl' keys' u' =>
      rw [hev] at hstep
      obtain ⟨_, _, hcls, _, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp hstep
      by_cases hEq : cl' = cl
      · subst hEq
        have hst' : ((T.state idx.succ).cls cl').clState =
            .rtxnInProg ((T.state idx.castSucc).cls cl').clClock keys' (fun _ => none) := by
          rw [hcls, Function.update_self]
        rw [hst'] at hst
        obtain ⟨rfl, rfl, _⟩ := TxnState.rtxnInProg.inj hst
        exact ⟨idx, Nat.lt_succ_self m, ⟨u', hev⟩, rfl, fun u hu1 hu2 => by
          dsimp only [idx, Fin.val_succ] at hu1 hu2; omega⟩
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inl ⟨keys', u', hev⟩)
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | clRead cl' sn' k' tw' v' ls' cs' =>
      rw [hev] at hstep
      obtain ⟨clk₀, keys₀, kv₀, kv₀', _, _, _, _, _, hst₀, _, _, hsn₀, _, _, _, _, _, hcls,
        _, _, _, _⟩ := (eppTr_clRead_iff).mp hstep
      by_cases hEq : cl' = cl
      · subst hEq
        have hst' : ((T.state idx.succ).cls cl').clState = .rtxnInProg clk₀ keys₀ kv₀' := by
          rw [hcls, Function.update_self]
        have hsn' : ((T.state idx.succ).cls cl').clSn = ((T.state idx.castSucc).cls cl').clSn := by
          rw [hcls, Function.update_self]
        rw [hst'] at hst
        obtain ⟨rfl, rfl, _⟩ := TxnState.rtxnInProg.inj hst
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ := ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) hst₀
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          exact ⟨k', tw', v', ls', cs', by rw [hu_idx, hev, hsn', hsn₀]⟩
        · rw [hsn']; exact hmid u hu1 hu_lt hc hcl
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inl ⟨sn', k', tw', v', ls', cs',
              hev⟩)))
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | skip =>
      rw [hev] at hstep
      have hEq : T.state idx.succ = T.state idx.castSucc := (eppTr_skip_iff).mp hstep
      obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
        ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hEq ▸ hst)
      refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r, fun u hu1 hu2 hc hcl => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
      · have hu_idx : u = idx := Fin.ext hu_eq
        rw [hu_idx, hev] at hc
        exact absurd hc not_isClientEvent_skip
      · rw [hEq]; exact hmid u hu1 hu_lt hc hcl
    | registerRead cl' sn' k' tw' =>
      rw [hev] at hstep
      have hs : isServerEvent (T.event idx) :=
        (isServerEvent_iff).mpr (Or.inl ⟨cl', sn', k', tw', hev⟩)
      have hcl_eq : (T.state idx.succ).cls = (T.state idx.castSucc).cls :=
        epp_step_cls_eq_of_server hs (hev ▸ hstep)
      have hst_prev : ((T.state idx.castSucc).cls cl).clState = .rtxnInProg clk keys kvMap := by
        rw [← hcl_eq]; exact hst
      obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
        ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) hst_prev
      refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r, fun u hu1 hu2 hc hcl => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
      · have hu_idx : u = idx := Fin.ext hu_eq
        exact absurd (hu_idx ▸ hc) (not_isClientEvent_of_isServerEvent hs)
      · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | prepareWrite cl' sn' k' v' =>
      rw [hev] at hstep
      have hs : isServerEvent (T.event idx) :=
        (isServerEvent_iff).mpr (Or.inr (Or.inl ⟨cl', sn', k', v', hev⟩))
      have hcl_eq : (T.state idx.succ).cls = (T.state idx.castSucc).cls :=
        epp_step_cls_eq_of_server hs (hev ▸ hstep)
      have hst_prev : ((T.state idx.castSucc).cls cl).clState = .rtxnInProg clk keys kvMap := by
        rw [← hcl_eq]; exact hst
      obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
        ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) hst_prev
      refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r, fun u hu1 hu2 hc hcl => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
      · have hu_idx : u = idx := Fin.ext hu_eq
        exact absurd (hu_idx ▸ hc) (not_isClientEvent_of_isServerEvent hs)
      · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | commitWrite cl' sn' k' =>
      rw [hev] at hstep
      have hs : isServerEvent (T.event idx) :=
        (isServerEvent_iff).mpr (Or.inr (Or.inr ⟨cl', sn', k', hev⟩))
      have hcl_eq : (T.state idx.succ).cls = (T.state idx.castSucc).cls :=
        epp_step_cls_eq_of_server hs (hev ▸ hstep)
      have hst_prev : ((T.state idx.castSucc).cls cl).clState = .rtxnInProg clk keys kvMap := by
        rw [← hcl_eq]; exact hst
      obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
        ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) hst_prev
      refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r, fun u hu1 hu2 hc hcl => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
      · have hu_idx : u = idx := Fin.ext hu_eq
        exact absurd (hu_idx ▸ hc) (not_isClientEvent_of_isServerEvent hs)
      · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | clReadDone cl' sn' u' kv' =>
      rw [hev] at hstep
      obtain ⟨_, _, _, _, _, _, hcls, _, _, _, _⟩ := (eppTr_clReadDone_iff).mp hstep
      by_cases hEq : cl' = cl
      · subst hEq; rw [hcls, Function.update_self] at hst; cases hst
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn', u', kv', hev⟩))))
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | clWriteInvoke cl' kv' =>
      rw [hev] at hstep
      obtain ⟨_, _, hcls, _, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp hstep
      by_cases hEq : cl' = cl
      · subst hEq; rw [hcls, Function.update_self] at hst; cases hst
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kv', hev⟩)))))
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | clWriteCommit cl' kv' cts' sn' u' clk' =>
      rw [hev] at hstep
      obtain ⟨_, _, _, _, _, _, _, _, hcls, _, _, _, _⟩ :=
        (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp hstep)
      by_cases hEq : cl' = cl
      · subst hEq; rw [hcls, Function.update_self] at hst; cases hst
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨kv', cts', sn', u', clk', hev⟩)))))))
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl
    | clWriteDone cl' sn' =>
      rw [hev] at hstep
      obtain ⟨_, _, _, _, _, hcls, _, _, _, _⟩ := (eppTr_clWriteDone_iff).mp hstep
      by_cases hEq : cl' = cl
      · subst hEq; rw [hcls, Function.update_self] at hst; cases hst
      · have hcl_eq : (T.state idx.succ).cls cl = (T.state idx.castSucc).cls cl := by
          rw [hcls, Function.update_of_ne (Ne.symm hEq)]
        obtain ⟨r, hrt, hinv_r, hclk_r, hmid⟩ :=
          ih (Nat.lt_trans hm_lt (Nat.lt_succ_self n)) (hcl_eq ▸ hst)
        refine ⟨r, Nat.lt_trans hrt (Nat.lt_succ_self m), hinv_r, hclk_r,
          fun u hu1 hu2 hc hcl => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with hu_eq | hu_lt
        · have hu_idx : u = idx := Fin.ext hu_eq
          have hcl' : eventClient? (T.event idx) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨sn', hev⟩))))))))
          exact absurd (eventClient_eq_of_eq hcl' (hu_idx ▸ hcl)) hEq
        · rw [hcl_eq]; exact hmid u hu1 hu_lt hc hcl

/-- Persistence invariant after `registerRead cl sn k tw` sets server clock `cs`. -/
private def AfterRegRead (cl : ClientID) (sn : ℕ) (k : Key) (cs : ℕ)
    (s : GlobalConf Key Val ClientID) : Prop :=
  ((s.cls cl).clSn = sn ∧
    (∃ clk keys kvMap, (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
      k ∈ keys ∧ kvMap k = none) ∧
    (s.svrs k).svrState (.tn sn cl) = .reg ∧
    ∃ tw c l cc v rm ls, (s.svrs k).svrState tw = .commit c l cc v rm ∧
      rm (.tn sn cl) = some (ls, cs)) ∨
  cs < (s.cls cl).clClock

private theorem afterRegRead_step {initVal : Key → Val} {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key} {cs : ℕ}
    (hinv : EPPInv initVal s) (htr : eppTr s e s') (hP : AfterRegRead cl sn k cs s) :
    AfterRegRead cl sn k cs s' := by
  rcases hP with ⟨hsn, ⟨clk, keys, kvMap, hcl_st, hk_in, hkv_none⟩, hreg,
      tw, c, l, cc, v, rm, ls, hcomm, hrm⟩ | hlt
  · cases e with
    | skip => exact Or.inl (((eppTr_skip_iff).mp htr) ▸
        ⟨hsn, ⟨clk, keys, kvMap, hcl_st, hk_in, hkv_none⟩, hreg,
          tw, c, l, cc, v, rm, ls, hcomm, hrm⟩)
    | clReadInvoke cl' _ _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_in, hkv_none⟩,
        hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | clRead cl' sn' k' tw' v' ls' cs' =>
      obtain ⟨clk', keys', kv', kv'', _, c', l', cc', rm', hst', _, _, hsn', _, hcomm', hrm',
        hkv_upd, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clRead_iff).mp htr
      by_cases hEq : cl' = cl
      · subst hEq
        rw [hcl_st] at hst'
        obtain ⟨rfl, rfl, rfl⟩ := TxnState.rtxnInProg.inj hst'
        have hsn_eq : sn' = sn := hsn'.trans hsn
        subst hsn_eq
        rcases Classical.em (k' = k) with rfl | hk_ne
        · obtain ⟨_, _, _, _, _, _, _, huniq, _, _, _⟩ :=
            hinv.readermap_inv k' tw c l cc v rm (.tn sn' cl') ls cs hcomm hrm
          have htw_eq : tw' = tw := huniq tw' c' l' cc' v' rm' hcomm' (by simp [hrm'])
          subst htw_eq
          rw [hcomm] at hcomm'
          obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hcomm'
          rw [hrm] at hrm'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hrm')
          right
          rw [hcls, Function.update_self]; dsimp only; omega
        · left
          refine ⟨by rw [hcls, Function.update_self]; exact hsn,
            ⟨clk, keys, kv'', by rw [hcls, Function.update_self], hk_in,
              by rw [hkv_upd.of_ne k (Ne.symm hk_ne)]; exact hkv_none⟩,
            hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
      · left
        exact ⟨by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hsn,
          ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hcl_st,
            hk_in, hkv_none⟩,
          hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | clReadDone cl' _ _ _ =>
      obtain ⟨_, _, hst', hdom, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
      by_cases hEq : cl' = cl
      · subst hEq
        rw [hcl_st] at hst'
        obtain ⟨_, rfl, rfl⟩ := TxnState.rtxnInProg.inj hst'
        have hsome := (hdom k).mp hk_in
        rw [hkv_none] at hsome; simp at hsome
      · left
        exact ⟨by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hsn,
          ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hcl_st,
            hk_in, hkv_none⟩,
          hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | clWriteInvoke cl' _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_in, hkv_none⟩,
        hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | clWriteCommit cl' _ _ _ _ _ =>
      obtain ⟨hwp, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
        (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hwp; cases hwp
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_in, hkv_none⟩,
        hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | clWriteDone cl' _ =>
      obtain ⟨_, _, hwc, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hwc; cases hwc
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨clk, keys, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_in, hkv_none⟩,
        hsvrs ▸ hreg, tw, c, l, cc, v, rm, ls, hsvrs ▸ hcomm, hrm⟩
    | registerRead cl' sn' k' tw' =>
      obtain ⟨clk', _, _, c', l', cc', v', rm', _, _, _, hno', hcomm', _, _, hcls, hsvrs, _, _,
        _⟩ :=
        (eppTr_registerRead_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨clk, keys, kvMap, hcls ▸ hcl_st, hk_in, hkv_none⟩,
        svrState_reg_persists hreg htr, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne_tr : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hno'] at hreg; cases hreg
        have hne_tw : tw ≠ .tn sn' cl' := fun heq => by rw [heq, hno'] at hcomm; cases hcomm
        by_cases htw_eq : tw = tw'
        · subst htw_eq
          rw [hcomm] at hcomm'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hcomm'
          refine ⟨tw, c, l, cc, v,
            Function.update rm (.tn sn' cl')
              (some ((s.svrs k).lst, max (s.svrs k).svrClock clk' + 1)), ls, ?_, ?_⟩
          · rw [hsvrs.at_key]; dsimp only
            rw [Function.update_of_ne hne_tw, Function.update_self]
          · rw [Function.update_of_ne hne_tr]; exact hrm
        · refine ⟨tw, c, l, cc, v, rm, ls, ?_, hrm⟩
          rw [hsvrs.at_key]; dsimp only
          rw [Function.update_of_ne hne_tw, Function.update_of_ne htw_eq]; exact hcomm
      · exact ⟨tw, c, l, cc, v, rm, ls, by rw [hsvrs.of_ne k hk_ne]; exact hcomm, hrm⟩
    | prepareWrite cl' sn' k' _ =>
      obtain ⟨_, _, _, _, hno', hcls, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨clk, keys, kvMap, hcls ▸ hcl_st, hk_in, hkv_none⟩,
        svrState_reg_persists hreg htr, tw, c, l, cc, v, rm, ls, ?_, hrm⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne_tw : tw ≠ .tn sn' cl' := fun heq => by rw [heq, hno'] at hcomm; cases hcomm
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne_tw]; exact hcomm
      · rw [hsvrs.of_ne k hk_ne]; exact hcomm
    | commitWrite cl' sn' k' =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hprep', _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_commitWrite_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨clk, keys, kvMap, hcls ▸ hcl_st, hk_in, hkv_none⟩,
        svrState_reg_persists hreg htr, tw, c, l, cc, v, rm, ls, ?_, hrm⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne_tw : tw ≠ .tn sn' cl' := fun heq => by rw [heq, hprep'] at hcomm; cases hcomm
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne_tw]; exact hcomm
      · rw [hsvrs.of_ne k hk_ne]; exact hcomm
  · exact Or.inr (lt_of_lt_of_le hlt ((epp_step_mono hinv htr).1 cl))

/-- Persistence invariant after `prepareWrite cl sn k v` sets `prepTs`. -/
private def AfterPrepWrite (cl : ClientID) (sn : ℕ) (k : Key) (prepTs : ℕ)
    (s : GlobalConf Key Val ClientID) : Prop :=
  ((s.cls cl).clSn = sn ∧
    (∃ kvMap, (s.cls cl).clState = .wtxnPrep kvMap ∧ (kvMap k).isSome) ∧
    ∃ pend v, (s.svrs k).svrState (.tn sn cl) = .prep pend prepTs v) ∨
  prepTs < (s.cls cl).clClock

private theorem afterPrepWrite_step {initVal : Key → Val} {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key} {prepTs : ℕ}
    (hinv : EPPInv initVal s) (htr : eppTr s e s') (hQ : AfterPrepWrite cl sn k prepTs s) :
    AfterPrepWrite cl sn k prepTs s' := by
  rcases hQ with ⟨hsn, ⟨kvMap, hcl_st, hk_some⟩, pend, v, hprep⟩ | hlt
  · cases e with
    | skip => exact Or.inl (((eppTr_skip_iff).mp htr) ▸
        ⟨hsn, ⟨kvMap, hcl_st, hk_some⟩, pend, v, hprep⟩)
    | clReadInvoke cl' _ _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        pend, v, hsvrs ▸ hprep⟩
    | clRead cl' _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hrt, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_clRead_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hrt; cases hrt
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        pend, v, hsvrs ▸ hprep⟩
    | clReadDone cl' _ _ _ =>
      obtain ⟨_, _, hrt, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hrt; cases hrt
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        pend, v, hsvrs ▸ hprep⟩
    | clWriteInvoke cl' _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        pend, v, hsvrs ▸ hprep⟩
    | clWriteCommit cl' kv' cts' sn' _ clk' =>
      obtain ⟨hwp', _, _, _, hle_cts, hsn', _, rfl, hcls, hsvrs, _, _, _⟩ :=
        (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
      by_cases hEq : cl' = cl
      · subst hEq
        rw [hcl_st] at hwp'; obtain rfl := TxnState.wtxnPrep.inj hwp'
        have hsn_eq : sn' = sn := hsn'.trans hsn
        subst hsn_eq
        have hle : prepTs ≤ cts' := hle_cts k prepTs hk_some (by simp [hprep])
        right
        rw [hcls, Function.update_self]; dsimp only; omega
      · exact Or.inl ⟨by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hsn,
          ⟨kvMap, by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hcl_st, hk_some⟩,
          pend, v, hsvrs ▸ hprep⟩
    | clWriteDone cl' _ =>
      obtain ⟨_, _, hwc, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hwc; cases hwc
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        pend, v, hsvrs ▸ hprep⟩
    | registerRead cl' sn' k' tw' =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hno', hcomm', _, _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_registerRead_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨kvMap, hcls ▸ hcl_st, hk_some⟩, pend, v, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne₁ : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hno'] at hprep; cases hprep
        have hne₂ : TxID.tn sn cl ≠ tw' := fun heq => by rw [heq, hcomm'] at hprep; cases hprep
        rw [hsvrs.at_key]; dsimp only
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂]; exact hprep
      · rw [hsvrs.of_ne k hk_ne]; exact hprep
    | prepareWrite cl' sn' k' _ =>
      obtain ⟨_, _, _, _, hno', hcls, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨kvMap, hcls ▸ hcl_st, hk_some⟩, pend, v, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hno'] at hprep; cases hprep
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne]; exact hprep
      · rw [hsvrs.of_ne k hk_ne]; exact hprep
    | commitWrite cl' sn' k' =>
      obtain ⟨_, _, _, _, _, _, hwc', _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_commitWrite_iff).mp htr
      have hne_cl : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hwc'; cases hwc'
      left
      refine ⟨hcls ▸ hsn, ⟨kvMap, hcls ▸ hcl_st, hk_some⟩, pend, v, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => hne_cl (TxID.tn.inj heq).2
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne]; exact hprep
      · rw [hsvrs.of_ne k hk_ne]; exact hprep
  · exact Or.inr (lt_of_lt_of_le hlt ((epp_step_mono hinv htr).1 cl))

/-- Persistence invariant after `commitWrite cl sn k` sets `cc`. -/
private def AfterCommitWrite (cl : ClientID) (sn : ℕ) (k : Key) (cc : ℕ)
    (s : GlobalConf Key Val ClientID) : Prop :=
  ((s.cls cl).clSn = sn ∧
    (∃ cts kvMap, (s.cls cl).clState = .wtxnCommit cts kvMap ∧ (kvMap k).isSome) ∧
    ∃ cts lc v rm, (s.svrs k).svrState (.tn sn cl) = .commit cts lc cc v rm) ∨
  cc < (s.cls cl).clClock

private theorem afterCommitWrite_step {initVal : Key → Val} {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key} {cc : ℕ}
    (hinv : EPPInv initVal s) (htr : eppTr s e s') (hR : AfterCommitWrite cl sn k cc s) :
    AfterCommitWrite cl sn k cc s' := by
  rcases hR with ⟨hsn, ⟨cts, kvMap, hcl_st, hk_some⟩, cts', lc, v, rm, hcomm⟩ | hlt
  · cases e with
    | skip => exact Or.inl (((eppTr_skip_iff).mp htr) ▸
        ⟨hsn, ⟨cts, kvMap, hcl_st, hk_some⟩, cts', lc, v, rm, hcomm⟩)
    | clReadInvoke cl' _ _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨cts, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | clRead cl' _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hrt, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_clRead_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hrt; cases hrt
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨cts, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | clReadDone cl' _ _ _ =>
      obtain ⟨_, _, hrt, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hrt; cases hrt
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨cts, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | clWriteInvoke cl' _ =>
      obtain ⟨hidle, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hidle; cases hidle
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨cts, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | clWriteCommit cl' _ _ _ _ _ =>
      obtain ⟨hwp, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
        (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
      have hne : cl ≠ cl' := fun heq => by subst heq; rw [hcl_st] at hwp; cases hwp
      exact Or.inl ⟨by rw [hcls, Function.update_of_ne hne]; exact hsn,
        ⟨cts, kvMap, by rw [hcls, Function.update_of_ne hne]; exact hcl_st, hk_some⟩,
        cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | clWriteDone cl' sn' =>
      obtain ⟨cts₀, kv₀, hwc', hsn', _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
      by_cases hEq : cl' = cl
      · subst hEq
        rw [hcl_st] at hwc'
        obtain ⟨rfl, rfl⟩ := TxnState.wtxnCommit.inj hwc'
        have hsn_eq : sn' = sn := hsn'.trans hsn
        subst hsn_eq
        obtain ⟨val, hkv⟩ := Option.isSome_iff_exists.mp hk_some
        right
        rw [hcls, Function.update_self]; dsimp only
        refine Nat.lt_succ_of_le (le_trans ?_ (le_max_right _ _))
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ k))
        simp [hkv, hcomm]
      · exact Or.inl ⟨by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hsn,
          ⟨cts, kvMap, by rw [hcls, Function.update_of_ne (Ne.symm hEq)]; exact hcl_st, hk_some⟩,
          cts', lc, v, rm, hsvrs ▸ hcomm⟩
    | registerRead cl' sn' k' tw' =>
      obtain ⟨clk', _, _, c', l', cc', v', rm', _, _, _, hno', hcomm', _, _, hcls, hsvrs, _, _,
        _⟩ :=
        (eppTr_registerRead_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨cts, kvMap, hcls ▸ hcl_st, hk_some⟩, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne₁ : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hno'] at hcomm; cases hcomm
        by_cases htw_eq : TxID.tn sn cl = tw'
        · rw [htw_eq] at hcomm
          rw [hcomm] at hcomm'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hcomm'
          refine ⟨cts', lc, v,
            Function.update rm (.tn sn' cl')
              (some ((s.svrs k).lst, max (s.svrs k).svrClock clk' + 1)), ?_⟩
          rw [hsvrs.at_key]; dsimp only
          rw [Function.update_of_ne hne₁, htw_eq, Function.update_self]
        · refine ⟨cts', lc, v, rm, ?_⟩
          rw [hsvrs.at_key]; dsimp only
          rw [Function.update_of_ne hne₁, Function.update_of_ne htw_eq]; exact hcomm
      · exact ⟨cts', lc, v, rm, by rw [hsvrs.of_ne k hk_ne]; exact hcomm⟩
    | prepareWrite cl' sn' k' _ =>
      obtain ⟨_, _, _, _, hno', hcls, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨cts, kvMap, hcls ▸ hcl_st, hk_some⟩, cts', lc, v, rm, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hno'] at hcomm; cases hcomm
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne]; exact hcomm
      · rw [hsvrs.of_ne k hk_ne]; exact hcomm
    | commitWrite cl' sn' k' =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hprep', _, hcls, hsvrs, _, _, _⟩ :=
        (eppTr_commitWrite_iff).mp htr
      left
      refine ⟨hcls ▸ hsn, ⟨cts, kvMap, hcls ▸ hcl_st, hk_some⟩, cts', lc, v, rm, ?_⟩
      rcases Classical.em (k = k') with rfl | hk_ne
      · have hne : TxID.tn sn cl ≠ .tn sn' cl' := fun heq => by
          rw [heq, hprep'] at hcomm; cases hcomm
        rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne hne]; exact hcomm
      · rw [hsvrs.of_ne k hk_ne]; exact hcomm
  · exact Or.inr (lt_of_lt_of_le hlt ((epp_step_mono hinv htr).1 cl))

/-- Along any valid `EPPTrace`, conflicting steps `i < m` satisfy `T.time i ≤ T.time m`, and
strictly `T.time i < T.time m` whenever step `i` is a `clWriteCommit`. -/
theorem eppTrace_conflict_time_le {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) {i m : Fin n} (him : i.val < m.val)
    (hconf : EPPConflict (T.event i) (T.event m)) :
    T.time i ≤ T.time m ∧ (isWriteCommitEvent (T.event i) → T.time i < T.time m) := by
  have eventClient_eq_of_eq : ∀ {e : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID},
      eventClient? e = some cl₁ → eventClient? e = some cl₂ → cl₁ = cl₂ :=
    fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
  have hi_le_m : i.succ.val ≤ m.castSucc.val := him
  rcases (eppConflict_iff).mp hconf with ⟨k, hk₁, hk₂⟩ | ⟨hc₁, hc₂, hcl_eq⟩ | ⟨hcs, hcl_eq, hnp⟩
  · -- Server–Server on same key `k`: strict `<`
    have h₁ := stepLamportTime_server_bounds hk₁ (T.step i)
    have h₂ := stepLamportTime_server_bounds hk₂ (T.step m)
    have hlt : T.time i < T.time m := by
      rw [EPPTrace.time_eq, EPPTrace.time_eq, h₁.2]
      exact lt_of_le_of_lt (trace_svrClock_mono T k hi_le_m) h₂.1
    exact ⟨hlt.le, fun _ => hlt⟩
  · -- Client–Client on same client `cl`
    obtain ⟨cl, hcl₁⟩ := exists_eventClient_of_isClientEvent hc₁
    have hcl₂ : eventClient? (T.event m) = some cl := hcl_eq.symm.trans hcl₁
    have h₁ := stepLamportTime_client_bounds (T.inv i.castSucc) hc₁ hcl₁ (T.step i)
    have h₂ := stepLamportTime_client_bounds (T.inv m.castSucc) hc₂ hcl₂ (T.step m)
    have hmono := trace_clClock_mono T cl hi_le_m
    refine ⟨le_trans h₁.2 (le_trans hmono h₂.1), fun hwc => ?_⟩
    obtain ⟨c, kv, cts, sn, u, clk, he⟩ := (isWriteCommitEvent_iff).mp hwc
    have hcl' : eventClient? (T.event i) = some c :=
      (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨kv, cts, sn, u, clk, he⟩)))))))
    have hEq : c = cl := eventClient_eq_of_eq hcl' hcl₁
    subst hEq
    have hlt₁ := stepLamportTime_clWriteCommit_lt_post (he ▸ T.step i)
    exact lt_of_lt_of_le
      (show T.time i < ((T.state i.succ).cls c).clClock by
        simpa [EPPTrace.time_eq, he] using hlt₁)
      (le_trans hmono h₂.1)
  · rcases hcs with ⟨hc₁, hs₂⟩ | ⟨hs₁, hc₂⟩
    · -- Client `cl` at `i`, Server `(cl, k)` at `m`: strict `<`
      obtain ⟨cl, hcl₁⟩ := exists_eventClient_of_isClientEvent hc₁
      have hcl₂ : eventClient? (T.event m) = some cl := hcl_eq.symm.trans hcl₁
      have h₁ := stepLamportTime_client_bounds (T.inv i.castSucc) hc₁ hcl₁ (T.step i)
      have hlt : T.time i < T.time m := by
        rcases (isServerEvent_iff).mp hs₂ with
          ⟨cl', sn', k', tw', hm_ev⟩ | ⟨cl', sn', k', v', hm_ev⟩ | ⟨cl', sn', k', hm_ev⟩
        · have hcl' : eventClient? (T.event m) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inl ⟨sn', k', tw', hm_ev⟩))
          have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₂
          subst hEq
          obtain ⟨clk', keys', kv', _, _, _, _, _, hcl_st, _, hsn', hno', _, _, _, _, hsvrs,
            _, _, _⟩ := (eppTr_registerRead_iff).mp (hm_ev ▸ T.step m)
          have hlt_m : clk' < T.time m := by
            simp only [EPPTrace.time_eq, hm_ev, stepLamportTime_registerRead]
            rw [hsvrs.at_key]; dsimp only; omega
          obtain ⟨r, hrm, ⟨u', hinv_r⟩, hclk_r, hmid⟩ :=
            exists_clReadInvoke_of_rtxnInProg T hcl_st
          rcases lt_trichotomy i.val r.val with hir | hir | hri
          · exact lt_of_le_of_lt (le_trans h₁.2
              (hclk_r ▸ trace_clClock_mono T cl' (Nat.succ_le_of_lt hir))) hlt_m
          · have hri_eq : i = r := Fin.ext hir
            have hti : T.time i = clk' := by
              rw [EPPTrace.time_eq, hri_eq, hinv_r, stepLamportTime_clReadInvoke]
              exact hclk_r
            exact hti ▸ hlt_m
          · obtain ⟨k₁, tw₁, v₁, ls₁, cs₁, hi_ev⟩ := hmid i hri him hc₁ hcl₁
            exfalso
            have hk_eq : k₁ = k' := by
              by_contra hne_k
              exact hnp (by
                rw [hi_ev, hm_ev]
                exact (isReadParallel_clRead_registerRead_iff).mpr ⟨rfl, hsn'.symm, hne_k⟩)
            subst hk_eq
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreg₁, _, _, _, _, _, _, _, _, _⟩ :=
              (eppTr_clRead_iff).mp (hi_ev ▸ T.step i)
            have hreg_m := trace_svrState_reg_persists T (j := m.castSucc)
              (Nat.le_of_lt him) (hsn' ▸ hreg₁)
            rw [hno'] at hreg_m; cases hreg_m
        · have hcl' : eventClient? (T.event m) = some cl' :=
            (eventClient_eq_some_iff).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn', k', v', hm_ev⟩))))))
          have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₂
          subst hEq
          obtain ⟨_, _, _, _, _, _, hsvrs, _, _, _⟩ :=
            (eppTr_prepareWrite_iff).mp (hm_ev ▸ T.step m)
          have hlt_m : ((T.state m.castSucc).cls cl').clClock < T.time m := by
            simp only [EPPTrace.time_eq, hm_ev, stepLamportTime_prepareWrite]
            rw [hsvrs.at_key]; dsimp only; omega
          exact lt_of_le_of_lt (le_trans h₁.2 (trace_clClock_mono T cl' hi_le_m)) hlt_m
        · have hcl' : eventClient? (T.event m) = some cl' :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨sn', k', hm_ev⟩))))))))
          have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₂
          subst hEq
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsvrs, _, _, _⟩ :=
            (eppTr_commitWrite_iff).mp (hm_ev ▸ T.step m)
          have hlt_m : ((T.state m.castSucc).cls cl').clClock < T.time m := by
            simp only [EPPTrace.time_eq, hm_ev, stepLamportTime_commitWrite]
            rw [hsvrs.at_key]; dsimp only; omega
          exact lt_of_le_of_lt (le_trans h₁.2 (trace_clClock_mono T cl' hi_le_m)) hlt_m
      exact ⟨hlt.le, fun _ => hlt⟩
    · -- Server `(cl, k)` at `i`, Client `cl` at `m`
      refine ⟨?_, fun hwc => absurd hwc (not_isWriteCommitEvent_of_isServerEvent hs₁)⟩
      obtain ⟨cl, hcl₂⟩ := exists_eventClient_of_isClientEvent hc₂
      have hcl₁ : eventClient? (T.event i) = some cl := hcl_eq.trans hcl₂
      have h₂ := stepLamportTime_client_bounds (T.inv m.castSucc) hc₂ hcl₂ (T.step m)
      rcases (isServerEvent_iff).mp hs₁ with
        ⟨cl', sn', k', tw', hi_ev⟩ | ⟨cl', sn', k', v', hi_ev⟩ | ⟨cl', sn', k', hi_ev⟩
      · have hcl' : eventClient? (T.event i) = some cl' :=
          (eventClient_eq_some_iff).mpr (Or.inr (Or.inl ⟨sn', k', tw', hi_ev⟩))
        have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₁
        subst hEq
        obtain ⟨clk', keys', kv', cts', lc', cc', v', rm', hcl_st, hk_in, hsn', hno', hcomm',
          _, _, hcls₁, hsvrs₁, _, _, _⟩ := (eppTr_registerRead_iff).mp (hi_ev ▸ T.step i)
        have hkv_none : kv' k' = none := by
          cases hkv : kv' k' with
          | none => rfl
          | some val =>
            obtain ⟨_, _, tw₀, c₀, l₀, cc₀, rm₀, ls₀, cs₀, hcomm₀, hrm₀⟩ :=
              ((T.inv i.castSucc).cl_rtxn_inv cl' clk' keys' kv' hcl_st).2.2 k' val hkv
            obtain ⟨_, _, _, hreg₀, _⟩ :=
              (T.inv i.castSucc).readermap_inv k' tw₀ c₀ l₀ cc₀ val rm₀
                (.tn ((T.state i.castSucc).cls cl').clSn cl') ls₀ cs₀ hcomm₀ hrm₀
            rw [← hsn', hno'] at hreg₀; cases hreg₀
        have hP_start : AfterRegRead cl' sn' k' (T.time i) (T.state i.succ) := by
          left
          have hne_tr_tw : TxID.tn sn' cl' ≠ tw' := fun heq => by
            rw [heq, hcomm'] at hno'; cases hno'
          refine ⟨by rw [hcls₁]; exact hsn'.symm,
            ⟨clk', keys', kv', by rw [hcls₁]; exact hcl_st, hk_in, hkv_none⟩,
            by rw [hsvrs₁.at_key]; dsimp only; exact Function.update_self _ _ _,
            tw', cts', lc', cc', v',
            Function.update rm' (.tn sn' cl')
              (some (((T.state i.castSucc).svrs k').lst,
                max ((T.state i.castSucc).svrs k').svrClock clk' + 1)),
            ((T.state i.castSucc).svrs k').lst, ?_, ?_⟩
          · rw [hsvrs₁.at_key]; dsimp only
            rw [Function.update_of_ne hne_tr_tw.symm, Function.update_self]
          · simp only [EPPTrace.time_eq, hi_ev, stepLamportTime_registerRead]
            rw [hsvrs₁.at_key]; dsimp only; exact Function.update_self _ _ _
        have hP_m := trace_persist T (fun _ _ _ => afterRegRead_step) hi_le_m hP_start
        rcases hP_m with ⟨hsn_m, ⟨clk_m, keys_m, kv_m, hst_m, hk_m, hkv_m⟩, _,
            tw_m, c_m, l_m, cc_m, v_m, rm_m, ls_m, hcomm_m, hrm_m⟩ | hlt
        · rcases (isClientEvent_iff).mp hc₂ with
            ⟨cl₂, ks₂, u₂, hm_ev⟩ | ⟨cl₂, sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩ |
            ⟨cl₂, sn₂, u₂, kv₂, hm_ev⟩ | ⟨cl₂, kv₂, hm_ev⟩ |
            ⟨cl₂, kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩ | ⟨cl₂, sn₂, hm_ev⟩
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inl ⟨ks₂, u₂, hm_ev⟩)
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clReadInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inl ⟨sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩)))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, _, _, _, c₂, l₂, cc₂, rm₂, _, _, _, hsn₂, _, hcomm₂, hrm₂, _, _,
              hcls_m, _, _, _, _⟩ := (eppTr_clRead_iff).mp (hm_ev ▸ T.step m)
            have hsn_eq : sn₂ = sn' := hsn₂.trans hsn_m
            subst hsn_eq
            have hk_eq : k₂ = k' := by
              by_contra hne_k
              exact hnp (by
                rw [hi_ev, hm_ev]
                exact (isReadParallel_registerRead_clRead_iff).mpr ⟨rfl, rfl, Ne.symm hne_k⟩)
            subst hk_eq
            obtain ⟨_, _, _, _, _, _, _, huniq, _, _, _⟩ :=
              (T.inv m.castSucc).readermap_inv k₂ tw_m c_m l_m cc_m v_m rm_m
                (.tn sn₂ cl₂) ls_m (T.time i) hcomm_m hrm_m
            have htw_eq : tw₂ = tw_m := huniq tw₂ c₂ l₂ cc₂ v₂ rm₂ hcomm₂ (by simp [hrm₂])
            subst htw_eq
            rw [hcomm_m] at hcomm₂
            obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hcomm₂
            rw [hrm_m] at hrm₂
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hrm₂)
            rw [EPPTrace.time_eq (i := m), hm_ev, stepLamportTime_clRead, hcls_m,
              Function.update_self]
            dsimp only; omega
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn₂, u₂, kv₂,
                hm_ev⟩))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hst₂, hdom, _, _, _, _, _, _, _⟩ :=
              (eppTr_clReadDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hst₂
            obtain ⟨_, rfl, rfl⟩ := TxnState.rtxnInProg.inj hst₂
            have hsome := (hdom k').mp hk_m; rw [hkv_m] at hsome; simp at hsome
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kv₂, hm_ev⟩)))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clWriteInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩)))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hwp, _⟩ :=
              (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp (hm_ev ▸ T.step m))
            rw [hst_m] at hwp; cases hwp
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr ⟨sn₂, hm_ev⟩))))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hwc, _⟩ := (eppTr_clWriteDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hwc; cases hwc
        · exact le_trans hlt.le h₂.1
      · have hcl' : eventClient? (T.event i) = some cl' :=
          (eventClient_eq_some_iff).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn', k', v', hi_ev⟩))))))
        have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₁
        subst hEq
        obtain ⟨kv', hcl_st, hkv', hsn', _, hcls₁, hsvrs₁, _, _, _⟩ :=
          (eppTr_prepareWrite_iff).mp (hi_ev ▸ T.step i)
        have hQ_start : AfterPrepWrite cl' sn' k' (T.time i) (T.state i.succ) := by
          left
          refine ⟨by rw [hcls₁]; exact hsn'.symm,
            ⟨kv', by rw [hcls₁]; exact hcl_st, by simp [hkv']⟩,
            ((T.state i.castSucc).svrs k').svrClock, v', ?_⟩
          simp only [EPPTrace.time_eq, hi_ev, stepLamportTime_prepareWrite]
          rw [hsvrs₁.at_key]; dsimp only; exact Function.update_self _ _ _
        have hQ_m := trace_persist T (fun _ _ _ => afterPrepWrite_step) hi_le_m hQ_start
        rcases hQ_m with ⟨hsn_m, ⟨kv_m, hst_m, hk_m⟩, pend_m, v_m, hprep_m⟩ | hlt
        · rcases (isClientEvent_iff).mp hc₂ with
            ⟨cl₂, ks₂, u₂, hm_ev⟩ | ⟨cl₂, sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩ |
            ⟨cl₂, sn₂, u₂, kv₂, hm_ev⟩ | ⟨cl₂, kv₂, hm_ev⟩ |
            ⟨cl₂, kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩ | ⟨cl₂, sn₂, hm_ev⟩
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inl ⟨ks₂, u₂, hm_ev⟩)
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clReadInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inl ⟨sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩)))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, _, _, _, _, _, _, _, hrt, _⟩ := (eppTr_clRead_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hrt; cases hrt
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn₂, u₂, kv₂,
                hm_ev⟩))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hrt, _⟩ := (eppTr_clReadDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hrt; cases hrt
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kv₂, hm_ev⟩)))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clWriteInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩)))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hwp, _, _, _, hle_cts, hsn₂, _, _, _, _, _, _, _⟩ :=
              (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp (hm_ev ▸ T.step m))
            rw [hst_m] at hwp; obtain rfl := TxnState.wtxnPrep.inj hwp
            have hsn_eq : sn₂ = sn' := hsn₂.trans hsn_m
            subst hsn_eq
            simpa [EPPTrace.time_eq, hm_ev, stepLamportTime_clWriteCommit] using
              hle_cts k' (T.time i) hk_m (by simp [hprep_m])
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr ⟨sn₂, hm_ev⟩))))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hwc, _⟩ := (eppTr_clWriteDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hwc; cases hwc
        · exact le_trans hlt.le h₂.1
      · have hcl' : eventClient? (T.event i) = some cl' :=
          (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨sn', k', hi_ev⟩))))))))
        have hEq : cl' = cl := eventClient_eq_of_eq hcl' hcl₁
        subst hEq
        obtain ⟨cts', kv', _, _, v', lst', hcl_st, hkv', hsn', _, _, hcls₁, hsvrs₁, _, _, _⟩ :=
          (eppTr_commitWrite_iff).mp (hi_ev ▸ T.step i)
        have hR_start : AfterCommitWrite cl' sn' k' (T.time i) (T.state i.succ) := by
          left
          refine ⟨by rw [hcls₁]; exact hsn'.symm,
            ⟨cts', kv', by rw [hcls₁]; exact hcl_st, hkv'⟩,
            cts', lst', v', fun _ => none, ?_⟩
          simp only [EPPTrace.time_eq, hi_ev, stepLamportTime_commitWrite]
          rw [hsvrs₁.at_key]; dsimp only; exact Function.update_self _ _ _
        have hR_m := trace_persist T (fun _ _ _ => afterCommitWrite_step) hi_le_m hR_start
        rcases hR_m with ⟨hsn_m, ⟨cts_m, kv_m, hst_m, hk_m⟩, c_m, l_m, v_m, rm_m, hcomm_m⟩ | hlt
        · rcases (isClientEvent_iff).mp hc₂ with
            ⟨cl₂, ks₂, u₂, hm_ev⟩ | ⟨cl₂, sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩ |
            ⟨cl₂, sn₂, u₂, kv₂, hm_ev⟩ | ⟨cl₂, kv₂, hm_ev⟩ |
            ⟨cl₂, kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩ | ⟨cl₂, sn₂, hm_ev⟩
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inl ⟨ks₂, u₂, hm_ev⟩)
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clReadInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inl ⟨sn₂, k₂, tw₂, v₂, ls₂, cs₂, hm_ev⟩)))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, _, _, _, _, _, _, _, hrt, _⟩ := (eppTr_clRead_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hrt; cases hrt
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn₂, u₂, kv₂,
                hm_ev⟩))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hrt, _⟩ := (eppTr_clReadDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hrt; cases hrt
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kv₂, hm_ev⟩)))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hidle, _⟩ := (eppTr_clWriteInvoke_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hidle; cases hidle
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨kv₂, cts₂, sn₂, u₂, clk₂, hm_ev⟩)))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨hwp, _⟩ :=
              (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp (hm_ev ▸ T.step m))
            rw [hst_m] at hwp; cases hwp
          · have hclm : eventClient? (T.event m) = some cl₂ :=
              (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr ⟨sn₂, hm_ev⟩))))))))
            have hEq : cl₂ = cl' := eventClient_eq_of_eq hclm hcl₂
            subst hEq
            obtain ⟨_, _, hwc, hsn₂, _, hcls_m, _, _, _, _⟩ :=
              (eppTr_clWriteDone_iff).mp (hm_ev ▸ T.step m)
            rw [hst_m] at hwc; obtain ⟨rfl, rfl⟩ := TxnState.wtxnCommit.inj hwc
            have hsn_eq : sn₂ = sn' := hsn₂.trans hsn_m
            subst hsn_eq
            obtain ⟨val, hkv_val⟩ := Option.isSome_iff_exists.mp hk_m
            rw [EPPTrace.time_eq (i := m), hm_ev, stepLamportTime_clWriteDone, hcls_m,
              Function.update_self]
            dsimp only
            refine le_trans ?_ (le_trans (le_max_right _ _) (Nat.le_succ _))
            refine le_trans ?_ (Finset.le_sup (Finset.mem_univ k'))
            simp [hkv_val, hcomm_m]
        · exact le_trans hlt.le h₂.1

end LamportMonotonicity

end Papers.arxiv_2411_07049

end
