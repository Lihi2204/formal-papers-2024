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

public import Papers.arxiv_2410_19102.Defs
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Trace Invariants, Step Uniqueness, and Timestamp Uniqueness

Core inductive invariants for execution traces of Algorithm 1 (`alg:wait-free-simple`,
`arXiv:2410.19102`), establishing:
- Per-process lexicographic progress monotonicity and step uniqueness for `line:op_start`,
  `line:time_assignment`, `line:reset_help_struct`, and `line:op_done`.
- Clock monotonicity and Observation `observation:unique_timestamps` (`opTime_ne_iff`).
- The master trace invariant `TraceInv` tracking well-formedness of `A`, `S`, `R_p`, local
  per-process causal snapshots (`ValidPhase`), and external `History.WellFormed`.

## Main definitions

* `Papers.arxiv_2410_19102.ValidAnnounce`, `Papers.arxiv_2410_19102.ValidState`,
  `Papers.arxiv_2410_19102.ValidRespEntry`, `Papers.arxiv_2410_19102.LoopInv`,
  `Papers.arxiv_2410_19102.ValidPhase`, `Papers.arxiv_2410_19102.TraceInv`

## Main results

* `Papers.arxiv_2410_19102.isInvokeStep_unique`,
  `Papers.arxiv_2410_19102.isTimeAssignStep_unique`,
  `Papers.arxiv_2410_19102.isResetHelpStep_unique`,
  `Papers.arxiv_2410_19102.isOpDoneStep_unique`
* `Papers.arxiv_2410_19102.opTime_ne_iff` (Observation `observation:unique_timestamps`)
* `Papers.arxiv_2410_19102.respObj_time_only_reset`
  (Observation `observation:only_owner_changes_times_of_help_struct`, part 1)
* `Papers.arxiv_2410_19102.traceInv_holds`
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

universe u

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

/-! ### Step-extraction helpers, phase ordering, and operation-step uniqueness -/

/-- When `tr.steps k = some (.exec q done)`, `tr.states (k + 1)` equals `(stepFn hApply _ q).1`. -/
theorem trace_exec_eq {tr : Trace (P := P) T hApply} {k : ℕ} {q : P} {done : Bool}
    (hs : tr.steps k = some (.exec q done)) :
    tr.states (k + 1) = (stepFn hApply (tr.states k) q).1 := by
  have hv := tr.valid k
  rw [hs] at hv
  exact (congrArg Prod.fst hv.2).symm

/-- When `tr.steps k = some (.exec q done)`, `done = (stepFn hApply _ q).2`. -/
theorem trace_exec_done_eq {tr : Trace (P := P) T hApply} {k : ℕ} {q : P} {done : Bool}
    (hs : tr.steps k = some (.exec q done)) :
    done = (stepFn hApply (tr.states k) q).2 := by
  have hv := tr.valid k
  rw [hs] at hv
  exact (congrArg Prod.snd hv.2).symm

private def phaseRank : ProcPhase Q Op Resp P → ℕ
  | .idle => 0
  | .getTime _ => 1
  | .resetHelp _ _ => 2
  | .returnResp _ _ _ => 4
  | _ => 3

private def procKey (s : Config P Q Op Resp) (p : P) : ℕ × ℕ :=
  (s.completedCount p, phaseRank (s.threads p))

private def lexLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private def lexLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private theorem lexLe_refl (a : ℕ × ℕ) : lexLe a a := Or.inr ⟨rfl, le_rfl⟩

private theorem lexLe_trans {a b c : ℕ × ℕ} (h1 : lexLe a b) (h2 : lexLe b c) : lexLe a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.le_trans l1 l2⟩

private theorem lexLt_of_lexLt_of_lexLe {a b c : ℕ × ℕ} (h1 : lexLt a b) (h2 : lexLe b c) :
    lexLt a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_of_lt_of_le l1 l2⟩

private theorem lexLt_irrefl (a : ℕ × ℕ) : ¬ lexLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

private theorem stepFn_frame_other (s : Config P Q Op Resp) {p q : P} (hqp : q ≠ p) :
    (stepFn hApply s p).1.threads q = s.threads q ∧
      (stepFn hApply s p).1.completedCount q = s.completedCount q :=
  ⟨stepFn_threads_of_ne hApply s hqp, stepFn_completedCount_of_ne hApply s hqp⟩

private theorem stepFn_procKey_mono (s : Config P Q Op Resp) (p q : P) :
    lexLe (procKey s q) (procKey (stepFn hApply s p).1 q) := by
  by_cases hqp : q = p
  · subst hqp
    cases h : s.threads q
    · rw [stepFn_idle hApply h]; exact lexLe_refl _
    · rw [stepFn_getTime hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_resetHelp hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_loopCheck hApply h]
      cases (s.respObj q).resp <;>
        exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_readState hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rename_i st
      rw [stepFn_copyResp hApply h]
      cases st.roptr <;>
        exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_announceGCAS hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_readAnnounce hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_readHelp hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rename_i st ann hr
      rw [stepFn_checkHelp hApply h]
      split_ifs <;>
        exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rename_i st ann
      rw [stepFn_applyOp hApply h]
      cases ann.op <;>
        exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_stateCAS hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_announceCAS hApply h]
      exact Or.inr ⟨rfl, (by simp only [procKey, h, Function.update_self, phaseRank]; omega)⟩
    · rw [stepFn_returnResp hApply h]
      exact Or.inl (by simp only [procKey, Function.update_self]; omega)
  · obtain ⟨ht, hc⟩ := stepFn_frame_other (hApply := hApply) s hqp
    simp only [procKey, ht, hc]
    exact lexLe_refl _

private theorem trace_procKey_step (tr : Trace (P := P) T hApply) (k : ℕ) (p : P) :
    lexLe (procKey (tr.states k) p) (procKey (tr.states (k + 1)) p) := by
  have hv := tr.valid k
  cases hs : tr.steps k with
  | none => rw [hs] at hv; rw [hv]; exact lexLe_refl _
  | some lbl =>
    rw [hs] at hv
    cases lbl with
    | invoke q =>
      obtain ⟨hq, _, hst⟩ := hv
      rw [hst]
      by_cases hpq : p = q
      · subst hpq
        exact Or.inr ⟨rfl, (by simp only [procKey, hq, Function.update_self, phaseRank]; omega)⟩
      · simp only [procKey, Function.update_of_ne hpq]
        exact lexLe_refl _
    | exec q done =>
      rw [trace_exec_eq hs]
      exact stepFn_procKey_mono (tr.states k) q p

private theorem trace_procKey_mono (tr : Trace (P := P) T hApply) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (p : P) :
    lexLe (procKey (tr.states k₁) p) (procKey (tr.states k₂) p) := by
  induction k₂, hle using Nat.le_induction with
  | base => exact lexLe_refl _
  | succ m _ ih => exact lexLe_trans ih (trace_procKey_step tr m p)

/-- `completedCount p` is monotonically non-decreasing along any trace. -/
theorem completedCount_mono (tr : Trace (P := P) T hApply) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (p : P) :
    (tr.states k₁).completedCount p ≤ (tr.states k₂).completedCount p := by
  rcases trace_procKey_mono tr hle p with hlt | ⟨heq, _⟩
  · exact Nat.le_of_lt hlt
  · exact le_of_eq heq

private theorem trace_step_elim (tr : Trace (P := P) T hApply) (k : ℕ) {prop : Prop}
    (hnone : tr.states (k + 1) = tr.states k → prop)
    (hinv : ∀ q op, tr.steps k = some (.invoke q) → (tr.states k).threads q = .idle →
      tr.states (k + 1) =
        { tr.states k with
          threads := Function.update (tr.states k).threads q (.getTime op)
          history := (tr.states k).history ++ [.inv q () op] } → prop)
    (hexec : ∀ q done, tr.steps k = some (.exec q done) →
      tr.states (k + 1) = (stepFn hApply (tr.states k) q).1 → prop) : prop := by
  have hv := tr.valid k
  cases hs : tr.steps k with
  | none => rw [hs] at hv; exact hnone hv
  | some lbl =>
    rw [hs] at hv
    cases lbl with
    | invoke q => obtain ⟨hq, op, hst⟩ := hv; exact hinv q op hs hq hst
    | exec q done => exact hexec q done hs (trace_exec_eq hs)

/-- If step `k` does not execute `line:op_done` for `p`, then `completedCount p` is unchanged. -/
theorem completedCount_step_eq_of_ne_opDone (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (hno : ∀ r, ¬ IsOpDoneStep tr k ⟨p, (tr.states k).completedCount p⟩ r) :
    (tr.states (k + 1)).completedCount p = (tr.states k).completedCount p := by
  refine trace_step_elim tr k (fun h ↦ by rw [h]) (fun _ _ _ _ hst ↦ by rw [hst]) ?_
  intro q done hs hst
  rw [hst]
  by_cases hpq : p = q
  · subst hpq
    exact congrFun (stepFn_of_ne_returnResp hApply (tr.states k) p fun op t r hth ↦ by
      have hdone : done = true := by
        have hd := trace_exec_done_eq hs; rw [stepFn_returnResp hApply hth] at hd; exact hd
      subst hdone
      exact hno r ⟨hs, rfl, op, t, hth⟩).1 p
  · exact stepFn_completedCount_of_ne hApply (tr.states k) hpq

/-- At any step `k`, either `completedCount p` is unchanged, or step `k` is `IsOpDoneStep` for
`⟨p, completedCount p⟩` and increments `completedCount p` by `1`. -/
theorem completedCount_step_cases (tr : Trace (P := P) T hApply) (k : ℕ) (p : P) :
    (tr.states (k + 1)).completedCount p = (tr.states k).completedCount p ∨
      ∃ r, IsOpDoneStep tr k ⟨p, (tr.states k).completedCount p⟩ r ∧
        (tr.states (k + 1)).completedCount p = (tr.states k).completedCount p + 1 := by
  by_cases h : ∃ r, IsOpDoneStep tr k ⟨p, (tr.states k).completedCount p⟩ r
  · obtain ⟨r, hdone⟩ := h
    refine Or.inr ⟨r, hdone, ?_⟩
    obtain ⟨hstep, _, _, _, hth⟩ := hdone
    rw [trace_exec_eq hstep, stepFn_returnResp hApply hth]
    simp only [Function.update_self]
  · push Not at h
    exact Or.inl (completedCount_step_eq_of_ne_opDone tr k p h)

/-- Each operation execution `id` has at most one `line:op_start` invocation step. -/
theorem isInvokeStep_unique {tr : Trace (P := P) T hApply} {k₁ k₂ : ℕ} {id : OpId P} {op₁ op₂ : Op}
    (h1 : IsInvokeStep tr k₁ id op₁) (h2 : IsInvokeStep tr k₂ id op₂) :
    k₁ = k₂ ∧ op₁ = op₂ := by
  have hlt_contra : ∀ {a b : ℕ} {oa ob : Op},
      a < b → IsInvokeStep tr a id oa → IsInvokeStep tr b id ob → False := by
    intro a b oa ob hab ha hb
    have hva := tr.valid a; rw [ha.1] at hva
    have hvb := tr.valid b; rw [hb.1] at hvb
    obtain ⟨hidle, _, hst⟩ := hva
    have hstep_a : lexLt (procKey (tr.states a) id.proc) (procKey (tr.states (a + 1)) id.proc) :=
      Or.inr ⟨by rw [hst]; rfl,
        (by rw [hst]; simp only [procKey, hidle, Function.update_self, phaseRank]; omega)⟩
    have hlt := lexLt_of_lexLt_of_lexLe hstep_a
      (trace_procKey_mono tr (by omega : a + 1 ≤ b) id.proc)
    have hsame : procKey (tr.states a) id.proc = procKey (tr.states b) id.proc := by
      simp only [procKey, ha.2.1, hb.2.1, hidle, hvb.1]
    rw [hsame] at hlt
    exact lexLt_irrefl _ hlt
  have hk : k₁ = k₂ := by
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact False.elim (hlt_contra hlt h1 h2)
    · exact heq
    · exact False.elim (hlt_contra hgt h2 h1)
  subst hk
  exact ⟨rfl, by injection (h1.2.2.symm.trans h2.2.2)⟩

/-- Each operation execution `id` executes `line:time_assignment` at most once. -/
theorem isTimeAssignStep_unique {tr : Trace (P := P) T hApply} {k₁ k₂ : ℕ} {id : OpId P}
    (h1 : IsTimeAssignStep tr k₁ id) (h2 : IsTimeAssignStep tr k₂ id) : k₁ = k₂ := by
  have hlt_contra : ∀ {a b : ℕ},
      a < b → IsTimeAssignStep tr a id → IsTimeAssignStep tr b id → False := by
    intro a b hab ha hb
    obtain ⟨⟨⟨_, hst⟩, hca⟩, _, htha⟩ := ha
    obtain ⟨⟨_, hcb⟩, _, hthb⟩ := hb
    have hstep_a : lexLt (procKey (tr.states a) id.proc) (procKey (tr.states (a + 1)) id.proc) := by
      rw [trace_exec_eq hst, stepFn_getTime hApply htha]
      exact Or.inr ⟨rfl, (by simp only [procKey, htha, Function.update_self, phaseRank]; omega)⟩
    have hlt := lexLt_of_lexLt_of_lexLe hstep_a
      (trace_procKey_mono tr (by omega : a + 1 ≤ b) id.proc)
    have hsame : procKey (tr.states a) id.proc = procKey (tr.states b) id.proc := by
      simp only [procKey, hca, hcb, htha, hthb, phaseRank]
    rw [hsame] at hlt
    exact lexLt_irrefl _ hlt
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact False.elim (hlt_contra hlt h1 h2)
  · exact heq
  · exact False.elim (hlt_contra hgt h2 h1)

/-- Each operation execution `id` executes `line:reset_help_struct` at most once. -/
theorem isResetHelpStep_unique {tr : Trace (P := P) T hApply} {k₁ k₂ : ℕ} {id : OpId P}
    (h1 : IsResetHelpStep tr k₁ id) (h2 : IsResetHelpStep tr k₂ id) : k₁ = k₂ := by
  have hlt_contra : ∀ {a b : ℕ},
      a < b → IsResetHelpStep tr a id → IsResetHelpStep tr b id → False := by
    intro a b hab ha hb
    obtain ⟨⟨⟨_, hst⟩, hca⟩, _, _, htha⟩ := ha
    obtain ⟨⟨_, hcb⟩, _, _, hthb⟩ := hb
    have hstep_a : lexLt (procKey (tr.states a) id.proc) (procKey (tr.states (a + 1)) id.proc) := by
      rw [trace_exec_eq hst, stepFn_resetHelp hApply htha]
      exact Or.inr ⟨rfl, (by simp only [procKey, htha, Function.update_self, phaseRank]; omega)⟩
    have hlt := lexLt_of_lexLt_of_lexLe hstep_a
      (trace_procKey_mono tr (by omega : a + 1 ≤ b) id.proc)
    have hsame : procKey (tr.states a) id.proc = procKey (tr.states b) id.proc := by
      simp only [procKey, hca, hcb, htha, hthb, phaseRank]
    rw [hsame] at hlt
    exact lexLt_irrefl _ hlt
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact False.elim (hlt_contra hlt h1 h2)
  · exact heq
  · exact False.elim (hlt_contra hgt h2 h1)

/-- Each operation execution `id` executes `line:op_done` at most once. -/
theorem isOpDoneStep_unique {tr : Trace (P := P) T hApply} {k₁ k₂ : ℕ} {id : OpId P}
    {r₁ r₂ : Resp} (h1 : IsOpDoneStep tr k₁ id r₁) (h2 : IsOpDoneStep tr k₂ id r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have hlt_contra : ∀ {a b : ℕ} {ra rb : Resp},
      a < b → IsOpDoneStep tr a id ra → IsOpDoneStep tr b id rb → False := by
    intro a b ra rb hab ha hb
    obtain ⟨hsa, hca, _, _, htha⟩ := ha
    have hca1 : (tr.states (a + 1)).completedCount id.proc = id.idx + 1 := by
      rw [trace_exec_eq hsa, stepFn_returnResp hApply htha]; simp only [Function.update_self, hca]
    have hmono := completedCount_mono tr (by omega : a + 1 ≤ b) id.proc
    rw [hca1, hb.2.1] at hmono
    omega
  have hk : k₁ = k₂ := by
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact False.elim (hlt_contra hlt h1 h2)
    · exact heq
    · exact False.elim (hlt_contra hgt h2 h1)
  subst hk
  obtain ⟨_, _, _, _, hth1⟩ := h1
  obtain ⟨_, _, _, _, hth2⟩ := h2
  exact ⟨rfl, by injection (hth1.symm.trans hth2)⟩

/-- After `IsOpDoneStep tr k id r`, `id.idx < (tr.states t).completedCount id.proc` for `t > k`. -/
theorem completedCount_gt_of_opDone {tr : Trace (P := P) T hApply} {k t : ℕ} {id : OpId P}
    {r : Resp} (hd : IsOpDoneStep tr k id r) (hlt : k < t) :
    id.idx < (tr.states t).completedCount id.proc := by
  obtain ⟨hs, hc, _, _, hth⟩ := hd
  have hc1 : (tr.states (k + 1)).completedCount id.proc = id.idx + 1 := by
    rw [trace_exec_eq hs, stepFn_returnResp hApply hth]; simp only [Function.update_self, hc]
  have hmono := completedCount_mono tr (by omega : k + 1 ≤ t) id.proc
  omega

/-- After `line:op_done` for `id`, process `p(id)` takes no further step in `DoOp(id)`. -/
theorem not_isExecStepOf_after_opDone {tr : Trace (P := P) T hApply} {k k' : ℕ} {id : OpId P}
    {r : Resp} (hd : IsOpDoneStep tr k id r) (hlt : k < k') :
    ¬ IsExecStepOf tr k' id := by
  intro hex
  have hgt := completedCount_gt_of_opDone hd hlt
  rw [hex.2] at hgt
  omega

/-- Whenever `id` executes `line:time_assignment` at step `k`, its timestamp `opTime tr (.real id)`
equals `(tr.states k).clock`. -/
theorem opTime_of_isTimeAssignStep {tr : Trace (P := P) T hApply} {k : ℕ} {id : OpId P}
    (hk : IsTimeAssignStep tr k id) :
    opTime tr (.real id) = ((tr.states k).clock : WithTop ℕ) :=
  opTime_eq_clock_of_unique hk fun _ h' ↦ isTimeAssignStep_unique h' hk

/-! ### Clock monotonicity and Observation `observation:unique_timestamps` -/

/-- At each step `k`, either `clock` is unchanged or step `k` executes `line:time_assignment`
and increments `clock` by `1`. -/
theorem clock_step_cases (tr : Trace (P := P) T hApply) (k : ℕ) :
    (tr.states (k + 1)).clock = (tr.states k).clock ∨
      ∃ id : OpId P, IsTimeAssignStep tr k id ∧
        (tr.states (k + 1)).clock = (tr.states k).clock + 1 := by
  refine trace_step_elim tr k (fun h ↦ Or.inl (congrArg Config.clock h))
    (fun _ _ _ _ hst ↦ Or.inl (by rw [hst])) ?_
  intro q done hs hst
  rw [hst]
  by_cases hgt : ∃ op, (tr.states k).threads q = .getTime op
  · obtain ⟨op, hth⟩ := hgt
    exact Or.inr ⟨⟨q, (tr.states k).completedCount q⟩, ⟨⟨⟨done, hs⟩, rfl⟩, op, hth⟩,
      by rw [stepFn_getTime hApply hth]⟩
  · push Not at hgt
    exact Or.inl (stepFn_clock_of_ne_getTime hApply (tr.states k) q hgt)

/-- `clock` is monotonically non-decreasing along any trace. -/
theorem clock_mono (tr : Trace (P := P) T hApply) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (tr.states k₁).clock ≤ (tr.states k₂).clock := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rcases clock_step_cases tr m with heq | ⟨_, _, hsucc⟩ <;> omega

/-- `clock` is always at least `1` (since `C` starts at `1`). -/
theorem clock_pos (tr : Trace (P := P) T hApply) (t : ℕ) :
    1 ≤ (tr.states t).clock := by
  have h0 : (tr.states 0).clock = 1 := by rw [tr.states_zero]; rfl
  have hm := clock_mono tr (Nat.zero_le t)
  omega

/-- If step `k` executes `line:time_assignment`, `clock` strictly increases at every `t > k`. -/
theorem clock_lt_of_timeAssign {tr : Trace (P := P) T hApply} {k t : ℕ} {id : OpId P}
    (hk : IsTimeAssignStep tr k id) (hlt : k < t) :
    (tr.states k).clock < (tr.states t).clock := by
  obtain ⟨⟨⟨_, hs⟩, _⟩, _, hth⟩ := hk
  have hc1 : (tr.states (k + 1)).clock = (tr.states k).clock + 1 := by
    rw [trace_exec_eq hs, stepFn_getTime hApply hth]
  have hm := clock_mono tr (by omega : k + 1 ≤ t)
  omega

/-- Every finite timestamp of a real operation execution is at least `1`. -/
theorem opTime_pos_of_real {tr : Trace (P := P) T hApply} {id : OpId P} {ts : ℕ}
    (ht : opTime tr (.real id) = (ts : WithTop ℕ)) : 1 ≤ ts := by
  obtain ⟨k, hk⟩ := exists_timeAssign_of_opTime_ne_top (ht ▸ WithTop.coe_ne_top)
  have hck := opTime_of_isTimeAssignStep hk
  rw [ht] at hck
  have heq : ts = (tr.states k).clock := WithTop.coe_injective hck
  rw [heq]
  exact clock_pos tr k

/-- **Observation (`observation:unique_timestamps`)**: For all operations `o` and `o'`, if
`t(o) ≠ ∞` and `t(o') ≠ ∞` then `o ≠ o'` iff `t(o) ≠ t(o')`. -/
theorem opTime_ne_iff (tr : Trace (P := P) T hApply) {o₁ o₂ : OpExec P}
    (h₁ : opTime tr o₁ ≠ ⊤) (h₂ : opTime tr o₂ ≠ ⊤) :
    o₁ ≠ o₂ ↔ opTime tr o₁ ≠ opTime tr o₂ := by
  constructor
  · intro hne ht
    cases o₁ with
    | noop =>
      cases o₂ with
      | noop => exact hne rfl
      | real id₂ =>
        rw [opTime_noop] at ht
        have hpos := opTime_pos_of_real ht.symm
        omega
    | real id₁ =>
      cases o₂ with
      | noop =>
        rw [opTime_noop] at ht
        have hpos := opTime_pos_of_real ht
        omega
      | real id₂ =>
        obtain ⟨k₁, hk₁⟩ := exists_timeAssign_of_opTime_ne_top h₁
        obtain ⟨k₂, hk₂⟩ := exists_timeAssign_of_opTime_ne_top h₂
        rw [opTime_of_isTimeAssignStep hk₁, opTime_of_isTimeAssignStep hk₂] at ht
        have hck : (tr.states k₁).clock = (tr.states k₂).clock := WithTop.coe_injective ht
        have hk_eq : k₁ = k₂ := by
          rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · have := clock_lt_of_timeAssign hk₁ hlt; omega
          · exact heq
          · have := clock_lt_of_timeAssign hk₂ hgt; omega
        subst hk_eq
        obtain ⟨⟨⟨d₁, hs₁⟩, hc₁⟩, _, _⟩ := hk₁
        obtain ⟨⟨⟨d₂, hs₂⟩, hc₂⟩, _, _⟩ := hk₂
        have hlbl : StepLabel.exec id₁.proc d₁ = StepLabel.exec id₂.proc d₂ :=
          Option.some.inj (hs₁.symm.trans hs₂)
        have hp : id₁.proc = id₂.proc := by injection hlbl
        exact hne (congrArg OpExec.real (OpId.ext hp (by rw [← hc₁, ← hc₂, hp])))
  · intro hne heq
    exact hne (congrArg (opTime tr) heq)

/-- Injectivity of `opTime` on operations with finite timestamps. -/
theorem opTime_injective {tr : Trace (P := P) T hApply} {o₁ o₂ : OpExec P} {ts : ℕ}
    (h₁ : opTime tr o₁ = (ts : WithTop ℕ)) (h₂ : opTime tr o₂ = (ts : WithTop ℕ)) :
    o₁ = o₂ := by
  by_contra hne
  exact ((opTime_ne_iff tr (h₁ ▸ WithTop.coe_ne_top) (h₂ ▸ WithTop.coe_ne_top)).mp hne)
    (h₁.trans h₂.symm)

/-! ### Master inductive trace invariant -/

/-- Well-formedness of an announce entry `ann` at time `t` in trace `tr`. -/
@[expose]
def ValidAnnounce (tr : Trace (P := P) T hApply) (t : ℕ) (ann : AnnounceEntry Op P) : Prop :=
  ann = ⟨0, none, .noop⟩ ∨
    ∃ (id : OpId P) (op : Op),
      opTime tr (.real id) = (ann.time : WithTop ℕ) ∧
      ann.op = some op ∧
      ann.roptr = .proc id.proc ∧
      (∃ k_inv < t, IsInvokeStep tr k_inv id op) ∧
      (∃ k_rst < t, IsResetHelpStep tr k_rst id)

/-- Well-formedness of a state entry `st` at time `t` in trace `tr`. -/
@[expose]
def ValidState (tr : Trace (P := P) T hApply) (t : ℕ) (st : StateEntry Q Resp P) : Prop :=
  st = ⟨0, T.init, .bot, .noop⟩ ∨
    ∃ (id : OpId P) (op : Op) (r : Resp) (p : P) (stPrev : StateEntry Q Resp P)
      (ann : AnnounceEntry Op P) (k : ℕ),
      k < t ∧
      IsStateCASSuccStep tr k p stPrev ann st.state (.val r) ∧
      opTime tr (.real id) = (st.time : WithTop ℕ) ∧
      st.resp = .val r ∧
      st.roptr = .proc id.proc ∧
      ann = ⟨st.time, some op, .proc id.proc⟩ ∧
      (∃ k_inv < k, IsInvokeStep tr k_inv id op)

/-- Well-formedness of process `p`'s response object `re = R_p` at time `t`. -/
@[expose]
def ValidRespEntry (tr : Trace (P := P) T hApply) (t : ℕ) (p : P) (re : RespEntry Resp) : Prop :=
  re.time < (tr.states t).clock ∧
  re.resp ≠ .bot ∧
  (re.time = 0 → re.resp = .null) ∧
  (0 < re.time → ∃ id : OpId P, id.proc = p ∧ opTime tr (.real id) = (re.time : WithTop ℕ) ∧
    (∃ k_rst < t, IsResetHelpStep tr k_rst id) ∧ id.idx ≤ (tr.states t).completedCount p) ∧
  (∀ r : Resp, re.resp = .val r →
    ∃ (q : P) (st : StateEntry Q Resp P) (k_cp : ℕ),
      k_cp < t ∧ IsCopyRespStep tr k_cp q st ∧
      st.time = re.time ∧ st.roptr = .proc p ∧ st.resp = .val r ∧ ValidState tr k_cp st)

/-- Common invariant shared by all loop phases of `p` after `line:reset_help_struct`. -/
@[expose]
def LoopInv (tr : Trace (P := P) T hApply) (t : ℕ) (p : P) (op : Op) (ts : ℕ) : Prop :=
  let id : OpId P := ⟨p, (tr.states t).completedCount p⟩
  (∃ k_inv < t, IsInvokeStep tr k_inv id op) ∧
  opTime tr (.real id) = (ts : WithTop ℕ) ∧
  ts < (tr.states t).clock ∧
  (∃ k_rst < t, IsResetHelpStep tr k_rst id) ∧
  ((tr.states t).respObj p).time = ts

/-- Per-process local phase invariant linking local variables to earlier shared-memory steps. -/
@[expose]
def ValidPhase (tr : Trace (P := P) T hApply) (t : ℕ) (p : P) : Prop :=
  let id : OpId P := ⟨p, (tr.states t).completedCount p⟩
  match (tr.states t).threads p with
  | .idle => True
  | .getTime op => ∃ k_inv < t, IsInvokeStep tr k_inv id op
  | .resetHelp op ts =>
    (∃ k_inv < t, IsInvokeStep tr k_inv id op) ∧
    opTime tr (.real id) = (ts : WithTop ℕ) ∧
    ts < (tr.states t).clock ∧
    ((tr.states t).respObj p).time < ts
  | .loopCheck op ts => LoopInv tr t p op ts
  | .readState op ts => LoopInv tr t p op ts
  | .copyResp op ts st =>
    LoopInv tr t p op ts ∧
    ∃ k_rs < t, IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st
  | .announceGCAS op ts st =>
    LoopInv tr t p op ts ∧
    ∃ k_rs k_cp, k_rs < k_cp ∧ k_cp < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st
  | .readAnnounce op ts st =>
    LoopInv tr t p op ts ∧
    ∃ k_rs k_cp, k_rs < k_cp ∧ k_cp < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st
  | .readHelp op ts st ann =>
    LoopInv tr t p op ts ∧
    ∃ k_rs k_cp k_ra, k_rs < k_cp ∧ k_cp < k_ra ∧ k_ra < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st ∧
      IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
      ValidAnnounce tr k_ra ann
  | .checkHelp op ts st ann hr =>
    LoopInv tr t p op ts ∧
    ∃ k_rs k_cp k_ra k_rh, k_rs < k_cp ∧ k_cp < k_ra ∧ k_ra < k_rh ∧ k_rh < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st ∧
      IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
      ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
      (tr.states k_rh).readRespPtr ann.roptr = hr
  | .applyOp op ts st ann =>
    LoopInv tr t p op ts ∧
    ∃ k_rs k_cp k_ra k_rh, k_rs < k_cp ∧ k_cp < k_ra ∧ k_ra < k_rh ∧ k_rh < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st ∧
      IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
      ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
      (tr.states k_rh).readRespPtr ann.roptr = ⟨ann.time, .null⟩
  | .stateCAS op ts st ann newState newResp =>
    LoopInv tr t p op ts ∧
    (∃ k_rs k_cp k_ra k_rh, k_rs < k_cp ∧ k_cp < k_ra ∧ k_ra < k_rh ∧ k_rh < t ∧
      IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
      ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st ∧
      IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
      ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
      (tr.states k_rh).readRespPtr ann.roptr = ⟨ann.time, .null⟩) ∧
    ∃ (op' : Op) (r' : Resp),
      ann.op = some op' ∧ newResp = .val r' ∧ hApply.apply op' st.state = (newState, r')
  | .announceCAS op ts ann =>
    LoopInv tr t p op ts ∧
    ∃ k_ra k_rh, k_ra < k_rh ∧ k_rh < t ∧
      IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
      ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
      (tr.states k_rh).readRespPtr ann.roptr ≠ ⟨ann.time, .null⟩
  | .returnResp op ts r =>
    LoopInv tr t p op ts ∧
    ∃ k_lc < t, IsLoopCheckStep tr k_lc id ∧ (tr.states k_lc).respObj p = ⟨ts, .val r⟩

/-- Semantic projection of `ValidPhase` at `resetHelp`. -/
theorem validPhase_resetHelp {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    (h : ValidPhase tr t p) (hth : (tr.states t).threads p = .resetHelp op ts) :
    let id : OpId P := ⟨p, (tr.states t).completedCount p⟩
    (∃ k_inv < t, IsInvokeStep tr k_inv id op) ∧
      opTime tr (.real id) = (ts : WithTop ℕ) ∧
      ts < (tr.states t).clock ∧
      ((tr.states t).respObj p).time < ts := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `loopCheck`. -/
theorem validPhase_loopCheck {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    (h : ValidPhase tr t p) (hth : (tr.states t).threads p = .loopCheck op ts) :
    LoopInv tr t p op ts := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `copyResp`. -/
theorem validPhase_copyResp {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    {st : StateEntry Q Resp P} (h : ValidPhase tr t p)
    (hth : (tr.states t).threads p = .copyResp op ts st) :
    LoopInv tr t p op ts ∧
      ∃ k_rs < t, IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
        ValidState tr k_rs st := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `announceGCAS`. -/
theorem validPhase_announceGCAS {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    {st : StateEntry Q Resp P} (h : ValidPhase tr t p)
    (hth : (tr.states t).threads p = .announceGCAS op ts st) :
    LoopInv tr t p op ts ∧
      ∃ k_rs k_cp, k_rs < k_cp ∧ k_cp < t ∧
        IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
        ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `stateCAS`. -/
theorem validPhase_stateCAS {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P} {ns : Q} {nr : RespVal Resp}
    (h : ValidPhase tr t p) (hth : (tr.states t).threads p = .stateCAS op ts st ann ns nr) :
    LoopInv tr t p op ts ∧
      (∃ k_rs k_cp k_ra k_rh, k_rs < k_cp ∧ k_cp < k_ra ∧ k_ra < k_rh ∧ k_rh < t ∧
        IsReadStateStep tr k_rs p ∧ (tr.states k_rs).stateObj = st ∧
        ValidState tr k_rs st ∧ IsCopyRespStep tr k_cp p st ∧
        IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
        ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
        (tr.states k_rh).readRespPtr ann.roptr = ⟨ann.time, .null⟩) ∧
      ∃ (op' : Op) (r' : Resp),
        ann.op = some op' ∧ nr = .val r' ∧ hApply.apply op' st.state = (ns, r') := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `announceCAS`. -/
theorem validPhase_announceCAS {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    {ann : AnnounceEntry Op P} (h : ValidPhase tr t p)
    (hth : (tr.states t).threads p = .announceCAS op ts ann) :
    LoopInv tr t p op ts ∧
      ∃ k_ra k_rh, k_ra < k_rh ∧ k_rh < t ∧
        IsReadAnnounceStep tr k_ra p ∧ (tr.states k_ra).announceObj = ann ∧
        ValidAnnounce tr k_ra ann ∧ IsReadHelpStep tr k_rh p ann ∧
        (tr.states k_rh).readRespPtr ann.roptr ≠ ⟨ann.time, .null⟩ := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Semantic projection of `ValidPhase` at `returnResp`. -/
theorem validPhase_returnResp {tr : Trace (P := P) T hApply} {t : ℕ} {p : P} {op : Op} {ts : ℕ}
    {r : Resp} (h : ValidPhase tr t p) (hth : (tr.states t).threads p = .returnResp op ts r) :
    let id : OpId P := ⟨p, (tr.states t).completedCount p⟩
    LoopInv tr t p op ts ∧
      ∃ k_lc < t, IsLoopCheckStep tr k_lc id ∧ (tr.states k_lc).respObj p = ⟨ts, .val r⟩ := by
  unfold ValidPhase at h; simpa only [hth] using h

/-- Every non-`idle` phase has an earlier invocation step for `⟨p, completedCount p⟩`. -/
theorem validPhase_exists_invoke {tr : Trace (P := P) T hApply} {t : ℕ} {p : P}
    (h : ValidPhase tr t p) (hact : (tr.states t).threads p ≠ .idle) :
    ∃ k_inv < t, ∃ op, IsInvokeStep tr k_inv ⟨p, (tr.states t).completedCount p⟩ op := by
  unfold ValidPhase at h
  cases hth : (tr.states t).threads p <;> simp only [hth] at h
  · exact absurd hth hact
  · obtain ⟨k, hk, hi⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨k, hk, hi⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨k, hk, hi⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨k, hk, hi⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩
  · obtain ⟨⟨⟨k, hk, hi⟩, _⟩, _⟩ := h; exact ⟨k, hk, _, hi⟩

/-- Every non-`idle` phase past `getTime` and `resetHelp` satisfies `LoopInv`. -/
theorem validPhase_exists_resetHelp {tr : Trace (P := P) T hApply} {t : ℕ} {p : P}
    (h : ValidPhase tr t p) (h1 : (tr.states t).threads p ≠ .idle)
    (h2 : ∀ op, (tr.states t).threads p ≠ .getTime op)
    (h3 : ∀ op ts, (tr.states t).threads p ≠ .resetHelp op ts) :
    ∃ k_rst < t, IsResetHelpStep tr k_rst ⟨p, (tr.states t).completedCount p⟩ := by
  unfold ValidPhase at h
  cases hth : (tr.states t).threads p <;> simp only [hth] at h
  · exact absurd hth h1
  · exact absurd hth (h2 _)
  · exact absurd hth (h3 _ _)
  · exact h.2.2.2.1
  · exact h.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.1

/-- Combined inductive trace invariant at time `t`. -/
structure TraceInv (tr : Trace (P := P) T hApply) (t : ℕ) : Prop where
  /-- The shared announce object `A` is well-formed at time `t`. -/
  announce_valid : ValidAnnounce tr t (tr.states t).announceObj
  /-- The shared state object `S` is well-formed at time `t`. -/
  state_valid : ValidState tr t (tr.states t).stateObj
  /-- Every process's response object `R_p` is well-formed at time `t`. -/
  respObj_valid : ∀ p, ValidRespEntry tr t p ((tr.states t).respObj p)
  /-- Every process's local phase satisfies `ValidPhase` at time `t`. -/
  phase_valid : ∀ p, ValidPhase tr t p
  /-- The external history is well-formed at time `t`. -/
  history_wf : History.WellFormed (tr.states t).history
  /-- The length of `H | p` matches `2 * completedCount p` (+ 1 when active). -/
  history_len : ∀ p,
    (History.procSubhistory (tr.states t).history p).length =
      if (tr.states t).threads p = .idle then 2 * (tr.states t).completedCount p
      else 2 * (tr.states t).completedCount p + 1

private theorem validAnnounce_mono {tr : Trace (P := P) T hApply} {t₁ t₂ : ℕ}
    {ann : AnnounceEntry Op P} (h : ValidAnnounce tr t₁ ann) (hle : t₁ ≤ t₂) :
    ValidAnnounce tr t₂ ann := by
  rcases h with rfl | ⟨id, op, ht, hop, hptr, ⟨ki, hki, hinv⟩, ⟨kr, hkr, hrst⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨id, op, ht, hop, hptr, ⟨ki, Nat.lt_of_lt_of_le hki hle, hinv⟩,
      ⟨kr, Nat.lt_of_lt_of_le hkr hle, hrst⟩⟩

private theorem validState_mono {tr : Trace (P := P) T hApply} {t₁ t₂ : ℕ}
    {st : StateEntry Q Resp P} (h : ValidState tr t₁ st) (hle : t₁ ≤ t₂) :
    ValidState tr t₂ st := by
  rcases h with rfl | ⟨id, op, r, p, stP, ann, k, hk, hsc, ht, hr, hptr, hann, hinv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨id, op, r, p, stP, ann, k, Nat.lt_of_lt_of_le hk hle, hsc, ht, hr, hptr,
      hann, hinv⟩

private theorem validRespEntry_mono {tr : Trace (P := P) T hApply} {t₁ t₂ : ℕ}
    {p : P} {re : RespEntry Resp} (h : ValidRespEntry tr t₁ p re) (hle : t₁ ≤ t₂) :
    ValidRespEntry tr t₂ p re := by
  obtain ⟨hclk, hnb, h0, hpos, hval⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hclk (clock_mono tr hle), hnb, h0, ?_, ?_⟩
  · intro hp
    obtain ⟨id, hproc, ht, ⟨kr, hkr, hrst⟩, hle'⟩ := hpos hp
    exact ⟨id, hproc, ht, ⟨kr, Nat.lt_of_lt_of_le hkr hle, hrst⟩,
      Nat.le_trans hle' (completedCount_mono tr hle p)⟩
  · intro r hr
    obtain ⟨q, st, kcp, hkcp, hcp, hst, hptr, hsr, hvs⟩ := hval r hr
    exact ⟨q, st, kcp, Nat.lt_of_lt_of_le hkcp hle, hcp, hst, hptr, hsr, hvs⟩

/-- At step `k`, `(s.respObj p).time` can only change if `p` executes `line:reset_help_struct`. -/
theorem respObj_time_eq_of_ne_resetHelp (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (hno : ¬ IsResetHelpStep tr k ⟨p, (tr.states k).completedCount p⟩) :
    ((tr.states (k + 1)).respObj p).time = ((tr.states k).respObj p).time := by
  refine trace_step_elim tr k (fun h ↦ by rw [h]) (fun _ _ _ _ hst ↦ by rw [hst]) ?_
  intro q done hs hst
  rw [hst]
  exact stepFn_respObj_time_of_ne_resetHelp hApply (tr.states k) p q fun hpq op t hth ↦ by
    subst hpq
    exact hno ⟨⟨⟨done, hs⟩, rfl⟩, op, t, hth⟩

/-- **Observation (`observation:only_owner_changes_times_of_help_struct`, part 1)**:
`R_p.time` only changes when `p` executes `line:reset_help_struct`. -/
theorem respObj_time_only_reset (tr : Trace (P := P) T hApply) {k : ℕ} {p : P}
    (hchg : ((tr.states (k + 1)).respObj p).time ≠ ((tr.states k).respObj p).time) :
    IsResetHelpStep tr k ⟨p, (tr.states k).completedCount p⟩ := by
  by_contra hno
  exact hchg (respObj_time_eq_of_ne_resetHelp tr k p hno)

private theorem loopInv_preserve {tr : Trace (P := P) T hApply} {k : ℕ} {p : P} {op : Op} {ts : ℕ}
    (h : LoopInv tr k p op ts)
    (hcc : (tr.states (k + 1)).completedCount p = (tr.states k).completedCount p)
    (hrt : ((tr.states (k + 1)).respObj p).time = ((tr.states k).respObj p).time) :
    LoopInv tr (k + 1) p op ts := by
  obtain ⟨⟨ki, hki, hinv⟩, ht, hclk, ⟨kr, hkr, hrst⟩, hrp⟩ := h
  refine ⟨⟨ki, Nat.lt_succ_of_lt hki, ?_⟩, ?_,
    Nat.lt_of_lt_of_le hclk (clock_mono tr (Nat.le_succ k)),
    ⟨kr, Nat.lt_succ_of_lt hkr, ?_⟩, hrt.trans hrp⟩
  · simpa only [hcc] using hinv
  · simpa only [hcc] using ht
  · simpa only [hcc] using hrst

private theorem validPhase_preserve_other {tr : Trace (P := P) T hApply} {k : ℕ} {p : P}
    (h : ValidPhase tr k p)
    (hth : (tr.states (k + 1)).threads p = (tr.states k).threads p)
    (hcc : (tr.states (k + 1)).completedCount p = (tr.states k).completedCount p)
    (hrt : ((tr.states (k + 1)).respObj p).time = ((tr.states k).respObj p).time) :
    ValidPhase tr (k + 1) p := by
  unfold ValidPhase at h ⊢
  rw [hth]
  cases hph : (tr.states k).threads p with
  | idle => trivial
  | getTime op =>
    simp only [hph] at h
    obtain ⟨ki, hki, hinv⟩ := h
    exact ⟨ki, Nat.lt_succ_of_lt hki, by simpa only [hcc] using hinv⟩
  | resetHelp op ts =>
    simp only [hph] at h
    obtain ⟨⟨ki, hki, hinv⟩, ht, hclk, hlt⟩ := h
    exact ⟨⟨ki, Nat.lt_succ_of_lt hki, by simpa only [hcc] using hinv⟩,
      by simpa only [hcc] using ht,
      Nat.lt_of_lt_of_le hclk (clock_mono tr (Nat.le_succ k)), hrt.symm ▸ hlt⟩
  | loopCheck op ts => simp only [hph] at h; exact loopInv_preserve h hcc hrt
  | readState op ts => simp only [hph] at h; exact loopInv_preserve h hcc hrt
  | copyResp op ts st =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, hkrs, h1, h2, h3⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, Nat.lt_succ_of_lt hkrs, h1, h2, h3⟩
  | announceGCAS op ts st =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, k_cp, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, k_cp, h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6⟩
  | readAnnounce op ts st =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, k_cp, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, k_cp, h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6⟩
  | readHelp op ts st ann =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, k_cp, k_ra, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, k_cp, k_ra, h1, h2, Nat.lt_succ_of_lt h3,
      h4, h5, h6, h7, h8, h9, h10⟩
  | checkHelp op ts st ann hr =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, k_cp, k_ra, k_rh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, k_cp, k_ra, k_rh, h1, h2, h3,
      Nat.lt_succ_of_lt h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  | applyOp op ts st ann =>
    simp only [hph] at h
    obtain ⟨hl, k_rs, k_cp, k_ra, k_rh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_rs, k_cp, k_ra, k_rh, h1, h2, h3,
      Nat.lt_succ_of_lt h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  | stateCAS op ts st ann ns nr =>
    simp only [hph] at h
    obtain ⟨hl, ⟨k_rs, k_cp, k_ra, k_rh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩,
      hap⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt,
      ⟨k_rs, k_cp, k_ra, k_rh, h1, h2, h3, Nat.lt_succ_of_lt h4,
        h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hap⟩
  | announceCAS op ts ann =>
    simp only [hph] at h
    obtain ⟨hl, k_ra, k_rh, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_ra, k_rh, h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, h7⟩
  | returnResp op ts r =>
    simp only [hph] at h
    obtain ⟨hl, k_lc, hklc, hlc, hro⟩ := h
    exact ⟨loopInv_preserve hl hcc hrt, k_lc, Nat.lt_succ_of_lt hklc,
      by simpa only [hcc] using hlc, hro⟩

private theorem traceInv_of_active_exec (tr : Trace (P := P) T hApply) {k : ℕ} {q : P}
    (ih : TraceInv tr k)
    (hcc : (tr.states (k + 1)).completedCount = (tr.states k).completedCount)
    (hhist : (tr.states (k + 1)).history = (tr.states k).history)
    (hq_old : (tr.states k).threads q ≠ .idle)
    (hq_new : (tr.states (k + 1)).threads q ≠ .idle)
    (hth_other : ∀ p, p ≠ q → (tr.states (k + 1)).threads p = (tr.states k).threads p)
    (hrt_other : ∀ p, p ≠ q →
      ((tr.states (k + 1)).respObj p).time = ((tr.states k).respObj p).time)
    (hann : ValidAnnounce tr (k + 1) (tr.states (k + 1)).announceObj)
    (hstate : ValidState tr (k + 1) (tr.states (k + 1)).stateObj)
    (hresp : ∀ p, ValidRespEntry tr (k + 1) p ((tr.states (k + 1)).respObj p))
    (hph_q : ValidPhase tr (k + 1) q) :
    TraceInv tr (k + 1) where
  announce_valid := hann
  state_valid := hstate
  respObj_valid := hresp
  phase_valid := fun p ↦ by
    by_cases hpq : p = q
    · subst hpq; exact hph_q
    · exact validPhase_preserve_other (ih.phase_valid p) (hth_other p hpq)
        (congrFun hcc p) (hrt_other p hpq)
  history_wf := by rw [hhist]; exact ih.history_wf
  history_len := fun p ↦ by
    rw [hhist, hcc]
    by_cases hpq : p = q
    · subst hpq
      have hl := ih.history_len p
      simp only [hq_old, ↓reduceIte] at hl
      simp only [hq_new, ↓reduceIte, hl]
    · rw [hth_other p hpq]; exact ih.history_len p

private theorem isSequential_append_inv_of_even {P' Op' Resp' : Type u}
    {H : History P' (fun _ : Unit ↦ Op') (fun _ : Unit ↦ Resp')}
    (hseq : History.IsSequential H) (hev : H.length % 2 = 0) (p : P') (op : Op') :
    History.IsSequential (H ++ [.inv p () op]) := by
  obtain ⟨cs, rfl⟩ := History.exists_calls_of_isSequential_even hseq hev
  exact History.isSequential_flatMap_toEvents_append_inv cs p () op

private theorem isSequential_append_resp_of_odd {P' Op' Resp' : Type u}
    {H : History P' (fun _ : Unit ↦ Op') (fun _ : Unit ↦ Resp')}
    (hseq : History.IsSequential H) (hodd : H.length % 2 = 1)
    {p : P'} (hproc : ∀ e ∈ H, e.proc = p) (r : Resp') :
    History.IsSequential (H ++ [.resp p () r]) := by
  rcases History.isSequential_decomp hseq with ⟨cs, rfl⟩ | ⟨cs, q, u, op, rfl⟩
  · rw [History.length_flatMap_toEvents] at hodd; omega
  · cases u
    have hqp : q = p := hproc _ (List.mem_append_right _ List.mem_cons_self)
    subst hqp
    have h := History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
      (by rw [History.length_flatMap_toEvents]; omega) q () op r
    simpa only [List.append_assoc, List.singleton_append] using h

private theorem traceInv_zero (tr : Trace (P := P) T hApply) : TraceInv tr 0 where
  announce_valid := Or.inl (by rw [tr.states_zero]; rfl)
  state_valid := Or.inl (by rw [tr.states_zero]; rfl)
  respObj_valid := fun _ ↦ by
    unfold ValidRespEntry
    rw [tr.states_zero]
    exact ⟨by simp only [initConfig_respObj, initConfig_clock]; omega,
      (fun h ↦ nomatch h), (fun _ ↦ rfl),
      (fun h ↦ by simp only [initConfig_respObj] at h; omega), (fun _ h ↦ nomatch h)⟩
  phase_valid := fun _ ↦ by unfold ValidPhase; rw [tr.states_zero]; trivial
  history_wf := by rw [tr.states_zero]; exact History.wellFormed_nil
  history_len := fun _ ↦ by
    rw [tr.states_zero]
    simp only [initConfig_history, initConfig_threads, initConfig_completedCount,
      History.procSubhistory_nil, List.length_nil, ↓reduceIte, Nat.mul_zero]

private theorem traceInv_step (tr : Trace (P := P) T hApply) (k : ℕ) (ih : TraceInv tr k) :
    TraceInv tr (k + 1) := by
  have hv := tr.valid k
  cases hs : tr.steps k with
  | none =>
    rw [hs] at hv
    refine ⟨by rw [hv]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k),
      by rw [hv]; exact validState_mono ih.state_valid (Nat.le_succ k),
      fun p ↦ by rw [hv]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k),
      fun p ↦ validPhase_preserve_other (ih.phase_valid p)
        (congrArg (fun s ↦ s.threads p) hv) (congrArg (fun s ↦ s.completedCount p) hv)
        (congrArg (fun s ↦ (s.respObj p).time) hv),
      by rw [hv]; exact ih.history_wf, fun p ↦ by rw [hv]; exact ih.history_len p⟩
  | some lbl =>
    rw [hs] at hv
    cases lbl with
    | invoke q =>
      obtain ⟨hq_idle, op, hst⟩ := hv
      refine ⟨by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k),
        by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k),
        fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k),
        fun p ↦ ?_, ?_, ?_⟩
      · by_cases hpq : p = q
        · subst hpq
          unfold ValidPhase; rw [hst]; simp only [Function.update_self]
          exact ⟨k, Nat.lt_succ_self k, hs, rfl, by rw [hst]; simp⟩
        · exact validPhase_preserve_other (ih.phase_valid p)
            (by rw [hst]; simp [Function.update_of_ne hpq]) (by rw [hst]) (by rw [hst])
      · rw [hst]; intro p
        simp only [History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv]
        by_cases hpq : q = p
        · subst hpq
          simp only [↓reduceIte]
          have hlen := ih.history_len q; simp only [hq_idle, ↓reduceIte] at hlen
          exact isSequential_append_inv_of_even (ih.history_wf q) (by omega) q op
        · simp only [hpq, ↓reduceIte, List.append_nil]; exact ih.history_wf p
      · intro p; rw [hst]
        simp only [History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv]
        by_cases hpq : p = q
        · subst hpq
          have hlen := ih.history_len p; simp only [hq_idle, ↓reduceIte] at hlen
          simp only [↓reduceIte, List.length_append, List.length_singleton, hlen,
            Function.update_self, reduceCtorEq]
        · have hqp : q ≠ p := Ne.symm hpq
          simp only [hqp, ↓reduceIte, List.append_nil, Function.update_of_ne hpq]
          exact ih.history_len p
    | exec q done =>
      obtain ⟨hq_act, _⟩ := hv
      have h1 := trace_exec_eq hs
      have hph_q := ih.phase_valid q
      unfold ValidPhase at hph_q
      cases hth : (tr.states k).threads q with
      | idle => exact absurd hth hq_act
      | getTime op =>
        simp only [hth] at hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              clock := (tr.states k).clock + 1
              threads := Function.update (tr.states k).threads q
                (.resetHelp op (tr.states k).clock) } := by
          rw [h1, stepFn_getTime hApply hth]
        have hta : IsTimeAssignStep tr k ⟨q, (tr.states k).completedCount q⟩ :=
          ⟨⟨⟨done, hs⟩, rfl⟩, op, hth⟩
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        unfold ValidPhase; rw [hst]; simp only [Function.update_self]
        obtain ⟨ki, hki, hinv⟩ := hph_q
        exact ⟨⟨ki, Nat.lt_succ_of_lt hki, hinv⟩, opTime_of_isTimeAssignStep hta,
          Nat.lt_succ_self _, (ih.respObj_valid q).1⟩
      | resetHelp op ts =>
        simp only [hth] at hph_q
        obtain ⟨⟨ki, hki, hinv⟩, htime_q, hclk_q, _⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              respObj := Function.update (tr.states k).respObj q ⟨ts, .null⟩
              threads := Function.update (tr.states k).threads q (.loopCheck op ts) } := by
          rw [h1, stepFn_resetHelp hApply hth]
        have hrst_k : IsResetHelpStep tr k ⟨q, (tr.states k).completedCount q⟩ :=
          ⟨⟨⟨done, hs⟩, rfl⟩, op, ts, hth⟩
        have hclk' : ts < (tr.states (k + 1)).clock :=
          Nat.lt_of_lt_of_le hclk_q (clock_mono tr (Nat.le_succ k))
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ ?_) ?_
        · by_cases hpq : p = q
          · subst hpq
            have hro : (tr.states (k + 1)).respObj p = ⟨ts, .null⟩ := by rw [hst]; simp
            rw [hro]
            refine ⟨hclk', (fun h ↦ nomatch h), (fun _ ↦ rfl), (fun _ ↦ ?_),
              (fun _ h ↦ nomatch h)⟩
            exact ⟨⟨p, (tr.states k).completedCount p⟩, rfl, htime_q,
              ⟨k, Nat.lt_succ_self k, hrst_k⟩, completedCount_mono tr (Nat.le_succ k) p⟩
          · have hro : (tr.states (k + 1)).respObj p = (tr.states k).respObj p := by
              rw [hst]; simp [Function.update_of_ne hpq]
            rw [hro]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)
        · unfold ValidPhase
          have hth1 : (tr.states (k + 1)).threads q = .loopCheck op ts := by rw [hst]; simp
          have hcc1 : (tr.states (k + 1)).completedCount q = (tr.states k).completedCount q := by
            rw [hst]
          have hrt1 : ((tr.states (k + 1)).respObj q).time = ts := by rw [hst]; simp
          rw [hth1]
          exact ⟨⟨ki, Nat.lt_succ_of_lt hki, by simpa only [hcc1] using hinv⟩,
            by simpa only [hcc1] using htime_q, hclk',
            ⟨k, Nat.lt_succ_self k, by simpa only [hcc1] using hrst_k⟩, hrt1⟩
      | loopCheck op ts =>
        simp only [hth] at hph_q
        cases hro : ((tr.states k).respObj q).resp with
        | val r =>
          have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q (.returnResp op ts r) } := by
            rw [h1, stepFn_loopCheck hApply hth, hro]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun _ _ ↦ by rw [hst])
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase
          have hth1 : (tr.states (k + 1)).threads q = .returnResp op ts r := by rw [hst]; simp
          have hcc1 : (tr.states (k + 1)).completedCount q = (tr.states k).completedCount q := by
            rw [hst]
          rw [hth1]
          exact ⟨loopInv_preserve hph_q hcc1 (by rw [hst]),
            k, Nat.lt_succ_self k, ⟨⟨⟨done, hs⟩, hcc1.symm⟩, op, ts, hth⟩,
            RespEntry.ext hph_q.2.2.2.2 hro⟩
        | null =>
          have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q (.readState op ts) } := by
            rw [h1, stepFn_loopCheck hApply hth, hro]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun _ _ ↦ by rw [hst])
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase; rw [show (tr.states (k + 1)).threads q = .readState op ts by
            rw [hst]; simp]
          exact loopInv_preserve hph_q (by rw [hst]) (by rw [hst])
        | bot => exact absurd hro (ih.respObj_valid q).2.1
      | readState op ts =>
        simp only [hth] at hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              threads := Function.update (tr.states k).threads q
                (.copyResp op ts (tr.states k).stateObj) } := by
          rw [h1, stepFn_readState hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        unfold ValidPhase
        rw [show (tr.states (k + 1)).threads q = .copyResp op ts (tr.states k).stateObj by
          rw [hst]; simp]
        exact ⟨loopInv_preserve hph_q (by rw [hst]) (by rw [hst]),
          k, Nat.lt_succ_self k, ⟨⟨done, hs⟩, op, ts, hth⟩, rfl, ih.state_valid⟩
      | copyResp op ts st =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, hkrs, hrs, hst_eq, hvs⟩ := hph_q
        have hcp : IsCopyRespStep tr k q st := ⟨⟨done, hs⟩, op, ts, hth⟩
        have hrt_all : ∀ p, ((tr.states (k + 1)).respObj p).time =
            ((tr.states k).respObj p).time := fun p ↦
          respObj_time_eq_of_ne_resetHelp tr k p fun h ↦ by
            obtain ⟨⟨⟨_, hs'⟩, _⟩, _, _, hth'⟩ := h
            have heq := Option.some.inj (hs.symm.trans hs')
            have hpq : p = q := by injection heq with hqp _; exact hqp.symm
            subst hpq; rw [hth] at hth'; nomatch hth'
        cases hptr : st.roptr with
        | noop =>
          have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q
                  (.announceGCAS op ts st) } := by
            rw [h1, stepFn_copyResp hApply hth, hptr]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun p _ ↦ hrt_all p)
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .announceGCAS op ts st by rw [hst]; simp]
          exact ⟨loopInv_preserve hlq (by rw [hst]) (hrt_all q),
            k_rs, k, hkrs, Nat.lt_succ_self k, hrs, hst_eq, hvs, hcp⟩
        | proc target =>
          have hst : tr.states (k + 1) =
              { tr.states k with
                respObj := Function.update (tr.states k).respObj target
                  (if (tr.states k).respObj target = ⟨st.time, .null⟩ then ⟨st.time, st.resp⟩
                    else (tr.states k).respObj target)
                threads := Function.update (tr.states k).threads q
                  (.announceGCAS op ts st) } := by
            rw [h1, stepFn_copyResp hApply hth, hptr]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun p _ ↦ hrt_all p)
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ ?_) ?_
          · by_cases hpt : p = target
            · subst hpt
              by_cases hcond : (tr.states k).respObj p = ⟨st.time, .null⟩
              · have hnew : (tr.states (k + 1)).respObj p = ⟨st.time, st.resp⟩ := by
                  rw [hst]; simp [hcond]
                rw [hnew]
                have hvs' := hvs
                rcases hvs' with hnoop | ⟨id_s, _, r_s, _, _, _, _, _, _, ht_s, hsr, _, _, _⟩
                · rw [hnoop] at hptr; nomatch hptr
                · have hcur := validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)
                  rw [hcond] at hcur
                  refine ⟨hcur.1, (by rw [hsr]; exact fun h ↦ nomatch h),
                    (fun h0 ↦ by dsimp only at h0; have := opTime_pos_of_real ht_s; omega),
                    hcur.2.2.2.1, (fun r hr ↦ ?_)⟩
                  have hreq : r = r_s := by
                    dsimp only at hr; rw [hsr] at hr; injection hr with h'
                    exact h'.symm
                  subst hreq
                  exact ⟨q, st, k, Nat.lt_succ_self k, hcp, rfl, hptr, hsr,
                    validState_mono hvs (Nat.le_of_lt hkrs)⟩
              · have hsame : (tr.states (k + 1)).respObj p = (tr.states k).respObj p := by
                  rw [hst]; simp [hcond]
                rw [hsame]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)
            · have hsame : (tr.states (k + 1)).respObj p = (tr.states k).respObj p := by
                rw [hst]; simp [Function.update_of_ne hpt]
              rw [hsame]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)
          · unfold ValidPhase
            rw [show (tr.states (k + 1)).threads q = .announceGCAS op ts st by rw [hst]; simp]
            exact ⟨loopInv_preserve hlq (by rw [hst]) (hrt_all q),
              k_rs, k, hkrs, Nat.lt_succ_self k, hrs, hst_eq, hvs, hcp⟩
      | announceGCAS op ts st =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, k_cp, hk1, hk2, hrs, hst_eq, hvs, hcp⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              announceObj :=
                if (tr.states k).announceObj.time > ts then ⟨ts, some op, .proc q⟩
                else (tr.states k).announceObj
              threads := Function.update (tr.states k).threads q
                (.readAnnounce op ts st) } := by
          rw [h1, stepFn_announceGCAS hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst]) ?_
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        · rw [hst]; dsimp only
          split_ifs
          · obtain ⟨⟨ki, hki, hinv⟩, ht, _, ⟨kr, hkr, hrst⟩, _⟩ := hlq
            exact Or.inr ⟨⟨q, (tr.states k).completedCount q⟩, op, ht, rfl, rfl,
              ⟨ki, Nat.lt_succ_of_lt hki, hinv⟩, ⟨kr, Nat.lt_succ_of_lt hkr, hrst⟩⟩
          · exact validAnnounce_mono ih.announce_valid (Nat.le_succ k)
        · unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .readAnnounce op ts st by rw [hst]; simp]
          exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
            k_rs, k_cp, hk1, Nat.lt_succ_of_lt hk2, hrs, hst_eq, hvs, hcp⟩
      | readAnnounce op ts st =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, k_cp, hk1, hk2, hrs, hst_eq, hvs, hcp⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              threads := Function.update (tr.states k).threads q
                (.readHelp op ts st (tr.states k).announceObj) } := by
          rw [h1, stepFn_readAnnounce hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        unfold ValidPhase
        rw [show (tr.states (k + 1)).threads q = .readHelp op ts st (tr.states k).announceObj by
          rw [hst]; simp]
        exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
          k_rs, k_cp, k, hk1, hk2, Nat.lt_succ_self k, hrs, hst_eq, hvs, hcp,
          ⟨⟨done, hs⟩, op, ts, st, hth⟩, rfl, ih.announce_valid⟩
      | readHelp op ts st ann =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, k_cp, k_ra, hk1, hk2, hk3, hrs, hst_eq, hvs, hcp, hra, hann_eq,
          hva⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              threads := Function.update (tr.states k).threads q
                (.checkHelp op ts st ann ((tr.states k).readRespPtr ann.roptr)) } := by
          rw [h1, stepFn_readHelp hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        unfold ValidPhase
        rw [show (tr.states (k + 1)).threads q =
            .checkHelp op ts st ann ((tr.states k).readRespPtr ann.roptr) by rw [hst]; simp]
        exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
          k_rs, k_cp, k_ra, k, hk1, hk2, hk3, Nat.lt_succ_self k,
          hrs, hst_eq, hvs, hcp, hra, hann_eq, hva, ⟨⟨done, hs⟩, op, ts, st, hth⟩, rfl⟩
      | checkHelp op ts st ann hr =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, k_cp, k_ra, k_rh, hk1, hk2, hk3, hk4, hrs, hst_eq, hvs, hcp,
          hra, hann_eq, hva, hrh, hhr_eq⟩ := hph_q
        by_cases hcond : hr = ⟨ann.time, .null⟩
        · have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q (.applyOp op ts st ann) } := by
            rw [h1, stepFn_checkHelp hApply hth]; simp only [hcond, ↓reduceIte]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun _ _ ↦ by rw [hst])
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .applyOp op ts st ann by rw [hst]; simp]
          exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
            k_rs, k_cp, k_ra, k_rh, hk1, hk2, hk3, Nat.lt_succ_of_lt hk4,
            hrs, hst_eq, hvs, hcp, hra, hann_eq, hva, hrh, hhr_eq.trans hcond⟩
        · have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q (.announceCAS op ts ann) } := by
            rw [h1, stepFn_checkHelp hApply hth]; simp only [hcond, ↓reduceIte]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun _ _ ↦ by rw [hst])
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .announceCAS op ts ann by rw [hst]; simp]
          exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
            k_ra, k_rh, hk3, Nat.lt_succ_of_lt hk4, hra, hann_eq, hva, hrh, hhr_eq.symm ▸ hcond⟩
      | applyOp op ts st ann =>
        simp only [hth] at hph_q
        obtain ⟨hlq, k_rs, k_cp, k_ra, k_rh, hk1, hk2, hk3, hk4, hrs, hst_eq, hvs, hcp,
          hra, hann_eq, hva, hrh, hnull⟩ := hph_q
        rcases hva with hnoop | ⟨id_a, op', ht_a, hop_a, hptr_a, hinv_a, hrst_a⟩
        · rw [hnoop] at hnull; simp only [Config.readRespPtr_noop] at hnull
          injection hnull with _ hbn; exact nomatch hbn
        · have hst : tr.states (k + 1) =
              { tr.states k with
                threads := Function.update (tr.states k).threads q
                  (.stateCAS op ts st ann (hApply.apply op' st.state).1
                    (.val (hApply.apply op' st.state).2)) } := by
            rw [h1, stepFn_applyOp hApply hth, hop_a]
          refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
            (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
            (fun _ _ ↦ by rw [hst])
            (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k))
            (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
            (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
          unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q =
            .stateCAS op ts st ann (hApply.apply op' st.state).1
              (.val (hApply.apply op' st.state).2) by rw [hst]; simp]
          exact ⟨loopInv_preserve hlq (by rw [hst]) (by rw [hst]),
            ⟨k_rs, k_cp, k_ra, k_rh, hk1, hk2, hk3, Nat.lt_succ_of_lt hk4,
              hrs, hst_eq, hvs, hcp, hra, hann_eq,
              Or.inr ⟨id_a, op', ht_a, hop_a, hptr_a, hinv_a, hrst_a⟩, hrh, hnull⟩,
            op', (hApply.apply op' st.state).2, hop_a, rfl, rfl⟩
      | stateCAS op ts st ann newState newResp =>
        simp only [hth] at hph_q
        obtain ⟨hlq, ⟨_, _, _, _, _, _, hk3, hk4, _, _, _, _, _, _, hva, _, hnull⟩,
          op', r', hop', hnr', _⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              stateObj :=
                if (tr.states k).stateObj = st then ⟨ann.time, newState, newResp, ann.roptr⟩
                else (tr.states k).stateObj
              threads := Function.update (tr.states k).threads q (.loopCheck op ts) } := by
          rw [h1, stepFn_stateCAS hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst])
          (by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k)) ?_
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        · rw [hst]; dsimp only
          split_ifs with hcond
          · rcases hva with hnoop | ⟨id_a, op_a, ht_a, hop_a, hptr_a, ⟨ki, hki, hinv_a⟩, _⟩
            · rw [hnoop] at hnull; simp only [Config.readRespPtr_noop] at hnull
              injection hnull with _ hbn; exact nomatch hbn
            · have hop_eq : op_a = op' := Option.some.inj (hop_a.symm.trans hop')
              subst hop_eq
              exact Or.inr ⟨id_a, op_a, r', q, st, ann, k, Nat.lt_succ_self k,
                ⟨⟨⟨done, hs⟩, op, ts, hnr' ▸ hth⟩, hcond⟩,
                ht_a, hnr', hptr_a, AnnounceEntry.ext rfl hop_a hptr_a,
                ⟨ki, Nat.lt_trans hki (Nat.lt_trans hk3 hk4), hinv_a⟩⟩
          · exact validState_mono ih.state_valid (Nat.le_succ k)
        · unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .loopCheck op ts by rw [hst]; simp]
          exact loopInv_preserve hlq (by rw [hst]) (by rw [hst])
      | announceCAS op ts ann =>
        simp only [hth] at hph_q
        obtain ⟨hlq, _⟩ := hph_q
        have hst : tr.states (k + 1) =
            { tr.states k with
              announceObj :=
                if (tr.states k).announceObj = ann then ⟨ts, some op, .proc q⟩
                else (tr.states k).announceObj
              threads := Function.update (tr.states k).threads q (.loopCheck op ts) } := by
          rw [h1, stepFn_announceCAS hApply hth]
        refine traceInv_of_active_exec tr ih (by rw [hst]) (by rw [hst]) hq_act
          (by rw [hst]; simp) (fun p hpq ↦ by rw [hst]; simp [Function.update_of_ne hpq])
          (fun _ _ ↦ by rw [hst]) ?_
          (by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k))
          (fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k)) ?_
        · rw [hst]; dsimp only
          split_ifs
          · obtain ⟨⟨ki, hki, hinv⟩, ht, _, ⟨kr, hkr, hrst⟩, _⟩ := hlq
            exact Or.inr ⟨⟨q, (tr.states k).completedCount q⟩, op, ht, rfl, rfl,
              ⟨ki, Nat.lt_succ_of_lt hki, hinv⟩, ⟨kr, Nat.lt_succ_of_lt hkr, hrst⟩⟩
          · exact validAnnounce_mono ih.announce_valid (Nat.le_succ k)
        · unfold ValidPhase
          rw [show (tr.states (k + 1)).threads q = .loopCheck op ts by rw [hst]; simp]
          exact loopInv_preserve hlq (by rw [hst]) (by rw [hst])
      | returnResp op ts r =>
        have hst : tr.states (k + 1) =
            { tr.states k with
              threads := Function.update (tr.states k).threads q .idle
              completedCount := Function.update (tr.states k).completedCount q
                ((tr.states k).completedCount q + 1)
              history := (tr.states k).history ++ [.resp q () r] } := by
          rw [h1, stepFn_returnResp hApply hth]
        refine ⟨by rw [hst]; exact validAnnounce_mono ih.announce_valid (Nat.le_succ k),
          by rw [hst]; exact validState_mono ih.state_valid (Nat.le_succ k),
          fun p ↦ by rw [hst]; exact validRespEntry_mono (ih.respObj_valid p) (Nat.le_succ k),
          fun p ↦ ?_, ?_, ?_⟩
        · by_cases hpq : p = q
          · subst hpq; unfold ValidPhase; rw [hst]; simp only [Function.update_self]
          · exact validPhase_preserve_other (ih.phase_valid p)
              (by rw [hst]; simp [Function.update_of_ne hpq])
              (by rw [hst]; simp [Function.update_of_ne hpq]) (by rw [hst])
        · rw [hst]; intro p
          simp only [History.procSubhistory_append, History.procSubhistory_cons,
            History.procSubhistory_nil, Event.proc_resp]
          by_cases hpq : q = p
          · subst hpq; simp only [↓reduceIte]
            have hlen := ih.history_len q; simp only [hth, reduceCtorEq, ↓reduceIte] at hlen
            exact isSequential_append_resp_of_odd (ih.history_wf q) (by omega)
              (fun e he ↦ of_decide_eq_true (List.mem_filter.mp he).2) r
          · simp only [hpq, ↓reduceIte, List.append_nil]; exact ih.history_wf p
        · intro p; rw [hst]
          simp only [History.procSubhistory_append, History.procSubhistory_cons,
            History.procSubhistory_nil, Event.proc_resp]
          by_cases hpq : p = q
          · subst hpq
            have hl := ih.history_len p; simp only [hth, reduceCtorEq, ↓reduceIte] at hl
            simp only [↓reduceIte, List.length_append, List.length_singleton, hl,
              Function.update_self]
            omega
          · have hqp : q ≠ p := Ne.symm hpq
            simp only [hqp, ↓reduceIte, List.append_nil, Function.update_of_ne hpq]
            exact ih.history_len p

/-- The master invariant `TraceInv tr t` holds at every time `t` along any trace `tr`. -/
theorem traceInv_holds (tr : Trace (P := P) T hApply) (t : ℕ) : TraceInv tr t := by
  induction t with
  | zero => exact traceInv_zero tr
  | succ k ih => exact traceInv_step tr k ih

end Papers.arxiv_2410_19102
