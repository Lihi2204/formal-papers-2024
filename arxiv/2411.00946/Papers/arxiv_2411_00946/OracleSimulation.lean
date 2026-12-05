module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.CircuitIteration
public import Papers.arxiv_2411_00946.ComplexityClasses

import Papers.arxiv_2411_00946.BQOperator
import Papers.arxiv_2411_00946.ClassContainments
import Papers.arxiv_2411_00946.HastadPCP
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memoized `PromiseBQP`-Oracle Simulation (`exists_sim_polyTimeOracleProgram`)

Simulates any deterministic polynomial-time oracle program (`IsOraclePPTOn`) with access to a
`PromiseBQP` promise oracle `Π`, using `UniformDualOracleCircuit.iterate` and `exists_dispatchBQP`
with a classical memo table. With probability at least `1 - ε`, the output matches the program's
evaluation against a single admissible oracle language `O` solving `Π`
(`Π.yes ⊆ O ∧ Disjoint O Π.no`).

## Main results

* `Papers.arxiv_2411_00946.exists_sim_polyTimeOracleProgram`: high-probability single-oracle
  simulation of polynomial-time oracle programs against `PromiseBQP`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine Turing.MultiTapePTM
open scoped BigOperators

/-! ### Section 3: Memoized `PromiseBQP`-Oracle Simulation (`exists_sim_polyTimeOracleProgram`) -/

section MemoReplay

variable {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)

/-- One memoized step of a deterministic coin-fixed oracle machine: if a query `w` is pending,
looks `w` up in `memo`; on a hit reuses the recorded reply, and on a miss uses the fresh bit `b`
and prepends `(w, b)` to `memo`. Non-query steps run `localStep` unchanged. -/
private def replayOne
    (st : FiniteConfig k Bool Control Unit × List (List Bool × Bool)) (b : Bool) :
    FiniteConfig k Bool Control Unit × List (List Bool × Bool) :=
  if (machine.pendingQuery st.1).isSome then
    let w := machine.pendingRequest st.1
    match st.2.find? (fun p => p.1 == w) with
    | some (_, b') => (machine.receiveBit (st.1, b'), st.2)
    | none => (machine.receiveBit (st.1, b), (w, b) :: st.2)
  else
    (machine.localStep st.1, st.2)

/-- Replay `log.length` steps of `machine` starting from `(init x, [])` using bit `log[i]` on any
memo-miss query at step `i`. -/
private def replay (x log : List Bool) :
    FiniteConfig k Bool Control Unit × List (List Bool × Bool) :=
  log.foldl (replayOne machine) (FiniteConfig.init machine.initial x, [])

/-- A memo list is consistent with promise problem `P` if every recorded valid query received the
correct answer. -/
private def GoodMemo (P : PromiseProblem (List Bool)) (memo : List (List Bool × Bool)) : Prop :=
  ∀ e ∈ memo, (e.1 ∈ P.yes → e.2 = true) ∧ (e.1 ∈ P.no → e.2 = false)

/-- Canonical admissible oracle language determined by a memo table `memo` and promise problem `P`.
Uses the memoized bit for queried words and `P.yes` elsewhere. -/
private def oracleOfMemo (P : PromiseProblem (List Bool)) (memo : List (List Bool × Bool)) :
    Set (List Bool) :=
  {w | match memo.find? (fun p => p.1 == w) with
       | some (_, b) => b = true
       | none => w ∈ P.yes}

private theorem oracleOfMemo_admissible {P : PromiseProblem (List Bool)}
    {memo : List (List Bool × Bool)} (hgood : GoodMemo P memo) :
    P.yes ⊆ oracleOfMemo P memo ∧ Disjoint (oracleOfMemo P memo) P.no := by
  constructor
  · intro w hw
    change match memo.find? (fun p => p.1 == w) with | some (_, b) => b = true | none => w ∈ P.yes
    cases hf : memo.find? (fun p => p.1 == w) with
    | none => exact hw
    | some e =>
      have hmem : e ∈ memo := List.mem_of_find?_eq_some hf
      have hbeq : (e.1 == w) = true :=
        List.find?_some (p := fun p : List Bool × Bool => p.1 == w) hf
      have heq : e.1 = w := beq_iff_eq.mp hbeq
      exact (hgood e hmem).1 (heq ▸ hw)
  · rw [Set.disjoint_left]
    intro w hwO hwno
    change match memo.find? (fun p => p.1 == w) with
      | some (_, b) => b = true | none => w ∈ P.yes at hwO
    cases hf : memo.find? (fun p => p.1 == w) with
    | none =>
      rw [hf] at hwO
      exact Set.disjoint_left.mp P.disjoint hwO hwno
    | some e =>
      rw [hf] at hwO
      have hmem : e ∈ memo := List.mem_of_find?_eq_some hf
      have hbeq : (e.1 == w) = true :=
        List.find?_some (p := fun p : List Bool × Bool => p.1 == w) hf
      have heq : e.1 = w := beq_iff_eq.mp hbeq
      have hbf := (hgood e hmem).2 (heq ▸ hwno)
      dsimp only at hwO
      rw [hbf] at hwO
      exact Bool.false_ne_true hwO

private theorem replay_append_singleton (x log : List Bool) (b : Bool) :
    replay machine x (log ++ [b]) = replayOne machine (replay machine x log) b := by
  simp [replay, List.foldl_append]

private theorem replay_invariants (x log : List Bool) :
    let st := replay machine x log
    FiniteConfig.SpaceBound x.length log.length 1 st.1 ∧
    st.2.length ≤ log.length ∧
    (∀ e ∈ st.2, e.1.length ≤ log.length) ∧
    (st.2.map Prod.fst).Nodup := by
  induction log using List.reverseRecOn with
  | nil =>
    exact ⟨FiniteConfig.spaceBound_init _ _ _, le_rfl,
      fun _ h => by simp [replay] at h, by simp [replay]⟩
  | append_singleton log b ih =>
    obtain ⟨hsp, hlen, hwl, hnd⟩ := ih
    rw [replay_append_singleton, List.length_append, List.length_singleton]
    dsimp only [replayOne]
    split_ifs with hq
    · set w := machine.pendingRequest (replay machine x log).1
      have hw_le : w.length ≤ log.length := machine.length_pendingRequest_le hsp
      cases hf : (replay machine x log).2.find? (fun p => p.1 == w) with
      | some e =>
        have hstep : machine.receiveBit ((replay machine x log).1, e.2) =
            machine.answerStep (fun _ => [e.2]) (replay machine x log).1 := by
          rw [machine.answerStep_bit (fun _ => e.2), ite_eq_left hq]
        refine ⟨by dsimp only; rw [hstep]; exact machine.spaceBound_answerStep (fun _ => e.2) hsp,
          hlen.trans (Nat.le_succ _),
          fun e' he' => (hwl e' he').trans (Nat.le_succ _), hnd⟩
      | none =>
        have hstep : machine.receiveBit ((replay machine x log).1, b) =
            machine.answerStep (fun _ => [b]) (replay machine x log).1 := by
          rw [machine.answerStep_bit (fun _ => b), ite_eq_left hq]
        have hnotmem : w ∉ (replay machine x log).2.map Prod.fst := by
          intro hmem
          obtain ⟨e, he, hew⟩ := List.mem_map.mp hmem
          have := List.find?_eq_none.mp hf e he
          simp [hew] at this
        refine ⟨by dsimp only; rw [hstep]; exact machine.spaceBound_answerStep (fun _ => b) hsp,
          by simp only [List.length_cons]; omega,
          fun e' he' => by
            rcases List.mem_cons.mp he' with rfl | he'
            · exact hw_le.trans (Nat.le_succ _)
            · exact (hwl e' he').trans (Nat.le_succ _),
          by rw [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hnd⟩⟩
    · have hstep : machine.localStep (replay machine x log).1 =
          machine.answerStep (fun _ => [false]) (replay machine x log).1 := by
        rw [machine.answerStep_bit (fun _ => false), ite_eq_right hq]
      refine ⟨by dsimp only; rw [hstep]; exact machine.spaceBound_answerStep (fun _ => false) hsp,
        hlen.trans (Nat.le_succ _),
        fun e' he' => (hwl e' he').trans (Nat.le_succ _), hnd⟩

/-- Memo suffixes: every prefix `log.take m` has memo a suffix of the final memo `memo_fin`, so
`find?` lookups agree whenever the final memo has `Nodup` keys. -/
private theorem replay_memo_suffix (x log : List Bool) (m : ℕ) :
    (replay machine x (log.take m)).2 <:+ (replay machine x log).2 := by
  induction log using List.reverseRecOn generalizing m with
  | nil => simp [replay]
  | append_singleton log b ih =>
    by_cases hm : m ≤ log.length
    · rw [List.take_append_of_le_length hm, replay_append_singleton]
      refine (ih m).trans ?_
      dsimp only [replayOne]
      split_ifs
      · cases (replay machine x log).2.find? (fun p => p.1 == machine.pendingRequest _) with
        | none => exact List.suffix_cons _ _
        | some _ => exact List.suffix_rfl
      · exact List.suffix_rfl
    · have hge : (log ++ [b]).length ≤ m := by simp; omega
      rw [List.take_of_length_le hge]

private theorem find?_eq_of_suffix_nodup {α β : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List (α × β)} (hsuf : l₁ <:+ l₂) (hnd : (l₂.map Prod.fst).Nodup)
    {a : α} {e : α × β} (hf : l₁.find? (fun p => p.1 == a) = some e) :
    l₂.find? (fun p => p.1 == a) = some e := by
  obtain ⟨pre, rfl⟩ := hsuf
  have he_mem : e ∈ l₁ := List.mem_of_find?_eq_some hf
  have hbeq : (e.1 == a) = true := List.find?_some (p := fun p : α × β => p.1 == a) hf
  have he_eq : e.1 = a := beq_iff_eq.mp hbeq
  rw [List.map_append, List.nodup_append] at hnd
  have hpre_none : pre.find? (fun p => p.1 == a) = none := by
    rw [List.find?_eq_none]
    intro p hp hpa
    have hp_eq : p.1 = a := beq_iff_eq.mp hpa
    exact hnd.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) e.1 (List.mem_map.mpr ⟨e, he_mem, rfl⟩)
      (hp_eq.trans he_eq.symm)
  rw [List.find?_append, hpre_none, Option.none_or, hf]

/-- **Exact single-oracle correspondence**: for ANY `log`, letting `O := oracleOfMemo P
(replay machine x log).2`, the final replayed configuration equals `log.length` steps of
`machine.answerStep (languageOracle O)`! -/
private theorem replay_eq_iterate_answerStep (P : PromiseProblem (List Bool)) (x log : List Bool) :
    let O := oracleOfMemo P (replay machine x log).2
    (replay machine x log).1 =
      (machine.answerStep (languageOracle O))^[log.length]
        (FiniteConfig.init machine.initial x) := by
  classical
  set memoFin := (replay machine x log).2
  set O := oracleOfMemo P memoFin
  have hndFin : (memoFin.map Prod.fst).Nodup := (replay_invariants machine x log).2.2.2
  have hpref : ∀ m ≤ log.length,
      (replay machine x (log.take m)).1 =
        (machine.answerStep (languageOracle O))^[m] (FiniteConfig.init machine.initial x) := by
    intro m
    induction m with
    | zero => intro _; simp [replay]
    | succ m ih =>
      intro hm
      have htake : log.take (m + 1) = log.take m ++ [log[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, replay_append_singleton, Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hm)]
      have hlang : languageOracle O = fun q : Unit × List Bool => [decide (q.2 ∈ O)] := rfl
      rw [hlang, machine.answerStep_bit (fun w => decide (w ∈ O))]
      dsimp only [replayOne]
      split_ifs with hq
      · set st := replay machine x (log.take m)
        set w := machine.pendingRequest st.1
        have hsuf_next : (replay machine x (log.take (m + 1))).2 <:+ memoFin :=
          replay_memo_suffix machine x log (m + 1)
        rw [htake, replay_append_singleton] at hsuf_next
        dsimp only [replayOne] at hsuf_next
        rw [ite_eq_left hq] at hsuf_next
        cases hf : st.2.find? (fun p => p.1 == w) with
        | some e =>
          have hsuf_m : st.2 <:+ memoFin := replay_memo_suffix machine x log m
          have hfin_e : memoFin.find? (fun p => p.1 == w) = some e :=
            find?_eq_of_suffix_nodup hsuf_m hndFin hf
          have hdec : decide (w ∈ O) = e.2 := by
            have hiff : w ∈ O ↔ e.2 = true := by
              change (match memoFin.find? (fun p => p.1 == w) with
                | some (_, b) => b = true | none => w ∈ P.yes) ↔ e.2 = true
              rw [hfin_e]
            cases hb : e.2 <;> simp [hiff, hb]
          rw [hdec]
        | none =>
          rw [hf] at hsuf_next
          have hfind_cons : ((w, log[m]'(by omega)) :: st.2).find? (fun p => p.1 == w) =
              some (w, log[m]'(by omega)) := by simp
          have hfin_b : memoFin.find? (fun p => p.1 == w) = some (w, log[m]'(by omega)) :=
            find?_eq_of_suffix_nodup hsuf_next hndFin hfind_cons
          have hdec : decide (w ∈ O) = log[m]'(by omega) := by
            have hiff : w ∈ O ↔ log[m]'(by omega) = true := by
              change (match memoFin.find? (fun p => p.1 == w) with
                | some (_, b) => b = true | none => w ∈ P.yes) ↔ log[m]'(by omega) = true
              rw [hfin_b]
            cases hb : log[m]'(by omega) <;> simp [hiff, hb]
          rw [hdec]
      · rfl
  simpa using hpref log.length le_rfl

/-- Polynomial-time computability of `replay` on `(x, log) : List Bool × List Bool`. -/
private theorem computableInPolyTime_replay [Finite Control] :
    ComputableInPolyTime (fun p : List Bool × List Bool => replay machine p.1 p.2)
      (encPair encBits encBits)
      (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
        (encList (encPair encBits encBool))) := by
  let encCfg := encFiniteConfig (k := k) (State := Control) (Oracle := Unit)
  let encMemo := encList (encPair encBits encBool)
  let encSt := encPair encCfg encMemo
  let popStepM : (FiniteConfig k Bool Control Unit × List (List Bool × Bool)) × List Bool →
      (FiniteConfig k Bool Control Unit × List (List Bool × Bool)) × List Bool :=
    fun p => (replayOne machine p.1 (p.2.headD false), p.2.tail)
  have hpop_eq (x log : List Bool) :
      (popStepM^[log.length] ((FiniteConfig.init machine.initial x, []), log)).1 =
        replay machine x log := by
    have hgen : ∀ (st : FiniteConfig k Bool Control Unit × List (List Bool × Bool))
        (l : List Bool),
        (popStepM^[l.length] (st, l)).1 = l.foldl (replayOne machine) st := by
      intro st l
      induction l generalizing st with
      | nil => rfl
      | cons b bs ih =>
        rw [List.length_cons, Function.iterate_succ_apply, List.foldl_cons]
        exact ih (replayOne machine st b)
    exact hgen _ log
  have hpop_pt : ComputableInPolyTime popStepM (encPair encSt encBits) (encPair encSt encBits) := by
    have hcfg := (ComputableInPolyTime.fst encCfg encMemo).comp
      (ComputableInPolyTime.fst encSt encBits)
    have hmemo := (ComputableInPolyTime.snd encCfg encMemo).comp
      (ComputableInPolyTime.fst encSt encBits)
    have hlog := ComputableInPolyTime.snd encSt encBits
    have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hlog
    have hq := (ComputableInPolyTime.of_finite (encOut := encBool) Option.isSome).comp
      (machine.pendingQuery_pt.comp hcfg)
    have hreq := machine.pendingRequest_pt.comp hcfg
    have hfind := ComputableInPolyTime.findWithInput hmemo
      (test := fun (x : (FiniteConfig k Bool Control Unit × List (List Bool × Bool)) × List Bool)
          (e : List Bool × Bool) => e.1 == machine.pendingRequest x.1.1)
      ((((ComputableInPolyTime.fst encBits encBool).comp
        (ComputableInPolyTime.snd (encPair encSt encBits) (encPair encBits encBool))).beq
        (hreq.comp (ComputableInPolyTime.fst (encPair encSt encBits)
          (encPair encBits encBool)))).of_enc_eq
        fun _ => rfl)
    have hhit_cond := ComputableInPolyTime.optionIsSome hfind
    have hhit_b := (ComputableInPolyTime.snd encBits encBool).comp
      (ComputableInPolyTime.optionGetDWithInput hfind (.const ([], false)))
    have hbr_hit := (machine.receiveBit_pt.comp (hcfg.prod hhit_b)).prod hmemo
    have hbr_miss := (machine.receiveBit_pt.comp (hcfg.prod hbit)).prod
      ((ComputableInPolyTime.cons (encPair encBits encBool)).comp ((hreq.prod hbit).prod hmemo))
    have hbr_query := (ComputableInPolyTime.ite hhit_cond hbr_hit hbr_miss).of_enc_eq
      (encD := encSt)
      (g := fun p : (FiniteConfig k Bool Control Unit × List (List Bool × Bool)) × List Bool =>
        match p.1.2.find? fun e => e.1 == machine.pendingRequest p.1.1 with
        | some (_, b') => (machine.receiveBit (p.1.1, b'), p.1.2)
        | none => (machine.receiveBit (p.1.1, p.2.headD false),
            (machine.pendingRequest p.1.1, p.2.headD false) :: p.1.2))
      fun p => by
        dsimp only [Function.comp_apply]
        have hopt : ∀ o : Option (List Bool × Bool),
            (match o with
              | some (_, b') => (machine.receiveBit (p.1.1, b'), p.1.2)
              | none => (machine.receiveBit (p.1.1, p.2.headD false),
                  (machine.pendingRequest p.1.1, p.2.headD false) :: p.1.2)) =
            (if o.isSome = true then (machine.receiveBit (p.1.1, (o.getD ([], false)).2), p.1.2)
              else (machine.receiveBit (p.1.1, p.2.headD false),
                (machine.pendingRequest p.1.1, p.2.headD false) :: p.1.2)) := by
          rintro (_ | ⟨_, _⟩) <;> rfl
        exact congrArg encSt (hopt _)
    have hbr_local := (machine.localStep_pt.comp hcfg).prod hmemo
    have hfst := (ComputableInPolyTime.ite hq hbr_query hbr_local).of_enc_eq
      (g := fun p : (FiniteConfig k Bool Control Unit × List (List Bool × Bool)) × List Bool =>
        replayOne machine p.1 (p.2.headD false))
      fun _ => rfl
    exact (hfst.prod (ComputableInPolyTime.bitsTail.comp hlog)).of_enc_eq fun _ => rfl
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((FiniteConfig.init (k := k) (Oracle := Unit) machine.initial p.1,
          ([] : List (List Bool × Bool))), p.2))
      (encPair encBits encBits) (encPair encSt encBits) :=
    ((ComputableInPolyTime.finiteConfig_init (ComputableInPolyTime.fst _ _) machine.initial).prod
      (.const [])).prod (ComputableInPolyTime.snd _ _)
  have hstep_rel (x log : List Bool) (i : ℕ) (hi : i ≤ log.length) :
      popStepM^[i] ((FiniteConfig.init machine.initial x, []), log) =
        (replay machine x (log.take i), log.drop i) := by
    induction i with
    | zero => simp [replay]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
      have htake : log.take (i + 1) = log.take i ++ [log[i]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hdrop : log.drop i = log[i]'(by omega) :: log.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [htake, replay_append_singleton]
      dsimp only [popStepM]
      rw [hdrop]
      rfl
  have hmemo_len_bd (memo : List (List Bool × Bool)) (m : ℕ)
      (hl : memo.length ≤ m) (hw : ∀ e ∈ memo, e.1.length ≤ m) :
      (encMemo memo).length ≤ m * (4 * m + 5) := by
    have h1 := length_encList_le (encPair encBits encBool) memo (b := 2 * m + 2) fun e he => by
      rw [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      have := hw e he; omega
    have h2 : 2 * (2 * m + 2) + 1 = 4 * m + 5 := by omega
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  let B (p : List Bool × List Bool) : ℕ :=
    let L := (encPair encBits encBits p).length
    2 * (2 * (cf * (2 * L + 2)) + 1 + L * (4 * L + 5)) + 1 + L
  have hB_poly : PolyBounded (fun p : List Bool × List Bool => (encPair encBits encBits p).length)
      B := by
    dsimp only [B]
    growth_poly
  have hit := ComputableInPolyTime.iterate hcount hinit hpop_pt hB_poly fun p i hi => by
    rw [hstep_rel p.1 p.2 i hi]
    obtain ⟨hsp, hml, hmw, _⟩ := replay_invariants machine p.1 (p.2.take i)
    have hti : (p.2.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi]
    rw [hti] at hsp hml hmw
    have hL : (encPair encBits encBits p).length = 2 * p.1.length + 1 + p.2.length :=
      length_encPair p
    have hcfg_le : (encFiniteConfig (replay machine p.1 (p.2.take i)).1).length ≤
        cf * (2 * (encPair encBits encBits p).length + 2) :=
      (hcf _ _ _ _ hsp).trans (Nat.mul_le_mul_left cf (by omega))
    have hmemo_le : (encMemo (replay machine p.1 (p.2.take i)).2).length ≤
        (encPair encBits encBits p).length * (4 * (encPair encBits encBits p).length + 5) :=
      (hmemo_len_bd _ i hml hmw).trans
        (Nat.mul_le_mul (by omega) (by omega))
    have hdrop_le : (p.2.drop i).length ≤ (encPair encBits encBits p).length := by
      rw [List.length_drop]; omega
    rw [length_encPair, length_encPair, encBits_apply]
    dsimp only [encCfg, B]
    omega
  exact ((ComputableInPolyTime.fst encSt encBits).comp hit).of_enc_eq fun p =>
    congrArg encSt (hpop_eq p.1 p.2).symm

end MemoReplay

/-- Fixed-length padded encoding of `(x, log)` recoverable by `Decoder`. -/
private def padState (L : ℕ) (x log : List Bool) : List Bool :=
  (frame (encPair encBits encBits (x, log)) ++ List.replicate L false).take L

private theorem length_padState (L : ℕ) (x log : List Bool) :
    (padState L x log).length = L := by
  simp [padState]

private theorem decode_padState {L : ℕ} {x log : List Bool}
    (hL : 2 * (2 * x.length + 1 + log.length) + 1 ≤ L) :
    ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode
      (padState L x log)).1 = (x, log) := by
  have hpre : (frame (encPair encBits encBits (x, log))).length ≤ L := by
    rw [length_frame, length_encPair, encBits_apply, encBits_apply]; exact hL
  have heq : padState L x log =
      encPair (encPair encBits encBits) encBits
        ((x, log),
          List.replicate (L - (frame (encPair encBits encBits (x, log))).length) false) := by
    unfold padState
    rw [List.take_append, List.take_of_length_le hpre, List.take_replicate,
      Nat.min_eq_left (Nat.sub_le _ _)]
    rfl
  rw [heq, (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc]

/-- **Memoized `PromiseBQP`-oracle simulation**: given any deterministic polynomial-time oracle
program `prog : List Bool → WordQueryComp Unit (List Bool)`, any `P ∈ PromiseBQP`, and any
constant error `ε > 0`, there exists an oracle-free, proof-free `UniformDualOracleCircuit` `Sim`
and a polynomial-time decoder `dec` such that for every input `x`, with probability at least
`1 - ε`, `dec z` equals `prog x` evaluated against a single admissible oracle language `O`
solving `P` (`P.yes ⊆ O ∧ Disjoint O P.no`). -/
theorem exists_sim_polyTimeOracleProgram
    {prog : List Bool → WordQueryComp Unit (List Bool)}
    (hprog : IsOraclePPTOn encBits encBits
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)))
    {P : PromiseProblem (List Bool)} (hP : P ∈ PromiseBQP) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Sim : UniformDualOracleCircuit) (dec : List Bool → List Bool),
      Sim.IsOracleFree ∧ Sim.IsProofFree ∧
      ComputableInPolyTime dec encBits encBits ∧
      ∀ x : List Bool,
        1 - ε ≤ ((Sim.outputDist ∅ [] x).toOuterMeasure
          {z | ∃ O : Set (List Bool), P.yes ⊆ O ∧ Disjoint O P.no ∧
            dec z = OracleComp.interpret (m := Id) (languageOracle O) (prog x)}).toReal := by
  classical
  obtain ⟨F_P, hPyes, hPno⟩ := hP
  obtain ⟨k, Control, hfinC, machine, c, d, hmach⟩ := hprog.exists_run_pure_false
  let T (n : ℕ) : ℕ := c * (n + 1) ^ d
  have hT_pt : ComputableInPolyTime T encUnary encUnary :=
    (ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).of_enc_eq
      fun n => by simp [T]
  have hT_mono : Monotone T := fun a b hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  let L (n : ℕ) : ℕ := 2 * (2 * n + 1 + T n) + 2
  have hL_pt : ComputableInPolyTime L encUnary encUnary := by
    unfold L; fun_prop
  have hL_strict : StrictMono L := fun a b hab => by
    have := hT_mono hab.le; dsimp only [L]; omega
  have hL_ge (n : ℕ) : n ≤ L n := by dsimp only [L]; omega
  -- Amplification parameter `R m` giving error `≤ ε / (m + 1)`.
  let C_err : ℕ := ⌈1 / ε⌉₊ + 1
  have hCerr_pos : 0 < C_err := Nat.succ_pos _
  have hinv_Cerr : (1 : ℝ) / (C_err : ℝ) ≤ ε := by
    have h1 : 1 / ε < (C_err : ℝ) := by
      have := Nat.le_ceil (1 / ε); dsimp only [C_err]; push_cast; linarith
    rw [div_lt_iff₀ hε] at h1
    rw [div_le_iff₀ (Nat.cast_pos.mpr hCerr_pos)]
    linarith
  let R' (m : ℕ) : ℕ := 6 * (Nat.log 2 (C_err * (m + 1) + 1) + 1)
  have hR'_pt : ComputableInPolyTime R' encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 6)
      (computableInPolyTime_log_succ_unary.comp
        (ComputableInPolyTime.unary_mul' (.const C_err)
          (ComputableInPolyTime.unary_add' .id' (.const 1))))
  have herr_R' (m : ℕ) : ((8 : ℝ) / 9) ^ (R' m) ≤ ε / ((m + 1 : ℕ) : ℝ) := by
    have h1 := eight_ninths_pow_le (Nat.log 2 (C_err * (m + 1) + 1) + 1)
    have h2 : C_err * (m + 1) + 1 < 2 ^ (Nat.log 2 (C_err * (m + 1) + 1) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    have h3 : (C_err : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (Nat.log 2 (C_err * (m + 1) + 1) + 1) := by
      have : C_err * (m + 1) ≤ 2 ^ (Nat.log 2 (C_err * (m + 1) + 1) + 1) := by omega
      exact_mod_cast this
    have h4 : ((2 : ℝ) ^ (Nat.log 2 (C_err * (m + 1) + 1) + 1))⁻¹ ≤
        1 / ((C_err : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]
      exact h3
    have h5 : 1 / ((C_err : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ ε / ((m + 1 : ℕ) : ℝ) := by
      rw [show (1 : ℝ) / ((C_err : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        (1 / (C_err : ℝ)) / ((m + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right hinv_Cerr (by positivity)
    exact h1.trans (h4.trans h5)
  obtain ⟨F_disp, hFdo, hFdp, hFdlen, hFdbit⟩ := exists_dispatchBQP F_P R' hR'_pt
  -- Classical helpers using `computableInPolyTime_replay`.
  have hrep_pt := computableInPolyTime_replay machine
  let decState : List Bool → List Bool × List Bool := fun s =>
    ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode s).1
  have hdecState_pt : ComputableInPolyTime decState encBits (encPair encBits encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
  -- `F_id`: identity circuit on `m` bits.
  obtain ⟨F_id, hFido, hFidp, hFidlen, hFiddist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList (f := fun s : List Bool => s)
      .id' .id' (fun _ => rfl)
  -- `F_pre`: maps `u = encPair (s, s)` to `w_pad` of length `u.length`.
  let preFn (u : List Bool) : List Bool :=
    let s := ((Decoder.pair Decoder.bits Decoder.bits).decode u).1
    let p := decState s
    let w := machine.pendingRequest (replay machine p.1 p.2).1
    (w ++ List.replicate u.length false).take u.length
  have hpre_pt : ComputableInPolyTime preFn encBits encBits := by
    have hs := (ComputableInPolyTime.fst encBits encBits).comp
      (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hst := hrep_pt.comp (hdecState_pt.comp hs)
    have hcfg := (ComputableInPolyTime.fst
      (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
      (encList (encPair encBits encBool))).comp hst
    have hw := machine.pendingRequest_pt.comp hcfg
    have hrep0 := (ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits
    exact (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hw hrep0) ComputableInPolyTime.length_bits).of_enc_eq
      fun _ => rfl
  obtain ⟨F_pre, hFpreo, hFprep, hFprelen, hFpredist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hpre_pt .id'
      (fun u => by simp [preFn])
  -- `F_query := F_pre.comp F_disp`, `F_mid := F_id.bindPair F_query`.
  let F_query := F_pre.comp F_disp
  let F_mid := F_id.bindPair F_query
  have hFmid_len (m : ℕ) : F_mid.outLen m = 5 * m + 3 := by
    let s0 : List Bool := List.replicate m false
    obtain ⟨a, ha⟩ := (F_mid.outputDist ∅ [] s0).support_nonempty
    have hlen1 : a.length = F_mid.outLen m := by
      simpa [s0] using F_mid.length_of_mem_support_outputDist ∅ [] s0 ha
    dsimp only [F_mid, F_query] at ha
    rw [UniformDualOracleCircuit.outputDist_bindPair, PMF.mem_support_bind_iff] at ha
    obtain ⟨y₁, hy₁, ha'⟩ := ha
    rw [PMF.mem_support_map_iff] at ha'
    obtain ⟨y₂, hy₂, rfl⟩ := ha'
    have hy₁len : y₁.length = m := by
      simpa [s0, hFidlen] using F_id.length_of_mem_support_outputDist ∅ [] s0 hy₁
    have hin2 : (encPair encBits encBits (s0, y₁)).length = 3 * m + 1 := by
      rw [length_encPair, encBits_apply, encBits_apply, List.length_replicate, hy₁len]; omega
    have hy₂len : y₂.length = 3 * m + 2 := by
      have h := (F_pre.comp F_disp).length_of_mem_support_outputDist ∅ [] _ hy₂
      rw [UniformDualOracleCircuit.outLen_comp, hin2, hFprelen, hFdlen] at h
      simpa using h
    rw [← hlen1, length_encPair, encBits_apply, encBits_apply, hy₁len, hy₂len]; omega
  -- `F_post`: maps `v` of length `M` to `padState ((M - 3) / 5) x (log ++ [b])`.
  let postLen (M : ℕ) : ℕ := (M - 3) / 5
  have hpostLen_pt : ComputableInPolyTime postLen encUnary encUnary :=
    (ComputableInPolyTime.unary_div_const 5).comp
      (ComputableInPolyTime.unary_sub' .id' (.const 3))
  let postFn (v : List Bool) : List Bool :=
    let sa := (Decoder.pair Decoder.bits Decoder.bits).decode v
    let p := decState sa.1
    let w := machine.pendingRequest (replay machine p.1 p.2).1
    let b := sa.2.getD w.length false
    padState (postLen v.length) p.1 (p.2 ++ [b])
  have hpost_pt : ComputableInPolyTime postFn encBits encBits := by
    have hsa := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hp := hdecState_pt.comp ((ComputableInPolyTime.fst encBits encBits).comp hsa)
    have hcfg := (ComputableInPolyTime.fst
      (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
      (encList (encPair encBits encBool))).comp (hrep_pt.comp hp)
    have hwlen := ComputableInPolyTime.length_bits.comp (machine.pendingRequest_pt.comp hcfg)
    have hb := ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.snd encBits encBits).comp hsa) hwlen false
    have hlog' := ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.snd encBits encBits).comp hp) (hb.of_enc_eq fun _ => rfl)
    have hpair' := (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).comp (((ComputableInPolyTime.fst encBits encBits).comp hp).prod hlog')
    have hfr := (ComputableInPolyTime.bitsFrame encBits).comp hpair'
    have hplen := hpostLen_pt.comp ComputableInPolyTime.length_bits
    have hpad0 := (ComputableInPolyTime.bitsReplicate false).comp hplen
    exact (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hfr hpad0) hplen).of_enc_eq fun _ => rfl
  obtain ⟨F_post, hFposto, hFpostp, hFpostlen, hFpostdist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hpost_pt hpostLen_pt
      (fun v => length_padState _ _ _)
  let Step := F_mid.comp F_post
  have hStep_len (m : ℕ) : Step.outLen m = m := by
    dsimp only [Step]
    rw [UniformDualOracleCircuit.outLen_comp, hFmid_len m, hFpostlen]
    dsimp only [postLen]; omega
  -- `F_init`: maps `x` of length `n` to `padState (L n) x []` of length `L n`.
  let initFn (x : List Bool) : List Bool := padState (L x.length) x []
  have hinit_pt : ComputableInPolyTime initFn encBits encBits := by
    have hpair : ComputableInPolyTime (fun x : List Bool => encPair encBits encBits (x, []))
        encBits encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (ComputableInPolyTime.id'.prod (.const []))
    have hfr : ComputableInPolyTime
        (fun x : List Bool => frame (encPair encBits encBits (x, []))) encBits encBits :=
      (ComputableInPolyTime.bitsFrame encBits).comp hpair
    have hLx : ComputableInPolyTime (fun x : List Bool => L x.length) encBits encUnary :=
      hL_pt.comp ComputableInPolyTime.length_bits
    have hpad0 : ComputableInPolyTime (fun x : List Bool => List.replicate (L x.length) false)
        encBits encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hLx
    exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hfr hpad0) hLx
  obtain ⟨F_init, hFinito, hFinitp, hFinitlen, hFinitdist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hinit_pt hL_pt (fun x => length_padState _ _ _)
  let T_iter (m : ℕ) : ℕ := T (invStrictMono L m)
  have hT_iter_pt : ComputableInPolyTime T_iter encUnary encUnary :=
    hT_pt.comp (computableInPolyTime_invStrictMono hL_pt)
  let F_iter := UniformDualOracleCircuit.iterate T_iter hT_iter_pt Step hStep_len
  let Sim := F_init.comp F_iter
  let dec (z : List Bool) : List Bool :=
    let p := decState z
    (replay machine p.1 p.2).1.tapes.output
  have hdec_pt : ComputableInPolyTime dec encBits encBits :=
    (ComputableInPolyTime.finiteCfg_output.comp
      (ComputableInPolyTime.finiteConfig_tapes.comp
        ((ComputableInPolyTime.fst _ _).comp (hrep_pt.comp hdecState_pt))))
  have hSimo : Sim.IsOracleFree :=
    UniformDualOracleCircuit.isOracleFree_comp hFinito
      (UniformDualOracleCircuit.isOracleFree_iterate T_iter hT_iter_pt hStep_len
        (UniformDualOracleCircuit.isOracleFree_comp
          (UniformDualOracleCircuit.isOracleFree_bindPair hFido
            (UniformDualOracleCircuit.isOracleFree_comp hFpreo hFdo))
          hFposto))
  have hSimp : Sim.IsProofFree :=
    UniformDualOracleCircuit.isProofFree_comp hFinitp
      (UniformDualOracleCircuit.isProofFree_iterate T_iter hT_iter_pt hStep_len
        (UniformDualOracleCircuit.isProofFree_comp
          (UniformDualOracleCircuit.isProofFree_bindPair hFidp
            (UniformDualOracleCircuit.isProofFree_comp hFprep hFdp))
          hFpostp))
  refine ⟨Sim, dec, hSimo, hSimp, hdec_pt, fun x => ?_⟩
  let n := x.length
  let Ln := L n
  -- One-step action of `Step` on a valid state `padState Ln x log` (`log.length < T n`).
  have hStep_dist (log : List Bool) (hlog : log.length < T n) :
      let s := padState Ln x log
      let w := machine.pendingRequest (replay machine x log).1
      let uLen := 3 * Ln + 1
      let w_pad := (w ++ List.replicate uLen false).take uLen
      Step.outputDist ∅ [] s =
        (F_disp.outputDist ∅ [] w_pad).map fun ansBits =>
          padState Ln x (log ++ [ansBits.getD w.length false]) := by
    let s := padState Ln x log
    have hslen : s.length = Ln := length_padState Ln x log
    have hdec_s : decState s = (x, log) :=
      decode_padState (by dsimp only [Ln, L, n] at hlog ⊢; omega)
    dsimp only [Step, F_mid, F_query]
    rw [UniformDualOracleCircuit.outputDist_comp, UniformDualOracleCircuit.outputDist_bindPair,
      hFiddist ∅ [] s, PMF.pure_bind, UniformDualOracleCircuit.outputDist_comp,
      hFpredist ∅ [] (encPair encBits encBits (s, s)), PMF.pure_bind, PMF.bind_map]
    have hulen : (encPair encBits encBits (s, s)).length = 3 * Ln + 1 := by
      rw [length_encPair, encBits_apply]; dsimp only; rw [hslen]; omega
    set w_pad : List Bool :=
      (machine.pendingRequest (replay machine x log).1 ++
        List.replicate (3 * Ln + 1) false).take (3 * Ln + 1)
    have hpre_eq : preFn (encPair encBits encBits (s, s)) = w_pad := by
      dsimp only [preFn, w_pad]
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, hdec_s, hulen]
    rw [hpre_eq]
    refine PMF.ext fun z => ?_
    rw [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun ansBits => ?_
    by_cases hans : ansBits ∈ (F_disp.outputDist ∅ [] w_pad).support
    · have hans_len : ansBits.length = 3 * Ln + 2 := by
        have h1 := F_disp.length_of_mem_support_outputDist ∅ [] w_pad hans
        rw [hFdlen] at h1
        simpa [w_pad] using h1
      have hv_len : (encPair encBits encBits (s, ansBits)).length = 5 * Ln + 3 := by
        rw [length_encPair, encBits_apply, encBits_apply, hslen, hans_len]; omega
      have hpost_eq : postFn (encPair encBits encBits (s, ansBits)) =
          padState Ln x (log ++ [ansBits.getD
            (machine.pendingRequest (replay machine x log).1).length false]) := by
        dsimp only [postFn]
        rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, hdec_s, hv_len]
        have : postLen (5 * Ln + 3) = Ln := by dsimp only [postLen]; omega
        rw [this]
      dsimp only [Function.comp_apply]
      rw [hFpostdist ∅ [] _, hpost_eq, PMF.pure_apply]
      by_cases hz : z = padState Ln x (log ++ [ansBits.getD
          (machine.pendingRequest (replay machine x log).1).length false])
      · rw [ite_eq_left hz, ite_eq_left hz, mul_one]
      · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
    · have h0 : F_disp.outputDist ∅ [] w_pad ansBits = 0 := (PMF.apply_eq_zero_iff _ _).mpr hans
      simp [h0]
  -- Inductive bound on the probability of valid `log` of length `j` with `GoodMemo P`.
  let GoodAt (j : ℕ) : Set (List Bool) :=
    {s | ∃ log : List Bool, log.length = j ∧ s = padState Ln x log ∧
      GoodMemo P (replay machine x log).2}
  have hgood_ind : ∀ j ≤ T n,
      1 - (j : ℝ) * (ε / ((T n + 1 : ℕ) : ℝ)) ≤
        ((iteratePMF (Step.outputDist ∅ []) j (padState Ln x [])).toOuterMeasure
          (GoodAt j)).toReal := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [iteratePMF_zero, PMF.toOuterMeasure_pure_apply]
      have hmem : padState Ln x [] ∈ GoodAt 0 :=
        ⟨[], rfl, rfl, fun _ h => by simp [replay] at h⟩
      simp [hmem]
    | succ j ih =>
      intro hj
      have hj_lt : j < T n := Nat.lt_of_succ_le hj
      let μ_j := iteratePMF (Step.outputDist ∅ []) j (padState Ln x [])
      -- For every `s ∈ GoodAt j`, `Step.outputDist ∅ [] s` stays in `GoodAt (j + 1)`
      -- with probability at least `1 - ε / (T n + 1)`.
      have hstep_good (s : List Bool) (hs : s ∈ GoodAt j) :
          1 - ε / ((T n + 1 : ℕ) : ℝ) ≤
            ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal := by
        obtain ⟨log, hlog_len, rfl, hgm⟩ := hs
        have hlt : log.length < T n := hlog_len ▸ hj_lt
        rw [hStep_dist log hlt, PMF.toOuterMeasure_map_apply]
        set w := machine.pendingRequest (replay machine x log).1
        set uLen := 3 * Ln + 1
        set w_pad := (w ++ List.replicate uLen false).take uLen
        have hw_le_log : w.length ≤ log.length :=
          machine.length_pendingRequest_le (replay_invariants machine x log).1
        have hw_le_uLen : w.length ≤ uLen := by dsimp only [uLen, Ln, L]; omega
        have hw_take : w_pad.take w.length = w := by
          dsimp only [w_pad]
          rw [List.take_take, Nat.min_eq_left hw_le_uLen, List.take_append_of_le_length le_rfl,
            List.take_length]
        have hR_le : ((8 : ℝ) / 9) ^ (R' w_pad.length) ≤ ε / ((T n + 1 : ℕ) : ℝ) := by
          have hwpad_len : w_pad.length = uLen := by simp [w_pad]
          have hT_le_uLen : T n ≤ uLen := by dsimp only [uLen, Ln, L]; omega
          have h1 := herr_R' w_pad.length
          rw [hwpad_len] at h1 ⊢
          exact h1.trans (div_le_div_of_nonneg_left hε.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hT_le_uLen 1))
        have hgood_of (b : Bool) (hb : (w ∈ P.yes → b = true) ∧ (w ∈ P.no → b = false)) :
            padState Ln x (log ++ [b]) ∈ GoodAt (j + 1) := by
          refine ⟨log ++ [b], by simp [hlog_len], rfl, ?_⟩
          rw [replay_append_singleton]
          dsimp only [replayOne]
          split_ifs
          · cases (replay machine x log).2.find? (fun p => p.1 == w) with
            | some _ => exact hgm
            | none =>
              intro e he
              rcases List.mem_cons.mp he with rfl | he
              · exact hb
              · exact hgm e he
          · exact hgm
        by_cases hwy : w ∈ P.yes
        · have hsub : {r : List Bool | r.getD w.length false = true} ⊆
              (fun ansBits : List Bool => padState Ln x (log ++ [ansBits.getD w.length false])) ⁻¹'
                GoodAt (j + 1) := by
            intro r hr
            refine hgood_of _ ⟨fun _ => hr, fun hno =>
              (Set.disjoint_left.mp P.disjoint hwy hno).elim⟩
          have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
            ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure.mono hsub)
          change ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure _).toReal ≤ _ at hmono
          have hbit := hFdbit ∅ [] w_pad w.length (by simp [w_pad, hw_le_uLen])
          have hamp := F_P.one_sub_le_acceptProb_amplify (.const (R' w_pad.length)) (hPyes w hwy)
          rw [hw_take] at hbit
          linarith
        · by_cases hwn : w ∈ P.no
          · have hsub : {r : List Bool | r.getD w.length false = true}ᶜ ⊆
                (fun ansBits : List Bool =>
                  padState Ln x (log ++ [ansBits.getD w.length false])) ⁻¹'
                  GoodAt (j + 1) := by
              intro r hr
              have hrf : r.getD w.length false = false := by
                cases h : r.getD w.length false
                · rfl
                · exact absurd h hr
              exact hgood_of _ ⟨fun hy => absurd hy hwy, fun _ => hrf⟩
            have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
              ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure.mono hsub)
            change ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure _).toReal ≤ _ at hmono
            rw [pmf_toOuterMeasure_compl_toReal] at hmono
            have hbit := hFdbit ∅ [] w_pad w.length (by simp [w_pad, hw_le_uLen])
            have hamp := F_P.acceptProb_amplify_le (.const (R' w_pad.length)) (hPno w hwn)
            rw [hw_take] at hbit
            linarith
          · have hsub : Set.univ ⊆
                (fun ansBits : List Bool =>
                  padState Ln x (log ++ [ansBits.getD w.length false])) ⁻¹'
                  GoodAt (j + 1) :=
              fun r _ => hgood_of _ ⟨fun hy => absurd hy hwy, fun hn => absurd hn hwn⟩
            have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
              ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure.mono hsub)
            change ((F_disp.outputDist ∅ [] w_pad).toOuterMeasure _).toReal ≤ _ at hmono
            have h1 : (F_disp.outputDist ∅ [] w_pad).toOuterMeasure Set.univ = 1 := by
              rw [PMF.toOuterMeasure_apply]
              simp [(F_disp.outputDist ∅ [] w_pad).tsum_coe]
            rw [h1, ENNReal.toReal_one] at hmono
            have hnn : 0 ≤ ε / ((T n + 1 : ℕ) : ℝ) := by positivity
            linarith
      -- Combine via the Markov bind inequality:
      -- `Pr[Good_{j+1}] ≥ Pr[Good_j] * (1 - δ) ≥ (1 - j * δ) - δ = 1 - (j + 1) * δ`.
      have hfin_supp : Set.Finite μ_j.support := by
        refine Set.Finite.subset ((Set.finite_univ (α := Fin Ln → Bool)).image List.ofFn)
          fun s hs => ?_
        have hlen_s : s.length = Ln := by
          have hall : ∀ (k' : ℕ) (u : List Bool),
              u ∈ (iteratePMF (Step.outputDist ∅ []) k' (padState Ln x [])).support →
                u.length = Ln := by
            intro k'
            induction k' with
            | zero =>
              intro u hu
              rw [iteratePMF_zero, PMF.mem_support_pure_iff] at hu
              rw [hu]; exact length_padState Ln x []
            | succ k' ih' =>
              intro u hu
              rw [iteratePMF_succ, PMF.mem_support_bind_iff] at hu
              obtain ⟨s', hs', hss'⟩ := hu
              have := Step.length_of_mem_support_outputDist ∅ [] s' hss'
              rw [hStep_len, ih' s' hs'] at this
              exact this
          exact hall j s hs
        exact ⟨fun i => s[i.1]'(by omega), Set.mem_univ _,
          List.ext_getElem (by rw [List.length_ofFn, hlen_s]) fun i hi _ => List.getElem_ofFn hi⟩
      have hbind_eq :
          ((iteratePMF (Step.outputDist ∅ []) (j + 1) (padState Ln x [])).toOuterMeasure
            (GoodAt (j + 1))).toReal =
          ∑ s ∈ hfin_supp.toFinset,
            (μ_j s).toReal * ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal := by
        rw [iteratePMF_succ, PMF.toOuterMeasure_bind_apply,
          tsum_eq_sum (s := hfin_supp.toFinset)]
        · rw [ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (pmf_toOuterMeasure_ne_top _ _)]
          exact sum_congr rfl fun s _ => ENNReal.toReal_mul
        · intro s hs
          have h0 : μ_j s = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun h =>
            hs (hfin_supp.mem_toFinset.mpr h)
          dsimp only [μ_j] at h0
          rw [h0, zero_mul]
      have hμ_good : (μ_j.toOuterMeasure (GoodAt j)).toReal =
          ∑ s ∈ hfin_supp.toFinset.filter (· ∈ GoodAt j), (μ_j s).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := hfin_supp.toFinset)]
        · rw [ENNReal.toReal_sum fun s _ => by
            by_cases h : s ∈ GoodAt j <;> simp [Set.indicator, h, PMF.apply_ne_top], sum_filter]
          refine sum_congr rfl fun s _ => ?_
          by_cases h : s ∈ GoodAt j <;> simp [Set.indicator, h]
        · intro s hs
          have h0 : μ_j s = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun h =>
            hs (hfin_supp.mem_toFinset.mpr h)
          simp [Set.indicator, h0]
      rw [hbind_eq]
      by_cases hδ1 : ε / ((T n + 1 : ℕ) : ℝ) ≤ 1
      · have hlb : (∑ s ∈ hfin_supp.toFinset.filter (· ∈ GoodAt j), (μ_j s).toReal) *
            (1 - ε / ((T n + 1 : ℕ) : ℝ)) ≤
            ∑ s ∈ hfin_supp.toFinset,
              (μ_j s).toReal *
                ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal := by
          calc (∑ s ∈ hfin_supp.toFinset.filter (· ∈ GoodAt j), (μ_j s).toReal) *
                (1 - ε / ((T n + 1 : ℕ) : ℝ))
              = ∑ s ∈ hfin_supp.toFinset.filter (· ∈ GoodAt j),
                  (μ_j s).toReal * (1 - ε / ((T n + 1 : ℕ) : ℝ)) := sum_mul ..
            _ ≤ ∑ s ∈ hfin_supp.toFinset.filter (· ∈ GoodAt j),
                  (μ_j s).toReal *
                    ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal :=
                sum_le_sum fun s hs =>
                  mul_le_mul_of_nonneg_left (hstep_good s (mem_filter.mp hs).2)
                    ENNReal.toReal_nonneg
            _ ≤ ∑ s ∈ hfin_supp.toFinset,
                  (μ_j s).toReal *
                    ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        rw [← hμ_good] at hlb
        have hih := ih (Nat.le_of_succ_le hj)
        have hμ_le1 : (μ_j.toOuterMeasure (GoodAt j)).toReal ≤ 1 := by
          have := ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ_j (GoodAt j))
          simpa using this
        have hnn : 0 ≤ (j : ℝ) * (ε / ((T n + 1 : ℕ) : ℝ)) := by positivity
        have h1δ : 0 ≤ 1 - ε / ((T n + 1 : ℕ) : ℝ) := by linarith
        have hprod : 1 - ((j + 1 : ℕ) : ℝ) * (ε / ((T n + 1 : ℕ) : ℝ)) ≤
            (μ_j.toOuterMeasure (GoodAt j)).toReal * (1 - ε / ((T n + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one]
          nlinarith [mul_nonneg hnn (by positivity : 0 ≤ ε / ((T n + 1 : ℕ) : ℝ))]
        exact hprod.trans hlb
      · have h0 : 0 ≤ ∑ s ∈ hfin_supp.toFinset,
            (μ_j s).toReal * ((Step.outputDist ∅ [] s).toOuterMeasure (GoodAt (j + 1))).toReal :=
          sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have hneg : 1 - ((j + 1 : ℕ) : ℝ) * (ε / ((T n + 1 : ℕ) : ℝ)) ≤ 0 := by
          rw [Nat.cast_add, Nat.cast_one]
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
        exact hneg.trans h0
  -- Connect `Sim.outputDist ∅ [] x` to `iteratePMF` at `j = T n` and `GoodAt (T n)`.
  have hSim_dist : Sim.outputDist ∅ [] x =
      iteratePMF (Step.outputDist ∅ []) (T n) (padState Ln x []) := by
    dsimp only [Sim, F_iter]
    rw [UniformDualOracleCircuit.outputDist_comp, hFinitdist ∅ [] x, PMF.pure_bind,
      UniformDualOracleCircuit.outputDist_iterate]
    have hT_eq : T_iter (initFn x).length = T n := by
      have hlen : (initFn x).length = Ln := length_padState Ln x []
      rw [hlen]
      dsimp only [T_iter, Ln]
      rw [invStrictMono_apply hL_strict hL_ge n]
    rw [hT_eq]
  rw [hSim_dist]
  have hsub : GoodAt (T n) ⊆
      {z | ∃ O : Set (List Bool), P.yes ⊆ O ∧ Disjoint O P.no ∧
        dec z = OracleComp.interpret (m := Id) (languageOracle O) (prog x)} := by
    rintro z ⟨log, hlog_len, rfl, hgm⟩
    let O := oracleOfMemo P (replay machine x log).2
    obtain ⟨hyO, hnoO⟩ := oracleOfMemo_admissible hgm
    refine ⟨O, hyO, hnoO, ?_⟩
    have hdec_z : decState (padState Ln x log) = (x, log) :=
      decode_padState (by dsimp only [Ln, L, n] at hlog_len ⊢; omega)
    dsimp only [dec]
    rw [hdec_z, replay_eq_iterate_answerStep machine P x log, hlog_len]
    have hrun := machine.interpret_run_pure_false (languageOracle O) (T n) x
    have hprog_eq := hmach x (languageOracle O)
    simpa only [encBits_apply, T, n] using hrun.symm.trans hprog_eq
  have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((iteratePMF (Step.outputDist ∅ []) (T n) (padState Ln x [])).toOuterMeasure.mono hsub)
  change ((iteratePMF (Step.outputDist ∅ []) (T n) (padState Ln x [])).toOuterMeasure _).toReal ≤ _
    at hmono
  have hTn_bd := hgood_ind (T n) le_rfl
  have hfrac : (T n : ℝ) * (ε / ((T n + 1 : ℕ) : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : (T n : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  linarith

end Papers.arxiv_2411_00946
