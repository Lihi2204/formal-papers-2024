module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.PartrecCode
public import Papers.arxiv_2411_15979.FiniteTerms

import Mathlib.Tactic.FinCases

/-!
# Two-Counter Machines, Algebraic Transition Semantics, and Determinism

This module formalizes Section 3 (`sec:machines`, up through the deterministic step lemma
`main.tex:643–765`) of `arXiv:2411.15979v1` in `FreePreKA` under standard Lean axioms:

* `TwoCounterInstr` and `TwoCounterMachine` (`def:two-counter-machine`), plus `FinTwoCounterMachine`
  equipped with `Primcodable` / `Denumerable` syntactic encodings (`⟨M, n⟩`).
* `MachineSym`, `machineCommSet`, `runningConfigs`, and `allConfigs` (`def:configurations`).
* `encodeInstr`, `transitionRel`, and `HaltsWith` (`def:two-counter-transition`).
* Functional step semantics `evalInstrFun` and deterministic characterization
  `transitionRel_step_iff` (`main.tex:745–765`), together with syntactic step iteration `runSteps`
  matching transitive closure of `Relates M.transitionRel`.

## Main declarations

* `Papers.arxiv_2411_15979.TwoCounterInstr`,
  `Papers.arxiv_2411_15979.TwoCounterMachine`,
  `Papers.arxiv_2411_15979.FinTwoCounterMachine`: two-counter machine instructions, general
  machines over finite control state types `Q`, and primitive-codable canonical machines on
  `Fin (numStates + 1)`.
* `Papers.arxiv_2411_15979.MachineSym`,
  `Papers.arxiv_2411_15979.machineCommSet`,
  `Papers.arxiv_2411_15979.runningConfigs`,
  `Papers.arxiv_2411_15979.allConfigs`: symbol alphabet `Σ_M` and configuration languages
  `C_M`, `T_M`.
* `Papers.arxiv_2411_15979.TwoCounterMachine.encodeInstr`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.HaltsWith`: algebraic transition relation `R_M`
  and halting/output predicate.
* `Papers.arxiv_2411_15979.TwoCounterMachine.evalInstrFun`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_step_iff`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.relates_halt_pos_counter_false`:
  deterministic single-step equivalence (`main.tex:745–765`) and `Halt` counterexample.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`\label{def:two-counter-machine}`, `main.tex` lines 643–765):
  `TwoCounterInstr`, `TwoCounterMachine`, `MachineSym`, `machineCommSet`, `runningConfigs`,
  `allConfigs`, `TwoCounterMachine.encodeInstr`, `TwoCounterMachine.transitionRel`,
  `TwoCounterMachine.HaltsWith`, `TwoCounterMachine.evalInstrFun`,
  `TwoCounterMachine.transitionRel_step_iff`, and
  `TwoCounterMachine.relates_halt_pos_counter_false`.

## Formalization Notes

* `main.tex:734, 745–765`: `encodeInstr (.halt x) = (c_x)_r` omits `a_l^* b_l^*`, so
  positive-counter halt configurations fail (`TwoCounterMachine.relates_halt_pos_counter_false`);
  repaired sharply in `TwoCounterMachine.transitionRel_step_iff`
  (`∀ x, M.instr q = .halt x → n = 0 ∧ m = 0`).
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u

/-! ### Instructions and Two-Counter Machines (`def:two-counter-machine`) -/

/-- Counter selector `{1, 2}` for a two-counter machine (`r ∈ {1, 2}`). -/
inductive CounterId : Type
  /-- Counter `1` (encoded by occurrences of `a`). -/
  | one : CounterId
  /-- Counter `2` (encoded by occurrences of `b`). -/
  | two : CounterId
  deriving DecidableEq, Repr, Inhabited

/-- Fintype instance on `CounterId`. -/
instance instFintypeCounterId : Fintype CounterId where
  elems := {.one, .two}
  complete c := by cases c <;> simp

/-- Equiv identifying `CounterId` with `Bool`. -/
def counterIdEquivBool : CounterId ≃ Bool where
  toFun | .one => false | .two => true
  invFun | false => .one | true => .two
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

/-- `Primcodable` instance on `CounterId`. -/
instance instPrimcodableCounterId : Primcodable CounterId :=
  Primcodable.ofEquiv Bool counterIdEquivBool

/-- Instruction set `I_M` of a two-counter machine over control state type `Q`
(`def:two-counter-machine`). -/
inductive TwoCounterInstr (Q : Type u) : Type u
  /-- Increment counter `r` by `1` and transition to control state `q`. -/
  | inc (r : CounterId) (q : Q) : TwoCounterInstr Q
  /-- Branch on counter `r`: if `0`, go to `q₁`; if `p + 1`, decrement to `p` and go to `q₂`. -/
  | jzdec (r : CounterId) (q₁ q₂ : Q) : TwoCounterInstr Q
  /-- Halt and emit boolean output `x ∈ {false (0), true (1)}`. -/
  | halt (x : Bool) : TwoCounterInstr Q
  deriving DecidableEq, Repr

/-- Transport a `TwoCounterInstr` along a function `f : Q → Q'`. -/
def TwoCounterInstr.map {Q Q' : Type*} (f : Q → Q') :
    TwoCounterInstr Q → TwoCounterInstr Q'
  | .inc r q => .inc r (f q)
  | .jzdec r q₁ q₂ => .jzdec r (f q₁) (f q₂)
  | .halt x => .halt x

@[simp] theorem TwoCounterInstr.map_inc {Q Q' : Type*} (f : Q → Q') (r : CounterId) (q : Q) :
    (TwoCounterInstr.inc r q).map f = .inc r (f q) := by dsimp [TwoCounterInstr.map]

@[simp] theorem TwoCounterInstr.map_jzdec {Q Q' : Type*} (f : Q → Q')
    (r : CounterId) (q₁ q₂ : Q) :
    (TwoCounterInstr.jzdec r q₁ q₂).map f = .jzdec r (f q₁) (f q₂) := by
  dsimp [TwoCounterInstr.map]

@[simp] theorem TwoCounterInstr.map_halt {Q Q' : Type*} (f : Q → Q') (x : Bool) :
    (TwoCounterInstr.halt x : TwoCounterInstr Q).map f = .halt x := by
  dsimp [TwoCounterInstr.map]

@[simp] theorem TwoCounterInstr.map_id {Q : Type*} (i : TwoCounterInstr Q) :
    i.map id = i := by cases i <;> rfl

theorem TwoCounterInstr.map_comp {Q Q' Q'' : Type*} (g : Q' → Q'') (f : Q → Q')
    (i : TwoCounterInstr Q) :
    (i.map f).map g = i.map (g ∘ f) := by cases i <;> rfl

/-- Encoding equivalence `TwoCounterInstr Q ≃ (CounterId × Q) ⊕ (CounterId × Q × Q) ⊕ Bool`. -/
def twoCounterInstrEquiv {Q : Type*} :
    TwoCounterInstr Q ≃ (CounterId × Q) ⊕ (CounterId × Q × Q) ⊕ Bool where
  toFun
    | .inc r q => .inl (r, q)
    | .jzdec r q₁ q₂ => .inr (.inl (r, q₁, q₂))
    | .halt x => .inr (.inr x)
  invFun
    | .inl (r, q) => .inc r q
    | .inr (.inl (r, q₁, q₂)) => .jzdec r q₁ q₂
    | .inr (.inr x) => .halt x
  left_inv i := by cases i <;> rfl
  right_inv v := by
    rcases v with ⟨r, q⟩ | ⟨r, q₁, q₂⟩ | x <;> rfl

/-- `Primcodable` instance on `TwoCounterInstr Q` for any `[Primcodable Q]`. -/
instance instPrimcodableTwoCounterInstr {Q : Type} [Primcodable Q] :
    Primcodable (TwoCounterInstr Q) :=
  Primcodable.ofEquiv _ twoCounterInstrEquiv

/-- A **two-counter machine** `M = (Q_M, q̇, ι)` (`def:two-counter-machine`), consisting of an
initial control state `init : Q` and transition table `instr : Q → TwoCounterInstr Q`. -/
@[ext]
structure TwoCounterMachine (Q : Type u) where
  /-- Initial control state `q̇`. -/
  init : Q
  /-- Transition table `ι : Q → I_M`. -/
  instr : Q → TwoCounterInstr Q

/-- `DecidableEq` on `TwoCounterMachine (Fin n)` via pointwise `Fin` equality. -/
instance instDecidableEqTwoCounterMachineFin {n : ℕ} :
    DecidableEq (TwoCounterMachine (Fin n)) := fun m₁ m₂ ↦
  if h : m₁.init = m₂.init ∧ ∀ i : Fin n, m₁.instr i = m₂.instr i then
    isTrue (TwoCounterMachine.ext h.1 (funext h.2))
  else
    isFalse fun heq ↦ h ⟨congrArg TwoCounterMachine.init heq,
      fun i ↦ congrFun (congrArg TwoCounterMachine.instr heq) i⟩

/-- Syntactic finite-state two-counter machine packaged with explicit control-state count
`numStates + 1` so `Fin (numStates + 1)` is nonempty and primitive-codable (`⟨M⟩`). -/
@[ext]
structure FinTwoCounterMachine : Type where
  /-- Number of states minus one (`Q = Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Underlying `TwoCounterMachine (Fin (numStates + 1))`. -/
  machine : TwoCounterMachine (Fin (numStates + 1))

instance instDecidableEqFinTwoCounterMachine : DecidableEq FinTwoCounterMachine := by
  intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    exact decidable_of_iff (m₁ = m₂) ⟨fun h ↦ congrArg (FinTwoCounterMachine.mk k₁) h,
      fun h ↦ by cases h; rfl⟩
  · exact isFalse fun h ↦ hk (congrArg FinTwoCounterMachine.numStates h)

/-- Relabel `M : TwoCounterMachine Q` along an equivalence `e : Q ≃ Q'`. -/
def TwoCounterMachine.mapEquiv {Q Q' : Type*} (M : TwoCounterMachine Q) (e : Q ≃ Q') :
    TwoCounterMachine Q' where
  init := e M.init
  instr q' := (M.instr (e.symm q')).map e

@[simp] theorem TwoCounterMachine.mapEquiv_init {Q Q' : Type*} (M : TwoCounterMachine Q)
    (e : Q ≃ Q') :
    (M.mapEquiv e).init = e M.init := by rfl

@[simp] theorem TwoCounterMachine.mapEquiv_instr {Q Q' : Type*} (M : TwoCounterMachine Q)
    (e : Q ≃ Q') (q' : Q') :
    (M.mapEquiv e).instr q' = (M.instr (e.symm q')).map e := by rfl

private def instrToNat {k : ℕ} : TwoCounterInstr (Fin (k + 1)) → TwoCounterInstr ℕ
  | .inc r q => .inc r q.1
  | .jzdec r q₁ q₂ => .jzdec r q₁.1 q₂.1
  | .halt x => .halt x

private theorem instrToNat_inj {k : ℕ} : Function.Injective (instrToNat (k := k)) := by
  intro i₁ i₂ h
  cases i₁ with
  | inc r₁ q₁ =>
      cases i₂ with
      | inc r₂ q₂ =>
          simp only [instrToNat, TwoCounterInstr.inc.injEq] at h
          rcases h with ⟨rfl, hq⟩; rw [Fin.ext hq]
      | jzdec => simp [instrToNat] at h
      | halt => simp [instrToNat] at h
  | jzdec r₁ q₁ q₂ =>
      cases i₂ with
      | inc => simp [instrToNat] at h
      | jzdec r₂ q₁' q₂' =>
          simp only [instrToNat, TwoCounterInstr.jzdec.injEq] at h
          rcases h with ⟨rfl, h1, h2⟩; rw [Fin.ext h1, Fin.ext h2]
      | halt => simp [instrToNat] at h
  | halt x₁ =>
      cases i₂ with
      | inc => simp [instrToNat] at h
      | jzdec => simp [instrToNat] at h
      | halt x₂ => simp only [instrToNat, TwoCounterInstr.halt.injEq] at h; rw [h]

/-- Canonical injective encoding tuple for `FinTwoCounterMachine`:
`(numStates, init.1, List.ofFn (fun i ↦ instrToNat (instr i)))`. -/
def FinTwoCounterMachine.rawTuple (M : FinTwoCounterMachine) :
    ℕ × ℕ × List (TwoCounterInstr ℕ) :=
  (M.numStates, M.machine.init.1, List.ofFn fun i : Fin (M.numStates + 1) ↦
    instrToNat (M.machine.instr i))

theorem FinTwoCounterMachine.rawTuple_def (M : FinTwoCounterMachine) :
    M.rawTuple =
      (M.numStates, M.machine.init.1, List.ofFn fun i : Fin (M.numStates + 1) ↦
        (M.machine.instr i).map Fin.val) := by
  refine Prod.ext rfl (Prod.ext rfl (List.ext_getElem (by simp [rawTuple]) fun i hi₁ hi₂ ↦ ?_))
  simp only [rawTuple, List.getElem_ofFn]
  cases M.machine.instr ⟨i, by simpa [rawTuple] using hi₁⟩ <;> rfl

private theorem rawTuple_injective : Function.Injective FinTwoCounterMachine.rawTuple := by
  intro M₁ M₂ h
  simp only [FinTwoCounterMachine.rawTuple, Prod.mk.injEq] at h
  rcases h with ⟨hk, hinit, hlist⟩
  rcases M₁ with ⟨k₁, m₁⟩
  rcases M₂ with ⟨k₂, m₂⟩
  dsimp only at hk hinit hlist
  subst hk
  have him : m₁.init = m₂.init := Fin.ext hinit
  have hinstr : m₁.instr = m₂.instr := by
    funext i
    have hi := congrArg (fun L : List (TwoCounterInstr ℕ) ↦ L[i.1]?) hlist
    have hi₁ : i.1 < (List.ofFn fun j : Fin (k₁ + 1) ↦ instrToNat (m₁.instr j)).length := by
      simp
    have hi₂ : i.1 < (List.ofFn fun j : Fin (k₁ + 1) ↦ instrToNat (m₂.instr j)).length := by
      simp
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      List.getElem_ofFn, List.getElem_ofFn] at hi
    exact instrToNat_inj (Option.some.inj hi)
  exact congrArg (FinTwoCounterMachine.mk k₁) (TwoCounterMachine.ext him hinstr)

/-- Decidable instruction bounds check on `TwoCounterInstr ℕ`. -/
def instrWithinBound (bound : ℕ) : TwoCounterInstr ℕ → Prop
  | .inc _ q => q < bound
  | .jzdec _ q₁ q₂ => q₁ < bound ∧ q₂ < bound
  | .halt _ => True

@[simp] theorem instrWithinBound_inc (bound : ℕ) (r : CounterId) (q : ℕ) :
    instrWithinBound bound (.inc r q) ↔ q < bound := Iff.rfl

@[simp] theorem instrWithinBound_jzdec (bound : ℕ) (r : CounterId) (q₁ q₂ : ℕ) :
    instrWithinBound bound (.jzdec r q₁ q₂) ↔ q₁ < bound ∧ q₂ < bound := Iff.rfl

@[simp] theorem instrWithinBound_halt (bound : ℕ) (x : Bool) :
    instrWithinBound bound (.halt x) ↔ True := Iff.rfl

instance instDecidableInstrWithinBound (bound : ℕ) :
    DecidablePred (instrWithinBound bound) := fun i ↦ by
  cases i with
  | inc _ q => exact inferInstanceAs (Decidable (q < bound))
  | jzdec _ q₁ q₂ => exact inferInstanceAs (Decidable (q₁ < bound ∧ q₂ < bound))
  | halt _ => exact inferInstanceAs (Decidable True)

/-- Convert a bounded `TwoCounterInstr ℕ` back into `TwoCounterInstr (Fin bound)`. -/
def natToInstr {bound : ℕ} :
    (i : TwoCounterInstr ℕ) → instrWithinBound bound i → TwoCounterInstr (Fin bound)
  | .inc r q, h => .inc r ⟨q, h⟩
  | .jzdec r q₁ q₂, h => .jzdec r ⟨q₁, h.1⟩ ⟨q₂, h.2⟩
  | .halt x, _ => .halt x

@[simp] theorem natToInstr_inc {bound : ℕ} (r : CounterId) (q : ℕ)
    (h : instrWithinBound bound (.inc r q)) :
    natToInstr (.inc r q) h = .inc r ⟨q, (instrWithinBound_inc bound r q).mp h⟩ := by rfl

@[simp] theorem natToInstr_jzdec {bound : ℕ} (r : CounterId) (q₁ q₂ : ℕ)
    (h : instrWithinBound bound (.jzdec r q₁ q₂)) :
    natToInstr (.jzdec r q₁ q₂) h =
      .jzdec r ⟨q₁, ((instrWithinBound_jzdec bound r q₁ q₂).mp h).1⟩
        ⟨q₂, ((instrWithinBound_jzdec bound r q₁ q₂).mp h).2⟩ := by rfl

@[simp] theorem natToInstr_halt {bound : ℕ} (x : Bool)
    (h : instrWithinBound bound (.halt x)) :
    natToInstr (.halt x) h = .halt x := by rfl

private theorem instrToNat_natToInstr {k : ℕ} (i : TwoCounterInstr ℕ)
    (h : instrWithinBound (k + 1) i) :
    instrToNat (k := k) (natToInstr i h) = i := by
  cases i <;> rfl

/-- Validity predicate characterizing `Set.range FinTwoCounterMachine.rawTuple`. -/
def finMachinePred (p : ℕ × ℕ × List (TwoCounterInstr ℕ)) : Prop :=
  p.2.1 < p.1 + 1 ∧ p.2.2.length = p.1 + 1 ∧
    ∀ instr ∈ p.2.2, instrWithinBound (p.1 + 1) instr

theorem finMachinePred_iff (p : ℕ × ℕ × List (TwoCounterInstr ℕ)) :
    finMachinePred p ↔
      p.2.1 < p.1 + 1 ∧ p.2.2.length = p.1 + 1 ∧
        ∀ instr ∈ p.2.2, instrWithinBound (p.1 + 1) instr :=
  Iff.rfl

instance instDecidablePredFinMachinePred : DecidablePred finMachinePred := fun p ↦
  inferInstanceAs (Decidable (p.2.1 < p.1 + 1 ∧ p.2.2.length = p.1 + 1 ∧
    ∀ instr ∈ p.2.2, instrWithinBound (p.1 + 1) instr))

private theorem primrecRel_instrWithinBound :
    PrimrecRel fun (i : TwoCounterInstr ℕ) (bound : ℕ) ↦ instrWithinBound bound i := by
  have hdec : Primrec₂ fun (i : TwoCounterInstr ℕ) (bound : ℕ) ↦
      decide (instrWithinBound bound i) := by
    have h₁ : Primrec₂ fun (p : TwoCounterInstr ℕ × ℕ) (x : CounterId × ℕ) ↦
        decide (x.2 < p.2) := by
      have hlt : PrimrecRel fun (a b : ℕ) ↦ a < b := Primrec.nat_lt
      exact (hlt.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).decide.to₂
    have h₂ : Primrec₂ fun (p : TwoCounterInstr ℕ × ℕ) (x : CounterId × ℕ × ℕ) ↦
        decide (x.2.1 < p.2 ∧ x.2.2 < p.2) := by
      have hlt : PrimrecRel fun (a b : ℕ) ↦ a < b := Primrec.nat_lt
      have hp1 : PrimrecPred fun q : (TwoCounterInstr ℕ × ℕ) × (CounterId × ℕ × ℕ) ↦
          q.2.2.1 < q.1.2 :=
        hlt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)
      have hp2 : PrimrecPred fun q : (TwoCounterInstr ℕ × ℕ) × (CounterId × ℕ × ℕ) ↦
          q.2.2.2 < q.1.2 :=
        hlt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)
      exact (hp1.and hp2).decide.to₂
    have hcases := Primrec.sumCasesOn (Primrec.of_equiv.comp (Primrec.fst :
        Primrec fun p : TwoCounterInstr ℕ × ℕ ↦ p.1)) h₁
      (Primrec.sumCasesOn (Primrec.snd : Primrec fun q :
          (TwoCounterInstr ℕ × ℕ) × ((CounterId × ℕ × ℕ) ⊕ Bool) ↦ q.2)
        (h₂.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (Primrec.const true).to₂).to₂
    refine Primrec₂.mk (hcases.of_eq fun ⟨i, bound⟩ ↦ ?_)
    cases i <;> rfl
  exact hdec.primrecRel

theorem primrecPred_finMachinePred : PrimrecPred finMachinePred := by
  have hk : Primrec (fun p : ℕ × ℕ × List (TwoCounterInstr ℕ) ↦ p.1 + 1) :=
    Primrec.succ.comp Primrec.fst
  have hinit : PrimrecPred fun p : ℕ × ℕ × List (TwoCounterInstr ℕ) ↦ p.2.1 < p.1 + 1 :=
    PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.snd) hk
  have hlen : PrimrecPred fun p : ℕ × ℕ × List (TwoCounterInstr ℕ) ↦ p.2.2.length = p.1 + 1 :=
    PrimrecRel.comp Primrec.eq (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) hk
  have hforall : PrimrecPred fun p : ℕ × ℕ × List (TwoCounterInstr ℕ) ↦
      ∀ instr ∈ p.2.2, instrWithinBound (p.1 + 1) instr :=
    (PrimrecRel.forall_mem_list primrecRel_instrWithinBound).comp
      (Primrec.snd.comp Primrec.snd) hk
  exact hinit.and (hlen.and hforall)

/-- Equivalence between `FinTwoCounterMachine` and valid encoding tuples. -/
def finMachineEquivSubtype : FinTwoCounterMachine ≃ Subtype finMachinePred where
  toFun M :=
    ⟨M.rawTuple, Nat.lt_of_lt_of_eq M.machine.init.2 rfl, List.length_ofFn, by
      intro instr hi
      change instr ∈ List.ofFn (fun i : Fin (M.numStates + 1) ↦ instrToNat (M.machine.instr i))
        at hi
      rw [List.mem_ofFn] at hi
      obtain ⟨j, rfl⟩ := hi
      rcases hj : M.machine.instr j with ⟨r, q⟩ | ⟨r, q₁, q₂⟩ | x
      · exact q.isLt
      · exact ⟨q₁.isLt, q₂.isLt⟩
      · trivial⟩
  invFun s :=
    { numStates := s.1.1
      machine :=
        { init := ⟨s.1.2.1, s.2.1⟩
          instr := fun i ↦
            have hi : i.1 < s.1.2.2.length := by rw [s.2.2.1]; exact i.2
            natToInstr s.1.2.2[i.1] (s.2.2.2 _ (List.getElem_mem hi)) } }
  left_inv M := by
    refine rawTuple_injective ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    refine List.ext_getElem (by simp [FinTwoCounterMachine.rawTuple]) fun i hi₁ hi₂ ↦ ?_
    simp only [FinTwoCounterMachine.rawTuple, List.getElem_ofFn, Fin.eta] at hi₁ ⊢
    exact instrToNat_natToInstr _ _
  right_inv s := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    refine List.ext_getElem (by simp [FinTwoCounterMachine.rawTuple, s.2.2.1]) fun i hi₁ hi₂ ↦ ?_
    simp only [FinTwoCounterMachine.rawTuple, List.getElem_ofFn]
    exact instrToNat_natToInstr _ _

@[simp] theorem finMachineEquivSubtype_apply_val (M : FinTwoCounterMachine) :
    (finMachineEquivSubtype M).1 = M.rawTuple := by rfl

@[simp] theorem finMachineEquivSubtype_symm_numStates (s : Subtype finMachinePred) :
    (finMachineEquivSubtype.symm s).numStates = s.1.1 := by rfl

@[simp] theorem finMachineEquivSubtype_symm_init_val (s : Subtype finMachinePred) :
    (finMachineEquivSubtype.symm s).machine.init.1 = s.1.2.1 := by rfl

theorem finMachineEquivSubtype_symm_instr_map (s : Subtype finMachinePred)
    (i : Fin ((finMachineEquivSubtype.symm s).numStates + 1)) :
    s.1.2.2[i.1]? = some (((finMachineEquivSubtype.symm s).machine.instr i).map Fin.val) := by
  have hinv := congrArg Subtype.val (finMachineEquivSubtype.apply_symm_apply s)
  rw [finMachineEquivSubtype_apply_val, FinTwoCounterMachine.rawTuple_def] at hinv
  have hlist := congrArg (fun p ↦ p.2.2) hinv
  have hget : (List.ofFn fun j : Fin ((finMachineEquivSubtype.symm s).numStates + 1) ↦
      ((finMachineEquivSubtype.symm s).machine.instr j).map Fin.val)[i.1]? =
      some (((finMachineEquivSubtype.symm s).machine.instr i).map Fin.val) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  exact (congrArg (fun L : List (TwoCounterInstr ℕ) ↦ L[i.1]?) hlist).symm.trans hget

instance instPrimcodableSubtypeFinMachinePred : Primcodable (Subtype finMachinePred) :=
  Primcodable.subtype primrecPred_finMachinePred

/-- `Primcodable` instance on canonical finite two-counter machines `FinTwoCounterMachine`. -/
instance instPrimcodableFinTwoCounterMachine : Primcodable FinTwoCounterMachine :=
  Primcodable.ofEquiv (Subtype finMachinePred) finMachineEquivSubtype

/-- Canonical trivial finite two-counter machine with `numStates = k` (all states halt with `x`),
showing `FinTwoCounterMachine` is infinite. -/
private def padHaltMachine (k : ℕ) (x : Bool) : FinTwoCounterMachine where
  numStates := k
  machine := { init := 0, instr := fun _ ↦ .halt x }

private theorem padHaltMachine_injective (x : Bool) :
    Function.Injective fun k : ℕ ↦ padHaltMachine k x := fun _ _ h ↦
  congrArg FinTwoCounterMachine.numStates h

instance instInfiniteFinTwoCounterMachine : Infinite FinTwoCounterMachine :=
  Infinite.of_injective _ (padHaltMachine_injective false)

/-- Canonical `Denumerable` instance on `FinTwoCounterMachine`. -/
noncomputable instance instDenumerableFinTwoCounterMachine : Denumerable FinTwoCounterMachine :=
  Denumerable.ofEncodableOfInfinite FinTwoCounterMachine

/-- `FinTwoCounterMachine.rawTuple` is primitive recursive. -/
theorem primrec_finTwoCounterMachine_rawTuple : Primrec FinTwoCounterMachine.rawTuple := by
  have hv : Primrec (fun s : Subtype finMachinePred ↦ s.1) :=
    Primrec.subtype_val (hp := primrecPred_finMachinePred)
  exact (hv.comp (Primrec.of_equiv (β := FinTwoCounterMachine))).of_eq fun _ ↦ rfl

/-- Syntactic constructor building a `FinTwoCounterMachine` from `(k, init, instr)` with decidable
bounds checks is primitive recursive. -/
theorem primrec_mkFinTwoCounterMachine {α : Type*} {f : α → ℕ × ℕ × List (TwoCounterInstr ℕ)}
    [Primcodable α] (hf : Primrec f) (hvalid : ∀ a, finMachinePred (f a)) :
    Primrec fun a ↦ (finMachineEquivSubtype.symm ⟨f a, hvalid a⟩) := by
  refine (Primrec.of_equiv_symm.comp ?_).of_eq fun _ ↦ rfl
  exact Primrec.subtype_val_iff.mp (hf.of_eq fun _ ↦ rfl)

/-! ### Alphabet `Σ_M` and Configurations `C_M`, `T_M` (`def:configurations`) -/

/-- Alphabet `Σ_M := Q + {a, b, c₀, c₁}` for configurations of a two-counter machine
(`def:configurations`). -/
inductive MachineSym (Q : Type u) : Type u
  /-- Control state symbol `q ∈ Q`. -/
  | state (q : Q) : MachineSym Q
  /-- Counter-1 tally symbol `a`. -/
  | symA : MachineSym Q
  /-- Counter-2 tally symbol `b`. -/
  | symB : MachineSym Q
  /-- Halting configuration symbol `c₀` (reject / `0`) or `c₁` (accept / `1`). -/
  | haltSym (x : Bool) : MachineSym Q
  deriving DecidableEq, Repr

/-- `Fintype` instance on `MachineSym Q` for finite `Q`. -/
instance instFintypeMachineSym (Q : Type u) [Fintype Q] [DecidableEq Q] :
    Fintype (MachineSym Q) where
  elems := (Finset.univ.image MachineSym.state) ∪
    ({MachineSym.symA, MachineSym.symB, MachineSym.haltSym false, MachineSym.haltSym true} :
      Finset (MachineSym Q))
  complete s := by
    cases s with
    | state q =>
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    | symA => simp
    | symB => simp
    | haltSym x => cases x <;> simp

/-- Discrete commutable set `Σ_M` on `MachineSym Q` (`def:configurations`). -/
@[expose, reducible] def machineCommSet (Q : Type u) : CommSet.{u} :=
  CommSet.discrete (MachineSym Q)

theorem machineCommSet_isDiscrete (Q : Type u) : (machineCommSet Q).IsDiscrete :=
  CommSet.isDiscrete_discrete (MachineSym Q)

/-- Generator `FreePreKA.of (.symA)` in `FreePreKA (machineCommSet Q)`. -/
def termA (Q : Type u) : FreePreKA (machineCommSet Q) := FreePreKA.of (MachineSym.symA)

/-- Generator `FreePreKA.of (.symB)` in `FreePreKA (machineCommSet Q)`. -/
def termB (Q : Type u) : FreePreKA (machineCommSet Q) := FreePreKA.of (MachineSym.symB)

/-- Trace `a^n b^m q` in `TraceMonoid (machineCommSet Q)`. -/
def configTrace {Q : Type u} (n m : ℕ) (q : Q) : TraceMonoid (machineCommSet Q) :=
  (TraceMonoid.of (MachineSym.symA : MachineSym Q)) ^ n *
    (TraceMonoid.of (MachineSym.symB : MachineSym Q)) ^ m *
    TraceMonoid.of (MachineSym.state q)

/-- Halting configuration trace `c_x` in `TraceMonoid (machineCommSet Q)`. -/
def haltTrace {Q : Type u} (x : Bool) : TraceMonoid (machineCommSet Q) :=
  TraceMonoid.of (MachineSym.haltSym x : MachineSym Q)

/-- Running configuration term `C_M := a^* b^* Q_M` in `FreePreKA (machineCommSet Q)`
(`def:configurations`). -/
def runningConfigs (Q : Type u) [Fintype Q] : FreePreKA (machineCommSet Q) :=
  (termA Q)∗ * (termB Q)∗ * ∑ q : Q, FreePreKA.of (MachineSym.state q)

/-- All configuration term `T_M := C_M + c₀ + c₁` in `FreePreKA (machineCommSet Q)`
(`def:configurations`). -/
def allConfigs (Q : Type u) [Fintype Q] : FreePreKA (machineCommSet Q) :=
  runningConfigs Q + FreePreKA.of (MachineSym.haltSym false) +
    FreePreKA.of (MachineSym.haltSym true)

theorem runningConfigs_def (Q : Type u) [Fintype Q] :
    runningConfigs Q = (termA Q)∗ * (termB Q)∗ * ∑ q : Q, FreePreKA.of (MachineSym.state q) := by
  rfl

theorem allConfigs_def (Q : Type u) [Fintype Q] :
    allConfigs Q = runningConfigs Q + FreePreKA.of (MachineSym.haltSym false) +
      FreePreKA.of (MachineSym.haltSym true) := by rfl

theorem termA_def (Q : Type u) : termA Q = FreePreKA.of (MachineSym.symA) := by rfl

theorem termB_def (Q : Type u) : termB Q = FreePreKA.of (MachineSym.symB) := by rfl

theorem configTrace_def {Q : Type u} (n m : ℕ) (q : Q) :
    configTrace n m q =
      (TraceMonoid.of (MachineSym.symA : MachineSym Q)) ^ n *
        (TraceMonoid.of (MachineSym.symB : MachineSym Q)) ^ m *
        TraceMonoid.of (MachineSym.state q) := by rfl

theorem haltTrace_def {Q : Type u} (x : Bool) :
    haltTrace (Q := Q) x = TraceMonoid.of (MachineSym.haltSym x : MachineSym Q) := by rfl

/-- Every running configuration `a^n b^m q` lies in `runningConfigs Q` (`s ≤ C_M`). -/
theorem ofS_configTrace_le_runningConfigs {Q : Type u} [Fintype Q] (n m : ℕ) (q : Q) :
    FreePreKA.ofS (configTrace n m q) ≤ runningConfigs Q := by
  have ha : FreePreKA.ofS (TraceMonoid.of (MachineSym.symA : machineCommSet Q)) = termA Q :=
    FreePreKA.ofS_of (X := machineCommSet Q) MachineSym.symA
  have hb : FreePreKA.ofS (TraceMonoid.of (MachineSym.symB : machineCommSet Q)) = termB Q :=
    FreePreKA.ofS_of (X := machineCommSet Q) MachineSym.symB
  have hq : FreePreKA.ofS (TraceMonoid.of (MachineSym.state q : machineCommSet Q)) =
      FreePreKA.of (X := machineCommSet Q) (MachineSym.state q) :=
    FreePreKA.ofS_of (X := machineCommSet Q) (MachineSym.state q)
  rw [configTrace_def, map_mul, map_mul, map_pow, map_pow]
  change FreePreKA.ofS (TraceMonoid.of (MachineSym.symA : machineCommSet Q)) ^ n *
      FreePreKA.ofS (TraceMonoid.of (MachineSym.symB : machineCommSet Q)) ^ m *
      FreePreKA.ofS (TraceMonoid.of (MachineSym.state q : machineCommSet Q)) ≤ runningConfigs Q
  rw [ha, hb, hq, runningConfigs_def]
  refine mul_le_mul' (mul_le_mul' (pow_le_preKstar _ n) (pow_le_preKstar _ m)) ?_
  exact le_finset_sum_of_mem
    (f := fun j : Q ↦ FreePreKA.of (X := machineCommSet Q) (MachineSym.state j))
    (Finset.mem_univ q)

/-- Every running configuration `a^n b^m q` lies in `allConfigs Q` (`s ≤ T_M`). -/
theorem ofS_configTrace_le_allConfigs {Q : Type u} [Fintype Q] (n m : ℕ) (q : Q) :
    FreePreKA.ofS (configTrace n m q) ≤ allConfigs Q :=
  (ofS_configTrace_le_runningConfigs n m q).trans (le_sup_left.trans le_sup_left)

/-- Every halting configuration `c_x` lies in `allConfigs Q` (`c_x ≤ T_M`). -/
theorem ofS_haltTrace_le_allConfigs {Q : Type u} [Fintype Q] (x : Bool) :
    FreePreKA.ofS (haltTrace (Q := Q) x) ≤ allConfigs Q := by
  have hx : FreePreKA.ofS (TraceMonoid.of (MachineSym.haltSym x : machineCommSet Q)) =
      FreePreKA.of (X := machineCommSet Q) (MachineSym.haltSym x) :=
    FreePreKA.ofS_of (X := machineCommSet Q) (MachineSym.haltSym x)
  rw [haltTrace_def]
  change FreePreKA.ofS (TraceMonoid.of (MachineSym.haltSym x : machineCommSet Q)) ≤ allConfigs Q
  rw [hx, allConfigs_def]
  cases x
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

/-! ### Algebraic Transition Relation `R_M` and Functional Semantics (`def:two-counter-transition`)
-/

namespace TwoCounterMachine

private def diagA (Q : Type u) : FreePreKA (machineCommSet Q).double :=
  diagT (termA Q)

private def diagB (Q : Type u) : FreePreKA (machineCommSet Q).double :=
  diagT (termB Q)

/-- Algebraic encoding `⟦i⟧ ∈ FreePreKA ((machineCommSet Q).double)` of instruction `i`
(`def:two-counter-transition`). -/
def encodeInstr {Q : Type u} : TwoCounterInstr Q → FreePreKA (machineCommSet Q).double
  | .inc .one q =>
      inrT (termA Q) * (diagA Q)∗ * (diagB Q)∗ * inrT (FreePreKA.of (MachineSym.state q))
  | .jzdec .one q₁ q₂ =>
      (diagB Q)∗ * inrT (FreePreKA.of (MachineSym.state q₁)) +
        inlT (termA Q) * (diagA Q)∗ * (diagB Q)∗ * inrT (FreePreKA.of (MachineSym.state q₂))
  | .inc .two q =>
      (diagA Q)∗ * inrT (termB Q) * (diagB Q)∗ * inrT (FreePreKA.of (MachineSym.state q))
  | .jzdec .two q₁ q₂ =>
      (diagA Q)∗ * inrT (FreePreKA.of (MachineSym.state q₁)) +
        (diagA Q)∗ * inlT (termB Q) * (diagB Q)∗ * inrT (FreePreKA.of (MachineSym.state q₂))
  | .halt x =>
      inrT (FreePreKA.of (MachineSym.haltSym x))

/-- Transition relation `R_M := ∑ q : Q, ⟦ι(q)⟧ * q_l` of a two-counter machine `M`
(`def:two-counter-transition`). -/
def transitionRel {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) :
    FreePreKA (machineCommSet Q).double :=
  ∑ q : Q, encodeInstr (M.instr q) * inlT (FreePreKA.of (MachineSym.state q))

theorem encodeInstr_inc_one {Q : Type u} (q : Q) :
    encodeInstr (.inc .one q) =
      inrT (termA Q) * (diagT (termA Q))∗ * (diagT (termB Q))∗ *
        inrT (FreePreKA.of (MachineSym.state q)) := by rfl

theorem encodeInstr_jzdec_one {Q : Type u} (q₁ q₂ : Q) :
    encodeInstr (.jzdec .one q₁ q₂) =
      (diagT (termB Q))∗ * inrT (FreePreKA.of (MachineSym.state q₁)) +
        inlT (termA Q) * (diagT (termA Q))∗ * (diagT (termB Q))∗ *
          inrT (FreePreKA.of (MachineSym.state q₂)) := by rfl

theorem encodeInstr_inc_two {Q : Type u} (q : Q) :
    encodeInstr (.inc .two q) =
      (diagT (termA Q))∗ * inrT (termB Q) * (diagT (termB Q))∗ *
        inrT (FreePreKA.of (MachineSym.state q)) := by rfl

theorem encodeInstr_jzdec_two {Q : Type u} (q₁ q₂ : Q) :
    encodeInstr (.jzdec .two q₁ q₂) =
      (diagT (termA Q))∗ * inrT (FreePreKA.of (MachineSym.state q₁)) +
        (diagT (termA Q))∗ * inlT (termB Q) * (diagT (termB Q))∗ *
          inrT (FreePreKA.of (MachineSym.state q₂)) := by rfl

theorem encodeInstr_halt {Q : Type u} (x : Bool) :
    encodeInstr (Q := Q) (.halt x) = inrT (FreePreKA.of (MachineSym.haltSym x)) := by rfl

theorem transitionRel_def {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) :
    M.transitionRel =
      ∑ q : Q, encodeInstr (M.instr q) * inlT (FreePreKA.of (MachineSym.state q)) := by rfl

/-- `M` halts on input `n` with output `x : Bool` if `a^n b^0 q̇ →*_{R_M} c_x`, i.e.,
`Relation.ReflTransGen (Relates M.transitionRel) (configTrace n 0 M.init) (haltTrace x)`
(`def:two-counter-transition`). -/
def HaltsWith {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) (n : ℕ) (x : Bool) : Prop :=
  Relation.ReflTransGen (Relates M.transitionRel) (configTrace n 0 M.init) (haltTrace x)

theorem haltsWith_def {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) (n : ℕ) (x : Bool) :
    M.HaltsWith n x =
      Relation.ReflTransGen (Relates M.transitionRel) (configTrace n 0 M.init) (haltTrace x) := by
  rfl

theorem haltsWith_iff {Q : Type u} [Fintype Q] {M : TwoCounterMachine Q} {n : ℕ} {x : Bool} :
    M.HaltsWith n x ↔
      Relation.ReflTransGen (Relates M.transitionRel) (configTrace n 0 M.init) (haltTrace x) :=
  Iff.rfl

/-- Functional single-step evaluator `⟦i⟧_f (n, m)` (`main.tex:749–763`). -/
def evalInstrFun {Q : Type u} : TwoCounterInstr Q → ℕ → ℕ → TraceMonoid (machineCommSet Q)
  | .inc .one q, n, m => configTrace (n + 1) m q
  | .jzdec .one q₁ _, 0, m => configTrace 0 m q₁
  | .jzdec .one _ q₂, p + 1, m => configTrace p m q₂
  | .inc .two q, n, m => configTrace n (m + 1) q
  | .jzdec .two q₁ _, n, 0 => configTrace n 0 q₁
  | .jzdec .two _ q₂, n, p + 1 => configTrace n p q₂
  | .halt x, _, _ => haltTrace x

@[simp] theorem evalInstrFun_inc_one {Q : Type u} (q : Q) (n m : ℕ) :
    evalInstrFun (.inc .one q) n m = configTrace (n + 1) m q := by rfl

@[simp] theorem evalInstrFun_jzdec_one_zero {Q : Type u} (q₁ q₂ : Q) (m : ℕ) :
    evalInstrFun (.jzdec .one q₁ q₂) 0 m = configTrace 0 m q₁ := by rfl

@[simp] theorem evalInstrFun_jzdec_one_succ {Q : Type u} (q₁ q₂ : Q) (p m : ℕ) :
    evalInstrFun (.jzdec .one q₁ q₂) (p + 1) m = configTrace p m q₂ := by rfl

@[simp] theorem evalInstrFun_inc_two {Q : Type u} (q : Q) (n m : ℕ) :
    evalInstrFun (.inc .two q) n m = configTrace n (m + 1) q := by rfl

@[simp] theorem evalInstrFun_jzdec_two_zero {Q : Type u} (q₁ q₂ : Q) (n : ℕ) :
    evalInstrFun (.jzdec .two q₁ q₂) n 0 = configTrace n 0 q₁ := by rfl

@[simp] theorem evalInstrFun_jzdec_two_succ {Q : Type u} (q₁ q₂ : Q) (n p : ℕ) :
    evalInstrFun (.jzdec .two q₁ q₂) n (p + 1) = configTrace n p q₂ := by rfl

@[simp] theorem evalInstrFun_halt {Q : Type u} (x : Bool) (n m : ℕ) :
    evalInstrFun (Q := Q) (.halt x) n m = haltTrace x := by rfl

/-! ### Syntactic Config Step Semantics and Equivalence to `Relates M.transitionRel` -/

/-- Explicit syntactic configuration of a two-counter machine: either a running triple `(q, n, m)`
or a halted state `x : Bool`. -/
inductive MachineState (Q : Type u) : Type u
  /-- Running state `(q, n, m)` representing trace `a^n b^m q`. -/
  | running (q : Q) (n m : ℕ) : MachineState Q
  /-- Halted state outputting `x : Bool` representing trace `c_x`. -/
  | halted (x : Bool) : MachineState Q
  deriving DecidableEq, Repr

/-- Map `MachineState Q` to its configuration trace in `TraceMonoid (machineCommSet Q)`. -/
def MachineState.toTrace {Q : Type u} : MachineState Q → TraceMonoid (machineCommSet Q)
  | .running q n m => configTrace n m q
  | .halted x => haltTrace x

@[simp] theorem MachineState.toTrace_running {Q : Type u} (q : Q) (n m : ℕ) :
    (MachineState.running q n m).toTrace = configTrace n m q := by rfl

@[simp] theorem MachineState.toTrace_halted {Q : Type u} (x : Bool) :
    (MachineState.halted (Q := Q) x).toTrace = haltTrace x := by rfl

/-- Single-step option transition on `MachineState Q` matching `Relates M.transitionRel` exactly
(`encodeInstr (.halt x) = (c_x)_r` matches when counters are zero). -/
def stepState {Q : Type u} (M : TwoCounterMachine Q) :
    MachineState Q → Option (MachineState Q)
  | .halted _ => none
  | .running q n m =>
      match M.instr q with
      | .inc .one q' => some (.running q' (n + 1) m)
      | .jzdec .one q₁ q₂ =>
          some (match n with | 0 => .running q₁ 0 m | p + 1 => .running q₂ p m)
      | .inc .two q' => some (.running q' n (m + 1))
      | .jzdec .two q₁ q₂ =>
          some (match m with | 0 => .running q₁ n 0 | p + 1 => .running q₂ n p)
      | .halt x => if n = 0 ∧ m = 0 then some (.halted x) else none

@[simp] theorem stepState_halted {Q : Type u} (M : TwoCounterMachine Q) (x : Bool) :
    M.stepState (.halted x) = none := by rfl

theorem stepState_running_inc_one {Q : Type u} (M : TwoCounterMachine Q)
    {q q' : Q} (hq : M.instr q = .inc .one q') (n m : ℕ) :
    M.stepState (.running q n m) = some (.running q' (n + 1) m) := by simp [stepState, hq]

theorem stepState_running_inc_two {Q : Type u} (M : TwoCounterMachine Q)
    {q q' : Q} (hq : M.instr q = .inc .two q') (n m : ℕ) :
    M.stepState (.running q n m) = some (.running q' n (m + 1)) := by simp [stepState, hq]

theorem stepState_running_jzdec_one_zero {Q : Type u} (M : TwoCounterMachine Q)
    {q q₁ q₂ : Q} (hq : M.instr q = .jzdec .one q₁ q₂) (m : ℕ) :
    M.stepState (.running q 0 m) = some (.running q₁ 0 m) := by simp [stepState, hq]

theorem stepState_running_jzdec_one_succ {Q : Type u} (M : TwoCounterMachine Q)
    {q q₁ q₂ : Q} (hq : M.instr q = .jzdec .one q₁ q₂) (p m : ℕ) :
    M.stepState (.running q (p + 1) m) = some (.running q₂ p m) := by simp [stepState, hq]

theorem stepState_running_jzdec_two_zero {Q : Type u} (M : TwoCounterMachine Q)
    {q q₁ q₂ : Q} (hq : M.instr q = .jzdec .two q₁ q₂) (n : ℕ) :
    M.stepState (.running q n 0) = some (.running q₁ n 0) := by simp [stepState, hq]

theorem stepState_running_jzdec_two_succ {Q : Type u} (M : TwoCounterMachine Q)
    {q q₁ q₂ : Q} (hq : M.instr q = .jzdec .two q₁ q₂) (n p : ℕ) :
    M.stepState (.running q n (p + 1)) = some (.running q₂ n p) := by simp [stepState, hq]

theorem stepState_running_halt_zero {Q : Type u} (M : TwoCounterMachine Q)
    {q : Q} {x : Bool} (hq : M.instr q = .halt x) :
    M.stepState (.running q 0 0) = some (.halted x) := by simp [stepState, hq]

theorem stepState_running_halt {Q : Type u} (M : TwoCounterMachine Q)
    {q : Q} {x : Bool} (hq : M.instr q = .halt x) (n m : ℕ) :
    M.stepState (.running q n m) = if n = 0 ∧ m = 0 then some (.halted x) else none := by
  simp [stepState, hq]

/-- Totalized single-step transition fixing `.halted x` states. -/
def stepStateOrStay {Q : Type u} (M : TwoCounterMachine Q) (s : MachineState Q) :
    MachineState Q :=
  (M.stepState s).getD s

theorem stepStateOrStay_def {Q : Type u} (M : TwoCounterMachine Q) (s : MachineState Q) :
    M.stepStateOrStay s = (M.stepState s).getD s := by rfl

theorem stepStateOrStay_of_step {Q : Type u} {M : TwoCounterMachine Q} {s s' : MachineState Q}
    (h : M.stepState s = some s') : M.stepStateOrStay s = s' := by simp [stepStateOrStay, h]

/-- Iterate `stepStateOrStay` for `k` steps. -/
def runSteps {Q : Type u} (M : TwoCounterMachine Q) (k : ℕ) (s : MachineState Q) :
    MachineState Q :=
  (M.stepStateOrStay)^[k] s

theorem runSteps_def {Q : Type u} (M : TwoCounterMachine Q) (k : ℕ) (s : MachineState Q) :
    M.runSteps k s = (M.stepStateOrStay)^[k] s := by rfl

@[simp] theorem runSteps_zero {Q : Type u} (M : TwoCounterMachine Q) (s : MachineState Q) :
    M.runSteps 0 s = s := by rfl

theorem runSteps_one_of_step {Q : Type u} {M : TwoCounterMachine Q} {s s' : MachineState Q}
    (h : M.stepState s = some s') :
    M.runSteps 1 s = s' := by
  rw [runSteps_def, Function.iterate_one, stepStateOrStay_of_step h]

@[simp] theorem runSteps_succ {Q : Type u} (M : TwoCounterMachine Q) (k : ℕ) (s : MachineState Q) :
    M.runSteps (k + 1) s = M.runSteps k (M.stepStateOrStay s) :=
  Function.iterate_succ_apply M.stepStateOrStay k s

theorem runSteps_succ' {Q : Type u} (M : TwoCounterMachine Q) (k : ℕ) (s : MachineState Q) :
    M.runSteps (k + 1) s = M.stepStateOrStay (M.runSteps k s) :=
  Function.iterate_succ_apply' M.stepStateOrStay k s

theorem runSteps_add {Q : Type u} (M : TwoCounterMachine Q) (k₁ k₂ : ℕ) (s : MachineState Q) :
    M.runSteps (k₁ + k₂) s = M.runSteps k₂ (M.runSteps k₁ s) := by
  rw [runSteps, Nat.add_comm, Function.iterate_add_apply]; rfl

@[simp] theorem stepStateOrStay_halted {Q : Type u} (M : TwoCounterMachine Q) (x : Bool) :
    M.stepStateOrStay (.halted x) = .halted x := by
  rfl

@[simp] theorem runSteps_halted {Q : Type u} (M : TwoCounterMachine Q) (k : ℕ) (x : Bool) :
    M.runSteps k (.halted x) = .halted x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runSteps_succ, stepStateOrStay_halted, ih]

theorem runSteps_eq_halted_of_le {Q : Type u} (M : TwoCounterMachine Q) {k k' : ℕ}
    {s : MachineState Q} {x : Bool} (hk : M.runSteps k s = .halted x) (hle : k ≤ k') :
    M.runSteps k' s = .halted x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runSteps_add, hk, runSteps_halted]

private def toFreeFn {Q : Type u} :
    CommHom (machineCommSet Q) (monoidToCommSet (FreeMonoid (MachineSym Q))) where
  toFun := (FreeMonoid.of : MachineSym Q → FreeMonoid (MachineSym Q))
  map_comm' {x y} h := by
    have hxy : x = y := CommSet.discrete_comm_iff.mp h
    subst hxy
    exact (monoidToCommSet (FreeMonoid (MachineSym Q))).comm_refl _

private def traceToFree {Q : Type u} :
    TraceMonoid (machineCommSet Q) →* FreeMonoid (MachineSym Q) :=
  TraceMonoid.lift toFreeFn

private theorem traceToFree_of {Q : Type u} (sym : MachineSym Q) :
    traceToFree (TraceMonoid.of (X := machineCommSet Q) sym) = FreeMonoid.of sym :=
  (TraceMonoid.lift_of toFreeFn sym).trans rfl

private theorem trace_toList_pow {Q : Type u} (sym : MachineSym Q) (n : ℕ) :
    FreeMonoid.toList (traceToFree ((TraceMonoid.of (X := machineCommSet Q) sym) ^ n)) =
      List.replicate n sym := by
  induction n with
  | zero =>
      rw [pow_zero, map_one]
      exact FreeMonoid.toList_one
  | succ n ih =>
      rw [pow_succ, map_mul, traceToFree_of, FreeMonoid.toList_mul, ih,
        FreeMonoid.toList_of, List.replicate_succ']

private theorem list_configTrace {Q : Type u} (n m : ℕ) (q : Q) :
    FreeMonoid.toList (traceToFree (configTrace n m q)) =
      List.replicate n .symA ++ List.replicate m .symB ++ [.state q] := by
  rw [configTrace_def, map_mul, map_mul, traceToFree_of, FreeMonoid.toList_mul,
    FreeMonoid.toList_mul, trace_toList_pow, trace_toList_pow, FreeMonoid.toList_of]

private theorem list_haltTrace {Q : Type u} (x : Bool) :
    FreeMonoid.toList (traceToFree (haltTrace (Q := Q) x)) = [.haltSym x] := by
  rw [haltTrace_def, traceToFree_of, FreeMonoid.toList_of]

private def symCountAFn {Q : Type u} :
    CommHom (machineCommSet Q) (monoidToCommSet (Multiplicative ℕ)) where
  toFun := (fun
    | .symA => Multiplicative.ofAdd 1
    | _ => (1 : Multiplicative ℕ) : MachineSym Q → Multiplicative ℕ)
  map_comm' {x y} h := by
    have hxy : x = y := CommSet.discrete_comm_iff.mp h
    subst hxy
    exact (monoidToCommSet (Multiplicative ℕ)).comm_refl _

private def symCountA {Q : Type u} : TraceMonoid (machineCommSet Q) →* Multiplicative ℕ :=
  TraceMonoid.lift symCountAFn

private def symCountBFn {Q : Type u} :
    CommHom (machineCommSet Q) (monoidToCommSet (Multiplicative ℕ)) where
  toFun := (fun
    | .symB => Multiplicative.ofAdd 1
    | _ => (1 : Multiplicative ℕ) : MachineSym Q → Multiplicative ℕ)
  map_comm' {x y} h := by
    have hxy : x = y := CommSet.discrete_comm_iff.mp h
    subst hxy
    exact (monoidToCommSet (Multiplicative ℕ)).comm_refl _

private def symCountB {Q : Type u} : TraceMonoid (machineCommSet Q) →* Multiplicative ℕ :=
  TraceMonoid.lift symCountBFn

private theorem symCountA_configTrace {Q : Type u} (n m : ℕ) (q : Q) :
    symCountA (configTrace n m q) = Multiplicative.ofAdd n := by
  rw [configTrace_def, map_mul, map_mul, map_pow, map_pow]
  have ha : symCountA (Q := Q) (TraceMonoid.of (X := machineCommSet Q) MachineSym.symA) =
      Multiplicative.ofAdd 1 :=
    (TraceMonoid.lift_of symCountAFn MachineSym.symA).trans rfl
  have hb : symCountA (Q := Q) (TraceMonoid.of (X := machineCommSet Q) MachineSym.symB) = 1 :=
    (TraceMonoid.lift_of symCountAFn MachineSym.symB).trans rfl
  have hq : symCountA (Q := Q) (TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q)) = 1 :=
    (TraceMonoid.lift_of symCountAFn (MachineSym.state q)).trans rfl
  rw [ha, hb, hq, one_pow, mul_one, mul_one, ← ofAdd_nsmul, smul_eq_mul, mul_one]

private theorem symCountB_configTrace {Q : Type u} (n m : ℕ) (q : Q) :
    symCountB (configTrace n m q) = Multiplicative.ofAdd m := by
  rw [configTrace_def, map_mul, map_mul, map_pow, map_pow]
  have ha : symCountB (Q := Q) (TraceMonoid.of (X := machineCommSet Q) MachineSym.symA) = 1 :=
    (TraceMonoid.lift_of symCountBFn MachineSym.symA).trans rfl
  have hb : symCountB (Q := Q) (TraceMonoid.of (X := machineCommSet Q) MachineSym.symB) =
      Multiplicative.ofAdd 1 :=
    (TraceMonoid.lift_of symCountBFn MachineSym.symB).trans rfl
  have hq : symCountB (Q := Q) (TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q)) = 1 :=
    (TraceMonoid.lift_of symCountBFn (MachineSym.state q)).trans rfl
  rw [ha, hb, hq, one_pow, one_mul, mul_one, ← ofAdd_nsmul, smul_eq_mul, mul_one]

theorem configTrace_inj {Q : Type u} {n₁ m₁ n₂ m₂ : ℕ} {q₁ q₂ : Q}
    (h : configTrace n₁ m₁ q₁ = configTrace n₂ m₂ q₂) :
    n₁ = n₂ ∧ m₁ = m₂ ∧ q₁ = q₂ := by
  have ha : symCountA (configTrace n₁ m₁ q₁) = symCountA (configTrace n₂ m₂ q₂) :=
    congrArg symCountA h
  have hb : symCountB (configTrace n₁ m₁ q₁) = symCountB (configTrace n₂ m₂ q₂) :=
    congrArg symCountB h
  rw [symCountA_configTrace, symCountA_configTrace] at ha
  rw [symCountB_configTrace, symCountB_configTrace] at hb
  have hn : n₁ = n₂ := Multiplicative.ofAdd.injective ha
  have hm : m₁ = m₂ := Multiplicative.ofAdd.injective hb
  have hl := congrArg (fun t ↦ FreeMonoid.toList (traceToFree t)) h
  rw [list_configTrace, list_configTrace] at hl
  have hlast := congrArg List.getLast? hl
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq,
    MachineSym.state.injEq] at hlast
  exact ⟨hn, hm, hlast⟩

theorem configTrace_ne_haltTrace {Q : Type u} (n m : ℕ) (q : Q) (x : Bool) :
    configTrace n m q ≠ haltTrace x := by
  intro h
  have hl := congrArg (fun t ↦ FreeMonoid.toList (traceToFree t)) h
  rw [list_configTrace, list_haltTrace] at hl
  have hlast := congrArg List.getLast? hl
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlast
  cases hlast

theorem haltTrace_inj {Q : Type u} {x y : Bool}
    (h : haltTrace (Q := Q) x = haltTrace y) : x = y := by
  have hl := congrArg (fun t ↦ FreeMonoid.toList (traceToFree t)) h
  rw [list_haltTrace, list_haltTrace] at hl
  simp only [List.cons.injEq, MachineSym.haltSym.injEq, and_true] at hl
  exact hl

theorem MachineState.toTrace_injective {Q : Type u} :
    Function.Injective (MachineState.toTrace (Q := Q)) := by
  intro s₁ s₂ h
  cases s₁ with
  | running q₁ n₁ m₁ =>
      cases s₂ with
      | running q₂ n₂ m₂ =>
          obtain ⟨hn, hm, hq⟩ := configTrace_inj h
          subst hn hm hq; rfl
      | halted x => exact (configTrace_ne_haltTrace n₁ m₁ q₁ x h).elim
  | halted x =>
      cases s₂ with
      | running q₂ n₂ m₂ => exact (configTrace_ne_haltTrace n₂ m₂ q₂ x h.symm).elim
      | halted y => rw [haltTrace_inj h]

private theorem mem_langHom_finset_sum_iff {X : CommSet.{u}} {ι : Type*} (U : Finset ι)
    (f : ι → FreePreKA X) (s : TraceMonoid X) :
    s ∈ langHom (∑ i ∈ U, f i) ↔ ∃ i ∈ U, s ∈ langHom (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
      rw [Finset.sum_insert hi, map_add, RegMonoidLang.mem_add]
      constructor
      · rintro (h | h)
        · exact ⟨i, Finset.mem_insert_self i U, h⟩
        · obtain ⟨j, hj, hmem⟩ := ih.mp h
          exact ⟨j, Finset.mem_insert_of_mem hj, hmem⟩
      · rintro ⟨j, hj, hmem⟩
        rcases Finset.mem_insert.mp hj with rfl | hjU
        · exact Or.inl hmem
        · exact Or.inr (ih.mpr ⟨j, hjU, hmem⟩)

private theorem mem_langHom_diag_kstar_iff {Q : Type u} (sym : MachineSym Q)
    (t : TraceMonoid (machineCommSet Q).double) :
    t ∈ langHom ((diagT (FreePreKA.of (X := machineCommSet Q) sym))∗) ↔
      ∃ k : ℕ, t = diagS ((TraceMonoid.of (X := machineCommSet Q) sym) ^ k) := by
  rw [langHom.map_kstar, RegMonoidLang.mem_kstar]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    induction k generalizing t with
    | zero =>
        rw [pow_zero] at hk ⊢
        rw [RegMonoidLang.mem_one.mp hk, map_one]
    | succ k ih =>
        rw [pow_succ, RegMonoidLang.mem_mul] at hk
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hk
        rw [langHom_diagT, langHom_of (X := machineCommSet Q) sym] at ht₂
        obtain ⟨x, hx, rfl⟩ := ht₂
        rw [RegLang.mem_of.mp hx, pow_succ, map_mul, ih t₁ ht₁]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    let usym : TraceMonoid (machineCommSet Q) := TraceMonoid.of (X := machineCommSet Q) sym
    change diagS (usym ^ k) ∈ langHom (diagT (FreePreKA.of (X := machineCommSet Q) sym)) ^ k
    induction k with
    | zero =>
        exact RegMonoidLang.mem_one.mpr
          ((congrArg (diagS (X := machineCommSet Q)) (pow_zero usym)).trans
            (map_one (diagS (X := machineCommSet Q))))
    | succ k ih =>
        rw [pow_succ, RegMonoidLang.mem_mul]
        refine ⟨diagS (usym ^ k), ih, diagS usym, ?_, ?_⟩
        · rw [langHom_diagT, langHom_of (X := machineCommSet Q) sym]
          exact ⟨usym, RegLang.mem_of.mpr rfl, rfl⟩
        · rw [← map_mul, ← pow_succ]

private theorem langHom_inlT_machine {Q : Type u} (x : MachineSym Q) :
    langHom (inlT (X := machineCommSet Q) (Y := machineCommSet Q)
        (FreePreKA.of (X := machineCommSet Q) x)) =
      RegLang.ofS (inlS (X := machineCommSet Q) (Y := machineCommSet Q)
        (TraceMonoid.of (X := machineCommSet Q) x)) := by
  rw [langHom_inlT, langHom_of (X := machineCommSet Q) x]
  change inlL (RegLang.ofS (TraceMonoid.of (X := machineCommSet Q) x)) =
    RegLang.ofS (inlS (TraceMonoid.of (X := machineCommSet Q) x))
  rw [inlL_ofS]

private theorem langHom_inrT_machine {Q : Type u} (x : MachineSym Q) :
    langHom (inrT (X := machineCommSet Q) (Y := machineCommSet Q)
        (FreePreKA.of (X := machineCommSet Q) x)) =
      RegLang.ofS (inrS (X := machineCommSet Q) (Y := machineCommSet Q)
        (TraceMonoid.of (X := machineCommSet Q) x)) := by
  rw [langHom_inrT, langHom_of (X := machineCommSet Q) x]
  change inrL (RegLang.ofS (TraceMonoid.of (X := machineCommSet Q) x)) =
    RegLang.ofS (inrS (TraceMonoid.of (X := machineCommSet Q) x))
  rw [inrL_ofS]

private theorem relates_encodeInstr_mul_iff {Q : Type u} (i : TwoCounterInstr Q) (q : Q)
    (s s' : TraceMonoid (machineCommSet Q)) :
    Relates (encodeInstr i * inlT (FreePreKA.of (X := machineCommSet Q) (MachineSym.state q)))
        s s' ↔
      ∃ n m : ℕ, s = configTrace n m q ∧ s' = evalInstrFun i n m ∧
        (∀ x, i = .halt x → n = 0 ∧ m = 0) := by
  rw [relates_iff_mem_langHom, map_mul, RegMonoidLang.mem_mul]
  let aM : TraceMonoid (machineCommSet Q) := TraceMonoid.of (X := machineCommSet Q) MachineSym.symA
  let bM : TraceMonoid (machineCommSet Q) := TraceMonoid.of (X := machineCommSet Q) MachineSym.symB
  let qM : TraceMonoid (machineCommSet Q) :=
    TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q)
  have hof := @langHom_inlT_machine Q
  have hofR := @langHom_inrT_machine Q
  have hdiag := @mem_langHom_diag_kstar_iff Q
  cases i with
  | inc r q' =>
      let qM' : TraceMonoid (machineCommSet Q) :=
        TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q')
      cases r with
      | one =>
          simp only [encodeInstr_inc_one, termA_def, termB_def, map_mul,
            reduceCtorEq, false_implies, forall_const, and_true]
          constructor
          · rintro ⟨t₁, ht₁, t₂, ht₂, hm⟩
            rw [hof] at ht₂
            rw [RegLang.mem_ofS] at ht₂; subst ht₂
            obtain ⟨t₁₂, ht₁₂, tq', htq', rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
            obtain ⟨taa, htaa, tb, htb, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁₂
            obtain ⟨ta₀, hta₀, ta, hta, rfl⟩ := RegMonoidLang.mem_mul.mp htaa
            rw [hofR] at hta₀ htq'; rw [RegLang.mem_ofS] at hta₀ htq'
            rw [hdiag] at hta htb
            obtain ⟨n, rfl⟩ := hta; obtain ⟨m, rfl⟩ := htb
            subst hta₀ htq'
            have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
            have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
            simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
              projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
            refine ⟨n, m, ?_, ?_⟩
            · rw [← hl, configTrace_def]
            · rw [← hr, evalInstrFun_inc_one, configTrace_def, pow_succ', mul_assoc, mul_assoc]
          · rintro ⟨n, m, rfl, rfl⟩
            refine ⟨((inrS aM * diagS (aM ^ n)) * diagS (bM ^ m)) * inrS qM', ?_,
                inlS qM, ?_, ?_⟩
            · refine RegMonoidLang.mem_mul.mpr ⟨_, RegMonoidLang.mem_mul.mpr
                ⟨_, RegMonoidLang.mem_mul.mpr
                  ⟨_, ?_, _, (hdiag MachineSym.symA _).mpr ⟨n, rfl⟩, rfl⟩,
                _, (hdiag MachineSym.symB _).mpr ⟨m, rfl⟩, rfl⟩,
                _, ?_, rfl⟩
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
            · rw [hof]; exact RegLang.mem_ofS.mpr rfl
            · rw [← inlS_projLeftS_mul_inrS_projRightS (((inrS aM *
                  diagS (aM ^ n)) * diagS (bM ^ m) * inrS qM') * inlS qM)]
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one,
                evalInstrFun_inc_one, configTrace_def, pow_succ', mul_assoc, aM, bM, qM, qM']
      | two =>
          simp only [encodeInstr_inc_two, termA_def, termB_def, map_mul,
            reduceCtorEq, false_implies, forall_const, and_true]
          constructor
          · rintro ⟨t₁, ht₁, t₂, ht₂, hm⟩
            rw [hof] at ht₂; rw [RegLang.mem_ofS] at ht₂; subst ht₂
            obtain ⟨t₁₂, ht₁₂, tq', htq', rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
            obtain ⟨tab, htab, tb, htb, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁₂
            obtain ⟨ta, hta, tb₀, htb₀, rfl⟩ := RegMonoidLang.mem_mul.mp htab
            rw [hofR] at htq' htb₀; rw [RegLang.mem_ofS] at htq' htb₀
            rw [hdiag] at hta htb
            obtain ⟨n, rfl⟩ := hta; obtain ⟨m, rfl⟩ := htb
            subst htq' htb₀
            have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
            have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
            simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
              projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
            refine ⟨n, m, ?_, ?_⟩
            · rw [← hl, configTrace_def]
            · rw [← hr, evalInstrFun_inc_two, configTrace_def, pow_succ', mul_assoc]
              simp only [mul_assoc]
          · rintro ⟨n, m, rfl, rfl⟩
            refine ⟨(((diagS (aM ^ n) * inrS bM) * diagS (bM ^ m)) * inrS qM'), ?_,
                inlS qM, ?_, ?_⟩
            · refine RegMonoidLang.mem_mul.mpr ⟨_, RegMonoidLang.mem_mul.mpr
                ⟨_, RegMonoidLang.mem_mul.mpr
                  ⟨_, (hdiag MachineSym.symA _).mpr ⟨n, rfl⟩, _, ?_, rfl⟩,
                _, (hdiag MachineSym.symB _).mpr ⟨m, rfl⟩, rfl⟩,
                _, ?_, rfl⟩
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
            · rw [hof]; exact RegLang.mem_ofS.mpr rfl
            · rw [← inlS_projLeftS_mul_inrS_projRightS ((((diagS (aM ^ n) *
                  inrS bM) * diagS (bM ^ m)) * inrS qM') * inlS qM)]
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one,
                evalInstrFun_inc_two, configTrace_def, pow_succ', mul_assoc, aM, bM, qM, qM']
  | jzdec r q₁ q₂ =>
      let q₁M : TraceMonoid (machineCommSet Q) :=
        TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q₁)
      let q₂M : TraceMonoid (machineCommSet Q) :=
        TraceMonoid.of (X := machineCommSet Q) (MachineSym.state q₂)
      cases r with
      | one =>
          simp only [encodeInstr_jzdec_one, termA_def, termB_def, map_add, map_mul,
            RegMonoidLang.mem_add, reduceCtorEq, false_implies, forall_const, and_true]
          constructor
          · rintro ⟨t₁, ht₁ | ht₁, t₂, ht₂, hm⟩
            · rw [hof] at ht₂; rw [RegLang.mem_ofS] at ht₂; subst ht₂
              obtain ⟨tb, htb, tq₁, htq₁, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
              rw [hofR] at htq₁; rw [RegLang.mem_ofS] at htq₁
              rw [hdiag] at htb
              obtain ⟨m, rfl⟩ := htb; subst htq₁
              have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
              refine ⟨0, m, ?_, ?_⟩
              · rw [← hl, configTrace_def, pow_zero, one_mul]
              · rw [← hr, evalInstrFun_jzdec_one_zero, configTrace_def, pow_zero, one_mul]
            · rw [hof] at ht₂; rw [RegLang.mem_ofS] at ht₂; subst ht₂
              obtain ⟨t₁₂, ht₁₂, tq₂, htq₂, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
              obtain ⟨taa, htaa, tb, htb, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁₂
              obtain ⟨ta₀, hta₀, ta, hta, rfl⟩ := RegMonoidLang.mem_mul.mp htaa
              rw [hofR] at htq₂; rw [hof] at hta₀
              rw [RegLang.mem_ofS] at htq₂ hta₀
              rw [hdiag] at hta htb
              obtain ⟨p, rfl⟩ := hta; obtain ⟨m, rfl⟩ := htb
              subst htq₂ hta₀
              have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
              refine ⟨p + 1, m, ?_, ?_⟩
              · rw [← hl, configTrace_def, pow_succ', mul_assoc]
              · rw [← hr, evalInstrFun_jzdec_one_succ, configTrace_def, mul_assoc]
          · rintro ⟨_ | p, m, rfl, rfl⟩
            · refine ⟨diagS (bM ^ m) * inrS q₁M, Or.inl (RegMonoidLang.mem_mul.mpr
                  ⟨_, (hdiag MachineSym.symB _).mpr ⟨m, rfl⟩, _, ?_, rfl⟩), inlS qM, ?_, ?_⟩
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [← inlS_projLeftS_mul_inrS_projRightS ((diagS (bM ^ m) * inrS q₁M) * inlS qM)]
                simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                  projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one,
                  evalInstrFun_jzdec_one_zero, configTrace_def, pow_zero, bM, qM, q₁M]
            · refine ⟨((inlS aM * diagS (aM ^ p)) * diagS (bM ^ m)) * inrS q₂M,
                Or.inr (RegMonoidLang.mem_mul.mpr ⟨_, RegMonoidLang.mem_mul.mpr
                  ⟨_, RegMonoidLang.mem_mul.mpr
                    ⟨_, ?_, _, (hdiag MachineSym.symA _).mpr ⟨p, rfl⟩, rfl⟩,
                  _, (hdiag MachineSym.symB _).mpr ⟨m, rfl⟩, rfl⟩,
                  _, ?_, rfl⟩), inlS qM, ?_, ?_⟩
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [← inlS_projLeftS_mul_inrS_projRightS ((((inlS aM *
                    diagS (aM ^ p)) * diagS (bM ^ m)) * inrS q₂M) * inlS qM)]
                simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                  projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one,
                  evalInstrFun_jzdec_one_succ, configTrace_def, pow_succ', mul_assoc,
                  aM, bM, qM, q₂M]
      | two =>
          simp only [encodeInstr_jzdec_two, termA_def, termB_def, map_add, map_mul,
            RegMonoidLang.mem_add, reduceCtorEq, false_implies, forall_const, and_true]
          constructor
          · rintro ⟨t₁, ht₁ | ht₁, t₂, ht₂, hm⟩
            · rw [hof] at ht₂; rw [RegLang.mem_ofS] at ht₂; subst ht₂
              obtain ⟨ta, hta, tq₁, htq₁, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
              rw [hofR] at htq₁; rw [RegLang.mem_ofS] at htq₁
              rw [hdiag] at hta
              obtain ⟨n, rfl⟩ := hta; subst htq₁
              have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
              refine ⟨n, 0, ?_, ?_⟩
              · rw [← hl, configTrace_def, pow_zero, mul_one]
              · rw [← hr, evalInstrFun_jzdec_two_zero, configTrace_def, pow_zero, mul_one]
            · rw [hof] at ht₂; rw [RegLang.mem_ofS] at ht₂; subst ht₂
              obtain ⟨t₁₂, ht₁₂, tq₂, htq₂, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁
              obtain ⟨tab, htab, tb, htb, rfl⟩ := RegMonoidLang.mem_mul.mp ht₁₂
              obtain ⟨ta, hta, tb₀, htb₀, rfl⟩ := RegMonoidLang.mem_mul.mp htab
              rw [hofR] at htq₂; rw [hof] at htb₀
              rw [RegLang.mem_ofS] at htq₂ htb₀
              rw [hdiag] at hta htb
              obtain ⟨n, rfl⟩ := hta; obtain ⟨p, rfl⟩ := htb
              subst htq₂ htb₀
              have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
              simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one] at hl hr
              refine ⟨n, p + 1, ?_, ?_⟩
              · rw [← hl, configTrace_def, pow_succ']
                simp only [mul_assoc]
              · rw [← hr, evalInstrFun_jzdec_two_succ, configTrace_def]
          · rintro ⟨n, _ | p, rfl, rfl⟩
            · refine ⟨diagS (aM ^ n) * inrS q₁M, Or.inl (RegMonoidLang.mem_mul.mpr
                  ⟨_, (hdiag MachineSym.symA _).mpr ⟨n, rfl⟩, _, ?_, rfl⟩), inlS qM, ?_, ?_⟩
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [← inlS_projLeftS_mul_inrS_projRightS ((diagS (aM ^ n) * inrS q₁M) * inlS qM)]
                simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                  projRightS_inlS, projRightS_inrS, projRightS_diagS, mul_one,
                  evalInstrFun_jzdec_two_zero, configTrace_def, pow_zero, aM, qM, q₁M]
            · refine ⟨((diagS (aM ^ n) * inlS bM) * diagS (bM ^ p)) * inrS q₂M,
                Or.inr (RegMonoidLang.mem_mul.mpr ⟨_, RegMonoidLang.mem_mul.mpr
                  ⟨_, RegMonoidLang.mem_mul.mpr
                    ⟨_, (hdiag MachineSym.symA _).mpr ⟨n, rfl⟩, _, ?_, rfl⟩,
                  _, (hdiag MachineSym.symB _).mpr ⟨p, rfl⟩, rfl⟩,
                  _, ?_, rfl⟩), inlS qM, ?_, ?_⟩
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
              · rw [hof]; exact RegLang.mem_ofS.mpr rfl
              · rw [← inlS_projLeftS_mul_inrS_projRightS ((((diagS (aM ^ n) *
                    inlS bM) * diagS (bM ^ p)) * inrS q₂M) * inlS qM)]
                simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projLeftS_diagS,
                  projRightS_inlS, projRightS_inrS, projRightS_diagS, one_mul, mul_one,
                  evalInstrFun_jzdec_two_succ, configTrace_def, pow_succ', mul_assoc,
                  aM, bM, qM, q₂M]
  | halt x =>
      let hxM : TraceMonoid (machineCommSet Q) :=
        TraceMonoid.of (X := machineCommSet Q) (MachineSym.haltSym x)
      simp only [encodeInstr_halt, TwoCounterInstr.halt.injEq, forall_eq']
      constructor
      · rintro ⟨t₁, ht₁, t₂, ht₂, hm⟩
        rw [hofR] at ht₁; rw [hof] at ht₂
        rw [RegLang.mem_ofS] at ht₁ ht₂; subst ht₁ ht₂
        have hl := congrArg (projLeftS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
        have hr := congrArg (projRightS (X := machineCommSet Q) (Y := machineCommSet Q)) hm
        simp only [map_mul, projLeftS_inlS, projLeftS_inrS, projRightS_inlS, projRightS_inrS,
          one_mul, mul_one] at hl hr
        refine ⟨0, 0, ?_, ?_, ⟨rfl, rfl⟩⟩
        · rw [← hl, configTrace_def, pow_zero, pow_zero, one_mul, one_mul]
        · rw [← hr, evalInstrFun_halt, haltTrace_def]
      · rintro ⟨_, _, rfl, rfl, rfl, rfl⟩
        refine ⟨inrS hxM, ?_, inlS qM, ?_, ?_⟩
        · rw [hofR]; exact RegLang.mem_ofS.mpr rfl
        · rw [hof]; exact RegLang.mem_ofS.mpr rfl
        · rw [← inlS_projLeftS_mul_inrS_projRightS (inrS hxM * inlS qM)]
          simp [configTrace_def, evalInstrFun_halt, haltTrace_def, hxM, qM]

/-- **Deterministic single-step equivalence (`main.tex:745–765`, corrected for `Halt`)**:
`s →_{R_M} s'` holds if and only if `s = a^n b^m q` for some `(n, m, q)`,
`s' = ⟦ι(q)⟧_f (n, m)`, and whenever `ι(q) = .halt x`, both counters are zero (`n = 0 ∧ m = 0`).
(The paper writes `⟦Halt(x)⟧ = (c_x)_r` without `a_l^* b_l^*`, so positive counters cannot fire
the halt transition; see `relates_halt_pos_counter_false`.) -/
theorem transitionRel_step_iff {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q)
    (s s' : TraceMonoid (machineCommSet Q)) :
    Relates M.transitionRel s s' ↔
      ∃ (q : Q) (n m : ℕ), s = configTrace n m q ∧ s' = evalInstrFun (M.instr q) n m ∧
        (∀ x, M.instr q = .halt x → n = 0 ∧ m = 0) := by
  rw [relates_iff_mem_langHom, transitionRel_def, mem_langHom_finset_sum_iff]
  constructor
  · rintro ⟨q, _, hq⟩
    rw [← relates_iff_mem_langHom, relates_encodeInstr_mul_iff] at hq
    obtain ⟨n, m, hcfg, hdst, hhalt⟩ := hq
    exact ⟨q, n, m, hcfg, hdst, hhalt⟩
  · rintro ⟨q, n, m, rfl, rfl, hhalt⟩
    refine ⟨q, Finset.mem_univ q, ?_⟩
    rw [← relates_iff_mem_langHom, relates_encodeInstr_mul_iff]
    exact ⟨n, m, rfl, rfl, hhalt⟩

/-- **Erratum witness (`main.tex:734, 745–764`)**: for `ι(q) = Halt(x)`, the literal term
`⟦Halt(x)⟧ = (c_x)_r` fails to transition from `a^1 b^0 q` to `c_x`. -/
theorem relates_halt_pos_counter_false :
    let M : TwoCounterMachine Unit := { init := (), instr := fun _ ↦ .halt true }
    ¬ Relates M.transitionRel (configTrace 1 0 ()) (haltTrace true) := by
  intro M hrel
  obtain ⟨q, n, m, hcfg, _, hhalt⟩ := (transitionRel_step_iff M _ _).mp hrel
  have hn := (configTrace_inj hcfg).1
  have hz := (hhalt true rfl).1
  omega

/-- Single-step transitions of `M.transitionRel` are deterministic (`main.tex:764`). -/
theorem transitionRel_deterministic {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q)
    {s s₁' s₂' : TraceMonoid (machineCommSet Q)}
    (h₁ : Relates M.transitionRel s s₁') (h₂ : Relates M.transitionRel s s₂') :
    s₁' = s₂' := by
  obtain ⟨q₁, n₁, m₁, hs₁, rfl, _⟩ := (transitionRel_step_iff M s s₁').mp h₁
  obtain ⟨q₂, n₂, m₂, hs₂, rfl, _⟩ := (transitionRel_step_iff M s s₂').mp h₂
  obtain ⟨rfl, rfl, rfl⟩ := configTrace_inj (hs₁.symm.trans hs₂)
  rfl

/-- Halting trace `c_x` has no outgoing transition under `M.transitionRel`. -/
theorem not_relates_haltTrace {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q)
    (x : Bool) (s' : TraceMonoid (machineCommSet Q)) :
    ¬ Relates M.transitionRel (haltTrace x) s' := by
  intro hrel
  obtain ⟨q, n, m, hcfg, _⟩ := (transitionRel_step_iff M _ _).mp hrel
  exact configTrace_ne_haltTrace n m q x hcfg.symm

/-- Exact correspondence between `M.stepState` and `Relates M.transitionRel` on
`MachineState.toTrace`. -/
theorem stepState_eq_some_iff_relates {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q)
    (st st' : MachineState Q) :
    M.stepState st = some st' ↔ Relates M.transitionRel st.toTrace st'.toTrace := by
  constructor
  · intro hstep
    cases st with
    | halted x => simp [stepState] at hstep
    | running q n m =>
        dsimp only [stepState] at hstep
        cases hi : M.instr q with
        | inc r q' =>
            rw [hi] at hstep
            cases r <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
              exact (transitionRel_step_iff M _ _).mpr
                ⟨q, n, m, rfl, by simp [MachineState.toTrace, hi], fun _ h ↦ by simp [hi] at h⟩
        | jzdec r q₁ q₂ =>
            rw [hi] at hstep
            cases r
            · cases n with
              | zero =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact (transitionRel_step_iff M _ _).mpr ⟨q, 0, m, rfl,
                    by simp [MachineState.toTrace, hi], fun _ h ↦ by simp [hi] at h⟩
              | succ p =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact (transitionRel_step_iff M _ _).mpr ⟨q, p + 1, m, rfl,
                    by simp [MachineState.toTrace, hi], fun _ h ↦ by simp [hi] at h⟩
            · cases m with
              | zero =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact (transitionRel_step_iff M _ _).mpr ⟨q, n, 0, rfl,
                    by simp [MachineState.toTrace, hi], fun _ h ↦ by simp [hi] at h⟩
              | succ p =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact (transitionRel_step_iff M _ _).mpr ⟨q, n, p + 1, rfl,
                    by simp [MachineState.toTrace, hi], fun _ h ↦ by simp [hi] at h⟩
        | halt x =>
            rw [hi] at hstep
            split_ifs at hstep with hnm
            simp only [Option.some.injEq] at hstep; subst hstep
            exact (transitionRel_step_iff M _ _).mpr
              ⟨q, n, m, rfl, by simp [MachineState.toTrace, hi], fun _ h ↦ by
                simp only [hi, TwoCounterInstr.halt.injEq] at h; exact hnm⟩
  · intro hrel
    obtain ⟨q, n, m, hsrc, hdst, hhalt⟩ := (transitionRel_step_iff M st.toTrace st'.toTrace).mp hrel
    cases st with
    | halted x => exact (configTrace_ne_haltTrace n m q x hsrc.symm).elim
    | running q₀ n₀ m₀ =>
        obtain ⟨hqe, hne, hme⟩ := configTrace_inj hsrc
        subst hqe hne hme
        dsimp only [stepState]
        cases hi : M.instr q₀ with
        | inc r q' =>
            rw [hi] at hdst
            cases r <;> simp only [evalInstrFun_inc_one, evalInstrFun_inc_two] at hdst
            · have : st' = .running q' (n₀ + 1) m₀ := MachineState.toTrace_injective hdst
              subst this; rfl
            · have : st' = .running q' n₀ (m₀ + 1) := MachineState.toTrace_injective hdst
              subst this; rfl
        | jzdec r q₁ q₂ =>
            rw [hi] at hdst
            cases r
            · cases n₀ with
              | zero =>
                  simp only [evalInstrFun_jzdec_one_zero] at hdst
                  have : st' = .running q₁ 0 m₀ := MachineState.toTrace_injective hdst
                  subst this; rfl
              | succ p =>
                  simp only [evalInstrFun_jzdec_one_succ] at hdst
                  have : st' = .running q₂ p m₀ := MachineState.toTrace_injective hdst
                  subst this; rfl
            · cases m₀ with
              | zero =>
                  simp only [evalInstrFun_jzdec_two_zero] at hdst
                  have : st' = .running q₁ n₀ 0 := MachineState.toTrace_injective hdst
                  subst this; rfl
              | succ p =>
                  simp only [evalInstrFun_jzdec_two_succ] at hdst
                  have : st' = .running q₂ n₀ p := MachineState.toTrace_injective hdst
                  subst this; rfl
        | halt x =>
            rw [hi] at hdst
            simp only [evalInstrFun_halt] at hdst
            have : st' = .halted x := MachineState.toTrace_injective hdst
            subst this
            simp only [hhalt x hi, and_self, ↓reduceIte]

/-- Characterization of reflexive-transitive reachability in `M.transitionRel` from running states
via `M.runSteps`. -/
theorem reflTransGen_relates_iff_exists_runSteps {Q : Type u} [Fintype Q]
    (M : TwoCounterMachine Q) (st₁ st₂ : MachineState Q) :
    Relation.ReflTransGen (Relates M.transitionRel) st₁.toTrace st₂.toTrace ↔
      ∃ k : ℕ, M.runSteps k st₁ = st₂ := by
  constructor
  · intro h
    have hgen : ∀ (st : MachineState Q) (t : TraceMonoid (machineCommSet Q)),
        Relation.ReflTransGen (Relates M.transitionRel) st.toTrace t →
          ∃ (k : ℕ) (st' : MachineState Q), M.runSteps k st = st' ∧ st'.toTrace = t := by
      intro st t hrt
      generalize ht : st.toTrace = t₀ at hrt
      induction hrt using Relation.ReflTransGen.head_induction_on generalizing st with
      | refl => exact ⟨0, st, rfl, ht⟩
      | @head a b hab hbc ih =>
          subst ht
          have hb_ex : ∃ sb : MachineState Q, sb.toTrace = b := by
            obtain ⟨q, n, m, _, rfl, _⟩ := (transitionRel_step_iff M st.toTrace b).mp hab
            cases M.instr q with
            | inc r q' => cases r <;> [exact ⟨.running q' (n + 1) m, rfl⟩;
                exact ⟨.running q' n (m + 1), rfl⟩]
            | jzdec r q₁ q₂ =>
                cases r <;> [cases n; cases m] <;> first
                  | exact ⟨.running q₁ 0 m, rfl⟩ | exact ⟨.running q₂ _ m, rfl⟩
                  | exact ⟨.running q₁ n 0, rfl⟩ | exact ⟨.running q₂ n _, rfl⟩
            | halt x => exact ⟨.halted x, rfl⟩
          obtain ⟨sb, rfl⟩ := hb_ex
          have hstep := (stepState_eq_some_iff_relates M st sb).mpr hab
          obtain ⟨k, st', hrun, htr⟩ := ih sb rfl
          refine ⟨k + 1, st', ?_, htr⟩
          rw [runSteps_succ, stepStateOrStay, hstep, Option.getD_some, hrun]
    obtain ⟨k, st', hrun, htr⟩ := hgen st₁ st₂.toTrace h
    exact ⟨k, by rw [hrun, MachineState.toTrace_injective htr]⟩
  · rintro ⟨k, rfl⟩
    induction k generalizing st₁ with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
        rw [runSteps_succ]
        cases hs : M.stepState st₁ with
        | none =>
            have hstay : M.stepStateOrStay st₁ = st₁ := by simp [stepStateOrStay, hs]
            rw [hstay]
            exact ih st₁
        | some sb =>
            have hstay : M.stepStateOrStay st₁ = sb := by simp [stepStateOrStay, hs]
            rw [hstay]
            exact Relation.ReflTransGen.head
              ((stepState_eq_some_iff_relates M st₁ sb).mp hs) (ih sb)

/-- Syntactic execution characterization of `M.HaltsWith n x`: `M` halts on `n` with output `x` iff
iterating `M.stepStateOrStay` from `(M.init, n, 0)` reaches `.halted x` in finitely many steps. -/
theorem haltsWith_iff_exists_runSteps_halted {Q : Type u} [Fintype Q]
    (M : TwoCounterMachine Q) (n : ℕ) (x : Bool) :
    M.HaltsWith n x ↔ ∃ k : ℕ, M.runSteps k (.running M.init n 0) = .halted x :=
  reflTransGen_relates_iff_exists_runSteps M (.running M.init n 0) (.halted x)

/-- Determinism of machine output: `M` cannot halt with both `true` and `false` on input `n`. -/
theorem HaltsWith.unique {Q : Type u} [Fintype Q] {M : TwoCounterMachine Q} {n : ℕ}
    {x y : Bool} (hx : M.HaltsWith n x) (hy : M.HaltsWith n y) : x = y := by
  obtain ⟨kx, hkx⟩ := (haltsWith_iff_exists_runSteps_halted M n x).mp hx
  obtain ⟨ky, hky⟩ := (haltsWith_iff_exists_runSteps_halted M n y).mp hy
  have hmax : (MachineState.halted x : MachineState Q) = MachineState.halted y := by
    have h1 := runSteps_eq_halted_of_le M hkx (le_max_left kx ky)
    have h2 := runSteps_eq_halted_of_le M hky (le_max_right kx ky)
    exact h1.symm.trans h2
  cases hmax; rfl

end TwoCounterMachine

end Papers.arxiv_2411_15979
