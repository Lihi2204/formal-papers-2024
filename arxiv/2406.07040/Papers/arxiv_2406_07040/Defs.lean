module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Germán Vega, Roland Groz, Catherine Oriat,
   Michael Foster, Neil Walkinshaw, Adenilso Simão, "Learning EFSM Models with Registers in
   Guards", arXiv:2406.07040, https://arxiv.org/abs/2406.07040. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Cslib.Foundations.Semantics.LTS.TraceEq

/-! # Core Models for EFSM Inference with Registers in Guards

Formalizes the foundational automata models from Section 3 (`main.tex:306-390`) of
*Learning EFSM Models with Registers in Guards* (`arXiv:2406.07040`):

- Extended Finite State Machines (`EFSM`), concrete execution semantics as a `Cslib.LTS`,
  deterministic/complete/observable properties, and the induced `Cslib.Automata.Transducer`.
- Control non-deterministic finite state machines (`ControlNFSM`) with deterministic transition
  function `Δ : Q → I → O → Option Q`, lifted `Δ*`, and strong connectivity.
- Sampled FSMs (`SampledFSM`) recording concrete observations `Λ` on abstract transitions.
- Indexed register configurations (`RegConfig`), subset projections (`R_w ⊆ R_g ⊆ R`),
  guard/update closure predicates, and null/refusal outputs (`Ω`, `ω`).
-/

public section

namespace Papers.arxiv_2406_07040

universe u₁ u₂ u₃ u₄ u₅ u₆

/-! ## Concrete Inputs, Outputs, and Abstraction -/

/-- A concrete (parameterized) input `(x, v)` with abstract symbol `x : I` and parameter
`v : PI x` (`main.tex:314`). -/
abbrev ConcreteIn (I : Type u₃) (PI : I → Type u₄) : Type (max u₃ u₄) :=
  (x : I) × PI x

/-- A concrete (parameterized) output `(y, v)` with abstract symbol `y : O` and parameter
`v : PO y` (`main.tex:314`). -/
abbrev ConcreteOut (O : Type u₅) (PO : O → Type u₆) : Type (max u₅ u₆) :=
  (y : O) × PO y

/-- Abstraction projection `π` mapping a concrete input to its abstract input symbol. -/
def abstractIn {I : Type u₃} {PI : I → Type u₄} (e : ConcreteIn I PI) : I :=
  e.1

/-- Abstraction projection `π` mapping a concrete output to its abstract output symbol. -/
def abstractOut {O : Type u₅} {PO : O → Type u₆} (e : ConcreteOut O PO) : O :=
  e.1

@[simp]
theorem abstractIn_mk {I : Type u₃} {PI : I → Type u₄} (x : I) (v : PI x) :
    abstractIn (⟨x, v⟩ : ConcreteIn I PI) = x := by
  rfl

@[simp]
theorem abstractOut_mk {O : Type u₅} {PO : O → Type u₆} (y : O) (v : PO y) :
    abstractOut (⟨y, v⟩ : ConcreteOut O PO) = y := by
  rfl

/-- Abstraction projection `π` lifted to sequences of concrete outputs (`main.tex:1017`). -/
def abstractOutWord {O : Type u₅} {PO : O → Type u₆}
    (ys : List (ConcreteOut O PO)) : List O :=
  ys.map abstractOut

@[simp]
theorem abstractOutWord_nil {O : Type u₅} {PO : O → Type u₆} :
    abstractOutWord ([] : List (ConcreteOut O PO)) = [] := by
  rfl

@[simp]
theorem abstractOutWord_cons {O : Type u₅} {PO : O → Type u₆}
    (y : ConcreteOut O PO) (ys : List (ConcreteOut O PO)) :
    abstractOutWord (y :: ys) = abstractOut y :: abstractOutWord ys := by
  rfl

@[simp]
theorem abstractOutWord_append {O : Type u₅} {PO : O → Type u₆}
    (ys₁ ys₂ : List (ConcreteOut O PO)) :
    abstractOutWord (ys₁ ++ ys₂) = abstractOutWord ys₁ ++ abstractOutWord ys₂ :=
  List.map_append

@[simp]
theorem abstractOutWord_length {O : Type u₅} {PO : O → Type u₆}
    (ys : List (ConcreteOut O PO)) :
    (abstractOutWord ys).length = ys.length :=
  List.length_map _

@[simp]
theorem abstractOutWord_replicate {O : Type u₅} {PO : O → Type u₆}
    (k : ℕ) (y : ConcreteOut O PO) :
    abstractOutWord (List.replicate k y) = List.replicate k (abstractOut y) := by
  simp [abstractOutWord]

@[simp]
theorem abstractOutWord_getElem? {O : Type u₅} {PO : O → Type u₆}
    (ys : List (ConcreteOut O PO)) (i : ℕ) :
    (abstractOutWord ys)[i]? = ys[i]?.map abstractOut := by
  simp [abstractOutWord]

/-- Abstraction projection `π` lifted to sequences of concrete input/output pairs. -/
def abstractTrace {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    (tr : List (ConcreteIn I PI × ConcreteOut O PO)) : List (I × O) :=
  tr.map (fun p ↦ (abstractIn p.1, abstractOut p.2))

@[simp]
theorem abstractTrace_nil {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆} :
    abstractTrace ([] : List (ConcreteIn I PI × ConcreteOut O PO)) = [] := by
  rfl

@[simp]
theorem abstractTrace_cons {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    (p : ConcreteIn I PI × ConcreteOut O PO)
    (tr : List (ConcreteIn I PI × ConcreteOut O PO)) :
    abstractTrace (p :: tr) = (abstractIn p.1, abstractOut p.2) :: abstractTrace tr := by
  rfl

@[simp]
theorem abstractTrace_append {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    (tr₁ tr₂ : List (ConcreteIn I PI × ConcreteOut O PO)) :
    abstractTrace (tr₁ ++ tr₂) = abstractTrace tr₁ ++ abstractTrace tr₂ :=
  List.map_append

@[simp]
theorem abstractTrace_length {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    (tr : List (ConcreteIn I PI × ConcreteOut O PO)) :
    (abstractTrace tr).length = tr.length :=
  List.length_map _

/-! ## Extended Finite State Machines (EFSM) -/

/-- A transition `(s, x, y, G, F, U, s')` of an Extended Finite State Machine
(`main.tex:315-320`). -/
structure Transition (Q : Type u₁) (Reg : Type u₂)
    (I : Type u₃) (PI : I → Type u₄)
    (O : Type u₅) (PO : O → Type u₆) where
  /-- Source control state `s ∈ Q`. -/
  src : Q
  /-- Abstract input symbol `x ∈ I`. -/
  inSym : I
  /-- Abstract output symbol `y ∈ O`. -/
  outSym : O
  /-- Transition guard `G : P_I(x) × R → Bool`. -/
  guard : PI inSym → Reg → Bool
  /-- Output parameter function `F : P_I(x) × R → P_O(y)`. -/
  outFun : PI inSym → Reg → PO outSym
  /-- Register update function `U : P_I(x) × R → R`. -/
  updFun : PI inSym → Reg → Reg
  /-- Target control state `s' ∈ Q`. -/
  tgt : Q

/-- An Extended Finite State Machine `(Q, R, I, O, T)` with a finite list of transitions
(`main.tex:311-320`). -/
@[ext]
structure EFSM (Q : Type u₁) (Reg : Type u₂)
    (I : Type u₃) (PI : I → Type u₄)
    (O : Type u₅) (PO : O → Type u₆) where
  /-- Finite collection of transitions `T`. -/
  transitions : List (Transition Q Reg I PI O PO)

namespace Transition

variable {Q : Type u₁} {Reg : Type u₂} {I : Type u₃} {PI : I → Type u₄}
  {O : Type u₅} {PO : O → Type u₆}

/-- Firing relation of a single EFSM transition `t` from configuration `(s, r)` on concrete input
`inp` producing concrete output `out` and successor configuration `(s', r')`. -/
inductive Fires (t : Transition Q Reg I PI O PO) :
    Q × Reg → ConcreteIn I PI → ConcreteOut O PO → Q × Reg → Prop where
  | mk (r : Reg) (v : PI t.inSym) (hg : t.guard v r = true) :
      t.Fires (t.src, r) ⟨t.inSym, v⟩ ⟨t.outSym, t.outFun v r⟩ (t.tgt, t.updFun v r)

/-- Any firing of `t` originates from `t.src`. -/
theorem Fires.src_eq {t : Transition Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {inp : ConcreteIn I PI} {out : ConcreteOut O PO}
    (h : t.Fires cfg inp out cfg') : cfg.1 = t.src := by
  cases h
  rfl

/-- Any firing of `t` ends in `t.tgt`. -/
theorem Fires.tgt_eq {t : Transition Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {inp : ConcreteIn I PI} {out : ConcreteOut O PO}
    (h : t.Fires cfg inp out cfg') : cfg'.1 = t.tgt := by
  cases h
  rfl

/-- Any firing of `t` consumes an input with abstract symbol `t.inSym`. -/
theorem Fires.inSym_eq {t : Transition Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {inp : ConcreteIn I PI} {out : ConcreteOut O PO}
    (h : t.Fires cfg inp out cfg') : abstractIn inp = t.inSym := by
  cases h
  rfl

/-- Any firing of `t` emits an output with abstract symbol `t.outSym`. -/
theorem Fires.outSym_eq {t : Transition Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {inp : ConcreteIn I PI} {out : ConcreteOut O PO}
    (h : t.Fires cfg inp out cfg') : abstractOut out = t.outSym := by
  cases h
  rfl

/-- Firing a single transition from a fixed configuration and concrete input determines both the
concrete output and successor configuration uniquely. -/
theorem Fires.unique {t : Transition Q Reg I PI O PO} {cfg cfg₁' cfg₂' : Q × Reg}
    {inp : ConcreteIn I PI} {out₁ out₂ : ConcreteOut O PO}
    (h₁ : t.Fires cfg inp out₁ cfg₁') (h₂ : t.Fires cfg inp out₂ cfg₂') :
    out₁ = out₂ ∧ cfg₁' = cfg₂' := by
  cases h₁
  cases h₂
  exact ⟨rfl, rfl⟩

end Transition

namespace EFSM

variable {Q : Type u₁} {Reg : Type u₂} {I : Type u₃} {PI : I → Type u₄}
  {O : Type u₅} {PO : O → Type u₆}

/-- Concrete single-step execution relation of an EFSM: `(s, r) —inp/out→ (s', r')`. -/
def Step (M : EFSM Q Reg I PI O PO) (cfg : Q × Reg)
    (ev : ConcreteIn I PI × ConcreteOut O PO) (cfg' : Q × Reg) : Prop :=
  ∃ t ∈ M.transitions, t.Fires cfg ev.1 ev.2 cfg'

/-- Characterization of `EFSM.Step` in terms of firing transitions. -/
theorem step_iff {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {ev : ConcreteIn I PI × ConcreteOut O PO} :
    M.Step cfg ev cfg' ↔ ∃ t ∈ M.transitions, t.Fires cfg ev.1 ev.2 cfg' :=
  Iff.rfl

/-- Construct a concrete EFSM step from a transition in `M.transitions` whose guard holds. -/
theorem step_of_mem {M : EFSM Q Reg I PI O PO} {t : Transition Q Reg I PI O PO}
    (ht : t ∈ M.transitions) (r : Reg) (v : PI t.inSym) (hg : t.guard v r = true) :
    M.Step (t.src, r) (⟨t.inSym, v⟩, ⟨t.outSym, t.outFun v r⟩) (t.tgt, t.updFun v r) :=
  ⟨t, ht, .mk r v hg⟩

/-- Canonical `Cslib.LTS` semantics of an EFSM on configurations `Q × Reg` and concrete I/O events
`ConcreteIn I PI × ConcreteOut O PO`. -/
def toLTS (M : EFSM Q Reg I PI O PO) :
    Cslib.LTS (Q × Reg) (ConcreteIn I PI × ConcreteOut O PO) where
  Tr := M.Step

/-- Transitions in `M.toLTS` coincide with `M.Step`. -/
@[simp]
theorem toLTS_tr_iff (M : EFSM Q Reg I PI O PO) (cfg cfg' : Q × Reg)
    (ev : ConcreteIn I PI × ConcreteOut O PO) :
    M.toLTS.Tr cfg ev cfg' ↔ M.Step cfg ev cfg' :=
  Iff.rfl

/-- An EFSM is deterministic (at the concrete level) if every configuration and concrete input
admit at most one concrete output and successor configuration (`main.tex:346`). -/
def Deterministic (M : EFSM Q Reg I PI O PO) : Prop :=
  ∀ cfg inp out₁ cfg₁' out₂ cfg₂',
    M.Step cfg (inp, out₁) cfg₁' → M.Step cfg (inp, out₂) cfg₂' →
      out₁ = out₂ ∧ cfg₁' = cfg₂'

/-- Characterization of concrete determinism. -/
theorem deterministic_iff {M : EFSM Q Reg I PI O PO} :
    M.Deterministic ↔
      ∀ cfg inp out₁ cfg₁' out₂ cfg₂',
        M.Step cfg (inp, out₁) cfg₁' → M.Step cfg (inp, out₂) cfg₂' →
          out₁ = out₂ ∧ cfg₁' = cfg₂' :=
  Iff.rfl

/-- Concrete determinism implies `Cslib.LTS.Deterministic` on the induced LTS. -/
theorem Deterministic.toLTS_deterministic {M : EFSM Q Reg I PI O PO}
    (hdet : M.Deterministic) : M.toLTS.Deterministic := by
  refine ⟨fun cfg ev cfg₁' cfg₂' h₁ h₂ ↦ ?_⟩
  exact (hdet cfg ev.1 ev.2 cfg₁' ev.2 cfg₂' h₁ h₂).2

/-- An EFSM is complete if every configuration and concrete input enable at least one step. -/
def Complete (M : EFSM Q Reg I PI O PO) : Prop :=
  ∀ cfg inp, ∃ out cfg', M.Step cfg (inp, out) cfg'

/-- Characterization of EFSM completeness. -/
theorem complete_iff {M : EFSM Q Reg I PI O PO} :
    M.Complete ↔ ∀ cfg inp, ∃ out cfg', M.Step cfg (inp, out) cfg' :=
  Iff.rfl

/-- An EFSM is observable if any two concrete steps from the same control state sharing abstract
input and abstract output lead to the same target control state (`main.tex:346`). -/
def Observable (M : EFSM Q Reg I PI O PO) : Prop :=
  ∀ s r₁ r₂ x v₁ v₂ y w₁ w₂ s₁' r₁' s₂' r₂',
    M.Step (s, r₁) (⟨x, v₁⟩, ⟨y, w₁⟩) (s₁', r₁') →
    M.Step (s, r₂) (⟨x, v₂⟩, ⟨y, w₂⟩) (s₂', r₂') →
    s₁' = s₂'

/-- Characterization of EFSM observability. -/
theorem observable_iff {M : EFSM Q Reg I PI O PO} :
    M.Observable ↔
      ∀ s r₁ r₂ x v₁ v₂ y w₁ w₂ s₁' r₁' s₂' r₂',
        M.Step (s, r₁) (⟨x, v₁⟩, ⟨y, w₁⟩) (s₁', r₁') →
        M.Step (s, r₂) (⟨x, v₂⟩, ⟨y, w₂⟩) (s₂', r₂') →
        s₁' = s₂' :=
  Iff.rfl

/-- Syntactic transition-level observability implies semantic observability. -/
theorem observable_of_transitions {M : EFSM Q Reg I PI O PO}
    (h : ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
      t₁.src = t₂.src → t₁.inSym = t₂.inSym → t₁.outSym = t₂.outSym → t₁.tgt = t₂.tgt) :
    M.Observable := by
  intro s r₁ r₂ x v₁ v₂ y w₁ w₂ s₁' r₁' s₂' r₂' ⟨t₁, ht₁, hf₁⟩ ⟨t₂, ht₂, hf₂⟩
  have hsrc : t₁.src = t₂.src := hf₁.src_eq.symm.trans hf₂.src_eq
  have hin : t₁.inSym = t₂.inSym := hf₁.inSym_eq.symm.trans hf₂.inSym_eq
  have hout : t₁.outSym = t₂.outSym := hf₁.outSym_eq.symm.trans hf₂.outSym_eq
  exact hf₁.tgt_eq.trans ((h t₁ ht₁ t₂ ht₂ hsrc hin hout).trans hf₂.tgt_eq.symm)

/-- Multi-step input/output execution of an EFSM along an input sequence `xs`, producing output
sequence `ys` and ending in configuration `cfg'`. -/
def Exec (M : EFSM Q Reg I PI O PO) (cfg : Q × Reg)
    (xs : List (ConcreteIn I PI)) (ys : List (ConcreteOut O PO)) (cfg' : Q × Reg) : Prop :=
  xs.length = ys.length ∧ M.toLTS.MTr cfg (xs.zip ys) cfg'

/-- Characterization of `EFSM.Exec` via `Cslib.LTS.MTr`. -/
theorem exec_iff {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {xs : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)} :
    M.Exec cfg xs ys cfg' ↔ xs.length = ys.length ∧ M.toLTS.MTr cfg (xs.zip ys) cfg' :=
  Iff.rfl

/-- An execution always produces as many outputs as inputs. -/
theorem Exec.length_eq {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {xs : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)}
    (h : M.Exec cfg xs ys cfg') : xs.length = ys.length :=
  h.1

/-- Empty-word execution preserves the configuration. -/
@[simp]
theorem exec_nil_iff {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg} :
    M.Exec cfg [] [] cfg' ↔ cfg = cfg' := by
  simp [Exec]

/-- Reflexive empty-word execution. -/
theorem Exec.nil (M : EFSM Q Reg I PI O PO) (cfg : Q × Reg) :
    M.Exec cfg [] [] cfg :=
  ⟨rfl, .refl⟩

/-- Single-step execution as a length-1 `Exec`. -/
theorem Exec.single {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {x : ConcreteIn I PI} {y : ConcreteOut O PO}
    (h : M.Step cfg (x, y) cfg') : M.Exec cfg [x] [y] cfg' :=
  ⟨rfl, Cslib.LTS.MTr.single M.toLTS h⟩

/-- Cons characterization of multi-step execution. -/
theorem exec_cons_iff {M : EFSM Q Reg I PI O PO} {cfg cfg' : Q × Reg}
    {x : ConcreteIn I PI} {xs : List (ConcreteIn I PI)}
    {y : ConcreteOut O PO} {ys : List (ConcreteOut O PO)} :
    M.Exec cfg (x :: xs) (y :: ys) cfg' ↔
      ∃ cfg₁, M.Step cfg (x, y) cfg₁ ∧ M.Exec cfg₁ xs ys cfg' := by
  constructor
  · rintro ⟨hlen, hmtr⟩
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.zip_cons_cons, Cslib.LTS.MTr.cons_iff] at hmtr
    rcases hmtr with ⟨cfg₁, hstep, hrest⟩
    exact ⟨cfg₁, hstep, hlen, hrest⟩
  · rintro ⟨cfg₁, hstep, hlen, hrest⟩
    refine ⟨by simp [hlen], ?_⟩
    rw [List.zip_cons_cons]
    exact .stepL hstep hrest

/-- Concatenation of two multi-step executions. -/
theorem Exec.append {M : EFSM Q Reg I PI O PO} {cfg₁ cfg₂ cfg₃ : Q × Reg}
    {xs₁ xs₂ : List (ConcreteIn I PI)} {ys₁ ys₂ : List (ConcreteOut O PO)}
    (h₁ : M.Exec cfg₁ xs₁ ys₁ cfg₂) (h₂ : M.Exec cfg₂ xs₂ ys₂ cfg₃) :
    M.Exec cfg₁ (xs₁ ++ xs₂) (ys₁ ++ ys₂) cfg₃ := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  rw [List.zip_append h₁.1]
  exact Cslib.LTS.MTr.comp M.toLTS h₁.2 h₂.2

/-- Splitting a multi-step execution along a decomposition of the input word. -/
theorem Exec.split {M : EFSM Q Reg I PI O PO} {cfg₁ cfg₃ : Q × Reg}
    {xs₁ xs₂ : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)}
    (h : M.Exec cfg₁ (xs₁ ++ xs₂) ys cfg₃) :
    ∃ ys₁ ys₂ cfg₂, ys = ys₁ ++ ys₂ ∧ M.Exec cfg₁ xs₁ ys₁ cfg₂ ∧ M.Exec cfg₂ xs₂ ys₂ cfg₃ := by
  have hlen : xs₁.length + xs₂.length = ys.length := by simpa [List.length_append] using h.1
  refine ⟨ys.take xs₁.length, ys.drop xs₁.length, ?_⟩
  have htake : xs₁.length = (ys.take xs₁.length).length := by
    rw [List.length_take]
    omega
  have hdrop : xs₂.length = (ys.drop xs₁.length).length := by
    rw [List.length_drop]
    omega
  have hzip : (xs₁ ++ xs₂).zip ys =
      xs₁.zip (ys.take xs₁.length) ++ xs₂.zip (ys.drop xs₁.length) := by
    conv_lhs => rw [← List.take_append_drop xs₁.length ys]
    exact List.zip_append htake
  have hmtr := h.2
  rw [hzip] at hmtr
  rcases hmtr.split with ⟨cfg₂, hm₁, hm₂⟩
  exact ⟨cfg₂, (List.take_append_drop xs₁.length ys).symm, ⟨htake, hm₁⟩, ⟨hdrop, hm₂⟩⟩

/-- In a deterministic EFSM, multi-step execution on an input sequence uniquely determines both
the output sequence and the final configuration. -/
theorem Deterministic.exec_unique {M : EFSM Q Reg I PI O PO}
    (hdet : M.Deterministic) {cfg cfg₁' cfg₂' : Q × Reg}
    {xs : List (ConcreteIn I PI)} {ys₁ ys₂ : List (ConcreteOut O PO)}
    (h₁ : M.Exec cfg xs ys₁ cfg₁') (h₂ : M.Exec cfg xs ys₂ cfg₂') :
    ys₁ = ys₂ ∧ cfg₁' = cfg₂' := by
  induction xs generalizing cfg ys₁ ys₂ with
  | nil =>
    cases ys₁ with
    | nil =>
      cases ys₂ with
      | nil =>
        rw [exec_nil_iff] at h₁ h₂
        exact ⟨rfl, h₁.symm.trans h₂⟩
      | cons _ _ => exact absurd h₂.1 (by simp)
    | cons _ _ => exact absurd h₁.1 (by simp)
  | cons x xs ih =>
    cases ys₁ with
    | nil => exact absurd h₁.1 (by simp)
    | cons y₁ ys₁ =>
      cases ys₂ with
      | nil => exact absurd h₂.1 (by simp)
      | cons y₂ ys₂ =>
        rw [exec_cons_iff] at h₁ h₂
        rcases h₁ with ⟨c₁, hs₁, hr₁⟩
        rcases h₂ with ⟨c₂, hs₂, hr₂⟩
        rcases hdet cfg x y₁ c₁ y₂ c₂ hs₁ hs₂ with ⟨rfl, rfl⟩
        rcases ih hr₁ hr₂ with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩

/-- In a complete EFSM, every input sequence admits an execution from any configuration. -/
theorem Complete.exists_exec {M : EFSM Q Reg I PI O PO}
    (hcomp : M.Complete) (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) :
    ∃ ys cfg', M.Exec cfg xs ys cfg' := by
  induction xs generalizing cfg with
  | nil => exact ⟨[], cfg, .nil M cfg⟩
  | cons x xs ih =>
    rcases hcomp cfg x with ⟨y, cfg₁, hstep⟩
    rcases ih cfg₁ with ⟨ys, cfg', hexec⟩
    exact ⟨y :: ys, cfg', exec_cons_iff.mpr ⟨cfg₁, hstep, hexec⟩⟩

/-- An output symbol `o` (such as `Ω` or `ω` in `main.tex:265, 1066-1072`) is null/ineffective
for `M` if every concrete transition emitting abstract output `o` leaves both control state and
registers unchanged. -/
def IsNullOutput (M : EFSM Q Reg I PI O PO) (o : O) : Prop :=
  ∀ s r inp w s' r', M.Step (s, r) (inp, ⟨o, w⟩) (s', r') → s' = s ∧ r' = r

/-- Characterization of null/ineffective outputs (`Ω`, `ω`). -/
theorem isNullOutput_iff {M : EFSM Q Reg I PI O PO} {o : O} :
    M.IsNullOutput o ↔
      ∀ s r inp w s' r', M.Step (s, r) (inp, ⟨o, w⟩) (s', r') → s' = s ∧ r' = r :=
  Iff.rfl

/-- Functional concrete output sequence of a complete EFSM on an input sequence `xs`. -/
noncomputable def runOut {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) : List (ConcreteOut O PO) :=
  (hcomp.exists_exec cfg xs).choose

/-- Functional successor configuration of a complete EFSM on an input sequence `xs`. -/
noncomputable def runCfg {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) : Q × Reg :=
  (hcomp.exists_exec cfg xs).choose_spec.choose

/-- Specification linking `runOut` and `runCfg` to `EFSM.Exec`. -/
theorem exec_runOut_runCfg {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) :
    M.Exec cfg xs (M.runOut hcomp cfg xs) (M.runCfg hcomp cfg xs) :=
  (hcomp.exists_exec cfg xs).choose_spec.choose_spec

/-- Under determinism, `runOut` and `runCfg` agree with any concrete execution. -/
theorem run_eq_of_exec {M : EFSM Q Reg I PI O PO} (hdet : M.Deterministic)
    (hcomp : M.Complete) {cfg cfg' : Q × Reg}
    {xs : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)}
    (h : M.Exec cfg xs ys cfg') :
    M.runOut hcomp cfg xs = ys ∧ M.runCfg hcomp cfg xs = cfg' :=
  hdet.exec_unique (M.exec_runOut_runCfg hcomp cfg xs) h

/-- Abstract output sequence produced by a complete EFSM from `cfg` on input sequence `xs`. -/
noncomputable def runAbsOut {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) : List O :=
  abstractOutWord (M.runOut hcomp cfg xs)

/-- `runAbsOut` equals the abstract projection of `runOut`. -/
theorem runAbsOut_eq_abstractOutWord {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) :
    M.runAbsOut hcomp cfg xs = abstractOutWord (M.runOut hcomp cfg xs) := by
  rfl

/-- Under determinism, `runAbsOut` agrees with the abstract output of any concrete execution. -/
theorem runAbsOut_eq_of_exec {M : EFSM Q Reg I PI O PO} (hdet : M.Deterministic)
    (hcomp : M.Complete) {cfg cfg' : Q × Reg}
    {xs : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)}
    (h : M.Exec cfg xs ys cfg') :
    M.runAbsOut hcomp cfg xs = abstractOutWord ys := by
  rw [runAbsOut, (M.run_eq_of_exec hdet hcomp h).1]

/-- Length of `runAbsOut` equals the length of the input sequence. -/
theorem runAbsOut_length {M : EFSM Q Reg I PI O PO} (hcomp : M.Complete)
    (cfg : Q × Reg) (xs : List (ConcreteIn I PI)) :
    (M.runAbsOut hcomp cfg xs).length = xs.length := by
  simpa [runAbsOut] using (M.exec_runOut_runCfg hcomp cfg xs).length_eq.symm

end EFSM

/-! ## Configured EFSMs as `Cslib.Automata.Transducer`s -/

/-- An EFSM equipped with a starting configuration `(s₀, r₀)`. -/
@[ext]
structure ConfigEFSM (Q : Type u₁) (Reg : Type u₂)
    (I : Type u₃) (PI : I → Type u₄)
    (O : Type u₅) (PO : O → Type u₆) where
  /-- Underlying EFSM. -/
  efsm : EFSM Q Reg I PI O PO
  /-- Starting configuration `(s₀, r₀)`. -/
  init : Q × Reg

/-- Every configured EFSM defines a `Cslib.Automata.Transducer` translating concrete input words
to concrete output words. -/
instance instTransducerConfigEFSM {Q : Type u₁} {Reg : Type u₂}
    {I O : Type u₃} {PI : I → Type u₄} {PO : O → Type u₄} :
    Cslib.Automata.Transducer (ConfigEFSM Q Reg I PI O PO)
      (ConcreteIn I PI) (ConcreteOut O PO) where
  Translates c xs ys := ∃ cfg', c.efsm.Exec c.init xs ys cfg'

/-- Characterization of `Cslib.Automata.Transducer.Translates` on a configured EFSM. -/
theorem ConfigEFSM.translates_iff {Q : Type u₁} {Reg : Type u₂}
    {I O : Type u₃} {PI : I → Type u₄} {PO : O → Type u₄}
    (c : ConfigEFSM Q Reg I PI O PO)
    (xs : List (ConcreteIn I PI)) (ys : List (ConcreteOut O PO)) :
    Cslib.Automata.Transducer.Translates c xs ys ↔ ∃ cfg', c.efsm.Exec c.init xs ys cfg' :=
  Iff.rfl

/-- Trace equivalence of two EFSM configurations in `Cslib.LTS.TraceEq` coincides with translating
the exact same concrete input/output word pairs as `Cslib.Automata.Transducer`s. -/
theorem traceEq_iff_translates_iff {Q₁ Q₂ Reg₁ Reg₂ : Type*}
    {I O : Type u₃} {PI : I → Type u₄} {PO : O → Type u₄}
    (c₁ : ConfigEFSM Q₁ Reg₁ I PI O PO) (c₂ : ConfigEFSM Q₂ Reg₂ I PI O PO) :
    Cslib.LTS.TraceEq c₁.efsm.toLTS c₂.efsm.toLTS c₁.init c₂.init ↔
      ∀ xs ys, Cslib.Automata.Transducer.Translates c₁ xs ys ↔
        Cslib.Automata.Transducer.Translates c₂ xs ys := by
  constructor
  · intro htr xs ys
    constructor
    · rintro ⟨cfg₁', hlen, hm₁⟩
      have hmem : xs.zip ys ∈ c₁.efsm.toLTS.traces c₁.init := ⟨cfg₁', hm₁⟩
      rw [htr] at hmem
      rcases hmem with ⟨cfg₂', hm₂⟩
      exact ⟨cfg₂', hlen, hm₂⟩
    · rintro ⟨cfg₂', hlen, hm₂⟩
      have hmem : xs.zip ys ∈ c₂.efsm.toLTS.traces c₂.init := ⟨cfg₂', hm₂⟩
      rw [← htr] at hmem
      rcases hmem with ⟨cfg₁', hm₁⟩
      exact ⟨cfg₁', hlen, hm₁⟩
  · intro htr
    ext tr
    constructor
    · rintro ⟨cfg₁', hm₁⟩
      have hlen : (tr.unzip).1.length = (tr.unzip).2.length := by simp
      have hzip : (tr.unzip).1.zip (tr.unzip).2 = tr := List.zip_unzip tr
      have ht₁ : Cslib.Automata.Transducer.Translates c₁ (tr.unzip).1 (tr.unzip).2 :=
        ⟨cfg₁', hlen, by rw [hzip]; exact hm₁⟩
      rcases (htr _ _).mp ht₁ with ⟨cfg₂', _, hm₂⟩
      rw [hzip] at hm₂
      exact ⟨cfg₂', hm₂⟩
    · rintro ⟨cfg₂', hm₂⟩
      have hlen : (tr.unzip).1.length = (tr.unzip).2.length := by simp
      have hzip : (tr.unzip).1.zip (tr.unzip).2 = tr := List.zip_unzip tr
      have ht₂ : Cslib.Automata.Transducer.Translates c₂ (tr.unzip).1 (tr.unzip).2 :=
        ⟨cfg₂', hlen, by rw [hzip]; exact hm₂⟩
      rcases (htr _ _).mpr ht₂ with ⟨cfg₁', _, hm₁⟩
      rw [hzip] at hm₁
      exact ⟨cfg₁', hm₁⟩

/-- For deterministic EFSMs, `Cslib.LTS.Bisimilarity` and `Cslib.LTS.TraceEq` coincide
(by `Cslib.LTS.Bisimilarity.deterministic_bisim_eq_traceEq`). -/
theorem bisimilarity_iff_traceEq_of_deterministic {Q₁ Q₂ Reg₁ Reg₂ I O : Type*}
    {PI : I → Type*} {PO : O → Type*}
    {M₁ : EFSM Q₁ Reg₁ I PI O PO} {M₂ : EFSM Q₂ Reg₂ I PI O PO}
    (h₁ : M₁.Deterministic) (h₂ : M₂.Deterministic)
    (cfg₁ : Q₁ × Reg₁) (cfg₂ : Q₂ × Reg₂) :
    Cslib.LTS.Bisimilarity M₁.toLTS M₂.toLTS cfg₁ cfg₂ ↔
      Cslib.LTS.TraceEq M₁.toLTS M₂.toLTS cfg₁ cfg₂ := by
  have := h₁.toLTS_deterministic
  have := h₂.toLTS_deterministic
  exact iff_of_eq (congrFun (congrFun (Cslib.LTS.Bisimilarity.deterministic_bisim_eq_traceEq
    (lts₁ := M₁.toLTS) (lts₂ := M₂.toLTS)) cfg₁) cfg₂)

/-! ## Control NFSM (`main.tex:322-324`) -/

/-- A control NFSM `(Q, I, O, Δ)` with partial deterministic transition function
`Δ : Q → I → O → Option Q` (`main.tex:322-324`). -/
@[ext]
structure ControlNFSM (Q : Type u₁) (I : Type u₂) (O : Type u₃) where
  /-- Abstract transition function `Δ(s, x, y)`. -/
  delta : Q → I → O → Option Q

namespace ControlNFSM

variable {Q : Type u₁} {I : Type u₂} {O : Type u₃}

/-- Transition function `Δ*` lifted to sequences of abstract input/output pairs
(`main.tex:323-324`). -/
def deltaStar (N : ControlNFSM Q I O) : Q → List (I × O) → Option Q
  | s, [] => some s
  | s, (x, y) :: rest =>
    match N.delta s x y with
    | none => none
    | some s' => N.deltaStar s' rest

@[simp]
theorem deltaStar_nil (N : ControlNFSM Q I O) (s : Q) :
    N.deltaStar s [] = some s := by
  rfl

@[simp]
theorem deltaStar_cons (N : ControlNFSM Q I O) (s : Q) (x : I) (y : O)
    (rest : List (I × O)) :
    N.deltaStar s ((x, y) :: rest) = (N.delta s x y).bind (fun s' ↦ N.deltaStar s' rest) := by
  cases h : N.delta s x y <;> simp [deltaStar, h]

/-- `deltaStar` distributes over list concatenation via `Option.bind`. -/
theorem deltaStar_append (N : ControlNFSM Q I O) (s : Q) (σ₁ σ₂ : List (I × O)) :
    N.deltaStar s (σ₁ ++ σ₂) = (N.deltaStar s σ₁).bind (fun s' ↦ N.deltaStar s' σ₂) := by
  induction σ₁ generalizing s with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    cases h : N.delta s x y <;> simp [h, ih]

/-- Canonical `Cslib.LTS` semantics of a control NFSM on labels `I × O`. -/
def toLTS (N : ControlNFSM Q I O) : Cslib.LTS Q (I × O) where
  Tr s lbl s' := N.delta s lbl.1 lbl.2 = some s'

@[simp]
theorem toLTS_tr_iff (N : ControlNFSM Q I O) (s s' : Q) (lbl : I × O) :
    N.toLTS.Tr s lbl s' ↔ N.delta s lbl.1 lbl.2 = some s' :=
  Iff.rfl

/-- Because `Δ` is a partial function on `Q × I × O`, the induced control LTS is always
deterministic in the sense of `Cslib.LTS.Deterministic`. -/
instance instDeterministicToLTS (N : ControlNFSM Q I O) : N.toLTS.Deterministic where
  deterministic s lbl s₁ s₂ h₁ h₂ := by
    have h : some s₁ = some s₂ := h₁.symm.trans h₂
    exact Option.some.inj h

/-- Multi-step transitions in `N.toLTS` coincide with `N.deltaStar`. -/
theorem mtr_iff_deltaStar (N : ControlNFSM Q I O) (s s' : Q) (σ : List (I × O)) :
    N.toLTS.MTr s σ s' ↔ N.deltaStar s σ = some s' := by
  induction σ generalizing s with
  | nil =>
    simp
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rw [Cslib.LTS.MTr.cons_iff, deltaStar_cons]
    constructor
    · rintro ⟨s₁, htr, hrest⟩
      rw [toLTS_tr_iff] at htr
      rw [htr, Option.bind_some]
      exact (ih s₁).mp hrest
    · intro h
      cases hd : N.delta s x y with
      | none => simp [hd] at h
      | some s₁ =>
        simp only [hd, Option.bind_some] at h
        exact ⟨s₁, hd, (ih s₁).mpr h⟩

/-- A control NFSM is strongly connected if every state can reach every other state
(`main.tex:346`). -/
def StronglyConnected (N : ControlNFSM Q I O) : Prop :=
  ∀ s₁ s₂ : Q, N.toLTS.CanReach s₁ s₂

/-- Characterization of strong connectivity via `deltaStar`. -/
theorem stronglyConnected_iff_deltaStar (N : ControlNFSM Q I O) :
    N.StronglyConnected ↔ ∀ s₁ s₂ : Q, ∃ σ, N.deltaStar s₁ σ = some s₂ := by
  constructor
  · intro h s₁ s₂
    rcases h s₁ s₂ with ⟨σ, hm⟩
    exact ⟨σ, (N.mtr_iff_deltaStar s₁ s₂ σ).mp hm⟩
  · intro h s₁ s₂
    rcases h s₁ s₂ with ⟨σ, hds⟩
    exact ⟨σ, (N.mtr_iff_deltaStar s₁ s₂ σ).mpr hds⟩

end ControlNFSM

namespace EFSM

variable {Q : Type u₁} {Reg : Type u₂} {I : Type u₃} {PI : I → Type u₄}
  {O : Type u₅} {PO : O → Type u₆}

/-- Predicate stating that `M` has some concrete transition from `s` on abstract `(x, y)`
to `s'`. -/
def HasAbstractStep (M : EFSM Q Reg I PI O PO) (s : Q) (x : I) (y : O) (s' : Q) : Prop :=
  ∃ r v w r', M.Step (s, r) (⟨x, v⟩, ⟨y, w⟩) (s', r')

/-- Characterization of `HasAbstractStep`. -/
theorem hasAbstractStep_iff {M : EFSM Q Reg I PI O PO} {s s' : Q} {x : I} {y : O} :
    M.HasAbstractStep s x y s' ↔ ∃ r v w r', M.Step (s, r) (⟨x, v⟩, ⟨y, w⟩) (s', r') :=
  Iff.rfl

/-- Induced control NFSM `(Q, I, O, Δ)` obtained by abstracting from parameters, guards, and
registers (`main.tex:322-324`). -/
noncomputable def controlNFSM (M : EFSM Q Reg I PI O PO) : ControlNFSM Q I O where
  delta s x y :=
    let _ := Classical.propDecidable
    if h : ∃ s', M.HasAbstractStep s x y s' then some h.choose else none

/-- The control NFSM has a defined transition on `(s, x, y)` iff `M` admits some abstract step on
`(s, x, y)`. -/
theorem controlNFSM_delta_isSome_iff (M : EFSM Q Reg I PI O PO) (s : Q) (x : I) (y : O) :
    (∃ s', M.controlNFSM.delta s x y = some s') ↔ ∃ s', M.HasAbstractStep s x y s' := by
  classical
  simp only [controlNFSM]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ ⟨h.choose, rfl⟩⟩
  · exact ⟨fun ⟨_, hne⟩ ↦ absurd hne (by simp), fun hh ↦ absurd hh h⟩

/-- For an observable EFSM, `M.controlNFSM.delta s x y = some s'` iff `M` admits a concrete
transition from `s` with abstract `(x, y)` reaching `s'`. -/
theorem Observable.controlNFSM_delta_eq_some_iff {M : EFSM Q Reg I PI O PO}
    (hobs : M.Observable) (s s' : Q) (x : I) (y : O) :
    M.controlNFSM.delta s x y = some s' ↔ M.HasAbstractStep s x y s' := by
  classical
  simp only [controlNFSM]
  split_ifs with h
  · constructor
    · intro heq
      have hss : h.choose = s' := Option.some.inj heq
      simpa [hss] using h.choose_spec
    · intro hstep
      rcases h.choose_spec with ⟨r₁, v₁, w₁, r₁', hs₁⟩
      rcases hstep with ⟨r₂, v₂, w₂, r₂', hs₂⟩
      exact congrArg some (hobs s r₁ r₂ x v₁ v₂ y w₁ w₂ h.choose r₁' s' r₂' hs₁ hs₂)
  · constructor
    · intro hc
      exact absurd hc (by simp)
    · intro hstep
      exact absurd ⟨s', hstep⟩ h

/-- Every concrete step of an observable EFSM induces a corresponding transition in its
`controlNFSM`. -/
theorem Observable.controlNFSM_step {M : EFSM Q Reg I PI O PO} (hobs : M.Observable)
    {s s' : Q} {r r' : Reg} {inp : ConcreteIn I PI} {out : ConcreteOut O PO}
    (hstep : M.Step (s, r) (inp, out) (s', r')) :
    M.controlNFSM.delta s (abstractIn inp) (abstractOut out) = some s' := by
  rcases inp with ⟨x, v⟩
  rcases out with ⟨y, w⟩
  exact (hobs.controlNFSM_delta_eq_some_iff s s' x y).mpr ⟨r, v, w, r', hstep⟩

/-- Every concrete multi-step execution of an observable EFSM induces a corresponding lifted path
in `M.controlNFSM.deltaStar`. -/
theorem Observable.controlNFSM_exec {M : EFSM Q Reg I PI O PO} (hobs : M.Observable)
    {s s' : Q} {r r' : Reg} {xs : List (ConcreteIn I PI)} {ys : List (ConcreteOut O PO)}
    (hexec : M.Exec (s, r) xs ys (s', r')) :
    M.controlNFSM.deltaStar s (abstractTrace (xs.zip ys)) = some s' := by
  induction xs generalizing s r ys with
  | nil =>
    cases ys with
    | nil =>
      rw [exec_nil_iff] at hexec
      cases hexec
      rfl
    | cons _ _ => exact absurd hexec.1 (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd hexec.1 (by simp)
    | cons y ys =>
      rw [exec_cons_iff] at hexec
      rcases hexec with ⟨⟨s₁, r₁⟩, hstep, hrest⟩
      rw [List.zip_cons_cons, abstractTrace_cons, ControlNFSM.deltaStar_cons,
        hobs.controlNFSM_step hstep, Option.bind_some]
      exact ih hrest

end EFSM

/-! ## Sampled FSM (`main.tex:358-364`) -/

/-- A single concrete transition sample `(r, X, Y, r')` collected in `Λ` (`main.tex:359`). -/
@[ext]
structure Sample (Reg : Type u₂) (I : Type u₃) (PI : I → Type u₄)
    (O : Type u₅) (PO : O → Type u₆) where
  /-- Register configuration before the transition. -/
  regBefore : Reg
  /-- Concrete input applied. -/
  input : ConcreteIn I PI
  /-- Concrete output observed. -/
  output : ConcreteOut O PO
  /-- Register configuration after the transition. -/
  regAfter : Reg

/-- A Sampled FSM `(Q, I, O, Δ, Λ)` associating concrete transition observations `Λ` with
abstract transitions `Δ` (`main.tex:358-364`). -/
@[ext]
structure SampledFSM (Q : Type u₁) (Reg : Type u₂)
    (I : Type u₃) (PI : I → Type u₄)
    (O : Type u₅) (PO : O → Type u₆) where
  /-- Abstract control NFSM `(Q, I, O, Δ)`. -/
  control : ControlNFSM Q I O
  /-- Observed concrete transition instances `Λ(q, x, y)`. -/
  samples : Q → I → O → Set (Sample Reg I PI O PO)

namespace SampledFSM

variable {Q Q' Reg I O : Type*} {PI : I → Type*} {PO : O → Type*}

/-- Soundness of the abstract transitions `Δ` of a sampled FSM relative to an SUL `M` and state
projection `φ : Q → Q'`. -/
def TransitionSound (M : EFSM Q' Reg I PI O PO) (φ : Q → Q')
    (S : SampledFSM Q Reg I PI O PO) : Prop :=
  ∀ q x y q', S.control.delta q x y = some q' →
    M.controlNFSM.delta (φ q) x y = some (φ q')

/-- Characterization of `SampledFSM.TransitionSound`. -/
theorem transitionSound_iff {M : EFSM Q' Reg I PI O PO} {φ : Q → Q'}
    {S : SampledFSM Q Reg I PI O PO} :
    S.TransitionSound M φ ↔
      ∀ q x y q', S.control.delta q x y = some q' →
        M.controlNFSM.delta (φ q) x y = some (φ q') :=
  Iff.rfl

/-- Soundness of the collected concrete samples `Λ` relative to an SUL `M` and projection `φ`. -/
def SampleSound (M : EFSM Q' Reg I PI O PO) (φ : Q → Q')
    (S : SampledFSM Q Reg I PI O PO) : Prop :=
  ∀ q x y smp, smp ∈ S.samples q x y →
    abstractIn smp.input = x ∧
    abstractOut smp.output = y ∧
    ∃ s', M.Step (φ q, smp.regBefore) (smp.input, smp.output) (s', smp.regAfter) ∧
      ∀ q', S.control.delta q x y = some q' → s' = φ q'

/-- Characterization of `SampledFSM.SampleSound`. -/
theorem sampleSound_iff {M : EFSM Q' Reg I PI O PO} {φ : Q → Q'}
    {S : SampledFSM Q Reg I PI O PO} :
    S.SampleSound M φ ↔
      ∀ q x y smp, smp ∈ S.samples q x y →
        abstractIn smp.input = x ∧
        abstractOut smp.output = y ∧
        ∃ s', M.Step (φ q, smp.regBefore) (smp.input, smp.output) (s', smp.regAfter) ∧
          ∀ q', S.control.delta q x y = some q' → s' = φ q' :=
  Iff.rfl

/-- Transition soundness lifts to multi-step paths `Δ*`. -/
theorem TransitionSound.deltaStar {M : EFSM Q' Reg I PI O PO} {φ : Q → Q'}
    {S : SampledFSM Q Reg I PI O PO} (h : S.TransitionSound M φ)
    {q q' : Q} {σ : List (I × O)} (hds : S.control.deltaStar q σ = some q') :
    M.controlNFSM.deltaStar (φ q) σ = some (φ q') := by
  induction σ generalizing q with
  | nil =>
    simp only [ControlNFSM.deltaStar_nil, Option.some.injEq] at hds
    subst hds
    rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rw [ControlNFSM.deltaStar_cons] at hds ⊢
    cases hd : S.control.delta q x y with
    | none => simp [hd] at hds
    | some q₁ =>
      simp only [hd, Option.bind_some] at hds
      rw [h q x y q₁ hd, Option.bind_some]
      exact ih hds

end SampledFSM

/-- An EFSM `M` on state space `Q` is consistent with a sampled FSM `S` if `M` reproduces every
recorded concrete sample in `Λ` and agrees with `Δ` on defined transitions. -/
def EFSM.ConsistentWithSamples {Q : Type u₁} {Reg : Type u₂}
    {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    (M : EFSM Q Reg I PI O PO) (S : SampledFSM Q Reg I PI O PO) : Prop :=
  ∀ q x y smp, smp ∈ S.samples q x y →
    ∃ q', M.Step (q, smp.regBefore) (smp.input, smp.output) (q', smp.regAfter) ∧
      ∀ q'', S.control.delta q x y = some q'' → q' = q''

/-- Characterization of `EFSM.ConsistentWithSamples`. -/
theorem EFSM.consistentWithSamples_iff {Q : Type u₁} {Reg : Type u₂}
    {I : Type u₃} {PI : I → Type u₄} {O : Type u₅} {PO : O → Type u₆}
    {M : EFSM Q Reg I PI O PO} {S : SampledFSM Q Reg I PI O PO} :
    M.ConsistentWithSamples S ↔
      ∀ q x y smp, smp ∈ S.samples q x y →
        ∃ q', M.Step (q, smp.regBefore) (smp.input, smp.output) (q', smp.regAfter) ∧
          ∀ q'', S.control.delta q x y = some q'' → q' = q'' :=
  Iff.rfl

/-! ## Indexed Register Configurations and Subsets `R_w ⊆ R_g ⊆ R` (`main.tex:313, 356`) -/

/-- A register configuration as a Cartesian product of register domains `∏ i : Idx, Dom i`
(`main.tex:313`). -/
abbrev RegConfig (Idx : Type u₁) (Dom : Idx → Type u₂) : Type (max u₁ u₂) :=
  (i : Idx) → Dom i

namespace RegConfig

variable {Idx : Type u₁} {Dom : Idx → Type u₂}

/-- Projection of a register configuration onto a subset `S ⊆ Idx` (modeling `ρ_w` and `ρ_g`
from `main.tex:356, 1034`). -/
def restrict (S : Set Idx) (r : RegConfig Idx Dom) : (i : S) → Dom i.1 :=
  fun i ↦ r i.1

@[simp]
theorem restrict_apply (S : Set Idx) (r : RegConfig Idx Dom) (i : S) :
    r.restrict S i = r i.1 := by
  rfl

/-- Two register configurations have the same restriction to `S` iff they agree on every `i ∈ S`. -/
theorem restrict_eq_iff {S : Set Idx} {r₁ r₂ : RegConfig Idx Dom} :
    r₁.restrict S = r₂.restrict S ↔ ∀ i ∈ S, r₁ i = r₂ i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext ⟨i, hi⟩
    exact h i hi

/-- Agreement on a larger subset `S₂` implies agreement on any subset `S₁ ⊆ S₂`. -/
theorem restrict_mono {S₁ S₂ : Set Idx} (hsub : S₁ ⊆ S₂) {r₁ r₂ : RegConfig Idx Dom}
    (h : r₁.restrict S₂ = r₂.restrict S₂) : r₁.restrict S₁ = r₂.restrict S₁ := by
  rw [restrict_eq_iff] at h ⊢
  intro i hi
  exact h i (hsub hi)

end RegConfig

namespace EFSM

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

/-- All transition guards of `M` depend only on registers in `S` (modeling `R_g` in
`main.tex:356`). -/
def GuardsRespect (S : Set Idx) (M : EFSM Q (RegConfig Idx Dom) I PI O PO) : Prop :=
  ∀ t ∈ M.transitions, ∀ v r₁ r₂,
    r₁.restrict S = r₂.restrict S → t.guard v r₁ = t.guard v r₂

/-- Characterization of `EFSM.GuardsRespect`. -/
theorem guardsRespect_iff {S : Set Idx} {M : EFSM Q (RegConfig Idx Dom) I PI O PO} :
    M.GuardsRespect S ↔
      ∀ t ∈ M.transitions, ∀ v r₁ r₂,
        r₁.restrict S = r₂.restrict S → t.guard v r₁ = t.guard v r₂ :=
  Iff.rfl

/-- Whenever two register configurations agree on `S` and enable a transition `t`, the updated
register configurations still agree on `S`. -/
def UpdatesClosed (S : Set Idx) (M : EFSM Q (RegConfig Idx Dom) I PI O PO) : Prop :=
  ∀ t ∈ M.transitions, ∀ v r₁ r₂,
    r₁.restrict S = r₂.restrict S →
    t.guard v r₁ = true → t.guard v r₂ = true →
    (t.updFun v r₁).restrict S = (t.updFun v r₂).restrict S

/-- Characterization of `EFSM.UpdatesClosed`. -/
theorem updatesClosed_iff {S : Set Idx} {M : EFSM Q (RegConfig Idx Dom) I PI O PO} :
    M.UpdatesClosed S ↔
      ∀ t ∈ M.transitions, ∀ v r₁ r₂,
        r₁.restrict S = r₂.restrict S →
        t.guard v r₁ = true → t.guard v r₂ = true →
        (t.updFun v r₁).restrict S = (t.updFun v r₂).restrict S :=
  Iff.rfl

/-- Guard dependence on `S₁` implies guard dependence on any superset `S₂ ⊇ S₁`. -/
theorem GuardsRespect.mono {S₁ S₂ : Set Idx} (hsub : S₁ ⊆ S₂)
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO} (h : M.GuardsRespect S₁) :
    M.GuardsRespect S₂ :=
  fun t ht v r₁ r₂ hreq ↦ h t ht v r₁ r₂ (RegConfig.restrict_mono hsub hreq)

end EFSM

end Papers.arxiv_2406_07040

end
