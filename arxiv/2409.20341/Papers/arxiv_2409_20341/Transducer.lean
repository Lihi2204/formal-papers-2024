module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Mathlib.Computability.EpsilonNFA

import Mathlib.Data.List.ReduceOption
import Mathlib.Tactic.Tauto

/-!
# Finite-State Transducers and Automata Primitives

Formalizes Section 2 ("Basics of automata theory") and Section 4.2 of
*Conway's cosmological theorem and automata theory* (`arXiv:2409.20341`) by Pierre Lairez and
Aleksandr Storozhenko.

## Main definitions

- `FST`: nondeterministic finite-state transducer with ε-input and ε-output transitions,
  equipped with a `Cslib.Automata.Transducer` instance.
- `FST.comp`, `FST.pow`, `FST.transpose`, `FST.toFilter`: transducer composition (Section 2.3 and
  Section 4.2), iterated composition, transposition, and recognizer-to-filter conversion.
- `sinkTransducer`, `srcTransducer`, `multiTransducer`, `markTransducer`, `scissorsTransducer`,
  `counterTransducer`: the sink, source, multimark, single-mark, scissors, and bounded counter
  transducers of Sections 2.2 and 2.4 (Figures 1–5).
- `PartialDFA`: partial deterministic recognizer, bridged to Mathlib's `DFA` and `Cslib`'s
  `DA.FinAcc`.

## Main results

- `FST.translates_comp_iff`: composition realizes relational composition of transduction relations.
- `FST.isPartialFunc_comp`: composition preserves partial-function transducers.
- `FST.inputLang_sink_comp`, `FST.outputLang_comp_src`: `Sink ∘ T` recognizes `L_in(T)` and
  `T ∘ Src` generates `L_out(T)`.
- `FST.toEpsilonNFA_accepts`: every recognizer corresponds to an `εNFA` with the same language.
- Exact transduction characterizations for `multiTransducer`, `markTransducer`,
  `scissorsTransducer`, and `counterTransducer`.
-/

public section

namespace Papers.arxiv_2409_20341

universe u u₁ u₂ v v₁ v₂ v₃

/-- Alphabet `A` augmented with a distinguished splitting marker `mark` (denoted `◇` in the
paper). -/
inductive WithMark (A : Type v) : Type v
  | sym (a : A)
  | mark
  deriving DecidableEq, Repr

namespace WithMark

variable {A : Type v}

/-- Embed a word over `A` into a word over `WithMark A`. -/
@[expose] def embed (w : List A) : List (WithMark A) :=
  w.map WithMark.sym

/-- Delete all `mark` symbols from a word over `WithMark A`. -/
@[expose] def strip : List (WithMark A) → List A
  | [] => []
  | .sym a :: rest => a :: strip rest
  | .mark :: rest => strip rest

@[simp]
theorem embed_nil : embed ([] : List A) = [] := rfl

@[simp]
theorem embed_cons (a : A) (w : List A) : embed (a :: w) = .sym a :: embed w := rfl

@[simp]
theorem embed_append (u v : List A) : embed (u ++ v) = embed u ++ embed v :=
  List.map_append

@[simp]
theorem strip_nil : strip ([] : List (WithMark A)) = [] := rfl

@[simp]
theorem strip_sym (a : A) (w : List (WithMark A)) : strip (.sym a :: w) = a :: strip w := rfl

@[simp]
theorem strip_mark (w : List (WithMark A)) : strip (.mark :: w) = strip w := rfl

@[simp]
theorem strip_append (u v : List (WithMark A)) : strip (u ++ v) = strip u ++ strip v := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [strip, ih]

@[simp]
theorem strip_embed (w : List A) : strip (embed w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem embed_injective : Function.Injective (embed (A := A)) := fun _ _ h ↦ by
  have := congrArg strip h
  simpa using this

@[simp]
theorem embed_eq_nil_iff {w : List A} : embed w = [] ↔ w = [] :=
  List.map_eq_nil_iff

end WithMark

/-- A finite-state transducer `T = (Q, A, B, E, Q_initial, Q_final)` (Section 2.1).
Transitions have the form `(q₁, a, b, q₂)` with `a : Option A` and `b : Option B`, where `none`
denotes the empty word `ε`. -/
@[ext]
structure FST (Q : Type u) (A : Type v₁) (B : Type v₂) where
  /-- Transition relation `E ⊆ Q × A? × B? × Q`. -/
  step : Q → Option A → Option B → Q → Prop
  /-- Initial states `Q_initial ⊆ Q`. -/
  initial : Set Q
  /-- Final (accepting) states `Q_final ⊆ Q`. -/
  final : Set Q

namespace FST

section Semantics

variable {Q : Type u} {A : Type v₁} {B : Type v₂} (T : FST Q A B)

/-- A valid run (path) in `T` from `q₁` to `q₂` reading input `u` and emitting output `v`. -/
inductive Path : Q → List A → List B → Q → Prop
  | nil (q : Q) : Path q [] [] q
  | cons {q₁ q₂ q₃ : Q} {a : Option A} {b : Option B} {u : List A} {v : List B} :
      T.step q₁ a b q₂ → Path q₂ u v q₃ →
      Path q₁ (a.toList ++ u) (b.toList ++ v) q₃

variable {T}

theorem Path.single {q₁ q₂ : Q} {a : Option A} {b : Option B} (h : T.step q₁ a b q₂) :
    T.Path q₁ a.toList b.toList q₂ := by
  simpa using Path.cons h (Path.nil q₂)

theorem Path.trans {q₁ q₂ q₃ : Q} {u₁ u₂ : List A} {v₁ v₂ : List B}
    (h₁ : T.Path q₁ u₁ v₁ q₂) (h₂ : T.Path q₂ u₂ v₂ q₃) :
    T.Path q₁ (u₁ ++ u₂) (v₁ ++ v₂) q₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih =>
    simpa [List.append_assoc] using Path.cons hs (ih h₂)

/-- An edge-list path in `T` witnessing the explicit transition labels along a path. -/
inductive EdgePath (T : FST Q A B) : Q → List (Option A × Option B) → Q → Prop
  | nil (q : Q) : EdgePath T q [] q
  | cons {q₁ q₂ q₃ : Q} {a : Option A} {b : Option B} {es : List (Option A × Option B)} :
      T.step q₁ a b q₂ → EdgePath T q₂ es q₃ → EdgePath T q₁ ((a, b) :: es) q₃

/-- Equivalence between `FST.Path` and explicit edge lists whose non-`ε` input/output labels
concatenate to `u` and `v`. -/
theorem path_iff_exists_edgePath {q₁ q₂ : Q} {u : List A} {v : List B} :
    T.Path q₁ u v q₂ ↔
      ∃ es : List (Option A × Option B),
        T.EdgePath q₁ es q₂ ∧ (es.map Prod.fst).reduceOption = u ∧
          (es.map Prod.snd).reduceOption = v := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨[], EdgePath.nil q, rfl, rfl⟩
    | @cons q₁ q₂ q₃ a b u v hs _ ih =>
      obtain ⟨es, hes, hu, hv⟩ := ih
      refine ⟨(a, b) :: es, EdgePath.cons hs hes, ?_, ?_⟩
      · cases a <;> simp [hu]
      · cases b <;> simp [hv]
  · rintro ⟨es, hes, rfl, rfl⟩
    induction hes with
    | nil q => exact Path.nil q
    | @cons q₁ q₂ q₃ a b es hs _ ih =>
      have hp := Path.cons hs ih
      cases a <;> cases b <;> simpa using hp

variable (T)

/-- The transduction relation `u →_T v` (Section 2.1): there exists a path from an initial state
to a final state with input word `u` and output word `v`. -/
def Translates (u : List A) (v : List B) : Prop :=
  ∃ q₁ ∈ T.initial, ∃ q₂ ∈ T.final, T.Path q₁ u v q₂

/-- The input language `L_in(T)` of a transducer `T`. -/
def inputLang : Language A :=
  { u | ∃ v : List B, T.Translates u v }

/-- The output language `L_out(T)` of a transducer `T`. -/
def outputLang : Language B :=
  { v | ∃ u : List A, T.Translates u v }

/-- Equivalence of transducers `S ≡ T` (same transduction relation). -/
def Equiv {Q₁ : Type u₁} {Q₂ : Type u₂} (S : FST Q₁ A B) (T : FST Q₂ A B) : Prop :=
  ∀ u v, S.Translates u v ↔ T.Translates u v

/-- A transducer induces a partial function if each input word has at most one output word. -/
def IsPartialFunc : Prop :=
  ∀ u v₁ v₂, T.Translates u v₁ → T.Translates u v₂ → v₁ = v₂

theorem translates_iff {u : List A} {v : List B} :
    T.Translates u v ↔ ∃ q₁ ∈ T.initial, ∃ q₂ ∈ T.final, T.Path q₁ u v q₂ := Iff.rfl

theorem isPartialFunc_iff :
    T.IsPartialFunc ↔ ∀ u v₁ v₂, T.Translates u v₁ → T.Translates u v₂ → v₁ = v₂ := Iff.rfl

theorem mem_inputLang_iff {u : List A} :
    u ∈ T.inputLang ↔ ∃ v : List B, T.Translates u v := Iff.rfl

theorem mem_outputLang_iff {v : List B} :
    v ∈ T.outputLang ↔ ∃ u : List A, T.Translates u v := Iff.rfl

theorem equiv_iff {Q₁ : Type u₁} {Q₂ : Type u₂} {S : FST Q₁ A B} {T : FST Q₂ A B} :
    Equiv S T ↔ ∀ u v, S.Translates u v ↔ T.Translates u v := Iff.rfl

theorem Equiv.refl : Equiv T T := fun _ _ ↦ Iff.rfl

theorem Equiv.symm {Q₁ : Type u₁} {Q₂ : Type u₂} {S : FST Q₁ A B} {T : FST Q₂ A B}
    (h : Equiv S T) : Equiv T S :=
  fun u v ↦ (h u v).symm

theorem Equiv.trans {Q₁ : Type u₁} {Q₂ : Type u₂} {Q₃ : Type*}
    {R : FST Q₁ A B} {S : FST Q₂ A B} {T : FST Q₃ A B}
    (h₁ : Equiv R S) (h₂ : Equiv S T) : Equiv R T :=
  fun u v ↦ (h₁ u v).trans (h₂ u v)

theorem Equiv.inputLang_eq {Q₁ : Type u₁} {Q₂ : Type u₂} {S : FST Q₁ A B} {T : FST Q₂ A B}
    (h : Equiv S T) : S.inputLang = T.inputLang := by
  ext u
  simp only [mem_inputLang_iff, h u]

theorem Equiv.outputLang_eq {Q₁ : Type u₁} {Q₂ : Type u₂} {S : FST Q₁ A B} {T : FST Q₂ A B}
    (h : Equiv S T) : S.outputLang = T.outputLang := by
  ext v
  simp only [mem_outputLang_iff, h _ v]

end Semantics

/-- Every `FST Q A B` (with matching alphabet universes) instantiates Cslib's `Transducer`
typeclass. -/
instance instCslibTransducer {Q : Type u} {A B : Type v} :
    Cslib.Automata.Transducer (FST Q A B) A B where
  Translates := FST.Translates

/-- Every recognizer `FST Q A PEmpty` instantiates Cslib's `Acceptor` typeclass via its input
language. -/
instance instCslibAcceptor {Q : Type u} {A : Type v} :
    Cslib.Automata.Acceptor (FST Q A PEmpty) A where
  Accepts T u := u ∈ T.inputLang

section Composition

variable {Q₁ : Type u₁} {Q₂ : Type u₂} {A : Type v₁} {B : Type v₂} {C : Type v₃}

/-- Composition `V ∘ U` of transducers `U : A → B` and `V : B → C` (Section 2.3 and Section 4.2).
The state set is `Q₁ × Q₂`, with the three exact transition rules of Section 4.2. -/
def comp (V : FST Q₂ B C) (U : FST Q₁ A B) : FST (Q₁ × Q₂) A C where
  step p a c p' :=
    (U.step p.1 a none p'.1 ∧ c = none ∧ p'.2 = p.2) ∨
    (V.step p.2 none c p'.2 ∧ a = none ∧ p'.1 = p.1) ∨
    (∃ b : B, U.step p.1 a (some b) p'.1 ∧ V.step p.2 (some b) c p'.2)
  initial := U.initial ×ˢ V.initial
  final := U.final ×ˢ V.final

/-- Length-indexed paths for well-founded induction in the composition theorem. -/
private inductive PathN {Q : Type*} {X Y : Type*} (T : FST Q X Y) :
    ℕ → Q → List X → List Y → Q → Prop
  | nil (q : Q) : PathN T 0 q [] [] q
  | cons {n : ℕ} {q₁ q₂ q₃ : Q} {a : Option X} {b : Option Y} {u : List X} {v : List Y} :
      T.step q₁ a b q₂ → PathN T n q₂ u v q₃ →
      PathN T (n + 1) q₁ (a.toList ++ u) (b.toList ++ v) q₃

private theorem path_iff_exists_pathN {Q : Type*} {X Y : Type*} {T : FST Q X Y}
    {q₁ q₂ : Q} {u : List X} {v : List Y} :
    T.Path q₁ u v q₂ ↔ ∃ n, PathN T n q₁ u v q₂ := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨0, PathN.nil q⟩
    | cons hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, PathN.cons hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | nil q => exact Path.nil q
    | cons hs _ ih => exact Path.cons hs ih

private theorem path_comp_of_pathN {V : FST Q₂ B C} {U : FST Q₁ A B} :
    ∀ k {n m : ℕ} {q₁ q₁' : Q₁} {q₂ q₂' : Q₂} {u : List A} {v₁ v₂ : List B} {w : List C},
      n + m = k → v₁ = v₂ → PathN U n q₁ u v₁ q₁' → PathN V m q₂ v₂ w q₂' →
      (V.comp U).Path (q₁, q₂) u w (q₁', q₂')
  | k, n, m, q₁, q₁', q₂, q₂', u, v₁, v₂, w, hsum, hv_eq, hu, hv => by
    cases hu with
    | nil _ =>
      cases hv with
      | nil _ => exact Path.nil (q₁, q₂)
      | @cons m' _ q₂m _ b c v' w' hstep hv' =>
        cases b with
        | none =>
          have hstep' : (V.comp U).step (q₁, q₂) none c (q₁, q₂m) :=
            Or.inr (Or.inl ⟨hstep, rfl, rfl⟩)
          have htail := path_comp_of_pathN (U := U) m' (by omega) (by simpa using hv_eq)
            (PathN.nil (T := U) q₁) hv'
          simpa using Path.cons hstep' htail
        | some b' =>
          simp at hv_eq
    | @cons n' _ q₁m _ a b u' v' hstepU hu' =>
      cases b with
      | none =>
        have hstep' : (V.comp U).step (q₁, q₂) a none (q₁m, q₂) :=
          Or.inl ⟨hstepU, rfl, rfl⟩
        have htail := path_comp_of_pathN (n' + m) (by omega) (by simpa using hv_eq) hu' hv
        simpa using Path.cons hstep' htail
      | some bU =>
        cases hv with
        | nil _ => simp at hv_eq
        | @cons m' _ q₂m _ bV c v'' w' hstepV hv' =>
          cases bV with
          | none =>
            have hstep' : (V.comp U).step (q₁, q₂) none c (q₁, q₂m) :=
              Or.inr (Or.inl ⟨hstepV, rfl, rfl⟩)
            have htail := path_comp_of_pathN (n' + 1 + m') (by omega) (by simpa using hv_eq)
              (PathN.cons hstepU hu') hv'
            simpa using Path.cons hstep' htail
          | some bV' =>
            simp only [Option.toList_some, List.cons_append, List.nil_append,
              List.cons.injEq] at hv_eq
            obtain ⟨rfl, rfl⟩ := hv_eq
            have hstep' : (V.comp U).step (q₁, q₂) a c (q₁m, q₂m) :=
              Or.inr (Or.inr ⟨bU, hstepU, hstepV⟩)
            have htail := path_comp_of_pathN (n' + m') (by omega) rfl hu' hv'
            exact Path.cons hstep' htail

theorem path_comp_iff {V : FST Q₂ B C} {U : FST Q₁ A B}
    {p p' : Q₁ × Q₂} {u : List A} {w : List C} :
    (V.comp U).Path p u w p' ↔
      ∃ v : List B, U.Path p.1 u v p'.1 ∧ V.Path p.2 v w p'.2 := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨[], Path.nil q.1, Path.nil q.2⟩
    | @cons p₁ p₂ p₃ a c u w hs _ ih =>
      obtain ⟨v, hu, hv⟩ := ih
      rcases hs with ⟨hU, rfl, hp2⟩ | ⟨hV, rfl, hp1⟩ | ⟨b, hU, hV⟩
      · refine ⟨v, ?_, ?_⟩
        · simpa using Path.cons hU hu
        · simpa [hp2] using hv
      · refine ⟨v, ?_, ?_⟩
        · simpa [hp1] using hu
        · simpa using Path.cons hV hv
      · refine ⟨b :: v, ?_, ?_⟩
        · simpa using Path.cons hU hu
        · simpa using Path.cons hV hv
  · rintro ⟨v, hu, hv⟩
    obtain ⟨n, hn⟩ := path_iff_exists_pathN.mp hu
    obtain ⟨m, hm⟩ := path_iff_exists_pathN.mp hv
    exact path_comp_of_pathN (n + m) rfl rfl hn hm

/-- Composition theorem (Section 2.3): `x →_{V ∘ U} y` iff there exists `z ∈ B*` with
`x →_U z` and `z →_V y`. -/
theorem translates_comp_iff (V : FST Q₂ B C) (U : FST Q₁ A B) (x : List A) (y : List C) :
    (V.comp U).Translates x y ↔ ∃ z : List B, U.Translates x z ∧ V.Translates z y := by
  constructor
  · rintro ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, ⟨q₁', q₂'⟩, ⟨hq₁', hq₂'⟩, hp⟩
    obtain ⟨z, hU, hV⟩ := path_comp_iff.mp hp
    exact ⟨z, ⟨q₁, hq₁, q₁', hq₁', hU⟩, ⟨q₂, hq₂, q₂', hq₂', hV⟩⟩
  · rintro ⟨z, ⟨q₁, hq₁, q₁', hq₁', hU⟩, ⟨q₂, hq₂, q₂', hq₂', hV⟩⟩
    exact ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, (q₁', q₂'), ⟨hq₁', hq₂'⟩, path_comp_iff.mpr ⟨z, hU, hV⟩⟩

theorem comp_congr {Q₁' Q₂' : Type*} {V : FST Q₂ B C} {V' : FST Q₂' B C}
    {U : FST Q₁ A B} {U' : FST Q₁' A B} (hV : Equiv V V') (hU : Equiv U U') :
    Equiv (V.comp U) (V'.comp U') := by
  intro x y
  rw [translates_comp_iff, translates_comp_iff]
  exact exists_congr fun z ↦ and_congr (hU x z) (hV z y)

/-- If `U` and `V` induce partial functions, then so does `V ∘ U` (Section 2.3). -/
theorem isPartialFunc_comp {V : FST Q₂ B C} {U : FST Q₁ A B}
    (hV : V.IsPartialFunc) (hU : U.IsPartialFunc) : (V.comp U).IsPartialFunc := by
  intro x y₁ y₂ h₁ h₂
  obtain ⟨z₁, hU₁, hV₁⟩ := (translates_comp_iff V U x y₁).mp h₁
  obtain ⟨z₂, hU₂, hV₂⟩ := (translates_comp_iff V U x y₂).mp h₂
  have hz : z₁ = z₂ := hU x z₁ z₂ hU₁ hU₂
  subst hz
  exact hV z₁ y₁ y₂ hV₁ hV₂

end Composition

section Powers

variable {Q : Type u} {A : Type v}

/-- The identity filter transducer on alphabet `A`, realizing `u → v ↔ u = v`. -/
def idTransducer (A : Type v) : FST PUnit.{u + 1} A A where
  step _ a b _ := ∃ x : A, a = some x ∧ b = some x
  initial := Set.univ
  final := Set.univ

theorem path_idTransducer_iff {q₁ q₂ : PUnit.{u + 1}} {u v : List A} :
    (idTransducer.{u} A).Path q₁ u v q₂ ↔ u = v := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | cons hs _ ih =>
      rcases hs with ⟨x, rfl, rfl⟩
      simp [ih]
  · rintro rfl
    induction u with
    | nil => exact Path.nil q₁
    | cons a u ih =>
      have hs : (idTransducer.{u} A).step q₁ (some a) (some a) PUnit.unit := ⟨a, rfl, rfl⟩
      simpa using Path.cons hs ih

theorem translates_idTransducer_iff (u v : List A) :
    (idTransducer.{u} A).Translates u v ↔ u = v := by
  constructor
  · rintro ⟨q₁, _, q₂, _, hp⟩
    exact path_idTransducer_iff.mp hp
  · intro h
    exact ⟨PUnit.unit, trivial, PUnit.unit, trivial, path_idTransducer_iff.mpr h⟩

/-- State type of the `n`-fold transducer composition `U^n`. -/
@[expose] def PowState (Q : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => PowState Q n × Q

/-- The `n`-fold composition `U^n` of a transducer `U` (Section 2.3). -/
def pow (U : FST Q A A) : (n : ℕ) → FST (PowState Q n) A A
  | 0 => idTransducer.{u} A
  | n + 1 => U.comp (U.pow n)

theorem translates_pow_zero (U : FST Q A A) (u v : List A) :
    (U.pow 0).Translates u v ↔ u = v :=
  translates_idTransducer_iff u v

theorem translates_pow_succ (U : FST Q A A) (n : ℕ) (u v : List A) :
    (U.pow (n + 1)).Translates u v ↔ ∃ z : List A, (U.pow n).Translates u z ∧ U.Translates z v :=
  translates_comp_iff U (U.pow n) u v

theorem translates_pow_one (U : FST Q A A) (u v : List A) :
    (U.pow 1).Translates u v ↔ U.Translates u v := by
  simp only [translates_pow_succ, translates_pow_zero, exists_eq_left']

theorem translates_pow_succ_left (U : FST Q A A) (n : ℕ) (u v : List A) :
    (U.pow (n + 1)).Translates u v ↔ ∃ z : List A, U.Translates u z ∧ (U.pow n).Translates z v := by
  induction n generalizing v with
  | zero =>
    simp only [translates_pow_succ, translates_pow_zero, exists_eq_left', exists_eq_right]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨w, hw, hUv⟩ := (translates_pow_succ U (n + 1) u v).mp h
      obtain ⟨z, hUz, hzw⟩ := (ih w).mp hw
      exact ⟨z, hUz, (translates_pow_succ U n z v).mpr ⟨w, hzw, hUv⟩⟩
    · rintro ⟨z, hUz, hzv⟩
      obtain ⟨w, hzw, hUv⟩ := (translates_pow_succ U n z v).mp hzv
      exact (translates_pow_succ U (n + 1) u v).mpr ⟨w, (ih w).mpr ⟨z, hUz, hzw⟩, hUv⟩

theorem inputLang_pow_antitone (U : FST Q A A) (n : ℕ) :
    (U.pow (n + 1)).inputLang ≤ (U.pow n).inputLang := by
  intro u hu
  obtain ⟨v, hv⟩ := hu
  obtain ⟨z, hzn, _⟩ := (translates_pow_succ U n u v).mp hv
  exact ⟨z, hzn⟩

theorem isPartialFunc_pow {U : FST Q A A} (hU : U.IsPartialFunc) (n : ℕ) :
    (U.pow n).IsPartialFunc := by
  induction n with
  | zero =>
    intro u v₁ v₂ h₁ h₂
    rw [translates_pow_zero] at h₁ h₂
    exact h₁.symm.trans h₂
  | succ n ih =>
    exact isPartialFunc_comp hU ih

end Powers

section GeneratorsRecognizersFilters

variable {Q : Type u} {A : Type v₁} {B : Type v₂}

/-- Transpose a transducer by swapping input and output symbols on every transition (Section 4.1).
Converts generators into recognizers and vice versa. -/
def transpose (T : FST Q A B) : FST Q B A where
  step q b a q' := T.step q a b q'
  initial := T.initial
  final := T.final

theorem path_transpose_iff (T : FST Q A B) {q₁ q₂ : Q} {u : List A} {v : List B} :
    T.transpose.Path q₁ v u q₂ ↔ T.Path q₁ u v q₂ := by
  constructor <;> intro h <;> induction h with
  | nil q => exact Path.nil q
  | cons hs _ ih => exact Path.cons hs ih

theorem translates_transpose_iff (T : FST Q A B) (u : List A) (v : List B) :
    T.transpose.Translates v u ↔ T.Translates u v := by
  simp only [Translates, path_transpose_iff]
  rfl

theorem inputLang_transpose (T : FST Q A B) : T.transpose.inputLang = T.outputLang := by
  ext v
  simp only [mem_inputLang_iff, mem_outputLang_iff, translates_transpose_iff]

theorem outputLang_transpose (T : FST Q A B) : T.transpose.outputLang = T.inputLang := by
  ext u
  simp only [mem_outputLang_iff, mem_inputLang_iff, translates_transpose_iff]

/-- The "sink" transducer `Sink` (Figure 5, Section 2.4): a 1-state recognizer accepting `A*`. -/
def sinkTransducer (A : Type v₁) : FST PUnit.{u + 1} A PEmpty.{v₂ + 1} where
  step _ a b _ := (∃ x : A, a = some x) ∧ b = none
  initial := Set.univ
  final := Set.univ

/-- The "source" transducer `Src` (Figure 5, Section 2.4): a 1-state generator producing `B*`. -/
def srcTransducer (B : Type v₂) : FST PUnit.{u + 1} PEmpty.{v₁ + 1} B where
  step _ a b _ := a = none ∧ ∃ y : B, b = some y
  initial := Set.univ
  final := Set.univ

theorem list_pempty_eq_nil (w : List PEmpty.{v₂ + 1}) : w = [] := by
  cases w with
  | nil => rfl
  | cons x _ => exact PEmpty.elim x

theorem translates_sink_iff (u : List A) (v : List PEmpty.{v₂ + 1}) :
    (sinkTransducer.{u, v₁, v₂} A).Translates u v ↔ v = [] := by
  constructor
  · intro _
    exact list_pempty_eq_nil v
  · rintro rfl
    refine ⟨PUnit.unit, trivial, PUnit.unit, trivial, ?_⟩
    induction u with
    | nil => exact Path.nil PUnit.unit
    | cons a u ih =>
      have hs : (sinkTransducer.{u, v₁, v₂} A).step PUnit.unit (some a) none PUnit.unit :=
        ⟨⟨a, rfl⟩, rfl⟩
      simpa using Path.cons hs ih

theorem translates_src_iff (u : List PEmpty.{v₁ + 1}) (v : List B) :
    (srcTransducer.{u, v₁, v₂} B).Translates u v ↔ u = [] := by
  constructor
  · intro _
    exact list_pempty_eq_nil u
  · rintro rfl
    refine ⟨PUnit.unit, trivial, PUnit.unit, trivial, ?_⟩
    induction v with
    | nil => exact Path.nil PUnit.unit
    | cons b v ih =>
      have hs : (srcTransducer.{u, v₁, v₂} B).step PUnit.unit none (some b) PUnit.unit :=
        ⟨rfl, ⟨b, rfl⟩⟩
      simpa using Path.cons hs ih

/-- `Sink ∘ T` is a recognizer for `L_in(T)` (Section 2.4). -/
theorem inputLang_sink_comp (T : FST Q A B) :
    ((sinkTransducer.{u, v₂, v₂} B).comp T).inputLang = T.inputLang := by
  ext u
  rw [mem_inputLang_iff, mem_inputLang_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, hTz, _⟩ := (translates_comp_iff _ T u w).mp hw
    exact ⟨z, hTz⟩
  · rintro ⟨z, hTz⟩
    exact ⟨[], (translates_comp_iff _ T u []).mpr
      ⟨z, hTz, (translates_sink_iff z []).mpr rfl⟩⟩

/-- `T ∘ Src` is a generator for `L_out(T)` (Section 2.4). -/
theorem outputLang_comp_src (T : FST Q A B) :
    (T.comp (srcTransducer.{u, v₁, v₁} A)).outputLang = T.outputLang := by
  ext v
  rw [mem_outputLang_iff, mem_outputLang_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, _, hTz⟩ := (translates_comp_iff T _ w v).mp hw
    exact ⟨z, hTz⟩
  · rintro ⟨z, hTz⟩
    exact ⟨[], (translates_comp_iff T _ [] v).mpr
      ⟨z, (translates_src_iff [] z).mpr rfl, hTz⟩⟩

/-- Convert a recognizer `T : FST Q A PEmpty` into a filter on `A` by copying each input symbol to
the output (Section 2.4). -/
def toFilter (T : FST Q A PEmpty.{v₂ + 1}) : FST Q A A where
  step q a b q' := a = b ∧ T.step q a none q'
  initial := T.initial
  final := T.final

private theorem path_toFilter_iff (T : FST Q A PEmpty.{v₂ + 1}) {q₁ q₂ : Q} {u v : List A} :
    T.toFilter.Path q₁ u v q₂ ↔ u = v ∧ T.Path q₁ u [] q₂ := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨rfl, Path.nil q⟩
    | @cons q₁ q₂ q₃ a b u v hs _ ih =>
      rcases hs with ⟨rfl, hT⟩
      rcases ih with ⟨rfl, hP⟩
      exact ⟨rfl, by simpa using Path.cons hT hP⟩
  · rintro ⟨rfl, hP⟩
    generalize hw : ([] : List PEmpty.{v₂ + 1}) = w at hP
    induction hP with
    | nil q => exact Path.nil q
    | @cons q₁ q₂ q₃ a b u w' hs _ ih =>
      cases b with
      | none =>
        have hw' : [] = w' := by simpa using hw
        exact Path.cons ⟨rfl, hs⟩ (ih hw')
      | some x => exact PEmpty.elim x

/-- A filter obtained from a recognizer accepts `u` with output `u` iff `u ∈ L_in(T)` (Section 2.4).
-/
theorem translates_toFilter_iff (T : FST Q A PEmpty.{v₂ + 1}) (u v : List A) :
    T.toFilter.Translates u v ↔ u = v ∧ u ∈ T.inputLang := by
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    obtain ⟨rfl, hP⟩ := (path_toFilter_iff T).mp hp
    exact ⟨rfl, [], q₁, hq₁, q₂, hq₂, hP⟩
  · rintro ⟨rfl, w, q₁, hq₁, q₂, hq₂, hP⟩
    have hw : w = [] := list_pempty_eq_nil w
    subst hw
    exact ⟨q₁, hq₁, q₂, hq₂, (path_toFilter_iff T).mpr ⟨rfl, hP⟩⟩

/-- Convert a recognizer `FST Q A PEmpty` into Mathlib's `εNFA A Q` (Section 2.4). -/
def toEpsilonNFA (T : FST Q A PEmpty.{v₂ + 1}) : εNFA A Q where
  step q a := { q' | T.step q a none q' }
  start := T.initial
  accept := T.final

private theorem path_iff_epsNFA_isPath (T : FST Q A PEmpty.{v₂ + 1}) {q₁ q₂ : Q} {u : List A} :
    T.Path q₁ u [] q₂ ↔ ∃ u' : List (Option A), u'.reduceOption = u ∧
      T.toEpsilonNFA.IsPath q₁ q₂ u' := by
  constructor
  · intro h
    generalize hw : ([] : List PEmpty.{v₂ + 1}) = w at h
    induction h with
    | nil q => exact ⟨[], rfl, εNFA.IsPath.nil q⟩
    | @cons q₁ q₂ q₃ a b u w' hs _ ih =>
      cases b with
      | none =>
        obtain ⟨u', hu', hp⟩ := ih (by simpa using hw)
        refine ⟨a :: u', ?_, εNFA.IsPath.cons q₂ q₁ q₃ a u' hs hp⟩
        cases a <;> simp [hu']
      | some x => exact PEmpty.elim x
  · rintro ⟨u', rfl, hp⟩
    induction hp with
    | nil q => exact Path.nil q
    | cons q₂ q₁ q₃ a u' hs _ ih =>
      have hp' := Path.cons hs ih
      cases a <;> simpa using hp'

/-- Every recognizer `T` accepts the exact same language as its corresponding `εNFA` (Section 2.4).
-/
theorem toEpsilonNFA_accepts (T : FST Q A PEmpty.{v₂ + 1}) :
    T.toEpsilonNFA.accepts = T.inputLang := by
  ext u
  rw [εNFA.mem_accepts_iff_exists_path, mem_inputLang_iff]
  constructor
  · rintro ⟨q₁, q₂, u', hq₁, hq₂, rfl, hp⟩
    exact ⟨[], q₁, hq₁, q₂, hq₂, (path_iff_epsNFA_isPath T).mpr ⟨u', rfl, hp⟩⟩
  · rintro ⟨w, q₁, hq₁, q₂, hq₂, hp⟩
    have hw : w = [] := list_pempty_eq_nil w
    subst hw
    obtain ⟨u', rfl, hp'⟩ := (path_iff_epsNFA_isPath T).mp hp
    exact ⟨q₁, q₂, u', hq₁, hq₂, rfl, hp'⟩

end GeneratorsRecognizersFilters

section DFABridge

variable {Q : Type u} {A : Type v}

/-- Convert a Mathlib `DFA A Q` into a recognizer `FST Q A PEmpty`. -/
def ofDFA (M : DFA A Q) : FST Q A PEmpty.{v + 1} where
  step q a b q' := (∃ x : A, a = some x ∧ q' = M.step q x) ∧ b = none
  initial := {M.start}
  final := M.accept

private theorem path_ofDFA_iff (M : DFA A Q) {q₁ q₂ : Q} {u : List A} :
    (ofDFA M).Path q₁ u [] q₂ ↔ M.evalFrom q₁ u = q₂ := by
  constructor
  · intro h
    generalize hw : ([] : List PEmpty.{v + 1}) = w at h
    induction h with
    | nil q => rfl
    | @cons q₁ q₂ q₃ a b u w' hs _ ih =>
      rcases hs with ⟨⟨x, rfl, rfl⟩, rfl⟩
      simpa using ih (by simpa using hw)
  · intro h
    induction u generalizing q₁ with
    | nil =>
      cases h
      exact Path.nil q₁
    | cons x u ih =>
      have hs : (ofDFA M).step q₁ (some x) none (M.step q₁ x) := ⟨⟨x, rfl, rfl⟩, rfl⟩
      simpa using Path.cons hs (ih h)

/-- A DFA converted to a recognizer accepts the exact same language `M.accepts`. -/
theorem inputLang_ofDFA (M : DFA A Q) : (ofDFA M).inputLang = M.accepts := by
  ext u
  rw [mem_inputLang_iff, DFA.mem_accepts]
  constructor
  · rintro ⟨w, q₁, hq₁, q₂, hq₂, hp⟩
    have hw : w = [] := list_pempty_eq_nil w
    subst hw
    simp only [ofDFA, Set.mem_singleton_iff] at hq₁
    subst hq₁
    have hev := (path_ofDFA_iff M).mp hp
    rwa [← hev] at hq₂
  · intro hu
    exact ⟨[], M.start, Set.mem_singleton M.start, M.eval u, hu, (path_ofDFA_iff M).mpr rfl⟩

/-- Convert a Mathlib `DFA A Q` to Cslib's `DA.FinAcc Q A` (Section 2.5). -/
def dfaToCslib (M : DFA A Q) : Cslib.Automata.DA.FinAcc Q A where
  tr := M.step
  start := M.start
  accept := M.accept

/-- A partial deterministic finite automaton (Section 2.5): transitions return `Option Q`,
allowing missing transitions (rejection) without explicitly numbering a dead sink state. -/
@[ext]
structure PartialDFA (A : Type v) (Q : Type u) where
  /-- Partial transition function `Q → A → Option Q`. -/
  step : Q → A → Option Q
  /-- Unique initial state. -/
  start : Q
  /-- Acceptance predicate. -/
  accept : Q → Bool

namespace PartialDFA

/-- Evaluate a `PartialDFA` from an optional state (`none` denotes the dead state). -/
@[expose] def evalFrom (M : PartialDFA A Q) (s : Option Q) : List A → Option Q
  | [] => s
  | a :: w =>
    match s with
    | none => none
    | some q => M.evalFrom (M.step q a) w

/-- Evaluate a `PartialDFA` from its initial state. -/
@[expose] def eval (M : PartialDFA A Q) (w : List A) : Option Q :=
  M.evalFrom (some M.start) w

/-- Boolean acceptance decision for a `PartialDFA`. -/
@[expose] def acceptsBool (M : PartialDFA A Q) (w : List A) : Bool :=
  match M.eval w with
  | none => false
  | some q => M.accept q

/-- The language accepted by a `PartialDFA`. -/
def accepts (M : PartialDFA A Q) : Language A :=
  { w | M.acceptsBool w = true }

/-- Totalize a `PartialDFA A Q` into a Mathlib `DFA A (Option Q)` by adding a dead state `none`.
-/
def toDFA (M : PartialDFA A Q) : DFA A (Option Q) where
  step
    | none, _ => none
    | some q, a => M.step q a
  start := some M.start
  accept := { s | match s with | none => false | some q => M.accept q }

@[simp]
theorem evalFrom_nil (M : PartialDFA A Q) (s : Option Q) : M.evalFrom s [] = s := rfl

@[simp]
theorem evalFrom_none (M : PartialDFA A Q) (w : List A) : M.evalFrom none w = none := by
  cases w <;> rfl

@[simp]
theorem evalFrom_cons_some (M : PartialDFA A Q) (q : Q) (a : A) (w : List A) :
    M.evalFrom (some q) (a :: w) = M.evalFrom (M.step q a) w := rfl

theorem evalFrom_append (M : PartialDFA A Q) (s : Option Q) (u v : List A) :
    M.evalFrom s (u ++ v) = M.evalFrom (M.evalFrom s u) v := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
    cases s with
    | none => simp
    | some q => exact ih (M.step q a)

theorem eval_append (M : PartialDFA A Q) (u v : List A) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v :=
  M.evalFrom_append (some M.start) u v

theorem evalFrom_toDFA (M : PartialDFA A Q) (s : Option Q) (w : List A) :
    M.toDFA.evalFrom s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil => simp [DFA.evalFrom_nil]
  | cons a w ih =>
    cases s with
    | none => simpa [DFA.evalFrom_cons, toDFA] using ih none
    | some q => simpa [DFA.evalFrom_cons, toDFA] using ih (M.step q a)

theorem mem_accepts_iff (M : PartialDFA A Q) {w : List A} :
    w ∈ M.accepts ↔ M.acceptsBool w = true := Iff.rfl

theorem mem_accepts_iff_evalFrom (M : PartialDFA A Q) {w : List A} :
    w ∈ M.accepts ↔
      (match M.evalFrom (some M.start) w with
       | none => false
       | some q => M.accept q) = true :=
  Iff.rfl

theorem accepts_toDFA (M : PartialDFA A Q) : M.toDFA.accepts = M.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, evalFrom_toDFA, mem_accepts_iff]
  cases h : M.evalFrom (some M.start) w <;>
    simp [toDFA, acceptsBool, eval, h]

/-- Convert a `PartialDFA` into a recognizer transducer `FST (Option Q) A PEmpty`. -/
def toRecognizer (M : PartialDFA A Q) : FST (Option Q) A PEmpty.{v + 1} :=
  FST.ofDFA M.toDFA

/-- Convert a `PartialDFA` into a filter transducer `FST (Option Q) A A`. -/
def toFilter (M : PartialDFA A Q) : FST (Option Q) A A :=
  M.toRecognizer.toFilter

theorem inputLang_toRecognizer (M : PartialDFA A Q) :
    M.toRecognizer.inputLang = M.accepts := by
  rw [toRecognizer, inputLang_ofDFA, accepts_toDFA]

theorem translates_toFilter_iff (M : PartialDFA A Q) (u v : List A) :
    M.toFilter.Translates u v ↔ u = v ∧ u ∈ M.accepts := by
  rw [toFilter, FST.translates_toFilter_iff, inputLang_toRecognizer]

/-- Every recognizer `T : FST Q A PEmpty` is equivalent to a deterministic recognizer (`DFA`) via
Mathlib's powerset construction `T.toEpsilonNFA.toNFA.toDFA` (Section 2.5 and Section 4.3). -/
theorem exists_equiv_dfa (T : FST Q A PEmpty.{v + 1}) :
    ∃ (M : DFA A (Set Q)), M.accepts = T.inputLang :=
  ⟨T.toEpsilonNFA.toNFA.toDFA, by
    rw [NFA.toDFA_correct, εNFA.toNFA_correct, T.toEpsilonNFA_accepts]⟩

end PartialDFA

end DFABridge

section ExampleTransducers

variable {A : Type v}

/-- The "multimark" transducer `Multi` (Figure 1, Section 2.2): 1 state, nondeterministically
inserts arbitrarily many `mark` (`◇`) symbols into an input word over `A`. -/
def multiTransducer (A : Type v) : FST PUnit A (WithMark A) where
  step _ a b _ :=
    (∃ x : A, a = some x ∧ b = some (.sym x)) ∨ (a = none ∧ b = some .mark)
  initial := Set.univ
  final := Set.univ

private theorem path_multi_eq {q₁ q₂ : PUnit} {u : List A} {v : List (WithMark A)}
    (hp : (multiTransducer A).Path q₁ u v q₂) : u = WithMark.strip v := by
  induction hp with
  | nil _ => rfl
  | cons hs _ ih =>
    rcases hs with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [ih]
    · simp [ih]

/-- Characterization of `Multi` (Section 2.2): `u →_Multi v` iff `u` is obtained from `v` by
deleting all `◇` symbols. -/
theorem translates_multi_iff (u : List A) (v : List (WithMark A)) :
    (multiTransducer A).Translates u v ↔ u = WithMark.strip v := by
  constructor
  · rintro ⟨_, _, _, _, hp⟩
    exact path_multi_eq hp
  · rintro rfl
    refine ⟨PUnit.unit, trivial, PUnit.unit, trivial, ?_⟩
    induction v with
    | nil => exact Path.nil PUnit.unit
    | cons x v ih =>
      cases x with
      | sym a =>
        have hs : (multiTransducer A).step PUnit.unit (some a) (some (.sym a)) PUnit.unit :=
          Or.inl ⟨a, rfl, rfl⟩
        simpa using Path.cons hs ih
      | mark =>
        have hs : (multiTransducer A).step PUnit.unit none (some .mark) PUnit.unit :=
          Or.inr ⟨rfl, rfl⟩
        simpa using Path.cons hs ih

/-- State type of the "single mark" transducer `Mark` (Figure 2, Section 2.2). -/
inductive MarkState : Type
  | first
  | leftOfMark
  | rightOfMark
  | last
  deriving DecidableEq, Repr

/-- The "single mark" transducer `Mark` (Figure 2, Section 2.2): 4 states, maps `ε → ε` and
`uv → u ◇ v` for nonempty `u, v ∈ A*`. -/
def markTransducer (A : Type v) : FST MarkState A (WithMark A) where
  step q₁ a b q₂ :=
    (q₁ = .first ∧ q₂ = .leftOfMark ∧ ∃ x : A, a = some x ∧ b = some (.sym x)) ∨
    (q₁ = .leftOfMark ∧ q₂ = .leftOfMark ∧ ∃ x : A, a = some x ∧ b = some (.sym x)) ∨
    (q₁ = .leftOfMark ∧ q₂ = .rightOfMark ∧ a = none ∧ b = some .mark) ∨
    (q₁ = .rightOfMark ∧ q₂ = .rightOfMark ∧ ∃ x : A, a = some x ∧ b = some (.sym x)) ∨
    (q₁ = .rightOfMark ∧ q₂ = .last ∧ ∃ x : A, a = some x ∧ b = some (.sym x))
  initial := {.first}
  final := {.first, .last}

private theorem not_path_mark_to_first_aux {q₁ q₂ : MarkState} {u : List A} {v : List (WithMark A)}
    (hp : (markTransducer A).Path q₁ u v q₂) (hq₂ : q₂ = MarkState.first) :
    q₁ = MarkState.first ∧ u = [] ∧ v = [] := by
  induction hp with
  | nil s => exact ⟨hq₂, rfl, rfl⟩
  | @cons s₁ s₂ s₃ a b u' v' hs _ ih =>
    obtain ⟨hs₂, _, _⟩ := ih hq₂
    rcases hs with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
      exact absurd (h.symm.trans hs₂) (by decide)

private theorem not_path_mark_to_first {q : MarkState} {u : List A} {v : List (WithMark A)}
    (hp : (markTransducer A).Path q u v MarkState.first) : q = MarkState.first ∧ u = [] ∧ v = [] :=
  not_path_mark_to_first_aux hp rfl

private theorem path_mark_from_right {u : List A} {v : List (WithMark A)} :
    (markTransducer A).Path MarkState.rightOfMark u v MarkState.last ↔
      u ≠ [] ∧ v = WithMark.embed u := by
  constructor
  · intro h
    generalize hq₁ : MarkState.rightOfMark = q₁ at h
    generalize hq₂ : MarkState.last = q₂ at h
    induction h with
    | nil _ => exact absurd (hq₁.trans hq₂.symm) (by decide)
    | @cons s₁ s₂ s₃ a b u' v' hs hp ih =>
      subst hq₁; subst hq₂
      rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, x, rfl, rfl⟩ | ⟨_, rfl, x, rfl, rfl⟩
      · cases h
      · cases h
      · cases h
      · obtain ⟨_, hv'⟩ := ih rfl rfl
        exact ⟨List.cons_ne_nil _ _, by simp [hv']⟩
      · cases hp with
        | nil _ => exact ⟨List.cons_ne_nil _ _, by simp⟩
        | cons hs' _ =>
          rcases hs' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · rintro ⟨hne, rfl⟩
    induction u with
    | nil => exact absurd rfl hne
    | cons a u ih =>
      cases u with
      | nil =>
        have hs : (markTransducer A).step .rightOfMark (some a) (some (.sym a)) .last :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, a, rfl, rfl⟩)))
        simpa using Path.cons hs (Path.nil MarkState.last)
      | cons b u' =>
        have hs : (markTransducer A).step .rightOfMark (some a) (some (.sym a)) .rightOfMark :=
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a, rfl, rfl⟩)))
        simpa using Path.cons hs (ih (List.cons_ne_nil _ _))

private theorem path_mark_from_left {u : List A} {v : List (WithMark A)} :
    (markTransducer A).Path MarkState.leftOfMark u v MarkState.last ↔
      ∃ u₁ u₂ : List A, u₂ ≠ [] ∧ u = u₁ ++ u₂ ∧
        v = WithMark.embed u₁ ++ [.mark] ++ WithMark.embed u₂ := by
  constructor
  · intro h
    generalize hq₁ : MarkState.leftOfMark = q₁ at h
    generalize hq₂ : MarkState.last = q₂ at h
    induction h with
    | nil _ => exact absurd (hq₁.trans hq₂.symm) (by decide)
    | @cons s₁ s₂ s₃ a b u' v' hs hp ih =>
      subst hq₁; subst hq₂
      rcases hs with ⟨h, _⟩ | ⟨_, rfl, x, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · obtain ⟨u₁, u₂, hu₂, rfl, rfl⟩ := ih rfl rfl
        exact ⟨x :: u₁, u₂, hu₂, rfl, by simp⟩
      · obtain ⟨hu', rfl⟩ := path_mark_from_right.mp hp
        exact ⟨[], u', hu', rfl, by simp⟩
      · cases h
      · cases h
  · rintro ⟨u₁, u₂, hu₂, rfl, rfl⟩
    induction u₁ with
    | nil =>
      have hs : (markTransducer A).step .leftOfMark none (some .mark) .rightOfMark :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      simpa using Path.cons hs (path_mark_from_right.mpr ⟨hu₂, rfl⟩)
    | cons a u₁ ih =>
      have hs : (markTransducer A).step .leftOfMark (some a) (some (.sym a)) .leftOfMark :=
        Or.inr (Or.inl ⟨rfl, rfl, a, rfl, rfl⟩)
      simpa using Path.cons hs ih

/-- Characterization of `Mark` (Section 2.2): `ε →_Mark ε`, and `uv →_Mark u ◇ v` for nonempty
`u, v ∈ A*`. -/
theorem translates_mark_iff (u : List A) (v : List (WithMark A)) :
    (markTransducer A).Translates u v ↔
      (u = [] ∧ v = []) ∨
      ∃ u₁ u₂ : List A, u₁ ≠ [] ∧ u₂ ≠ [] ∧ u = u₁ ++ u₂ ∧
        v = WithMark.embed u₁ ++ [.mark] ++ WithMark.embed u₂ := by
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    simp only [markTransducer, Set.mem_singleton_iff] at hq₁
    subst hq₁
    rcases hq₂ with rfl | rfl
    · obtain ⟨_, rfl, rfl⟩ := not_path_mark_to_first hp
      exact Or.inl ⟨rfl, rfl⟩
    · cases hp with
      | cons hs hp' =>
        rcases hs with ⟨_, rfl, x, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · obtain ⟨u₁, u₂, hu₂, rfl, rfl⟩ := path_mark_from_left.mp hp'
          exact Or.inr ⟨x :: u₁, u₂, List.cons_ne_nil _ _, hu₂, rfl, by simp⟩
        · cases h
        · cases h
        · cases h
        · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨u₁, u₂, hu₁, hu₂, rfl, rfl⟩)
    · exact ⟨MarkState.first, Set.mem_singleton _, MarkState.first, Or.inl rfl,
        Path.nil MarkState.first⟩
    · cases u₁ with
      | nil => exact absurd rfl hu₁
      | cons a u₁' =>
        have hs : (markTransducer A).step .first (some a) (some (.sym a)) .leftOfMark :=
          Or.inl ⟨rfl, rfl, a, rfl, rfl⟩
        have htail := path_mark_from_left.mpr ⟨u₁', u₂, hu₂, rfl, rfl⟩
        exact ⟨MarkState.first, Set.mem_singleton _, MarkState.last, Or.inr rfl,
          by simpa using Path.cons hs htail⟩

/-- State type of the "scissors" transducer `Scissors` (Figure 3, Section 2.2). -/
inductive ScissorsState : Type
  | deleteLeft
  | copy
  | deleteRight
  deriving DecidableEq, Repr

/-- The "scissors" transducer `Scissors` (Figure 3, Section 2.2): 3 states, extracts a substring
over `A` delimited by `◇` symbols. -/
def scissorsTransducer (A : Type v) : FST ScissorsState (WithMark A) A where
  step q₁ a b q₂ :=
    (q₁ = .deleteLeft ∧ q₂ = .deleteLeft ∧ (∃ x : WithMark A, a = some x) ∧ b = none) ∨
    (q₁ = .deleteLeft ∧ q₂ = .copy ∧ a = some .mark ∧ b = none) ∨
    (q₁ = .copy ∧ q₂ = .copy ∧ ∃ x : A, a = some (.sym x) ∧ b = some x) ∨
    (q₁ = .copy ∧ q₂ = .deleteRight ∧ a = some .mark ∧ b = none) ∨
    (q₁ = .deleteRight ∧ q₂ = .deleteRight ∧ (∃ x : WithMark A, a = some x) ∧ b = none)
  initial := {.deleteLeft}
  final := {.deleteRight}

private theorem path_scissors_deleteRight_aux {q₁ q₂ : ScissorsState} {x : List (WithMark A)}
    {v : List A} (hp : (scissorsTransducer A).Path q₁ x v q₂)
    (hq₁ : q₁ = ScissorsState.deleteRight) : v = [] := by
  induction hp with
  | nil _ => rfl
  | cons hs _ ih =>
    subst hq₁
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, ⟨_, rfl⟩, rfl⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · simpa using ih rfl

private theorem path_scissors_deleteRight {x : List (WithMark A)} {v : List A} :
    (scissorsTransducer A).Path ScissorsState.deleteRight x v ScissorsState.deleteRight ↔
      v = [] := by
  constructor
  · intro h
    exact path_scissors_deleteRight_aux h rfl
  · rintro rfl
    induction x with
    | nil => exact Path.nil ScissorsState.deleteRight
    | cons c x ih =>
      have hs : (scissorsTransducer A).step .deleteRight (some c) none .deleteRight :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ⟨c, rfl⟩, rfl⟩)))
      simpa using Path.cons hs ih

private theorem path_scissors_copy {x : List (WithMark A)} {v : List A} :
    (scissorsTransducer A).Path ScissorsState.copy x v ScissorsState.deleteRight ↔
      ∃ w : List (WithMark A), x = WithMark.embed v ++ [.mark] ++ w := by
  constructor
  · intro h
    generalize hq₁ : ScissorsState.copy = q₁ at h
    generalize hq₂ : ScissorsState.deleteRight = q₂ at h
    induction h with
    | nil _ => exact absurd (hq₁.trans hq₂.symm) (by decide)
    | @cons s₁ s₂ s₃ a b x' v' hs hp ih =>
      subst hq₁; subst hq₂
      rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, y, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · obtain ⟨w, rfl⟩ := ih rfl rfl
        exact ⟨w, by simp⟩
      · have hv' : v' = [] := path_scissors_deleteRight.mp hp
        subst hv'
        exact ⟨x', by simp⟩
      · cases h
  · rintro ⟨w, rfl⟩
    induction v with
    | nil =>
      have hs : (scissorsTransducer A).step .copy (some .mark) none .deleteRight :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      simpa using Path.cons hs (path_scissors_deleteRight.mpr rfl)
    | cons a v ih =>
      have hs : (scissorsTransducer A).step .copy (some (.sym a)) (some a) .copy :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a, rfl, rfl⟩))
      simpa using Path.cons hs ih

/-- Characterization of `Scissors` (Section 2.2): `x →_Scissors v` iff
`x = u ◇ v ◇ w` for some `u, w ∈ B*` and `v ∈ A*`. -/
theorem translates_scissors_iff (x : List (WithMark A)) (v : List A) :
    (scissorsTransducer A).Translates x v ↔
      ∃ u w : List (WithMark A), x = u ++ [.mark] ++ WithMark.embed v ++ [.mark] ++ w := by
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    simp only [scissorsTransducer, Set.mem_singleton_iff] at hq₁ hq₂
    subst hq₁; subst hq₂
    generalize hq₁ : ScissorsState.deleteLeft = s₁ at hp
    generalize hq₂ : ScissorsState.deleteRight = s₂ at hp
    induction hp with
    | nil _ => exact absurd (hq₁.trans hq₂.symm) (by decide)
    | @cons p₁ p₂ p₃ a b x' v' hs hp' ih =>
      subst hq₁; subst hq₂
      rcases hs with ⟨_, rfl, ⟨c, rfl⟩, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · obtain ⟨u, w, rfl⟩ := ih rfl rfl
        exact ⟨c :: u, w, by simp⟩
      · obtain ⟨w, rfl⟩ := path_scissors_copy.mp hp'
        exact ⟨[], w, by simp [List.append_assoc]⟩
      · cases h
      · cases h
      · cases h
  · rintro ⟨u, w, rfl⟩
    refine ⟨ScissorsState.deleteLeft, Set.mem_singleton _, ScissorsState.deleteRight,
      Set.mem_singleton _, ?_⟩
    induction u with
    | nil =>
      have hs : (scissorsTransducer A).step .deleteLeft (some .mark) none .copy :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have htail := (path_scissors_copy (v := v)).mpr ⟨w, rfl⟩
      simpa [List.append_assoc] using Path.cons hs htail
    | cons c u ih =>
      have hs : (scissorsTransducer A).step .deleteLeft (some c) none .deleteLeft :=
        Or.inl ⟨rfl, rfl, ⟨c, rfl⟩, rfl⟩
      simpa [List.append_assoc] using Path.cons hs ih

/-- State type of the "bounded `a`-counter" transducer `Cnt_a` (Figure 4, Section 2.2): 6 states.
-/
inductive CounterState : Type
  | init
  | a11
  | a21
  | a31
  | a32
  | final
  deriving DecidableEq, Repr

/-- The "bounded `a`-counter" transducer `Cnt_a` (Figure 4, Section 2.2): 6 states, counting
1, 2, or 3 occurrences of `a`. Parameterized by the output symbols `c₁, c₂, c₃` representing
`1, 2, 3` and the embedding `embed : A → B`. -/
def counterTransducer {B : Type v₂} (a : A) (c₁ c₂ c₃ : B) (embed : A → B) :
    FST CounterState A B where
  step q₁ x y q₂ :=
    (q₁ = .init ∧ q₂ = .a11 ∧ x = some a ∧ y = some c₁) ∨
    (q₁ = .init ∧ q₂ = .a21 ∧ x = some a ∧ y = some c₂) ∨
    (q₁ = .init ∧ q₂ = .a31 ∧ x = some a ∧ y = some c₃) ∨
    (q₁ = .a11 ∧ q₂ = .final ∧ x = none ∧ y = some (embed a)) ∨
    (q₁ = .a21 ∧ q₂ = .final ∧ x = some a ∧ y = some (embed a)) ∨
    (q₁ = .a31 ∧ q₂ = .a32 ∧ x = some a ∧ y = some (embed a)) ∨
    (q₁ = .a32 ∧ q₂ = .final ∧ x = some a ∧ y = none)
  initial := {.init}
  final := {.final}

/-- Characterization of `Cnt_a` (Section 2.2): its transduction relation consists of exactly the
three pairs `(a, 1a)`, `(aa, 2a)`, and `(aaa, 3a)`. -/
theorem translates_counter_iff {B : Type v₂} (a : A) (c₁ c₂ c₃ : B) (embed : A → B)
    (u : List A) (v : List B) :
    (counterTransducer a c₁ c₂ c₃ embed).Translates u v ↔
      (u = [a] ∧ v = [c₁, embed a]) ∨
      (u = [a, a] ∧ v = [c₂, embed a]) ∨
      (u = [a, a, a] ∧ v = [c₃, embed a]) := by
  let T := counterTransducer a c₁ c₂ c₃ embed
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    simp only [counterTransducer, Set.mem_singleton_iff] at hq₁ hq₂
    subst hq₁; subst hq₂
    cases hp with
    | cons hs₁ hp₁ =>
      rcases hs₁ with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases hp₁ with
        | cons hs₂ hp₂ =>
          rcases hs₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · cases h
          · cases hp₂ with
            | nil _ => exact Or.inl ⟨rfl, rfl⟩
            | cons hs₃ _ =>
              rcases hs₃ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                cases h
          · cases h
          · cases h
          · cases h
      · cases hp₁ with
        | cons hs₂ hp₂ =>
          rcases hs₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · cases hp₂ with
            | nil _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            | cons hs₃ _ =>
              rcases hs₃ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                cases h
          · cases h
          · cases h
      · cases hp₁ with
        | cons hs₂ hp₂ =>
          rcases hs₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases hp₂ with
            | cons hs₃ hp₃ =>
              rcases hs₃ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                ⟨_, rfl, rfl, rfl⟩
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · cases hp₃ with
                | nil _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                | cons hs₄ _ =>
                  rcases hs₄ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                    cases h
          · cases h
      · cases h
      · cases h
      · cases h
      · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨CounterState.init, Set.mem_singleton _, CounterState.final, Set.mem_singleton _, ?_⟩
      have s1 : T.step .init (some a) (some c₁) .a11 := Or.inl ⟨rfl, rfl, rfl, rfl⟩
      have s2 : T.step .a11 none (some (embed a)) .final :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      exact Path.cons s1 (Path.cons s2 (Path.nil CounterState.final))
    · refine ⟨CounterState.init, Set.mem_singleton _, CounterState.final, Set.mem_singleton _, ?_⟩
      have s1 : T.step .init (some a) (some c₂) .a21 := Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have s2 : T.step .a21 (some a) (some (embed a)) .final :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      exact Path.cons s1 (Path.cons s2 (Path.nil CounterState.final))
    · refine ⟨CounterState.init, Set.mem_singleton _, CounterState.final, Set.mem_singleton _, ?_⟩
      have s1 : T.step .init (some a) (some c₃) .a31 :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      have s2 : T.step .a31 (some a) (some (embed a)) .a32 :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      have s3 : T.step .a32 (some a) none .final :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))
      exact Path.cons s1 (Path.cons s2 (Path.cons s3 (Path.nil CounterState.final)))

end ExampleTransducers

end FST

end Papers.arxiv_2409_20341
