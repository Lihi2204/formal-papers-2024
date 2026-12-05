module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Martin Vu, "Attributed
   Tree Transducers for Partial Functions", arXiv:2406.06141, https://arxiv.org/abs/2406.06141.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2406_06141.RankedTree

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Tree Automata, Relabelings, and Regular Look-Around

This module formalizes deterministic bottom-up tree automata, nondeterministic top-down tree
automata, bottom-up relabelings, top-down relabelings, and regular look-around devices from
Sections 3–5 of Sebastian Maneth and Martin Vu, *Attributed Tree Transducers for Partial
Functions* (`arXiv:2406.06141`).

## Main definitions

* `BottomUpTreeAutomaton`, `IsRegularTreeLang`: deterministic bottom-up tree automata and
  regular (recognizable) tree languages.
* `NondetTopDownTreeAutomaton`: nondeterministic top-down tree automata.
* `BottomUpRelabeling`: deterministic bottom-up tree relabelings (`main.tex:429-454`).
* `TopDownRelabeling`, `TopDownRelabeling.IsDeterministic`: (nondeterministic and deterministic)
  top-down tree relabelings (`main.tex:475-486, 698-705`).
* `LookAround`: top-down relabeling with regular look-ahead (`main.tex:485-496`).
* `LookAround.comp`: composition of two look-arounds into a single look-around.
* `TopDownRelabeling.restrictRange`: product construction restricting the range of a
  nondeterministic top-down relabeling to a regular tree language (`main.tex:828-837`).

## Main results

* `isRegularTreeLang_iff_exists_ntta`: equivalence between deterministic bottom-up and
  nondeterministic top-down tree automata.
* `BottomUpRelabeling.derives_iff_eval` and `BottomUpRelabeling.isFunctionalRel_translation`.
* `TopDownRelabeling.isFunctionalRel_of_isDeterministic`.
* `LookAround.translation_comp`: closure of look-arounds under composition
  (Engelfriet 1977 Theorem 2.6; Baker 1978 Theorem 1; cited at `main.tex:985-990`).
* `BottomUpTreeAutomaton.lang_preimageLookAround`: regular tree languages are closed under
  inverse look-around.
* `TopDownRelabeling.translation_restrictRange`: correctness of range restriction by a regular
  tree language.
-/

public section

namespace Papers.arxiv_2406_06141

universe u

private theorem option_get_eq_of_eq_some {α : Type*} {o : Option α} {a : α}
    (ho : o = some a) (h : o.isSome) : o.get h = a := by
  subst ho
  rfl

/-- Construct a `RankedTree` node from a symbol whose rank equals `k` and a `Fin k`-indexed
family of children. -/
def RankedTree.mkNodeCast {Γ : RankedAlphabet.{u}} {k : ℕ}
    (σ : Γ.Sym) (h : Γ.rank σ = k) (ch : Fin k → RankedTree Γ) : RankedTree Γ :=
  .node σ fun i ↦ ch (Fin.cast h i)

theorem RankedTree.mkNodeCast_eq {Γ : RankedAlphabet.{u}} {k : ℕ}
    (σ : Γ.Sym) (h : Γ.rank σ = k) (ch : Fin k → RankedTree Γ) :
    RankedTree.mkNodeCast σ h ch = .node σ fun i ↦ ch (Fin.cast h i) := by rfl

theorem RankedTree.mkNodeCast_eq_node_iff {Γ : RankedAlphabet.{u}} {k : ℕ}
    (σ τ : Γ.Sym) (h : Γ.rank σ = k)
    (ch₁ : Fin k → RankedTree Γ) (ch₂ : Fin (Γ.rank τ) → RankedTree Γ) :
    RankedTree.mkNodeCast σ h ch₁ = .node τ ch₂ ↔
      ∃ hστ : σ = τ, ∀ i : Fin k, ch₁ i = ch₂ (Fin.cast (by rw [← hστ, h]) i) := by
  constructor
  · intro heq
    unfold RankedTree.mkNodeCast at heq
    rcases RankedTree.node.inj heq with ⟨rfl, hch⟩
    refine ⟨rfl, fun i ↦ ?_⟩
    have hfun := eq_of_heq hch
    have hi := congrFun hfun (Fin.cast h.symm i)
    have hcast : Fin.cast h (Fin.cast h.symm i) = i := by ext; rfl
    rwa [hcast] at hi
  · rintro ⟨rfl, hch⟩
    unfold RankedTree.mkNodeCast
    congr 1
    funext i
    have hi := hch (Fin.cast h i)
    have hcast : Fin.cast h.symm (Fin.cast h i) = i := by ext; rfl
    rwa [hcast] at hi

theorem RankedTree.mkNodeCast_inj {Γ : RankedAlphabet.{u}} {k : ℕ}
    {σ₁ σ₂ : Γ.Sym} {h₁ : Γ.rank σ₁ = k} {h₂ : Γ.rank σ₂ = k}
    {ch₁ ch₂ : Fin k → RankedTree Γ}
    (h : RankedTree.mkNodeCast σ₁ h₁ ch₁ = RankedTree.mkNodeCast σ₂ h₂ ch₂) :
    σ₁ = σ₂ ∧ ch₁ = ch₂ := by
  unfold RankedTree.mkNodeCast at h
  rcases RankedTree.node.inj h with ⟨rfl, hch⟩
  refine ⟨rfl, funext fun i ↦ ?_⟩
  have hfun := eq_of_heq hch
  have hi := congrFun hfun (Fin.cast h₁.symm i)
  have hcast : Fin.cast h₁ (Fin.cast h₁.symm i) = i := by ext; rfl
  rwa [hcast] at hi

/-! ### Tree Automata and Regular Tree Languages -/

/-- A deterministic bottom-up finite tree automaton (DBTA) over a ranked alphabet `Γ` with state
type `P`. -/
structure BottomUpTreeAutomaton (Γ : RankedAlphabet.{u}) (P : Type u) : Type u where
  /-- Set of accepting (final) states. -/
  final : Finset P
  /-- Partial bottom-up transition function. -/
  transition : (σ : Γ.Sym) → (Fin (Γ.rank σ) → P) → Option P

/-- Evaluate a deterministic bottom-up tree automaton on a ranked tree. -/
def BottomUpTreeAutomaton.eval {Γ : RankedAlphabet.{u}} {P : Type u}
    (M : BottomUpTreeAutomaton Γ P) : RankedTree Γ → Option P
  | .node σ ch =>
    let r := fun i ↦ M.eval (ch i)
    if h : ∀ i, (r i).isSome then
      M.transition σ fun i ↦ (r i).get (h i)
    else
      none

theorem BottomUpTreeAutomaton.eval_node_eq_some_iff {Γ : RankedAlphabet.{u}} {P : Type u}
    (M : BottomUpTreeAutomaton Γ P) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) (p : P) :
    M.eval (.node σ ch) = some p ↔
      ∃ ps : Fin (Γ.rank σ) → P,
        (∀ i, M.eval (ch i) = some (ps i)) ∧ M.transition σ ps = some p := by
  simp only [BottomUpTreeAutomaton.eval]
  constructor
  · intro h
    split_ifs at h with hall
    refine ⟨fun i ↦ (M.eval (ch i)).get (hall i), fun i ↦ ?_, h⟩
    exact (Option.some_get (hall i)).symm
  · rintro ⟨ps, hps, htr⟩
    have hall : ∀ i, (M.eval (ch i)).isSome := fun i ↦ by rw [hps i]; rfl
    rw [dite_eq_left_of_eq_true (eq_true hall)]
    have hfun : (fun i ↦ (M.eval (ch i)).get (hall i)) = ps :=
      funext fun i ↦ option_get_eq_of_eq_some (hps i) (hall i)
    rw [hfun, htr]

/-- The tree language recognized by a deterministic bottom-up tree automaton. -/
def BottomUpTreeAutomaton.lang {Γ : RankedAlphabet.{u}} {P : Type u}
    (M : BottomUpTreeAutomaton Γ P) : Set (RankedTree Γ) :=
  { s | ∃ p ∈ M.final, M.eval s = some p }

theorem BottomUpTreeAutomaton.mem_lang {Γ : RankedAlphabet.{u}} {P : Type u}
    {M : BottomUpTreeAutomaton Γ P} {s : RankedTree Γ} :
    s ∈ M.lang ↔ ∃ p ∈ M.final, M.eval s = some p := by rfl

/-- A tree language $L \subseteq T_\Gamma$ is regular (recognizable) if it is recognized by a
finite deterministic bottom-up tree automaton. -/
def IsRegularTreeLang {Γ : RankedAlphabet.{u}} (L : Set (RankedTree Γ)) : Prop :=
  ∃ (P : Type u) (_ : Fintype P) (_ : DecidableEq P) (M : BottomUpTreeAutomaton Γ P),
    M.lang = L

theorem isRegularTreeLang_iff {Γ : RankedAlphabet.{u}} {L : Set (RankedTree Γ)} :
    IsRegularTreeLang L ↔
      ∃ (P : Type u) (_ : Fintype P) (_ : DecidableEq P) (M : BottomUpTreeAutomaton Γ P),
        M.lang = L := by rfl

/-- A nondeterministic top-down finite tree automaton (NTTA) over a ranked alphabet `Γ` with state
type `Q`. -/
structure NondetTopDownTreeAutomaton (Γ : RankedAlphabet.{u}) (Q : Type u) : Type u where
  /-- Initial state. -/
  init : Q
  /-- Top-down transition relation: for each symbol `σ` and state `q`, the finite set of tuples of
  child states. -/
  rules : (σ : Γ.Sym) → Q → Finset (Fin (Γ.rank σ) → Q)

/-- Acceptance of a ranked tree by an NTTA starting from state `q`. -/
def NondetTopDownTreeAutomaton.AcceptsFrom {Γ : RankedAlphabet.{u}} {Q : Type u}
    (M : NondetTopDownTreeAutomaton Γ Q) : Q → RankedTree Γ → Prop
  | q, .node σ ch => ∃ qs ∈ M.rules σ q, ∀ i, M.AcceptsFrom (qs i) (ch i)

/-- The tree language recognized by an NTTA. -/
def NondetTopDownTreeAutomaton.lang {Γ : RankedAlphabet.{u}} {Q : Type u}
    (M : NondetTopDownTreeAutomaton Γ Q) : Set (RankedTree Γ) :=
  { s | M.AcceptsFrom M.init s }

/-- Convert a deterministic bottom-up tree automaton into an equivalent nondeterministic
top-down tree automaton. -/
def BottomUpTreeAutomaton.toNTTA {Γ : RankedAlphabet.{u}} {P : Type u}
    [Fintype P] [DecidableEq P]
    (M : BottomUpTreeAutomaton Γ P) : NondetTopDownTreeAutomaton Γ (Option P) where
  init := none
  rules σ q :=
    match q with
    | some p => Finset.univ.filter fun cs ↦
        ∃ ps : Fin (Γ.rank σ) → P, (∀ i, cs i = some (ps i)) ∧ M.transition σ ps = some p
    | none => Finset.univ.filter fun cs ↦
        ∃ (p : P) (ps : Fin (Γ.rank σ) → P),
          p ∈ M.final ∧ (∀ i, cs i = some (ps i)) ∧ M.transition σ ps = some p

private theorem BottomUpTreeAutomaton.acceptsFrom_toNTTA_some {Γ : RankedAlphabet.{u}} {P : Type u}
    [Fintype P] [DecidableEq P] (M : BottomUpTreeAutomaton Γ P) (p : P) (s : RankedTree Γ) :
    M.toNTTA.AcceptsFrom (some p) s ↔ M.eval s = some p := by
  induction s generalizing p with
  | node σ ch ih =>
    simp only [NondetTopDownTreeAutomaton.AcceptsFrom, BottomUpTreeAutomaton.toNTTA,
      Finset.mem_filter, Finset.mem_univ, true_and, BottomUpTreeAutomaton.eval_node_eq_some_iff]
    constructor
    · rintro ⟨cs, ⟨ps, hcs, htr⟩, hall⟩
      refine ⟨ps, fun i ↦ ?_, htr⟩
      have hi := hall i
      rw [hcs i] at hi
      exact (ih i (ps i)).mp hi
    · rintro ⟨ps, hps, htr⟩
      exact ⟨fun i ↦ some (ps i), ⟨ps, fun _ ↦ rfl, htr⟩, fun i ↦ (ih i (ps i)).mpr (hps i)⟩

theorem BottomUpTreeAutomaton.lang_toNTTA {Γ : RankedAlphabet.{u}} {P : Type u}
    [Fintype P] [DecidableEq P] (M : BottomUpTreeAutomaton Γ P) :
    M.toNTTA.lang = M.lang := by
  ext s
  cases s with
  | node σ ch =>
    simp only [NondetTopDownTreeAutomaton.lang, NondetTopDownTreeAutomaton.AcceptsFrom,
      BottomUpTreeAutomaton.toNTTA, Finset.mem_filter, Finset.mem_univ, true_and,
      BottomUpTreeAutomaton.lang, Set.mem_ofPred_eq, BottomUpTreeAutomaton.eval_node_eq_some_iff]
    constructor
    · rintro ⟨cs, ⟨p, ps, hp, hcs, htr⟩, hall⟩
      refine ⟨p, hp, ps, fun i ↦ ?_, htr⟩
      have hi := hall i
      rw [hcs i] at hi
      exact (M.acceptsFrom_toNTTA_some (ps i) (ch i)).mp hi
    · rintro ⟨p, hp, ps, hps, htr⟩
      refine ⟨fun i ↦ some (ps i), ⟨p, ps, hp, fun _ ↦ rfl, htr⟩, fun i ↦ ?_⟩
      exact (M.acceptsFrom_toNTTA_some (ps i) (ch i)).mpr (hps i)

/-- Determinize a nondeterministic top-down tree automaton into an equivalent deterministic
bottom-up tree automaton via the powerset construction. -/
def NondetTopDownTreeAutomaton.toDBTA {Γ : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q]
    (M : NondetTopDownTreeAutomaton Γ Q) : BottomUpTreeAutomaton Γ (Finset Q) where
  final := Finset.univ.filter fun S ↦ M.init ∈ S
  transition σ ch :=
    some <| Finset.univ.filter fun q ↦ ∃ qs ∈ M.rules σ q, ∀ i, qs i ∈ ch i

private theorem NondetTopDownTreeAutomaton.eval_toDBTA {Γ : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (M : NondetTopDownTreeAutomaton Γ Q) (s : RankedTree Γ) :
    ∃ S : Finset Q, M.toDBTA.eval s = some S ∧ ∀ q, q ∈ S ↔ M.AcceptsFrom q s := by
  induction s with
  | node σ ch ih =>
    choose Ss hSeval hSmem using ih
    let S : Finset Q := Finset.univ.filter fun q ↦ ∃ qs ∈ M.rules σ q, ∀ i, qs i ∈ Ss i
    refine ⟨S, ?_, ?_⟩
    · rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
      exact ⟨Ss, hSeval, rfl⟩
    · intro q
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        NondetTopDownTreeAutomaton.AcceptsFrom]
      constructor
      · rintro ⟨qs, hqs, hall⟩
        exact ⟨qs, hqs, fun i ↦ (hSmem i (qs i)).mp (hall i)⟩
      · rintro ⟨qs, hqs, hall⟩
        exact ⟨qs, hqs, fun i ↦ (hSmem i (qs i)).mpr (hall i)⟩

theorem NondetTopDownTreeAutomaton.lang_toDBTA {Γ : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (M : NondetTopDownTreeAutomaton Γ Q) :
    M.toDBTA.lang = M.lang := by
  ext s
  rcases M.eval_toDBTA s with ⟨S, hSeval, hSmem⟩
  simp only [BottomUpTreeAutomaton.lang, NondetTopDownTreeAutomaton.lang, Set.mem_ofPred_eq,
    hSeval, Option.some.injEq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [NondetTopDownTreeAutomaton.toDBTA, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    exact (hSmem M.init).mp hp
  · intro hacc
    refine ⟨S, ?_, rfl⟩
    simp only [NondetTopDownTreeAutomaton.toDBTA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hSmem M.init).mpr hacc

/-- A tree language is regular iff it is recognized by a finite nondeterministic top-down tree
automaton. -/
theorem isRegularTreeLang_iff_exists_ntta {Γ : RankedAlphabet.{u}}
    (L : Set (RankedTree Γ)) :
    IsRegularTreeLang L ↔
      ∃ (Q : Type u) (_ : Fintype Q) (_ : DecidableEq Q) (M : NondetTopDownTreeAutomaton Γ Q),
        M.lang = L := by
  constructor
  · rintro ⟨P, _, _, M, rfl⟩
    exact ⟨Option P, inferInstance, inferInstance, M.toNTTA, M.lang_toNTTA⟩
  · rintro ⟨Q, _, _, M, rfl⟩
    exact ⟨Finset Q, inferInstance, inferInstance, M.toDBTA, M.lang_toDBTA⟩

/-! ### Bottom-Up Relabelings (`main.tex:429-454`) -/

/-- A (deterministic) bottom-up relabeling $B = (P, \Sigma, \Sigma', F, R)$. -/
structure BottomUpRelabeling (Γ Γ' : RankedAlphabet.{u}) (P : Type u) : Type u where
  /-- Final states $F \subseteq P$. -/
  final : Finset P
  /-- Partial deterministic bottom-up relabeling rules
  $\sigma(p_1(x_1), \dots, p_k(x_k)) \to p(\sigma'(x_1, \dots, x_k))$
  with $\mathrm{rank}(\sigma') = \mathrm{rank}(\sigma)$. -/
  transition : (σ : Γ.Sym) → (Fin (Γ.rank σ) → P) →
    Option (P × { σ' : Γ'.Sym // Γ'.rank σ' = Γ.rank σ })

/-- Inductive derivation relation $s \Rightarrow_B^* p(s')$ of a bottom-up relabeling
(`main.tex:439-448`). -/
inductive BottomUpRelabeling.Derives {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) : RankedTree Γ → P → RankedTree Γ' → Prop where
  /-- Inductive step on $\sigma(s_1, \dots, s_k)$ (including nullary $k = 0$). -/
  | node {σ : Γ.Sym} {ch : Fin (Γ.rank σ) → RankedTree Γ}
      {ps : Fin (Γ.rank σ) → P} {ch' : Fin (Γ.rank σ) → RankedTree Γ'}
      {p : P} {σ' : { τ : Γ'.Sym // Γ'.rank τ = Γ.rank σ }}
      (hch : ∀ i, B.Derives (ch i) (ps i) (ch' i))
      (htr : B.transition σ ps = some (p, σ')) :
      B.Derives (.node σ ch) p (RankedTree.mkNodeCast σ'.1 σ'.2 ch')

theorem BottomUpRelabeling.derives_node_iff {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ)
    (p : P) (s' : RankedTree Γ') :
    B.Derives (.node σ ch) p s' ↔
      ∃ (ps : Fin (Γ.rank σ) → P) (ch' : Fin (Γ.rank σ) → RankedTree Γ')
        (σ' : { τ : Γ'.Sym // Γ'.rank τ = Γ.rank σ }),
        (∀ i, B.Derives (ch i) (ps i) (ch' i)) ∧
        B.transition σ ps = some (p, σ') ∧
        s' = RankedTree.mkNodeCast σ'.1 σ'.2 ch' := by
  constructor
  · intro hd
    cases hd with
    | node hch htr => exact ⟨_, _, _, hch, htr, rfl⟩
  · rintro ⟨ps, ch', σ', hch, htr, rfl⟩
    exact BottomUpRelabeling.Derives.node hch htr

/-- Functional evaluation of a deterministic bottom-up relabeling. -/
def BottomUpRelabeling.eval {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) : RankedTree Γ → Option (P × RankedTree Γ')
  | .node σ ch =>
    let r := fun i ↦ B.eval (ch i)
    if h : ∀ i, (r i).isSome then
      match B.transition σ (fun i ↦ ((r i).get (h i)).1) with
      | some (p, σ') => some (p, RankedTree.mkNodeCast σ'.1 σ'.2 fun i ↦ ((r i).get (h i)).2)
      | none => none
    else
      none

theorem BottomUpRelabeling.derives_iff_eval {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) (s : RankedTree Γ) (p : P) (s' : RankedTree Γ') :
    B.Derives s p s' ↔ B.eval s = some (p, s') := by
  induction s generalizing p s' with
  | node σ ch ih =>
    constructor
    · intro hd
      cases hd with
      | node hch htr =>
        rename_i ps ch' σ'
        have hch' : ∀ i, B.eval (ch i) = some (ps i, ch' i) := fun i ↦ (ih i _ _).mp (hch i)
        simp only [BottomUpRelabeling.eval]
        have hall : ∀ i, (B.eval (ch i)).isSome := fun i ↦ by rw [hch' i]; rfl
        rw [dite_eq_left_of_eq_true (eq_true hall)]
        have hps : (fun i ↦ ((B.eval (ch i)).get (hall i)).1) = ps :=
          funext fun i ↦ congrArg Prod.fst (option_get_eq_of_eq_some (hch' i) (hall i))
        have htrees : (fun i ↦ ((B.eval (ch i)).get (hall i)).2) = ch' :=
          funext fun i ↦ congrArg Prod.snd (option_get_eq_of_eq_some (hch' i) (hall i))
        rw [hps, htr, htrees]
    · intro heval
      simp only [BottomUpRelabeling.eval] at heval
      split_ifs at heval with hall
      cases htr : B.transition σ (fun i ↦ ((B.eval (ch i)).get (hall i)).1) with
      | none => rw [htr] at heval; cases heval
      | some res =>
        rw [htr] at heval
        rcases res with ⟨q, σ'⟩
        rcases Prod.mk.inj (Option.some.inj heval) with ⟨rfl, rfl⟩
        refine BottomUpRelabeling.Derives.node (fun i ↦ ?_) htr
        exact (ih i _ _).mpr (Option.some_get (hall i)).symm

/-- State domain
$\mathrm{dom}_B(p) = \{s \in T_\Gamma \mid \exists s',\, s \Rightarrow_B^* p(s')\}$. -/
def BottomUpRelabeling.domState {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) (p : P) : Set (RankedTree Γ) :=
  { s | ∃ s', B.Derives s p s' }

/-- The translation $\tau_B$ realized by a bottom-up relabeling `B` (`main.tex:453`). -/
def BottomUpRelabeling.translation {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) : Set (RankedTree Γ × RankedTree Γ') :=
  { x | ∃ p ∈ B.final, B.Derives x.1 p x.2 }

theorem BottomUpRelabeling.mem_translation {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    {B : BottomUpRelabeling Γ Γ' P} {s : RankedTree Γ} {t : RankedTree Γ'} :
    (s, t) ∈ B.translation ↔ ∃ p ∈ B.final, B.Derives s p t := by rfl

theorem BottomUpRelabeling.isFunctionalRel_translation {Γ Γ' : RankedAlphabet.{u}} {P : Type u}
    (B : BottomUpRelabeling Γ Γ' P) : IsFunctionalRel B.translation := by
  rw [isFunctionalRel_iff]
  intro s t₁ t₂ ⟨p₁, _, h₁⟩ ⟨p₂, _, h₂⟩
  rw [B.derives_iff_eval] at h₁ h₂
  rw [h₁] at h₂
  exact (Prod.mk.inj (Option.some.inj h₂)).2

/-- Identity bottom-up relabeling on `Γ`. -/
def BottomUpRelabeling.id (Γ : RankedAlphabet.{u}) : BottomUpRelabeling Γ Γ PUnit.{u + 1} where
  final := {PUnit.unit}
  transition σ _ := some (PUnit.unit, ⟨σ, rfl⟩)

theorem BottomUpRelabeling.eval_id {Γ : RankedAlphabet.{u}} (s : RankedTree Γ) :
    (BottomUpRelabeling.id Γ).eval s = some (PUnit.unit, s) := by
  induction s with
  | node σ ch ih =>
    rw [← BottomUpRelabeling.derives_iff_eval]
    have hch : ∀ i, (BottomUpRelabeling.id Γ).Derives (ch i) PUnit.unit (ch i) :=
      fun i ↦ ((BottomUpRelabeling.id Γ).derives_iff_eval _ _ _).mpr (ih i)
    exact BottomUpRelabeling.Derives.node hch rfl

theorem BottomUpRelabeling.translation_id {Γ : RankedAlphabet.{u}} :
    (BottomUpRelabeling.id Γ).translation = { x | x.1 = x.2 } := by
  ext ⟨s, t⟩
  simp only [BottomUpRelabeling.translation, BottomUpRelabeling.derives_iff_eval,
    BottomUpRelabeling.eval_id, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, rfl⟩; rfl
  · rintro rfl; exact ⟨PUnit.unit, by simp [BottomUpRelabeling.id], trivial, rfl⟩

/-! ### Top-Down Relabelings (`main.tex:475-486, 698-705`) -/

/-- A (possibly nondeterministic) top-down tree relabeling with state type `Q`.
Every rule has the form $q(\sigma(x_1, \dots, x_k)) \to \sigma'(q_1(x_1), \dots, q_k(x_k))$
with $\mathrm{rank}(\sigma') = \mathrm{rank}(\sigma) = k$. -/
structure TopDownRelabeling (Γ Γ' : RankedAlphabet.{u}) (Q : Type u) : Type u where
  /-- Initial state. -/
  init : Q
  /-- For each input symbol `σ` and state `q`, the finite set of output symbols (of the same rank)
  paired with child state assignments. -/
  rules : (σ : Γ.Sym) → Q →
    Finset ({ σ' : Γ'.Sym // Γ'.rank σ' = Γ.rank σ } × (Fin (Γ.rank σ) → Q))

/-- A top-down relabeling is deterministic if every `(σ, q)` has at most one rule. -/
def TopDownRelabeling.IsDeterministic {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) : Prop :=
  ∀ σ q, (T.rules σ q).card ≤ 1

theorem TopDownRelabeling.isDeterministic_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    {T : TopDownRelabeling Γ Γ' Q} :
    T.IsDeterministic ↔ ∀ σ q, (T.rules σ q).card ≤ 1 := by rfl

/-- Inductive derivation relation of a top-down relabeling starting in state `q`. -/
inductive TopDownRelabeling.Derives {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) : Q → RankedTree Γ → RankedTree Γ' → Prop where
  /-- Apply rule $q(\sigma(x_1,\dots,x_k)) \to \sigma'(q_1(x_1),\dots,q_k(x_k))$. -/
  | node {q : Q} {σ : Γ.Sym} {ch : Fin (Γ.rank σ) → RankedTree Γ}
      {σ' : { τ : Γ'.Sym // Γ'.rank τ = Γ.rank σ }}
      {qs : Fin (Γ.rank σ) → Q}
      {ch' : Fin (Γ.rank σ) → RankedTree Γ'}
      (hrule : (σ', qs) ∈ T.rules σ q)
      (hch : ∀ i, T.Derives (qs i) (ch i) (ch' i)) :
      T.Derives q (.node σ ch) (RankedTree.mkNodeCast σ'.1 σ'.2 ch')

theorem TopDownRelabeling.derives_node_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) (q : Q) (σ : Γ.Sym)
    (ch : Fin (Γ.rank σ) → RankedTree Γ) (t : RankedTree Γ') :
    T.Derives q (.node σ ch) t ↔
      ∃ (σ' : { τ : Γ'.Sym // Γ'.rank τ = Γ.rank σ })
        (qs : Fin (Γ.rank σ) → Q) (ch' : Fin (Γ.rank σ) → RankedTree Γ'),
        (σ', qs) ∈ T.rules σ q ∧
        (∀ i, T.Derives (qs i) (ch i) (ch' i)) ∧
        t = RankedTree.mkNodeCast σ'.1 σ'.2 ch' := by
  constructor
  · intro hd
    cases hd with
    | node hrule hch => exact ⟨_, _, _, hrule, hch, rfl⟩
  · rintro ⟨σ', qs, ch', hrule, hch, rfl⟩
    exact TopDownRelabeling.Derives.node hrule hch

/-- The translation $\tau_T$ realized by a top-down relabeling `T`. -/
def TopDownRelabeling.translation {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) : Set (RankedTree Γ × RankedTree Γ') :=
  { x | T.Derives T.init x.1 x.2 }

theorem TopDownRelabeling.mem_translation {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    {T : TopDownRelabeling Γ Γ' Q} {s : RankedTree Γ} {t : RankedTree Γ'} :
    (s, t) ∈ T.translation ↔ T.Derives T.init s t := by rfl

/-- Unique rule lookup for a deterministic top-down relabeling. -/
noncomputable def TopDownRelabeling.detRule {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) (σ : Γ.Sym) (q : Q) :
    Option ({ σ' : Γ'.Sym // Γ'.rank σ' = Γ.rank σ } × (Fin (Γ.rank σ) → Q)) :=
  by
    classical
    exact if h : (T.rules σ q).Nonempty then some (Classical.choose h) else none

theorem TopDownRelabeling.detRule_eq_some_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) (hdet : T.IsDeterministic)
    (σ : Γ.Sym) (q : Q)
    (r : { σ' : Γ'.Sym // Γ'.rank σ' = Γ.rank σ } × (Fin (Γ.rank σ) → Q)) :
    T.detRule σ q = some r ↔ r ∈ T.rules σ q := by
  classical
  simp only [TopDownRelabeling.detRule]
  constructor
  · intro h
    split_ifs at h with hne
    have heq := Option.some.inj h
    rw [← heq]
    exact Classical.choose_spec hne
  · intro hr
    have hne : (T.rules σ q).Nonempty := ⟨r, hr⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    exact Finset.card_le_one.mp (hdet σ q) _ (Classical.choose_spec hne) _ hr

theorem TopDownRelabeling.derives_unique_of_isDeterministic {Γ Γ' : RankedAlphabet.{u}}
    {Q : Type u} (T : TopDownRelabeling Γ Γ' Q) (hdet : T.IsDeterministic)
    {q : Q} {s : RankedTree Γ} {t₁ t₂ : RankedTree Γ'}
    (h₁ : T.Derives q s t₁) (h₂ : T.Derives q s t₂) : t₁ = t₂ := by
  induction s generalizing q t₁ t₂ with
  | node σ ch ih =>
    cases h₁ with
    | node hr₁ hch₁ =>
      cases h₂ with
      | node hr₂ hch₂ =>
        have hreq := Finset.card_le_one.mp (hdet σ q) _ hr₁ _ hr₂
        rcases Prod.mk.inj hreq with ⟨rfl, rfl⟩
        congr 1
        funext i
        exact ih i (hch₁ i) (hch₂ i)

theorem TopDownRelabeling.isFunctionalRel_of_isDeterministic {Γ Γ' : RankedAlphabet.{u}}
    {Q : Type u} (T : TopDownRelabeling Γ Γ' Q) (hdet : T.IsDeterministic) :
    IsFunctionalRel T.translation := by
  rw [isFunctionalRel_iff]
  intro _ _ _ h₁ h₂
  exact T.derives_unique_of_isDeterministic hdet h₁ h₂

/-- Identity deterministic top-down relabeling on `Γ`. -/
def TopDownRelabeling.id (Γ : RankedAlphabet.{u}) : TopDownRelabeling Γ Γ PUnit.{u + 1} where
  init := PUnit.unit
  rules σ _ := {(⟨σ, rfl⟩, fun _ ↦ PUnit.unit)}

theorem TopDownRelabeling.isDeterministic_id (Γ : RankedAlphabet.{u}) :
    (TopDownRelabeling.id Γ).IsDeterministic := by
  intro σ q
  simp [TopDownRelabeling.id]

theorem TopDownRelabeling.derives_id {Γ : RankedAlphabet.{u}} (s t : RankedTree Γ) :
    (TopDownRelabeling.id Γ).Derives PUnit.unit s t ↔ s = t := by
  induction s generalizing t with
  | node σ ch ih =>
    rw [(TopDownRelabeling.id Γ).derives_node_iff]
    constructor
    · rintro ⟨σ', qs, ch', hrule, hch, rfl⟩
      simp only [TopDownRelabeling.id, Finset.mem_singleton, Prod.mk.injEq] at hrule
      rcases hrule with ⟨rfl, _⟩
      unfold RankedTree.mkNodeCast
      congr 1
      funext i
      exact (ih i (ch' i)).mp (hch i)
    · rintro rfl
      refine ⟨⟨σ, rfl⟩, fun _ ↦ PUnit.unit, ch, by simp [TopDownRelabeling.id], ?_, rfl⟩
      exact fun i ↦ (ih i (ch i)).mpr rfl

theorem TopDownRelabeling.translation_id {Γ : RankedAlphabet.{u}} :
    (TopDownRelabeling.id Γ).translation = { x | x.1 = x.2 } := by
  ext ⟨s, t⟩
  exact TopDownRelabeling.derives_id s t

/-! ### Regular Look-Around and Closure Under Composition (`main.tex:485-496, 985-990`) -/

/-- A regular look-around device $U = (B, T)$: a bottom-up relabeling followed by a deterministic
top-down relabeling (`main.tex:485-496`). -/
structure LookAround (Γ Γ' : RankedAlphabet.{u}) : Type (u + 1) where
  /-- Intermediate ranked alphabet between bottom-up and top-down phases. -/
  Mid : RankedAlphabet.{u}
  /-- Bottom-up state type. -/
  BuState : Type u
  /-- Finiteness of bottom-up states. -/
  [fintypeBuState : Fintype BuState]
  /-- Decidable equality on bottom-up states. -/
  [decidableEqBuState : DecidableEq BuState]
  /-- Top-down state type. -/
  TdState : Type u
  /-- Finiteness of top-down states. -/
  [fintypeTdState : Fintype TdState]
  /-- Decidable equality on top-down states. -/
  [decidableEqTdState : DecidableEq TdState]
  /-- Bottom-up relabeling phase. -/
  bu : BottomUpRelabeling Γ Mid BuState
  /-- Deterministic top-down relabeling phase. -/
  td : TopDownRelabeling Mid Γ' TdState
  /-- Determinism of the top-down phase. -/
  td_det : td.IsDeterministic

instance LookAround.instFintypeBuState {Γ Γ' : RankedAlphabet.{u}} (U : LookAround Γ Γ') :
    Fintype U.BuState := U.fintypeBuState

instance LookAround.instDecidableEqBuState {Γ Γ' : RankedAlphabet.{u}} (U : LookAround Γ Γ') :
    DecidableEq U.BuState := U.decidableEqBuState

instance LookAround.instFintypeTdState {Γ Γ' : RankedAlphabet.{u}} (U : LookAround Γ Γ') :
    Fintype U.TdState := U.fintypeTdState

instance LookAround.instDecidableEqTdState {Γ Γ' : RankedAlphabet.{u}} (U : LookAround Γ Γ') :
    DecidableEq U.TdState := U.decidableEqTdState

/-- The translation $\tau_U = \tau_B \circ \tau_T$ realized by a look-around `U`. -/
def LookAround.translation {Γ Γ' : RankedAlphabet.{u}} (U : LookAround Γ Γ') :
    Set (RankedTree Γ × RankedTree Γ') :=
  relComp U.bu.translation U.td.translation

theorem LookAround.mem_translation {Γ Γ' : RankedAlphabet.{u}} {U : LookAround Γ Γ'}
    {s : RankedTree Γ} {t : RankedTree Γ'} :
    (s, t) ∈ U.translation ↔ ∃ m, (s, m) ∈ U.bu.translation ∧ (m, t) ∈ U.td.translation := by
  exact mem_relComp

theorem LookAround.isFunctionalRel_translation {Γ Γ' : RankedAlphabet.{u}}
    (U : LookAround Γ Γ') : IsFunctionalRel U.translation :=
  isFunctionalRel_relComp U.bu.isFunctionalRel_translation
    (U.td.isFunctionalRel_of_isDeterministic U.td_det)

/-- Identity look-around on `Γ`. -/
def LookAround.id (Γ : RankedAlphabet.{u}) : LookAround Γ Γ where
  Mid := Γ
  BuState := PUnit.{u + 1}
  TdState := PUnit.{u + 1}
  bu := BottomUpRelabeling.id Γ
  td := TopDownRelabeling.id Γ
  td_det := TopDownRelabeling.isDeterministic_id Γ

theorem LookAround.translation_id {Γ : RankedAlphabet.{u}} :
    (LookAround.id Γ).translation = { x | x.1 = x.2 } := by
  ext ⟨s, t⟩
  simp only [LookAround.translation, LookAround.id, mem_relComp,
    BottomUpRelabeling.translation_id, TopDownRelabeling.translation_id, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨s, rfl, rfl⟩

/-- Intermediate alphabet for composing two look-arounds `U₁` and `U₂`. -/
private abbrev compLookAroundMid {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) : RankedAlphabet.{u} where
  Sym := (σ₁ : U₁.Mid.Sym) × (Fin (U₁.Mid.rank σ₁) → (U₁.TdState → Option U₂.BuState))
  rank p := U₁.Mid.rank p.1

/-- Bottom-up summary step for composing `U₁.td` and `U₂.bu`. -/
private noncomputable def compSummaryStep {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃)
    (σ₁ : U₁.Mid.Sym) (gs : Fin (U₁.Mid.rank σ₁) → (U₁.TdState → Option U₂.BuState))
    (q₁ : U₁.TdState) :
    Option (U₂.BuState × { σ₃ : U₂.Mid.Sym // U₂.Mid.rank σ₃ = U₁.Mid.rank σ₁ } ×
      (Fin (U₁.Mid.rank σ₁) → U₁.TdState)) :=
  match U₁.td.detRule σ₁ q₁ with
  | none => none
  | some (σ₂, qs₁) =>
    let childStates := fun i ↦ gs i (qs₁ i)
    if h : ∀ i, (childStates i).isSome then
      match U₂.bu.transition σ₂.1 (fun i ↦ (childStates (Fin.cast σ₂.2 i)).get (h _)) with
      | none => none
      | some (p₂, σ₃) => some (p₂, ⟨σ₃.1, σ₃.2.trans σ₂.2⟩, qs₁)
    else
      none

private noncomputable def compLookAroundBu {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) :
    BottomUpRelabeling Γ₁ (compLookAroundMid U₁ U₂)
      (U₁.BuState × (U₁.TdState → Option U₂.BuState)) where
  final := by
    classical
    exact Finset.univ.filter fun x ↦
      x.1 ∈ U₁.bu.final ∧ ∃ p₂ ∈ U₂.bu.final, x.2 U₁.td.init = some p₂
  transition σ₀ ch :=
    match U₁.bu.transition σ₀ (fun i ↦ (ch i).1) with
    | none => none
    | some (p₁, σ₁) =>
      let gs : Fin (U₁.Mid.rank σ₁.1) → (U₁.TdState → Option U₂.BuState) :=
        fun i ↦ (ch (Fin.cast σ₁.2 i)).2
      let g : U₁.TdState → Option U₂.BuState :=
        fun q₁ ↦ (compSummaryStep U₁ U₂ σ₁.1 gs q₁).map Prod.fst
      some ((p₁, g), ⟨⟨σ₁.1, gs⟩, σ₁.2⟩)

private noncomputable def compLookAroundTd {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) :
    TopDownRelabeling (compLookAroundMid U₁ U₂) Γ₃ (U₁.TdState × U₂.TdState) where
  init := (U₁.td.init, U₂.td.init)
  rules
    | ⟨σ₁, gs⟩, (q₁, q₂) =>
      match compSummaryStep U₁ U₂ σ₁ gs q₁ with
      | none => ∅
      | some (_, σ₃, qs₁) =>
        match U₂.td.detRule σ₃.1 q₂ with
        | none => ∅
        | some (σ₄, qs₂) =>
          {(⟨σ₄.1, σ₄.2.trans σ₃.2⟩, fun i ↦ (qs₁ i, qs₂ (Fin.cast σ₃.2.symm i)))}

private theorem compLookAroundTd_det {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) :
    (compLookAroundTd U₁ U₂).IsDeterministic := by
  intro ⟨σ₁, gs⟩ ⟨q₁, q₂⟩
  dsimp only [compLookAroundTd]
  cases compSummaryStep U₁ U₂ σ₁ gs q₁ with
  | none => simp
  | some v =>
    rcases v with ⟨_, σ₃, qs₁⟩
    dsimp only
    cases U₂.td.detRule σ₃.1 q₂ with
    | none => simp
    | some w =>
      rcases w with ⟨σ₄, qs₂⟩
      simp only [Finset.card_singleton, le_refl]

/-- Composition of two look-arounds into a single look-around
(Engelfriet 1977 Theorem 2.6; Baker 1978 Theorem 1; `main.tex:985-990`). -/
noncomputable def LookAround.comp {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) : LookAround Γ₁ Γ₃ where
  Mid := compLookAroundMid U₁ U₂
  BuState := U₁.BuState × (U₁.TdState → Option U₂.BuState)
  TdState := U₁.TdState × U₂.TdState
  bu := compLookAroundBu U₁ U₂
  td := compLookAroundTd U₁ U₂
  td_det := compLookAroundTd_det U₁ U₂

private theorem compLookAround_bu_spec {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) (s : RankedTree Γ₁) :
    (∀ p₁ g sHat, (compLookAroundBu U₁ U₂).eval s = some ((p₁, g), sHat) →
      ∃ s₁, U₁.bu.eval s = some (p₁, s₁) ∧
        (∀ q₁ p₂, g q₁ = some p₂ ↔
          ∃ s₂ s₃, U₁.td.Derives q₁ s₁ s₂ ∧ U₂.bu.eval s₂ = some (p₂, s₃)) ∧
        (∀ q₁ q₂ s₂ p₂ s₃ s₄,
          U₁.td.Derives q₁ s₁ s₂ → U₂.bu.eval s₂ = some (p₂, s₃) →
          ((compLookAroundTd U₁ U₂).Derives (q₁, q₂) sHat s₄ ↔
            U₂.td.Derives q₂ s₃ s₄))) ∧
    (∀ p₁ s₁, U₁.bu.eval s = some (p₁, s₁) →
      ∃ g sHat, (compLookAroundBu U₁ U₂).eval s = some ((p₁, g), sHat)) := by
  induction s with
  | node σ₀ ch ih =>
    constructor
    · intro p₁ g sHat heval
      rw [← BottomUpRelabeling.derives_iff_eval, BottomUpRelabeling.derives_node_iff] at heval
      rcases heval with ⟨ps, chHat, σHat, hch, htr, rfl⟩
      simp only [compLookAroundBu] at htr
      cases htr₁ : U₁.bu.transition σ₀ (fun i ↦ (ps i).1) with
      | none => rw [htr₁] at htr; cases htr
      | some r₁ =>
        rw [htr₁] at htr
        rcases r₁ with ⟨p₁', σ₁⟩
        rcases Prod.mk.inj (Option.some.inj htr) with ⟨hpEq, hσEq⟩
        rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
        have hchEval : ∀ i, (compLookAroundBu U₁ U₂).eval (ch i) = some (ps i, chHat i) :=
          fun i ↦ ((compLookAroundBu U₁ U₂).derives_iff_eval _ _ _).mp (hch i)
        have hih : ∀ i, ∃ s₁i, U₁.bu.eval (ch i) = some ((ps i).1, s₁i) ∧
            (∀ q₁ p₂, (ps i).2 q₁ = some p₂ ↔
              ∃ s₂ s₃, U₁.td.Derives q₁ s₁i s₂ ∧ U₂.bu.eval s₂ = some (p₂, s₃)) ∧
            (∀ q₁ q₂ s₂ p₂ s₃ s₄,
              U₁.td.Derives q₁ s₁i s₂ → U₂.bu.eval s₂ = some (p₂, s₃) →
              ((compLookAroundTd U₁ U₂).Derives (q₁, q₂) (chHat i) s₄ ↔
                U₂.td.Derives q₂ s₃ s₄)) :=
          fun i ↦ (ih i).1 (ps i).1 (ps i).2 (chHat i) (hchEval i)
        choose ch₁ hch₁Eval hch₁Map hch₁Td using hih
        let s₁ : RankedTree U₁.Mid := RankedTree.mkNodeCast σ₁.1 σ₁.2 ch₁
        have hs₁Eval : U₁.bu.eval (.node σ₀ ch) = some (p₁', s₁) := by
          rw [← BottomUpRelabeling.derives_iff_eval]
          exact BottomUpRelabeling.Derives.node
            (fun i ↦ (U₁.bu.derives_iff_eval _ _ _).mpr (hch₁Eval i)) htr₁
        let gs : Fin (U₁.Mid.rank σ₁.1) → (U₁.TdState → Option U₂.BuState) :=
          fun i ↦ (ps (Fin.cast σ₁.2 i)).2
        have hStep : ∀ q₁ p₂ σ₃ qs₁,
            compSummaryStep U₁ U₂ σ₁.1 gs q₁ = some (p₂, σ₃, qs₁) ↔
            ∃ (σ₂ : { τ : Γ₂.Sym // Γ₂.rank τ = U₁.Mid.rank σ₁.1 })
              (ch₂ : Fin (U₁.Mid.rank σ₁.1) → RankedTree Γ₂)
              (ps₂ : Fin (U₁.Mid.rank σ₁.1) → U₂.BuState)
              (ch₃ : Fin (U₁.Mid.rank σ₁.1) → RankedTree U₂.Mid),
              (σ₂, qs₁) ∈ U₁.td.rules σ₁.1 q₁ ∧
              (∀ i, U₁.td.Derives (qs₁ i) (ch₁ (Fin.cast σ₁.2 i)) (ch₂ i)) ∧
              (∀ i, U₂.bu.eval (ch₂ i) = some (ps₂ i, ch₃ i)) ∧
              U₂.bu.transition σ₂.1 (fun i ↦ ps₂ (Fin.cast σ₂.2 i)) =
                some (p₂, ⟨σ₃.1, σ₃.2.trans σ₂.2.symm⟩) := by
          intro q₁ p₂ σ₃ qs₁
          simp only [compSummaryStep]
          constructor
          · intro hcs
            cases htd : U₁.td.detRule σ₁.1 q₁ with
            | none => rw [htd] at hcs; cases hcs
            | some rtd =>
              rw [htd] at hcs
              rcases rtd with ⟨σ₂, qs₁'⟩
              dsimp only at hcs
              split_ifs at hcs with hall
              cases hbu₂ : U₂.bu.transition σ₂.1
                  (fun i ↦ (gs (Fin.cast σ₂.2 i) (qs₁' (Fin.cast σ₂.2 i))).get (hall _)) with
              | none => rw [hbu₂] at hcs; cases hcs
              | some rbu₂ =>
                rw [hbu₂] at hcs
                rcases rbu₂ with ⟨p₂', σ₃'⟩
                rcases Prod.mk.inj (Option.some.inj hcs) with ⟨rfl, hrest⟩
                rcases Prod.mk.inj hrest with ⟨hσ₃eq, rfl⟩
                have hrule := (U₁.td.detRule_eq_some_iff U₁.td_det σ₁.1 q₁ _).mp htd
                have hchild : ∀ i, ∃ s₂ s₃,
                    U₁.td.Derives (qs₁' i) (ch₁ (Fin.cast σ₁.2 i)) s₂ ∧
                    U₂.bu.eval s₂ = some ((gs i (qs₁' i)).get (hall i), s₃) := by
                  intro i
                  exact (hch₁Map (Fin.cast σ₁.2 i) (qs₁' i) _).mp (Option.some_get (hall i)).symm
                choose ch₂ ch₃ hch₂ hch₃ using hchild
                refine ⟨σ₂, ch₂, fun i ↦ (gs i (qs₁' i)).get (hall i), ch₃,
                  hrule, hch₂, hch₃, ?_⟩
                have hσ₃val : σ₃.1 = σ₃'.1 := (Subtype.mk.inj hσ₃eq).symm
                have hsub : (⟨σ₃.1, σ₃.2.trans σ₂.2.symm⟩ :
                    { τ : U₂.Mid.Sym // U₂.Mid.rank τ = Γ₂.rank σ₂.1 }) = σ₃' :=
                  Subtype.ext hσ₃val
                rw [hsub]
                exact hbu₂
          · rintro ⟨σ₂, ch₂, ps₂, ch₃, hrule, hch₂, hch₃, hbu₂⟩
            have htd := (U₁.td.detRule_eq_some_iff U₁.td_det σ₁.1 q₁ _).mpr hrule
            rw [htd]
            dsimp only
            have hgs : ∀ i, gs i (qs₁ i) = some (ps₂ i) := fun i ↦
              (hch₁Map (Fin.cast σ₁.2 i) (qs₁ i) (ps₂ i)).mpr ⟨ch₂ i, ch₃ i, hch₂ i, hch₃ i⟩
            have hall : ∀ i, (gs i (qs₁ i)).isSome := fun i ↦ by rw [hgs i]; rfl
            rw [dite_eq_left_of_eq_true (eq_true hall)]
            have harg : (fun i ↦ (gs (Fin.cast σ₂.2 i) (qs₁ (Fin.cast σ₂.2 i))).get
                (hall (Fin.cast σ₂.2 i))) = fun i ↦ ps₂ (Fin.cast σ₂.2 i) :=
              funext fun i ↦ option_get_eq_of_eq_some (hgs _) (hall _)
            rw [harg, hbu₂]
        refine ⟨s₁, hs₁Eval, ?_, ?_⟩
        · intro q₁ p₂
          constructor
          · intro hg
            change Option.map Prod.fst (compSummaryStep U₁ U₂ σ₁.1 gs q₁) = some p₂ at hg
            cases hcs : compSummaryStep U₁ U₂ σ₁.1 gs q₁ with
            | none => rw [hcs] at hg; cases hg
            | some v =>
              rcases v with ⟨p₂', σ₃, qs₁⟩
              rw [hcs] at hg
              have hp₂eq : p₂' = p₂ := Option.some.inj hg
              subst hp₂eq
              rcases (hStep q₁ p₂' σ₃ qs₁).mp hcs with
                ⟨σ₂, ch₂, ps₂, ch₃, hrule, hch₂, hch₃, hbu₂⟩
              refine ⟨RankedTree.mkNodeCast σ₂.1 σ₂.2 ch₂,
                RankedTree.mkNodeCast σ₃.1 σ₃.2 ch₃, ?_, ?_⟩
              · exact TopDownRelabeling.Derives.node hrule hch₂
              · rw [← BottomUpRelabeling.derives_iff_eval]
                have hd := BottomUpRelabeling.Derives.node
                  (ch := fun i ↦ ch₂ (Fin.cast σ₂.2 i))
                  (ps := fun i ↦ ps₂ (Fin.cast σ₂.2 i))
                  (ch' := fun i ↦ ch₃ (Fin.cast σ₂.2 i))
                  (fun i ↦ (U₂.bu.derives_iff_eval _ _ _).mpr (hch₃ _)) hbu₂
                have hcast : RankedTree.mkNodeCast σ₃.1 (σ₃.2.trans σ₂.2.symm)
                    (fun i ↦ ch₃ (Fin.cast σ₂.2 i)) = RankedTree.mkNodeCast σ₃.1 σ₃.2 ch₃ := rfl
                rw [hcast] at hd
                exact hd
          · rintro ⟨s₂, s₃, htd₁, hbu₂⟩
            dsimp only [s₁, RankedTree.mkNodeCast] at htd₁
            rcases (U₁.td.derives_node_iff _ _ _ _).mp htd₁ with ⟨σ₂, qs₁, ch₂, hrule, hch₂, rfl⟩
            rw [← BottomUpRelabeling.derives_iff_eval] at hbu₂
            dsimp only [RankedTree.mkNodeCast] at hbu₂
            rcases (U₂.bu.derives_node_iff _ _ _ _).mp hbu₂ with ⟨ps₂', ch₃', σ₃', hch₃, htr₂, rfl⟩
            have hch₃Eval : ∀ i, U₂.bu.eval (ch₂ i) =
                some (ps₂' (Fin.cast σ₂.2.symm i), ch₃' (Fin.cast σ₂.2.symm i)) := by
              intro i
              have hi := (U₂.bu.derives_iff_eval _ _ _).mp (hch₃ (Fin.cast σ₂.2.symm i))
              have hci : Fin.cast σ₂.2 (Fin.cast σ₂.2.symm i) = i := by ext; rfl
              rwa [hci] at hi
            have htr₂' : U₂.bu.transition σ₂.1
                (fun i ↦ ps₂' (Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i))) =
                some (p₂, ⟨σ₃'.1, (σ₃'.2.trans σ₂.2).trans σ₂.2.symm⟩) := by
              have hfun : (fun i ↦ ps₂' (Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i))) = ps₂' := by
                funext i
                have hci : Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i) = i := by ext; rfl
                rw [hci]
              rw [hfun]
              exact htr₂
            have hcs := (hStep q₁ p₂ ⟨σ₃'.1, σ₃'.2.trans σ₂.2⟩ qs₁).mpr
              ⟨σ₂, ch₂, fun i ↦ ps₂' (Fin.cast σ₂.2.symm i),
                fun i ↦ ch₃' (Fin.cast σ₂.2.symm i), hrule, hch₂, hch₃Eval, htr₂'⟩
            change Option.map Prod.fst (compSummaryStep U₁ U₂ σ₁.1 gs q₁) = some p₂
            rw [hcs]
            rfl
        · intro q₁ q₂ s₂ p₂ s₃ s₄ htd₁ hbu₂
          dsimp only [s₁, RankedTree.mkNodeCast] at htd₁
          rcases (U₁.td.derives_node_iff _ _ _ _).mp htd₁ with ⟨σ₂, qs₁, ch₂, hrule₁, hch₂, rfl⟩
          rw [← BottomUpRelabeling.derives_iff_eval] at hbu₂
          dsimp only [RankedTree.mkNodeCast] at hbu₂
          rcases (U₂.bu.derives_node_iff _ _ _ _).mp hbu₂ with ⟨ps₂', ch₃', σ₃', hch₃, htr₂, rfl⟩
          have hch₃Eval : ∀ i, U₂.bu.eval (ch₂ i) =
              some (ps₂' (Fin.cast σ₂.2.symm i), ch₃' (Fin.cast σ₂.2.symm i)) := by
            intro i
            have hi := (U₂.bu.derives_iff_eval _ _ _).mp (hch₃ (Fin.cast σ₂.2.symm i))
            have hci : Fin.cast σ₂.2 (Fin.cast σ₂.2.symm i) = i := by ext; rfl
            rwa [hci] at hi
          have htr₂' : U₂.bu.transition σ₂.1
              (fun i ↦ ps₂' (Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i))) =
              some (p₂, ⟨σ₃'.1, (σ₃'.2.trans σ₂.2).trans σ₂.2.symm⟩) := by
            have hfun : (fun i ↦ ps₂' (Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i))) = ps₂' := by
              funext i
              have hci : Fin.cast σ₂.2.symm (Fin.cast σ₂.2 i) = i := by ext; rfl
              rw [hci]
            rw [hfun]
            exact htr₂
          have hcs := (hStep q₁ p₂ ⟨σ₃'.1, σ₃'.2.trans σ₂.2⟩ qs₁).mpr
            ⟨σ₂, ch₂, fun i ↦ ps₂' (Fin.cast σ₂.2.symm i),
              fun i ↦ ch₃' (Fin.cast σ₂.2.symm i), hrule₁, hch₂, hch₃Eval, htr₂'⟩
          have hcastHat : RankedTree.mkNodeCast σHat.1 σHat.2 chHat =
              RankedTree.mkNodeCast (⟨σ₁.1, gs⟩ : (compLookAroundMid U₁ U₂).Sym) σ₁.2 chHat := by
            cases hσEq; rfl
          rw [hcastHat]
          constructor
          · intro hcomp
            rcases ((compLookAroundTd U₁ U₂).derives_node_iff _ _ _ _).mp hcomp with
              ⟨σ₄', qsComp, ch₄', hrComp, hchComp, rfl⟩
            simp only [compLookAroundTd, hcs] at hrComp
            cases htd₂ : U₂.td.detRule σ₃'.1 q₂ with
            | none => rw [htd₂] at hrComp; simp at hrComp
            | some rtd₂ =>
              rw [htd₂] at hrComp
              dsimp only at hrComp
              rcases rtd₂ with ⟨σ₄, qs₂⟩
              rw [Finset.mem_singleton] at hrComp
              rcases Prod.mk.inj hrComp with ⟨hσ₄eq, hqsEq⟩
              have hrule₂ := (U₂.td.detRule_eq_some_iff U₂.td_det σ₃'.1 q₂ _).mp htd₂
              have hch₄ : ∀ i : Fin (U₂.Mid.rank σ₃'.1),
                  U₂.td.Derives (qs₂ i) (ch₃' (Fin.cast σ₃'.2 i))
                    (ch₄' (Fin.cast (σ₃'.2.trans σ₂.2) i)) := by
                intro i
                have hci := hchComp (Fin.cast (σ₃'.2.trans σ₂.2) i)
                rw [hqsEq] at hci
                dsimp only at hci
                have hcast2 : Fin.cast (σ₃'.2.trans σ₂.2).symm
                    (Fin.cast (σ₃'.2.trans σ₂.2) i) = i := by ext; rfl
                rw [hcast2] at hci
                have htdEq := hch₁Td (Fin.cast σ₁.2 (Fin.cast (σ₃'.2.trans σ₂.2) i))
                  (qs₁ (Fin.cast (σ₃'.2.trans σ₂.2) i)) (qs₂ i)
                  (ch₂ (Fin.cast (σ₃'.2.trans σ₂.2) i))
                  (ps₂' (Fin.cast σ₃'.2 i)) (ch₃' (Fin.cast σ₃'.2 i))
                  (ch₄' (Fin.cast (σ₃'.2.trans σ₂.2) i))
                  (hch₂ _)
                  (by
                    have := hch₃Eval (Fin.cast (σ₃'.2.trans σ₂.2) i)
                    have hcast3 : Fin.cast σ₂.2.symm (Fin.cast (σ₃'.2.trans σ₂.2) i) =
                        Fin.cast σ₃'.2 i := by ext; rfl
                    rwa [hcast3] at this)
                exact htdEq.mp hci
              have hd := TopDownRelabeling.Derives.node hrule₂ hch₄
              have htreeEq : RankedTree.mkNodeCast σ₄.1 σ₄.2
                  (fun i ↦ ch₄' (Fin.cast (σ₃'.2.trans σ₂.2) i)) =
                  RankedTree.mkNodeCast σ₄'.1 σ₄'.2 ch₄' := by
                have hσ₄v : σ₄'.1 = σ₄.1 := Subtype.mk.inj hσ₄eq
                rcases σ₄' with ⟨s₄', hs₄'⟩
                rcases σ₄ with ⟨s₄, hs₄⟩
                dsimp only at hσ₄v
                subst hσ₄v
                rfl
              rw [htreeEq] at hd
              exact hd
          · intro htd₂
            rcases (U₂.td.derives_node_iff _ _ _ _).mp htd₂ with
              ⟨σ₄, qs₂, ch₄, hrule₂, hch₄, rfl⟩
            have hdet₂ := (U₂.td.detRule_eq_some_iff U₂.td_det σ₃'.1 q₂ _).mpr hrule₂
            have hrComp : (⟨σ₄.1, σ₄.2.trans (σ₃'.2.trans σ₂.2)⟩,
                fun i ↦ (qs₁ i, qs₂ (Fin.cast (σ₃'.2.trans σ₂.2).symm i))) ∈
                (compLookAroundTd U₁ U₂).rules ⟨σ₁.1, gs⟩ (q₁, q₂) := by
              dsimp only [compLookAroundTd]
              rw [hcs]
              dsimp only
              rw [hdet₂]
              exact Finset.mem_singleton_self _
            have hchComp : ∀ i : Fin (U₁.Mid.rank σ₁.1),
                (compLookAroundTd U₁ U₂).Derives
                  (qs₁ i, qs₂ (Fin.cast (σ₃'.2.trans σ₂.2).symm i))
                  (chHat (Fin.cast σ₁.2 i))
                  (ch₄ (Fin.cast (σ₃'.2.trans σ₂.2).symm i)) := by
              intro i
              have htdEq := hch₁Td (Fin.cast σ₁.2 i)
                (qs₁ i) (qs₂ (Fin.cast (σ₃'.2.trans σ₂.2).symm i))
                (ch₂ i)
                (ps₂' (Fin.cast σ₂.2.symm i))
                (ch₃' (Fin.cast σ₂.2.symm i))
                (ch₄ (Fin.cast (σ₃'.2.trans σ₂.2).symm i))
                (hch₂ i) (hch₃Eval i)
              have hci := hch₄ (Fin.cast (σ₃'.2.trans σ₂.2).symm i)
              have hcast : Fin.cast σ₃'.2 (Fin.cast (σ₃'.2.trans σ₂.2).symm i) =
                  Fin.cast σ₂.2.symm i := by ext; rfl
              rw [hcast] at hci
              exact htdEq.mpr hci
            have hd := TopDownRelabeling.Derives.node hrComp hchComp
            have htreeEq : RankedTree.mkNodeCast σ₄.1 (σ₄.2.trans (σ₃'.2.trans σ₂.2))
                (fun i ↦ ch₄ (Fin.cast (σ₃'.2.trans σ₂.2).symm i)) =
                RankedTree.mkNodeCast σ₄.1 σ₄.2 ch₄ := rfl
            rw [htreeEq] at hd
            exact hd
    · intro p₁ s₁ heval₁
      rw [← BottomUpRelabeling.derives_iff_eval, BottomUpRelabeling.derives_node_iff] at heval₁
      rcases heval₁ with ⟨ps₁, ch₁, σ₁, hch₁, htr₁, rfl⟩
      have hih : ∀ i, ∃ g sHat,
          (compLookAroundBu U₁ U₂).eval (ch i) = some ((ps₁ i, g), sHat) :=
        fun i ↦ (ih i).2 (ps₁ i) (ch₁ i) ((U₁.bu.derives_iff_eval _ _ _).mp (hch₁ i))
      choose gsHat chHat hchHat using hih
      let gs : Fin (U₁.Mid.rank σ₁.1) → (U₁.TdState → Option U₂.BuState) :=
        fun i ↦ gsHat (Fin.cast σ₁.2 i)
      let g : U₁.TdState → Option U₂.BuState :=
        fun q₁ ↦ (compSummaryStep U₁ U₂ σ₁.1 gs q₁).map Prod.fst
      let σHat : { τ : (compLookAroundMid U₁ U₂).Sym //
          (compLookAroundMid U₁ U₂).rank τ = Γ₁.rank σ₀ } := ⟨⟨σ₁.1, gs⟩, σ₁.2⟩
      refine ⟨g, RankedTree.mkNodeCast σHat.1 σHat.2 chHat, ?_⟩
      rw [← BottomUpRelabeling.derives_iff_eval]
      refine BottomUpRelabeling.Derives.node (ps := fun i ↦ (ps₁ i, gsHat i))
        (p := (p₁, g)) (σ' := σHat)
        (fun i ↦ ((compLookAroundBu U₁ U₂).derives_iff_eval _ _ _).mpr (hchHat i)) ?_
      simp [compLookAroundBu, htr₁, g, gs, σHat]

/-- Look-arounds are closed under composition
(Engelfriet 1977 Theorem 2.6; Baker 1978 Theorem 1; `main.tex:985-990`). -/
theorem LookAround.translation_comp {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}}
    (U₁ : LookAround Γ₁ Γ₂) (U₂ : LookAround Γ₂ Γ₃) :
    (U₁.comp U₂).translation = relComp U₁.translation U₂.translation := by
  classical
  ext ⟨s, t⟩
  have hcompL : (s, t) ∈ (U₁.comp U₂).translation ↔
      ∃ sHat, (∃ p ∈ (compLookAroundBu U₁ U₂).final,
        (compLookAroundBu U₁ U₂).Derives s p sHat) ∧
        (compLookAroundTd U₁ U₂).Derives (U₁.td.init, U₂.td.init) sHat t := by
    simp only [LookAround.translation, LookAround.comp, mem_relComp,
      BottomUpRelabeling.translation, TopDownRelabeling.translation, Set.mem_ofPred_eq]
    rfl
  rw [hcompL]
  simp only [LookAround.translation, mem_relComp, BottomUpRelabeling.translation,
    TopDownRelabeling.translation, Set.mem_ofPred_eq, BottomUpRelabeling.derives_iff_eval]
  constructor
  · rintro ⟨sHat, ⟨⟨p₁, g⟩, hfin, heval⟩, htd⟩
    dsimp only [compLookAroundBu] at hfin
    rw [Finset.mem_filter] at hfin
    rcases hfin.2 with ⟨hp₁, p₂, hp₂, hg⟩
    rcases (compLookAround_bu_spec U₁ U₂ s).1 p₁ g sHat heval with ⟨s₁, hs₁, hmap, htdSpec⟩
    rcases (hmap U₁.td.init p₂).mp hg with ⟨s₂, s₃, htd₁, hbu₂⟩
    have htd₂ := (htdSpec U₁.td.init U₂.td.init s₂ p₂ s₃ t htd₁ hbu₂).mp htd
    exact ⟨s₂, ⟨s₁, ⟨p₁, hp₁, hs₁⟩, htd₁⟩, ⟨s₃, ⟨p₂, hp₂, hbu₂⟩, htd₂⟩⟩
  · rintro ⟨s₂, ⟨s₁, ⟨p₁, hp₁, hs₁⟩, htd₁⟩, ⟨s₃, ⟨p₂, hp₂, hbu₂⟩, htd₂⟩⟩
    rcases (compLookAround_bu_spec U₁ U₂ s).2 p₁ s₁ hs₁ with ⟨g, sHat, heval⟩
    rcases (compLookAround_bu_spec U₁ U₂ s).1 p₁ g sHat heval with ⟨s₁', hs₁', hmap, htdSpec⟩
    have hs₁Eq : s₁' = s₁ := by
      rw [hs₁] at hs₁'
      exact (Prod.mk.inj (Option.some.inj hs₁')).2.symm
    subst hs₁Eq
    have hg : g U₁.td.init = some p₂ := (hmap U₁.td.init p₂).mpr ⟨s₂, s₃, htd₁, hbu₂⟩
    have htd := (htdSpec U₁.td.init U₂.td.init s₂ p₂ s₃ t htd₁ hbu₂).mpr htd₂
    refine ⟨sHat, ⟨(p₁, g), ?_, heval⟩, htd⟩
    dsimp only [compLookAroundBu]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp₁, p₂, hp₂, hg⟩

/-! ### Regular Preimages Under Relabelings and Look-Around -/

/-- Inverse image of a deterministic bottom-up tree automaton under a deterministic top-down
relabeling. -/
noncomputable def BottomUpTreeAutomaton.preimageTopDown {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P Q : Type u} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : BottomUpTreeAutomaton Γ₂ P) (T : TopDownRelabeling Γ₁ Γ₂ Q) :
    BottomUpTreeAutomaton Γ₁ (Q → Option P) where
  final := by
    classical
    exact Finset.univ.filter fun g ↦ ∃ p ∈ M.final, g T.init = some p
  transition σ gs :=
    some fun q ↦
      match T.detRule σ q with
      | none => none
      | some (σ', qs) =>
        if h : ∀ i, (gs i (qs i)).isSome then
          M.transition σ'.1 fun i ↦ (gs (Fin.cast σ'.2 i) (qs (Fin.cast σ'.2 i))).get (h _)
        else
          none

private theorem BottomUpTreeAutomaton.eval_preimageTopDown {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P Q : Type u} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : BottomUpTreeAutomaton Γ₂ P) (T : TopDownRelabeling Γ₁ Γ₂ Q) (hdet : T.IsDeterministic)
    (s : RankedTree Γ₁) :
    ∃ g : Q → Option P,
      (M.preimageTopDown T).eval s = some g ∧
      ∀ q p, g q = some p ↔ ∃ t, T.Derives q s t ∧ M.eval t = some p := by
  induction s with
  | node σ ch ih =>
    choose gs hgsEval hgsSpec using ih
    let g : Q → Option P := fun q ↦
      match T.detRule σ q with
      | none => none
      | some (σ', qs) =>
        if h : ∀ i, (gs i (qs i)).isSome then
          M.transition σ'.1 fun i ↦ (gs (Fin.cast σ'.2 i) (qs (Fin.cast σ'.2 i))).get (h _)
        else
          none
    refine ⟨g, ?_, ?_⟩
    · rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
      exact ⟨gs, hgsEval, rfl⟩
    · intro q p
      simp only [g]
      constructor
      · intro hgp
        cases htd : T.detRule σ q with
        | none => rw [htd] at hgp; cases hgp
        | some r =>
          rw [htd] at hgp
          rcases r with ⟨σ', qs⟩
          dsimp only at hgp
          split_ifs at hgp with hall
          have hrule := (T.detRule_eq_some_iff hdet σ q _).mp htd
          have hch : ∀ i, ∃ t, T.Derives (qs i) (ch i) t ∧
              M.eval t = some ((gs i (qs i)).get (hall i)) :=
            fun i ↦ (hgsSpec i (qs i) _).mp (Option.some_get (hall i)).symm
          choose ch' hchTd hchEval using hch
          refine ⟨RankedTree.mkNodeCast σ'.1 σ'.2 ch',
            TopDownRelabeling.Derives.node hrule hchTd, ?_⟩
          unfold RankedTree.mkNodeCast
          rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
          exact ⟨fun i ↦ (gs (Fin.cast σ'.2 i) (qs (Fin.cast σ'.2 i))).get (hall _),
            fun i ↦ hchEval _, hgp⟩
      · rintro ⟨t, htd, heval⟩
        cases htd with
        | node hrule hchTd =>
          rename_i σ' qs ch'
          unfold RankedTree.mkNodeCast at heval
          rw [BottomUpTreeAutomaton.eval_node_eq_some_iff] at heval
          rcases heval with ⟨ps, hpsEval, htr⟩
          have hdetEq := (T.detRule_eq_some_iff hdet σ q _).mpr hrule
          rw [hdetEq]
          dsimp only
          have hgsEq : ∀ i, gs i (qs i) = some (ps (Fin.cast σ'.2.symm i)) := by
            intro i
            refine (hgsSpec i (qs i) _).mpr ⟨ch' i, hchTd i, ?_⟩
            have hi := hpsEval (Fin.cast σ'.2.symm i)
            have hci : Fin.cast σ'.2 (Fin.cast σ'.2.symm i) = i := by ext; rfl
            rwa [hci] at hi
          have hall : ∀ i, (gs i (qs i)).isSome := fun i ↦ by rw [hgsEq i]; rfl
          rw [dite_eq_left_of_eq_true (eq_true hall)]
          have hfun : (fun i ↦ (gs (Fin.cast σ'.2 i) (qs (Fin.cast σ'.2 i))).get
              (hall (Fin.cast σ'.2 i))) = ps := by
            funext i
            have hgi := option_get_eq_of_eq_some (hgsEq (Fin.cast σ'.2 i)) (hall _)
            have hci : Fin.cast σ'.2.symm (Fin.cast σ'.2 i) = i := by ext; rfl
            rwa [hci] at hgi
          rw [hfun, htr]

theorem BottomUpTreeAutomaton.lang_preimageTopDown {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P Q : Type u} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : BottomUpTreeAutomaton Γ₂ P) (T : TopDownRelabeling Γ₁ Γ₂ Q) (hdet : T.IsDeterministic) :
    (M.preimageTopDown T).lang = { s | ∃ t, (s, t) ∈ T.translation ∧ t ∈ M.lang } := by
  classical
  ext s
  rcases M.eval_preimageTopDown T hdet s with ⟨g, hgeval, hgspec⟩
  simp only [BottomUpTreeAutomaton.lang, TopDownRelabeling.translation, Set.mem_ofPred_eq,
    hgeval, Option.some.injEq]
  constructor
  · rintro ⟨g', hg'fin, rfl⟩
    simp only [BottomUpTreeAutomaton.preimageTopDown, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg'fin
    rcases hg'fin with ⟨p, hp, hgp⟩
    rcases (hgspec T.init p).mp hgp with ⟨t, htd, heval⟩
    exact ⟨t, htd, p, hp, heval⟩
  · rintro ⟨t, htd, p, hp, heval⟩
    refine ⟨g, ?_, rfl⟩
    simp only [BottomUpTreeAutomaton.preimageTopDown, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, (hgspec T.init p).mpr ⟨t, htd, heval⟩⟩

/-- Inverse image of a deterministic bottom-up tree automaton under a bottom-up relabeling. -/
def BottomUpTreeAutomaton.preimageBottomUp {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P₁ P₂ : Type u} (M : BottomUpTreeAutomaton Γ₂ P₂) (B : BottomUpRelabeling Γ₁ Γ₂ P₁) :
    BottomUpTreeAutomaton Γ₁ (P₁ × P₂) where
  final := B.final ×ˢ M.final
  transition σ ps :=
    match B.transition σ (fun i ↦ (ps i).1) with
    | none => none
    | some (pB, σ') =>
      match M.transition σ'.1 (fun i ↦ (ps (Fin.cast σ'.2 i)).2) with
      | none => none
      | some pM => some (pB, pM)

private theorem BottomUpTreeAutomaton.eval_preimageBottomUp {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P₁ P₂ : Type u} (M : BottomUpTreeAutomaton Γ₂ P₂) (B : BottomUpRelabeling Γ₁ Γ₂ P₁)
    (s : RankedTree Γ₁) (pB : P₁) (pM : P₂) :
    (M.preimageBottomUp B).eval s = some (pB, pM) ↔
      ∃ t, B.eval s = some (pB, t) ∧ M.eval t = some pM := by
  induction s generalizing pB pM with
  | node σ ch ih =>
    rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
    constructor
    · rintro ⟨ps, hpsEval, htr⟩
      simp only [BottomUpTreeAutomaton.preimageBottomUp] at htr
      cases hB : B.transition σ (fun i ↦ (ps i).1) with
      | none => rw [hB] at htr; cases htr
      | some rB =>
        rw [hB] at htr
        dsimp only at htr
        rcases rB with ⟨pB', σ'⟩
        cases hM : M.transition σ'.1 (fun i ↦ (ps (Fin.cast σ'.2 i)).2) with
        | none => rw [hM] at htr; cases htr
        | some pM' =>
          rw [hM] at htr
          rcases Prod.mk.inj (Option.some.inj htr) with ⟨rfl, rfl⟩
          have hch : ∀ i, ∃ t, B.eval (ch i) = some ((ps i).1, t) ∧ M.eval t = some (ps i).2 :=
            fun i ↦ (ih i (ps i).1 (ps i).2).mp (hpsEval i)
          choose ch' hchB hchM using hch
          refine ⟨RankedTree.mkNodeCast σ'.1 σ'.2 ch', ?_, ?_⟩
          · rw [← BottomUpRelabeling.derives_iff_eval]
            exact BottomUpRelabeling.Derives.node
              (fun i ↦ (B.derives_iff_eval _ _ _).mpr (hchB i)) hB
          · unfold RankedTree.mkNodeCast
            rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
            exact ⟨fun i ↦ (ps (Fin.cast σ'.2 i)).2, fun i ↦ hchM _, hM⟩
    · rintro ⟨t, hBeval, hMeval⟩
      rw [← BottomUpRelabeling.derives_iff_eval] at hBeval
      cases hBeval with
      | node hchB hB =>
        rename_i psB ch' σ'
        unfold RankedTree.mkNodeCast at hMeval
        rw [BottomUpTreeAutomaton.eval_node_eq_some_iff] at hMeval
        rcases hMeval with ⟨psM, hpsM, hM⟩
        refine ⟨fun i ↦ (psB i, psM (Fin.cast σ'.2.symm i)), fun i ↦ ?_, ?_⟩
        · refine (ih i _ _).mpr ⟨ch' i, (B.derives_iff_eval _ _ _).mp (hchB i), ?_⟩
          have hi := hpsM (Fin.cast σ'.2.symm i)
          have hci : Fin.cast σ'.2 (Fin.cast σ'.2.symm i) = i := by ext; rfl
          rwa [hci] at hi
        · simp only [BottomUpTreeAutomaton.preimageBottomUp, hB]
          have hfun : (fun i ↦ psM (Fin.cast σ'.2.symm (Fin.cast σ'.2 i))) = psM := by
            funext i
            have hci : Fin.cast σ'.2.symm (Fin.cast σ'.2 i) = i := by ext; rfl
            rw [hci]
          rw [hfun, hM]

theorem BottomUpTreeAutomaton.lang_preimageBottomUp {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P₁ P₂ : Type u} (M : BottomUpTreeAutomaton Γ₂ P₂) (B : BottomUpRelabeling Γ₁ Γ₂ P₁) :
    (M.preimageBottomUp B).lang = { s | ∃ t, (s, t) ∈ B.translation ∧ t ∈ M.lang } := by
  ext s
  simp only [BottomUpTreeAutomaton.lang, BottomUpRelabeling.translation, Set.mem_ofPred_eq,
    BottomUpRelabeling.derives_iff_eval]
  constructor
  · rintro ⟨⟨pB, pM⟩, hfin, heval⟩
    simp only [BottomUpTreeAutomaton.preimageBottomUp, Finset.mem_product] at hfin
    rcases (M.eval_preimageBottomUp B s pB pM).mp heval with ⟨t, hB, hM⟩
    exact ⟨t, ⟨pB, hfin.1, hB⟩, ⟨pM, hfin.2, hM⟩⟩
  · rintro ⟨t, ⟨pB, hpB, hB⟩, ⟨pM, hpM, hM⟩⟩
    refine ⟨(pB, pM), ?_, (M.eval_preimageBottomUp B s pB pM).mpr ⟨t, hB, hM⟩⟩
    simp only [BottomUpTreeAutomaton.preimageBottomUp, Finset.mem_product]
    exact ⟨hpB, hpM⟩

/-- Inverse image of a deterministic bottom-up tree automaton under a look-around `U`. -/
noncomputable def BottomUpTreeAutomaton.preimageLookAround {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P : Type u} [Fintype P] [DecidableEq P]
    (M : BottomUpTreeAutomaton Γ₂ P) (U : LookAround Γ₁ Γ₂) :
    BottomUpTreeAutomaton Γ₁ (U.BuState × (U.TdState → Option P)) :=
  (M.preimageTopDown U.td).preimageBottomUp U.bu

theorem BottomUpTreeAutomaton.lang_preimageLookAround {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {P : Type u} [Fintype P] [DecidableEq P]
    (M : BottomUpTreeAutomaton Γ₂ P) (U : LookAround Γ₁ Γ₂) :
    (M.preimageLookAround U).lang = { s | ∃ t, (s, t) ∈ U.translation ∧ t ∈ M.lang } := by
  rw [BottomUpTreeAutomaton.preimageLookAround, BottomUpTreeAutomaton.lang_preimageBottomUp,
    BottomUpTreeAutomaton.lang_preimageTopDown M U.td U.td_det]
  ext s
  simp only [LookAround.translation, mem_relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hbu, t, htd, htM⟩
    exact ⟨t, ⟨m, hbu, htd⟩, htM⟩
  · rintro ⟨t, ⟨m, hbu, htd⟩, htM⟩
    exact ⟨m, hbu, t, htd, htM⟩

/-! ### Restricting the Range of a Top-Down Relabeling to a Regular Language (`main.tex:828-837`) -/

/-- Product construction restricting the range of a (nondeterministic) top-down relabeling `T`
to the regular tree language recognized by `M` (`main.tex:828-837`). -/
def TopDownRelabeling.restrictRange {Γ₁ Γ₂ : RankedAlphabet.{u}} {Q P : Type u}
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (T : TopDownRelabeling Γ₁ Γ₂ Q) (M : BottomUpTreeAutomaton Γ₂ P) :
    TopDownRelabeling Γ₁ Γ₂ (Option (Q × P)) where
  init := none
  rules σ s :=
    match s with
    | some (q, p) =>
      Finset.univ.filter fun r ↦
        ∃ (qs : Fin (Γ₁.rank σ) → Q) (ps : Fin (Γ₁.rank σ) → P),
          (r.1, qs) ∈ T.rules σ q ∧
          (∀ i, r.2 i = some (qs i, ps i)) ∧
          M.transition r.1.1 (fun i ↦ ps (Fin.cast r.1.2 i)) = some p
    | none =>
      Finset.univ.filter fun r ↦
        ∃ (p : P) (qs : Fin (Γ₁.rank σ) → Q) (ps : Fin (Γ₁.rank σ) → P),
          p ∈ M.final ∧
          (r.1, qs) ∈ T.rules σ T.init ∧
          (∀ i, r.2 i = some (qs i, ps i)) ∧
          M.transition r.1.1 (fun i ↦ ps (Fin.cast r.1.2 i)) = some p

private theorem TopDownRelabeling.derives_restrictRange_some {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {Q P : Type u} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (T : TopDownRelabeling Γ₁ Γ₂ Q) (M : BottomUpTreeAutomaton Γ₂ P)
    (q : Q) (p : P) (s : RankedTree Γ₁) (t : RankedTree Γ₂) :
    (T.restrictRange M).Derives (some (q, p)) s t ↔ T.Derives q s t ∧ M.eval t = some p := by
  induction s generalizing q p t with
  | node σ ch ih =>
    rw [(T.restrictRange M).derives_node_iff]
    constructor
    · rintro ⟨σ', cs, ch', hrule, hch, rfl⟩
      simp only [TopDownRelabeling.restrictRange, Finset.mem_filter, Finset.mem_univ,
        true_and] at hrule
      rcases hrule with ⟨qs, ps, hTrule, hcs, hMtr⟩
      have hchBoth : ∀ i, T.Derives (qs i) (ch i) (ch' i) ∧ M.eval (ch' i) = some (ps i) := by
        intro i
        have hi := hch i
        rw [hcs i] at hi
        exact (ih i (qs i) (ps i) (ch' i)).mp hi
      refine ⟨TopDownRelabeling.Derives.node hTrule (fun i ↦ (hchBoth i).1), ?_⟩
      unfold RankedTree.mkNodeCast
      rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
      exact ⟨fun i ↦ ps (Fin.cast σ'.2 i), fun i ↦ (hchBoth _).2, hMtr⟩
    · rintro ⟨hTd, hMeval⟩
      cases hTd with
      | node hTrule hchTd =>
        rename_i σ' qs ch'
        unfold RankedTree.mkNodeCast at hMeval
        rw [BottomUpTreeAutomaton.eval_node_eq_some_iff] at hMeval
        rcases hMeval with ⟨ps, hpsEval, hMtr⟩
        refine ⟨σ', fun i ↦ some (qs i, ps (Fin.cast σ'.2.symm i)), ch', ?_, ?_, rfl⟩
        · simp only [TopDownRelabeling.restrictRange, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨qs, fun i ↦ ps (Fin.cast σ'.2.symm i), hTrule, fun _ ↦ rfl, ?_⟩
          have hfun : (fun i ↦ ps (Fin.cast σ'.2.symm (Fin.cast σ'.2 i))) = ps := by
            funext i
            have hci : Fin.cast σ'.2.symm (Fin.cast σ'.2 i) = i := by ext; rfl
            rw [hci]
          rw [hfun, hMtr]
        · intro i
          refine (ih i _ _ _).mpr ⟨hchTd i, ?_⟩
          have hi := hpsEval (Fin.cast σ'.2.symm i)
          have hci : Fin.cast σ'.2 (Fin.cast σ'.2.symm i) = i := by ext; rfl
          rwa [hci] at hi

theorem TopDownRelabeling.translation_restrictRange {Γ₁ Γ₂ : RankedAlphabet.{u}}
    {Q P : Type u} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (T : TopDownRelabeling Γ₁ Γ₂ Q) (M : BottomUpTreeAutomaton Γ₂ P) :
    (T.restrictRange M).translation = { x | x ∈ T.translation ∧ x.2 ∈ M.lang } := by
  ext ⟨s, t⟩
  cases s with
  | node σ ch =>
    simp only [TopDownRelabeling.translation, BottomUpTreeAutomaton.lang, Set.mem_ofPred_eq]
    rw [(T.restrictRange M).derives_node_iff]
    constructor
    · rintro ⟨σ', cs, ch', hrule, hch, rfl⟩
      simp only [TopDownRelabeling.restrictRange, Finset.mem_filter, Finset.mem_univ,
        true_and] at hrule
      rcases hrule with ⟨p, qs, ps, hp, hTrule, hcs, hMtr⟩
      have hchBoth : ∀ i, T.Derives (qs i) (ch i) (ch' i) ∧ M.eval (ch' i) = some (ps i) := by
        intro i
        have hi := hch i
        rw [hcs i] at hi
        exact (T.derives_restrictRange_some M (qs i) (ps i) (ch i) (ch' i)).mp hi
      refine ⟨TopDownRelabeling.Derives.node hTrule (fun i ↦ (hchBoth i).1), p, hp, ?_⟩
      unfold RankedTree.mkNodeCast
      rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
      exact ⟨fun i ↦ ps (Fin.cast σ'.2 i), fun i ↦ (hchBoth _).2, hMtr⟩
    · rintro ⟨hTd, p, hp, hMeval⟩
      cases hTd with
      | node hTrule hchTd =>
        rename_i σ' qs ch'
        unfold RankedTree.mkNodeCast at hMeval
        rw [BottomUpTreeAutomaton.eval_node_eq_some_iff] at hMeval
        rcases hMeval with ⟨ps, hpsEval, hMtr⟩
        refine ⟨σ', fun i ↦ some (qs i, ps (Fin.cast σ'.2.symm i)), ch', ?_, ?_, rfl⟩
        · simp only [TopDownRelabeling.restrictRange, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨p, qs, fun i ↦ ps (Fin.cast σ'.2.symm i), hp, hTrule, fun _ ↦ rfl, ?_⟩
          have hfun : (fun i ↦ ps (Fin.cast σ'.2.symm (Fin.cast σ'.2 i))) = ps := by
            funext i
            have hci : Fin.cast σ'.2.symm (Fin.cast σ'.2 i) = i := by ext; rfl
            rw [hci]
          rw [hfun, hMtr]
        · intro i
          refine (T.derives_restrictRange_some M _ _ _ _).mpr ⟨hchTd i, ?_⟩
          have hi := hpsEval (Fin.cast σ'.2.symm i)
          have hci : Fin.cast σ'.2 (Fin.cast σ'.2.symm i) = i := by ext; rfl
          rwa [hci] at hi

end Papers.arxiv_2406_06141
