module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Foundations.Data.BitString.Hamming
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for One-Way Communication Complexity of Partial XOR Functions

This module defines the mathematical objects used throughout the formalization of
`lipics-icalp-2024-116`:
* Partial Boolean functions `PartialBoolFun n := BitString n → Option Bool`, domains `Dom`,
  undefined-input counts `undefCount`, and lifted XOR functions `xorFun`.
* Deterministic one-way communication protocols (`OneWayProtocol`, `OneWayMessageProtocol`,
  `oneWayComplexity`), two-way deterministic protocols (`TwoWayProtocol`, `twoWayComplexity`,
  plus the bridge `cslibTwoWayComplexity` using `Cslib.Communication.Protocol`), non-adaptive
  parity decision trees (`NADTProtocol`, `nadtComplexity`), and adaptive parity decision trees
  (`ParityDT`, `pdtComplexity`).
* Good shifts (`IsGoodShift`, `goodShifts`) and the total and partial `h`-induced graphs
  (`totalInducedGraph`, `partialInducedGraph`, Definition 15).
* Hypercube closed neighborhoods, open neighborhoods, vertex boundaries (Definition 1), Hales
  order and initial segments (Definition 2).
* Covering codes and direct sums (Definitions 5 and 8), and the separation family `fk` / `Fk`
  (Definition 25).
-/

public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString

/-! ### 1. Partial Boolean Functions and Lifted XOR Functions -/

/-- A partial Boolean function `f : {0, 1}^n → {0, 1, ⊥}` represented as `BitString n → Option Bool`
(`none` denotes `⊥`). -/
abbrev PartialBoolFun (n : ℕ) : Type := BitString n → Option Bool

/-- The domain `Dom(f) = f⁻¹({0, 1})` of inputs on which `f` is defined. -/
@[expose] def Dom {n : ℕ} (f : PartialBoolFun n) : Set (BitString n) :=
  {x | (f x).isSome}

/-- The finite set of inputs on which `f` is undefined (`f x = none`). -/
@[expose] def undefSet {n : ℕ} (f : PartialBoolFun n) : Finset (BitString n) :=
  Finset.univ.filter fun x => f x = none

/-- The number of inputs in `{0, 1}^n` on which `f` is undefined. -/
@[expose] def undefCount {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  (undefSet f).card

/-- The partial XOR function `F(x, y) = f(x ⊕ y)` associated to `f`. -/
@[expose] def xorFun {n : ℕ} (f : PartialBoolFun n) (x y : BitString n) : Option Bool :=
  f (x + y)

theorem fintype_card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

theorem card_bitString_univ (n : ℕ) : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by
  rw [Finset.card_univ, fintype_card_bitString]

theorem mem_dom_iff {n : ℕ} {f : PartialBoolFun n} {x : BitString n} :
    x ∈ Dom f ↔ ∃ b : Bool, f x = some b := by
  simp [Dom, Option.isSome_iff_exists]

theorem mem_undefSet_iff {n : ℕ} {f : PartialBoolFun n} {x : BitString n} :
    x ∈ undefSet f ↔ f x = none := by
  simp [undefSet]

theorem undefCount_eq_card {n : ℕ} (f : PartialBoolFun n) :
    undefCount f = (undefSet f).card := rfl

theorem undefCount_eq_zero_of_ne_none {n : ℕ} {f : PartialBoolFun n}
    (h : ∀ x : BitString n, f x ≠ none) : undefCount f = 0 := by
  rw [undefCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact h x (mem_undefSet_iff.mp hx)

theorem xorFun_apply {n : ℕ} (f : PartialBoolFun n) (x y : BitString n) :
    xorFun f x y = f (x + y) := rfl

theorem undefCount_add_dom_card {n : ℕ} (f : PartialBoolFun n) :
    undefCount f + (Finset.univ.filter fun x : BitString n => (f x).isSome).card = 2 ^ n := by
  have hnot : (Finset.univ.filter fun x : BitString n => ¬ (f x = none)) =
      Finset.univ.filter fun x : BitString n => (f x).isSome := by
    ext x
    cases hfx : f x <;> simp [hfx]
  rw [undefCount, undefSet, ← hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### 2. One-Way Communication Protocols -/

/-- A `t`-bit deterministic one-way communication protocol for inputs in `{0, 1}^n × {0, 1}^n`:
Alice sends `alice x : BitString t` and Bob outputs `bob (alice x) y : Bool`. -/
structure OneWayProtocol (n t : ℕ) where
  /-- Alice's `t`-bit message function `h : {0, 1}^n → {0, 1}^t`. -/
  alice : BitString n → BitString t
  /-- Bob's output function `φ : {0, 1}^t × {0, 1}^n → {0, 1}`. -/
  bob : BitString t → BitString n → Bool

/-- A `t`-bit one-way protocol computes the XOR function `F(x, y) = f(x ⊕ y)` on `Dom(F)`. -/
@[expose] def OneWayProtocol.Computes {n t : ℕ} (P : OneWayProtocol n t)
    (f : PartialBoolFun n) : Prop :=
  ∀ x y : BitString n, ∀ b : Bool, xorFun f x y = some b → P.bob (P.alice x) y = b

/-- A general `K`-message one-way communication protocol where Alice sends an index in `Fin K`. -/
structure OneWayMessageProtocol (n K : ℕ) where
  /-- Alice's message function into `Fin K`. -/
  alice : BitString n → Fin K
  /-- Bob's output function. -/
  bob : Fin K → BitString n → Bool

/-- A `K`-message one-way protocol computes `F(x, y) = f(x ⊕ y)` on `Dom(F)`. -/
@[expose] def OneWayMessageProtocol.Computes {n K : ℕ} (P : OneWayMessageProtocol n K)
    (f : PartialBoolFun n) : Prop :=
  ∀ x y : BitString n, ∀ b : Bool, xorFun f x y = some b → P.bob (P.alice x) y = b

/-- Every partial XOR function on `{0, 1}^n` has a trivial `n`-bit one-way protocol. -/
theorem exists_oneWayProtocol_self (n : ℕ) (f : PartialBoolFun n) :
    ∃ P : OneWayProtocol n n, P.Computes f := by
  refine ⟨⟨id, fun a y => (f (a + y)).getD false⟩, ?_⟩
  intro x y b hxy
  simp only [xorFun] at hxy
  simp [hxy]

/-- Deterministic one-way communication complexity `D_cc^→(F)` of `F(x, y) = f(x ⊕ y)`. -/
@[expose] noncomputable def oneWayComplexity {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  sInf {t : ℕ | ∃ P : OneWayProtocol n t, P.Computes f}

theorem oneWayComplexity_le {n t : ℕ} {f : PartialBoolFun n} (P : OneWayProtocol n t)
    (hP : P.Computes f) : oneWayComplexity f ≤ t :=
  Nat.sInf_le ⟨P, hP⟩

theorem exists_oneWayProtocol_of_oneWayComplexity {n : ℕ} (f : PartialBoolFun n) :
    ∃ P : OneWayProtocol n (oneWayComplexity f), P.Computes f :=
  Nat.sInf_mem (⟨n, exists_oneWayProtocol_self n f⟩ :
    {t : ℕ | ∃ P : OneWayProtocol n t, P.Computes f}.Nonempty)

theorem oneWayComplexity_le_self {n : ℕ} (f : PartialBoolFun n) :
    oneWayComplexity f ≤ n := by
  obtain ⟨P, hP⟩ := exists_oneWayProtocol_self n f
  exact oneWayComplexity_le P hP

/-- Any `K`-message one-way protocol yields a `Nat.clog 2 K`-bit one-way protocol. -/
theorem oneWayComplexity_le_clog_of_messageProtocol {n K : ℕ} {f : PartialBoolFun n}
    (P : OneWayMessageProtocol n K) (hP : P.Computes f) :
    oneWayComplexity f ≤ Nat.clog 2 K := by
  classical
  set t := Nat.clog 2 K
  have hK : K ≤ 2 ^ t := Nat.le_pow_clog (by decide) K
  have hcard : Fintype.card (BitString t) = 2 ^ t := fintype_card_bitString t
  -- Embed `Fin K` into `BitString t` via `Fintype.equivFin`.
  let enc : Fin K → BitString t := fun a =>
    (Fintype.equivFin (BitString t)).symm ⟨a.1, lt_of_lt_of_le a.2 (by rw [hcard]; exact hK)⟩
  let dec : BitString t → Option (Fin K) := fun w =>
    let idx := (Fintype.equivFin (BitString t) w).1
    if h : idx < K then some ⟨idx, h⟩ else none
  have hdec_enc : ∀ a : Fin K, dec (enc a) = some a := by
    intro a
    simp only [dec, enc, Equiv.apply_symm_apply, a.2, ↓reduceDIte]
  refine oneWayComplexity_le
    ⟨fun x => enc (P.alice x), fun w y => match dec w with | some a => P.bob a y | none => false⟩
    ?_
  intro x y b hxy
  dsimp only
  rw [hdec_enc]
  exact hP x y b hxy

/-! ### 3. Two-Way Communication Protocols -/

/-- A deterministic two-way communication protocol where Bob evaluates the output at each leaf,
directly generalizing one-way protocols (`bobOutput` at leaves). -/
inductive TwoWayProtocol (n : ℕ) where
  /-- Leaf: Bob computes the output from his input `y`. -/
  | leaf (out : BitString n → Bool)
  /-- Alice sends one bit `send x` and the protocol branches. -/
  | alice (send : BitString n → Bool) (ifFalse ifTrue : TwoWayProtocol n)
  /-- Bob sends one bit `send y` and the protocol branches. -/
  | bob (send : BitString n → Bool) (ifFalse ifTrue : TwoWayProtocol n)

/-- Execution of a two-way protocol on inputs `(x, y)`. -/
@[expose] def TwoWayProtocol.run {n : ℕ} :
    TwoWayProtocol n → BitString n → BitString n → Bool
  | .leaf out, _, y => out y
  | .alice send p₀ p₁, x, y => cond (send x) (p₁.run x y) (p₀.run x y)
  | .bob send p₀ p₁, x, y => cond (send y) (p₁.run x y) (p₀.run x y)

/-- Worst-case communication cost (tree depth) of a two-way protocol. -/
@[expose] def TwoWayProtocol.depth {n : ℕ} : TwoWayProtocol n → ℕ
  | .leaf _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- A two-way protocol computes `F(x, y) = f(x ⊕ y)` on `Dom(F)`. -/
@[expose] def TwoWayProtocol.Computes {n : ℕ} (P : TwoWayProtocol n)
    (f : PartialBoolFun n) : Prop :=
  ∀ x y : BitString n, ∀ b : Bool, xorFun f x y = some b → P.run x y = b

/-- Embed a `t`-bit message prefix into a `TwoWayProtocol` of depth `t`. -/
@[expose] def TwoWayProtocol.ofAliceBits {n : ℕ} :
    ∀ {t : ℕ}, (BitString n → BitString t) → (BitString t → BitString n → Bool) →
      TwoWayProtocol n
  | 0, _, φ => .leaf (φ Fin.elim0)
  | _ + 1, h, φ =>
    .alice (fun x => h x 0)
      (TwoWayProtocol.ofAliceBits (fun x => Fin.tail (h x))
        (fun a y => φ (Fin.cons false a) y))
      (TwoWayProtocol.ofAliceBits (fun x => Fin.tail (h x))
        (fun a y => φ (Fin.cons true a) y))

theorem TwoWayProtocol.depth_ofAliceBits {n t : ℕ} (h : BitString n → BitString t)
    (φ : BitString t → BitString n → Bool) :
    (TwoWayProtocol.ofAliceBits h φ).depth = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [TwoWayProtocol.ofAliceBits, TwoWayProtocol.depth, ih]

theorem TwoWayProtocol.run_ofAliceBits {n t : ℕ} (h : BitString n → BitString t)
    (φ : BitString t → BitString n → Bool) (x y : BitString n) :
    (TwoWayProtocol.ofAliceBits h φ).run x y = φ (h x) y := by
  induction t with
  | zero =>
    simp only [TwoWayProtocol.ofAliceBits, TwoWayProtocol.run]
    congr 1
    exact Subsingleton.elim _ _
  | succ t ih =>
    simp only [TwoWayProtocol.ofAliceBits, TwoWayProtocol.run]
    cases hx : h x 0
    · simp only [Bool.cond_false, ih]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [Fin.tail]
    · simp only [Bool.cond_true, ih]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [Fin.tail]

/-- Two-way deterministic communication complexity `D_cc(F)` of `F(x, y) = f(x ⊕ y)`. -/
@[expose] noncomputable def twoWayComplexity {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ P : TwoWayProtocol n, P.Computes f ∧ P.depth ≤ d}

theorem twoWayComplexity_le {n : ℕ} {f : PartialBoolFun n} (P : TwoWayProtocol n)
    (hP : P.Computes f) : twoWayComplexity f ≤ P.depth :=
  Nat.sInf_le ⟨P, hP, le_rfl⟩

/-- A `Cslib.Communication.Protocol` (public-output two-way model) solves the partial XOR function
`F(x, y) = f(x ⊕ y)` on `Dom(F)`. -/
@[expose] def CslibProtocolComputes {n : ℕ}
    (p : Cslib.Communication.Protocol (BitString n) (BitString n) Bool)
    (f : PartialBoolFun n) : Prop :=
  ∀ x y : BitString n, ∀ b : Bool, xorFun f x y = some b → p.run x y = b

/-- Public-output two-way communication complexity using `Cslib.Communication.Protocol`. -/
@[expose] noncomputable def cslibTwoWayComplexity {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ p : Cslib.Communication.Protocol (BitString n) (BitString n) Bool,
    CslibProtocolComputes p f ∧ p.depth ≤ d}

/-- Convert a Bob-output `TwoWayProtocol` to a public-output `Cslib.Communication.Protocol` by
having Bob announce the output bit at each leaf (adding 1 bit). -/
@[expose] def TwoWayProtocol.toCslib {n : ℕ} :
    TwoWayProtocol n → Cslib.Communication.Protocol (BitString n) (BitString n) Bool
  | .leaf out => .bob out (.output false) (.output true)
  | .alice send p₀ p₁ => .alice send p₀.toCslib p₁.toCslib
  | .bob send p₀ p₁ => .bob send p₀.toCslib p₁.toCslib

theorem TwoWayProtocol.run_toCslib {n : ℕ} (P : TwoWayProtocol n) (x y : BitString n) :
    P.toCslib.run x y = P.run x y := by
  induction P with
  | leaf out => cases h : out y <;> simp [toCslib, run, h]
  | alice send p₀ p₁ ih₀ ih₁ => cases send x <;> simp [toCslib, run, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ => cases send y <;> simp [toCslib, run, ih₀, ih₁]

theorem TwoWayProtocol.depth_toCslib {n : ℕ} (P : TwoWayProtocol n) :
    P.toCslib.depth = P.depth + 1 := by
  induction P with
  | leaf _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [toCslib, depth, Cslib.Communication.Protocol.depth_alice,
      Cslib.Communication.Protocol.depth_bob, ih₀, ih₁]
    omega

/-! ### 4. Parity Decision Trees (Non-Adaptive and Adaptive) -/

/-- A non-adaptive parity decision tree protocol (`NADT^⊕`) of complexity `p` on `{0, 1}^n`,
specified by `p` query vectors `s₁, …, s_p ∈ {0, 1}^n` and a combining function
`l : {0, 1}^p → {0, 1}`. -/
structure NADTProtocol (n p : ℕ) where
  /-- The `p` fixed parity query masks `s₁, …, s_p`. -/
  queries : Fin p → BitString n
  /-- The output function `l : {0, 1}^p → {0, 1}`. -/
  combine : BitString p → Bool

/-- Evaluate a `NADTProtocol` on `x : BitString n`. -/
@[expose] def NADTProtocol.eval {n p : ℕ} (P : NADTProtocol n p) (x : BitString n) : Bool :=
  P.combine (fun i => dotProduct (P.queries i) x)

theorem NADTProtocol.eval_apply {n p : ℕ} (P : NADTProtocol n p) (x : BitString n) :
    P.eval x = P.combine (fun i => dotProduct (P.queries i) x) := rfl

/-- A `NADTProtocol` computes the partial function `f` on `Dom(f)`. -/
@[expose] def NADTProtocol.Computes {n p : ℕ} (P : NADTProtocol n p)
    (f : PartialBoolFun n) : Prop :=
  ∀ x : BitString n, ∀ b : Bool, f x = some b → P.eval x = b

/-- Every partial Boolean function on `{0, 1}^n` has a trivial `n`-query `NADT^⊕` protocol
querying each coordinate bit. -/
theorem exists_nadtProtocol_self (n : ℕ) (f : PartialBoolFun n) :
    ∃ P : NADTProtocol n n, P.Computes f := by
  refine ⟨⟨fun i j => decide (i = j), fun a => (f a).getD false⟩, ?_⟩
  intro x b hfx
  have heq : (fun i : Fin n => dotProduct (fun j : Fin n => decide (i = j)) x) = x := by
    ext i
    rw [dotProduct, Fintype.sum_eq_single i]
    · simp only [decide_true]
      cases x i <;> rfl
    · intro j hj
      simp only [hj.symm, decide_false]
      cases x j <;> rfl
  simp only [NADTProtocol.eval, heq, hfx, Option.getD_some]

/-- Non-adaptive parity decision tree complexity `NADT^⊕(f)`. -/
@[expose] noncomputable def nadtComplexity {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  sInf {p : ℕ | ∃ P : NADTProtocol n p, P.Computes f}

theorem nadtComplexity_le {n p : ℕ} {f : PartialBoolFun n} (P : NADTProtocol n p)
    (hP : P.Computes f) : nadtComplexity f ≤ p :=
  Nat.sInf_le ⟨P, hP⟩

theorem exists_nadtProtocol_of_nadtComplexity {n : ℕ} (f : PartialBoolFun n) :
    ∃ P : NADTProtocol n (nadtComplexity f), P.Computes f :=
  Nat.sInf_mem (⟨n, exists_nadtProtocol_self n f⟩ :
    {p : ℕ | ∃ P : NADTProtocol n p, P.Computes f}.Nonempty)

theorem nadtComplexity_le_self {n : ℕ} (f : PartialBoolFun n) :
    nadtComplexity f ≤ n := by
  obtain ⟨P, hP⟩ := exists_nadtProtocol_self n f
  exact nadtComplexity_le P hP

/-- An adaptive parity decision tree (`DT^⊕`) on `{0, 1}^n`: each internal node queries the
inner product `⟨s, x⟩` for some `s : BitString n` and branches on the Boolean answer. -/
inductive ParityDT (n : ℕ) where
  /-- Leaf returning a Boolean value. -/
  | leaf (val : Bool)
  /-- Internal node querying `⟨mask, x⟩` and branching to `ifFalse` / `ifTrue`. -/
  | query (mask : BitString n) (ifFalse ifTrue : ParityDT n)

/-- Evaluate an adaptive parity decision tree on `x : BitString n`. -/
@[expose] def ParityDT.eval {n : ℕ} : ParityDT n → BitString n → Bool
  | .leaf b, _ => b
  | .query s t₀ t₁, x => cond (dotProduct s x) (t₁.eval x) (t₀.eval x)

theorem ParityDT.eval_leaf {n : ℕ} (b : Bool) (x : BitString n) :
    (ParityDT.leaf b).eval x = b := rfl

theorem ParityDT.eval_query {n : ℕ} (s : BitString n) (t₀ t₁ : ParityDT n) (x : BitString n) :
    (ParityDT.query s t₀ t₁).eval x = cond (dotProduct s x) (t₁.eval x) (t₀.eval x) := rfl

/-- Worst-case query cost (depth) of an adaptive parity decision tree. -/
@[expose] def ParityDT.depth {n : ℕ} : ParityDT n → ℕ
  | .leaf _ => 0
  | .query _ t₀ t₁ => max t₀.depth t₁.depth + 1

theorem ParityDT.depth_leaf {n : ℕ} (b : Bool) : (ParityDT.leaf (n := n) b).depth = 0 := rfl

theorem ParityDT.depth_query {n : ℕ} (s : BitString n) (t₀ t₁ : ParityDT n) :
    (ParityDT.query s t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

/-- An adaptive parity decision tree computes `f` on `Dom(f)`. -/
@[expose] def ParityDT.Computes {n : ℕ} (T : ParityDT n) (f : PartialBoolFun n) : Prop :=
  ∀ x : BitString n, ∀ b : Bool, f x = some b → T.eval x = b

/-- Embed a `p`-query `NADTProtocol` into an adaptive `ParityDT` of depth `p`. -/
@[expose] def ParityDT.ofNADT {n : ℕ} :
    ∀ {p : ℕ}, (Fin p → BitString n) → (BitString p → Bool) → ParityDT n
  | 0, _, l => .leaf (l Fin.elim0)
  | _ + 1, s, l =>
    .query (s 0)
      (ParityDT.ofNADT (fun i => s i.succ) (fun a => l (Fin.cons false a)))
      (ParityDT.ofNADT (fun i => s i.succ) (fun a => l (Fin.cons true a)))

theorem ParityDT.depth_ofNADT {n p : ℕ} (s : Fin p → BitString n) (l : BitString p → Bool) :
    (ParityDT.ofNADT s l).depth = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [ParityDT.ofNADT, ParityDT.depth, ih]

theorem ParityDT.eval_ofNADT {n p : ℕ} (s : Fin p → BitString n) (l : BitString p → Bool)
    (x : BitString n) :
    (ParityDT.ofNADT s l).eval x = l (fun i => dotProduct (s i) x) := by
  induction p with
  | zero =>
    simp only [ParityDT.ofNADT, ParityDT.eval]
    congr 1
    exact Subsingleton.elim _ _
  | succ p ih =>
    simp only [ParityDT.ofNADT, ParityDT.eval]
    cases h0 : dotProduct (s 0) x
    · simp only [Bool.cond_false, ih]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp
    · simp only [Bool.cond_true, ih]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp

/-- Adaptive parity decision tree complexity `DT^⊕(f)`. -/
@[expose] noncomputable def pdtComplexity {n : ℕ} (f : PartialBoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ T : ParityDT n, T.Computes f ∧ T.depth ≤ d}

theorem pdtComplexity_le {n : ℕ} {f : PartialBoolFun n} (T : ParityDT n)
    (hT : T.Computes f) : pdtComplexity f ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

theorem pdtComplexity_le_nadtComplexity {n : ℕ} (f : PartialBoolFun n) :
    pdtComplexity f ≤ nadtComplexity f := by
  obtain ⟨P, hP⟩ := exists_nadtProtocol_of_nadtComplexity f
  refine (pdtComplexity_le (ParityDT.ofNADT P.queries P.combine) ?_).trans_eq
    (ParityDT.depth_ofNADT P.queries P.combine)
  intro x b hfx
  rw [ParityDT.eval_ofNADT]
  exact hP x b hfx

/-! ### 5. Good Shifts and Induced Graphs (Definition 15) -/

/-- A vector `Δ : BitString n` is a good shift for `h : BitString n → BitString t` if there exist
`x, y : BitString n` such that `x + y = Δ` and `h x = h y`. -/
@[expose] def IsGoodShift {n t : ℕ} (h : BitString n → BitString t) (Δ : BitString n) : Prop :=
  ∃ x y : BitString n, x + y = Δ ∧ h x = h y

theorem isGoodShift_iff {n t : ℕ} {h : BitString n → BitString t} {Δ : BitString n} :
    IsGoodShift h Δ ↔ ∃ x y : BitString n, x + y = Δ ∧ h x = h y := Iff.rfl

/-- The set of all good shifts of `h`. -/
@[expose] def goodShifts {n t : ℕ} (h : BitString n → BitString t) : Set (BitString n) :=
  {Δ | IsGoodShift h Δ}

theorem zero_mem_goodShifts {n t : ℕ} (h : BitString n → BitString t) :
    (0 : BitString n) ∈ goodShifts h :=
  ⟨0, 0, by simp, rfl⟩

/-- **Definition 15 (Total `h`-induced graph)**: the simple graph on `{0, 1}^n` with an edge
between distinct `x` and `y` iff `x + y` is a good shift for `h`. -/
@[expose] def totalInducedGraph {n t : ℕ} (h : BitString n → BitString t) :
    SimpleGraph (BitString n) where
  Adj x y := x ≠ y ∧ IsGoodShift h (x + y)
  symm := ⟨fun _ _ ⟨hne, hgs⟩ => ⟨hne.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Definition 15 (Partial `h`-induced graph)**: the induced subgraph of `totalInducedGraph h`
on `Dom(f)`. -/
@[expose] def partialInducedGraph {n t : ℕ} (f : PartialBoolFun n)
    (h : BitString n → BitString t) : SimpleGraph (Dom f) :=
  (totalInducedGraph h).induce (Dom f)

/-- The `m`-dimensional Boolean hypercube graph `Q_m`, connecting strings at Hamming
distance `1`. -/
@[expose] def hypercubeGraph (m : ℕ) : SimpleGraph (BitString m) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-! ### 6. Neighborhoods, Vertex Boundary, and Hales Order (Definitions 1 and 2) -/

/-- **Definition 1 (Closed neighborhood)**:
`N[A] = {y ∈ {0, 1}^m | ∃ x ∈ A, dist(x, y) ≤ 1}`. -/
@[expose] def closedNbhd {m : ℕ} (A : Finset (BitString m)) : Finset (BitString m) :=
  Finset.univ.filter fun y => ∃ x ∈ A, hammingDist x y ≤ 1

theorem mem_closedNbhd_iff {m : ℕ} {A : Finset (BitString m)} {y : BitString m} :
    y ∈ closedNbhd A ↔ ∃ x ∈ A, hammingDist x y ≤ 1 := by
  simp [closedNbhd]

/-- **Definition 1 (Open neighborhood)**: `{y ∈ {0, 1}^m | ∃ x ∈ A, dist(x, y) = 1}`. -/
@[expose] def openNbhd {m : ℕ} (A : Finset (BitString m)) : Finset (BitString m) :=
  Finset.univ.filter fun y => ∃ x ∈ A, hammingDist x y = 1

/-- **Definition 1 (Vertex boundary `Γ' A`)**:
`Γ' A = N[A] \ A = {y ∉ A | ∃ x ∈ A, dist(x, y) = 1}`. -/
@[expose] def vertexBoundary {m : ℕ} (A : Finset (BitString m)) : Finset (BitString m) :=
  closedNbhd A \ A

theorem subset_closedNbhd {m : ℕ} (A : Finset (BitString m)) : A ⊆ closedNbhd A := by
  intro x hx
  simp only [closedNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, by simp⟩

theorem card_vertexBoundary_add_card {m : ℕ} (A : Finset (BitString m)) :
    (vertexBoundary A).card + A.card = (closedNbhd A).card := by
  rw [vertexBoundary, Finset.card_sdiff_add_card_eq_card (subset_closedNbhd A)]

theorem mem_vertexBoundary_iff {m : ℕ} {A : Finset (BitString m)} {y : BitString m} :
    y ∈ vertexBoundary A ↔ y ∉ A ∧ ∃ x ∈ A, hammingDist x y = 1 := by
  simp only [vertexBoundary, closedNbhd, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨x, hx, hd⟩, hyA⟩
    refine ⟨hyA, x, hx, ?_⟩
    have hne : x ≠ y := fun h => hyA (h ▸ hx)
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
    omega
  · rintro ⟨hyA, x, hx, hd⟩
    exact ⟨⟨x, hx, hd.le⟩, hyA⟩

/-- **Definition 2 (Strict Hales order)**: `x ≺ y` iff `|x| < |y|`, or `|x| = |y|` and the
smallest coordinate where `x` and `y` differ satisfies `x i = true` and `y i = false`. -/
@[expose] def halesLT {m : ℕ} (x y : BitString m) : Prop :=
  BitString.weight x < BitString.weight y ∨
    (BitString.weight x = BitString.weight y ∧
      ∃ i : Fin m, x i = true ∧ y i = false ∧ ∀ j : Fin m, j < i → x j = y j)

/-- Reflexive Hales order `x ⪯ y`. -/
@[expose] def halesLE {m : ℕ} (x y : BitString m) : Prop :=
  x = y ∨ halesLT x y

instance instDecidableHalesLT {m : ℕ} : DecidableRel (@halesLT m) := by
  intro x y
  unfold halesLT
  infer_instance

instance instDecidableHalesLE {m : ℕ} : DecidableRel (@halesLE m) := by
  intro x y
  unfold halesLE
  infer_instance

/-- The Hales rank of `x : BitString m`: the number of elements strictly preceding `x` in Hales
order. -/
@[expose] def halesRank {m : ℕ} (x : BitString m) : ℕ :=
  (Finset.univ.filter fun y : BitString m => halesLT y x).card

/-- **Definition 2 (`I_a^m`)**: the set of the first `a` elements of `{0, 1}^m` in Hales order. -/
@[expose] def halesInitSeg (m a : ℕ) : Finset (BitString m) :=
  Finset.univ.filter fun x : BitString m => halesRank x < a

theorem mem_halesInitSeg_iff {m a : ℕ} {x : BitString m} :
    x ∈ halesInitSeg m a ↔ halesRank x < a := by
  simp [halesInitSeg]

/-! ### 7. Covering Codes and Direct Sum (Definitions 5 and 8) -/

/-- **Definition 5 (`(n, K, R)` covering code)**: `C ⊆ {0, 1}^n` has `|C| ≤ K` and every
`x ∈ {0, 1}^n` lies within Hamming distance `R` of some `c ∈ C`. -/
@[expose] def IsCoveringCode (n K R : ℕ) (C : Finset (BitString n)) : Prop :=
  C.card ≤ K ∧ ∀ x : BitString n, ∃ c ∈ C, hammingDist x c ≤ R

/-- **Definition 8 (Direct sum of covering codes)**: `C₁ ⊕ C₂ = {(c₁, c₂) | c₁ ∈ C₁, c₂ ∈ C₂}`
in `{0, 1}^{n₁ + n₂}` via `Fin.append`. -/
@[expose] def codeDirectSum {n₁ n₂ : ℕ} (C₁ : Finset (BitString n₁))
    (C₂ : Finset (BitString n₂)) : Finset (BitString (n₁ + n₂)) :=
  (C₁ ×ˢ C₂).image fun p => Fin.append p.1 p.2

/-! ### 8. The Separation Family `f_k` and `F_k` (Definition 25) -/

/-- **Definition 25**: for `k < n`, `f_k(x) = 0` for `|x| ≤ k`, `⊥` for `k + 1 ≤ |x| ≤ n - 1`,
and `1` for `|x| = n`. -/
@[expose] def fk (n k : ℕ) : PartialBoolFun n := fun x =>
  if BitString.weight x = n then some true
  else if BitString.weight x ≤ k then some false
  else none

/-- **Definition 25**: the lifted XOR function `F_k(x, y) = f_k(x ⊕ y)`. -/
@[expose] def Fk (n k : ℕ) (x y : BitString n) : Option Bool :=
  xorFun (fk n k) x y

theorem fk_eq_some_false {n k : ℕ} (hk : k < n) {x : BitString n}
    (hx : BitString.weight x ≤ k) : fk n k x = some false := by
  have hne : BitString.weight x ≠ n := by omega
  simp [fk, hne, hx]

theorem fk_eq_some_true {n k : ℕ} {x : BitString n} (hx : BitString.weight x = n) :
    fk n k x = some true := by
  simp [fk, hx]

theorem fk_eq_none {n k : ℕ} {x : BitString n} (hlo : k < BitString.weight x)
    (hhi : BitString.weight x < n) : fk n k x = none := by
  have hne : BitString.weight x ≠ n := by omega
  have hle : ¬ BitString.weight x ≤ k := by omega
  simp [fk, hne, hle]

end Papers.lipics_icalp_2024_116
