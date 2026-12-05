/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.CountingQuantifiers
public import Papers.arxiv_2409_03113.Defs

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Automaton Table Combinators for Automatic Graphs

This helper module provides the canonical base-`(k + 1)` tuple-alphabet equivalence
`tupleOptionFinEquiv` (with least-significant last coordinate) and primitive-recursive table-code
combinators (`falsumTCode`, `prodTCode`, `comapTCode`, `liftOptionTCode`, `pairReindexTCode`,
`convWordTCode`, `llexLtTCode`) matching `FinDFA.equivTableCodeOfEquiv` verbatim, supporting the
proof of Lemma 5.4 in
`Papers/arxiv_2409_03113/EulerianOneEndAutomata.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_03113.TCode`, `Papers.arxiv_2409_03113.tupleOptionFinEquiv`,
  `Papers.arxiv_2409_03113.list_map_range_eq_ofFn`:
  table-code carrier, base-`(k + 1)` tuple-alphabet bijection, and range-to-`ofFn` bridge.
* `Papers.arxiv_2409_03113.falsumTCode`, `Papers.arxiv_2409_03113.prodTCode`,
  `Papers.arxiv_2409_03113.comapTCode`, `Papers.arxiv_2409_03113.liftOptionTCode`,
  `Papers.arxiv_2409_03113.pairReindexTCode`, `Papers.arxiv_2409_03113.convWordTCode`,
  `Papers.arxiv_2409_03113.llexLtTCode`: primitive-recursive `FinDFA` table combinators and
  their exact `FinDFA.equivTableCodeOfEquiv` identities.

## Source correspondence

* `main.tex`:
  - Section 5, Lemma 5.4 (`\label{lem:automatic}`, L2003-L2005): table-coding primitives used by
    `Papers/arxiv_2409_03113/EulerianOneEndAutomata.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_03113

open Computability

/-- Raw transition-table code `(stateCount, table, start, accept)` matching
`FinDFA.equivTableCodeOfEquiv`. -/
abbrev TCode := ℕ × List (List ℕ) × ℕ × List Bool

/-- Number of states stored in a table code. -/
@[expose] def tcStates (c : TCode) : ℕ := c.1

/-- Transition lookup `(q, j) ↦ q'` in a table code with default `0`. -/
@[expose] def tcStep (c : TCode) (q j : ℕ) : ℕ := (c.2.1.getD q []).getD j 0

/-- Initial state index stored in a table code. -/
@[expose] def tcStart (c : TCode) : ℕ := c.2.2.1

/-- Acceptance bit lookup `q ↦ b` in a table code with default `false`. -/
@[expose] def tcAccept (c : TCode) (q : ℕ) : Bool := c.2.2.2.getD q false

/-- Little-endian binary bitmask of a `List Bool`, matching `FinDFA.val_boolFunEquivFin`. -/
@[expose] def boolListToMask (l : List Bool) : ℕ :=
  l.foldr (fun b acc ↦ (if b then 1 else 0) + 2 * acc) 0

section PrimrecHelpers

/-- `List.any` preserves primitive recursiveness. -/
theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) := by
  have hfold : Primrec fun a ↦ (f a).foldl (fun b x ↦ b || p a x) false :=
    Primrec.list_foldl hf (Primrec.const false)
      (Primrec.to₂ (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))
  refine hfold.of_eq fun a ↦ ?_
  suffices ∀ (l : List β) (b : Bool),
      l.foldl (fun acc x ↦ acc || p a x) b = (b || l.any (p a)) by
    simpa using this (f a) false
  intro l
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    simp [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- Left-fold sum of a `List ℕ` is primitive recursive. -/
theorem primrec_list_sum : Primrec fun l : List ℕ ↦ l.foldl (· + ·) 0 :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

/-- `boolListToMask` is primitive recursive. -/
theorem primrec_boolListToMask : Primrec boolListToMask :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_add.comp
      ((Primrec.dom_bool fun b ↦ if b then 1 else 0).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))))

/-- `tcStates` is primitive recursive. -/
theorem primrec_tcStates : Primrec tcStates := Primrec.fst

/-- `tcStart` is primitive recursive. -/
theorem primrec_tcStart : Primrec tcStart :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

/-- `tcAccept` is primitive recursive. -/
theorem primrec_tcAccept : Primrec₂ tcAccept :=
  Primrec.to₂ ((Primrec.list_getD false).comp
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.fst) Primrec.snd)

/-- `tcStep` is primitive recursive. -/
theorem primrec_tcStep : Primrec fun x : TCode × ℕ × ℕ ↦ tcStep x.1 x.2.1 x.2.2 :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List ℕ)).comp
      ((Primrec.fst.comp Primrec.snd).comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

/-- Constructing a `TCode` tuple from primitive-recursive components is primitive recursive. -/
theorem primrec_mkTCode {α : Type*} [Primcodable α]
    {n s : α → ℕ} {tbl : α → List (List ℕ)} {acc : α → List Bool}
    (hn : Primrec n) (htbl : Primrec tbl) (hs : Primrec s) (hacc : Primrec acc) :
    Primrec fun a ↦ ((n a, tbl a, s a, acc a) : TCode) :=
  Primrec.pair hn (Primrec.pair htbl (Primrec.pair hs hacc))

/-- Building an `N × A` transition table by mapping over `List.range` is primitive recursive. -/
theorem primrec_tableMap {α : Type*} [Primcodable α]
    {N A : α → ℕ} {cell : α → ℕ → ℕ → ℕ}
    (hN : Primrec N) (hA : Primrec A)
    (hcell : Primrec fun y : (α × ℕ) × ℕ ↦ cell y.1.1 y.1.2 y.2) :
    Primrec fun a ↦ (List.range (N a)).map fun q ↦ (List.range (A a)).map fun j ↦ cell a q j := by
  have hrow : Primrec fun y : α × ℕ ↦ (List.range (A y.1)).map fun j ↦ cell y.1 y.2 j :=
    Primrec.list_map (Primrec.list_range.comp (hA.comp Primrec.fst)) (Primrec.to₂ hcell)
  exact Primrec.list_map (Primrec.list_range.comp hN) (Primrec.to₂ hrow)

/-- `(k + 1) ^ e` is primitive recursive. -/
theorem primrec_pow_succ {α : Type*} [Primcodable α] {k e : α → ℕ}
    (hk : Primrec k) (he : Primrec e) : Primrec fun a ↦ (k a + 1) ^ e a :=
  Primrec.nat_pow.comp (Primrec.succ.comp hk) he

/-- Base-`(k + 1)` digit extraction `(x / (k + 1) ^ (n - 1 - i)) % (k + 1)`. -/
@[expose] def tupleDigit (k n x i : ℕ) : ℕ :=
  (x / (k + 1) ^ (n - 1 - i)) % (k + 1)

/-- Definitional unfolding of `tupleDigit`. -/
theorem tupleDigit_def (k n x i : ℕ) :
    tupleDigit k n x i = (x / (k + 1) ^ (n - 1 - i)) % (k + 1) := rfl

/-- `tupleDigit` is primitive recursive. -/
theorem primrec_tupleDigit :
    Primrec fun p : (ℕ × ℕ) × ℕ × ℕ ↦ tupleDigit p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (ℕ × ℕ) × ℕ × ℕ
  have hk : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hexp := Primrec.nat_sub.comp (Primrec.pred.comp hn) hi
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp hx (primrec_pow_succ hk hexp))
    (Primrec.succ.comp hk)

end PrimrecHelpers

section TupleEncoding

private def tupleToFin (k : ℕ) : (n : ℕ) → (Fin n → Option (Fin k)) → Fin ((k + 1) ^ n)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | n + 1, a =>
    ⟨(optionFinSuccEquiv k (a (Fin.last n))).val +
        (k + 1) * (tupleToFin k n (a ∘ Fin.castSucc)).val, by
      have h1 := (optionFinSuccEquiv k (a (Fin.last n))).isLt
      have h2 := (tupleToFin k n (a ∘ Fin.castSucc)).isLt
      rw [Nat.pow_succ']
      have hmul : (k + 1) * (tupleToFin k n (a ∘ Fin.castSucc)).val + (k + 1) ≤
          (k + 1) * (k + 1) ^ n := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left _ h2
      omega⟩

private def finToTuple (k n : ℕ) (x : Fin ((k + 1) ^ n)) (i : Fin n) : Option (Fin k) :=
  (optionFinSuccEquiv k).symm ⟨tupleDigit k n x.val i.val, Nat.mod_lt _ (Nat.succ_pos k)⟩

private theorem tupleToFin_digit (k : ℕ) :
    ∀ (n : ℕ) (a : Fin n → Option (Fin k)) (i : Fin n),
      tupleDigit k n (tupleToFin k n a).val i.val = (optionFinSuccEquiv k (a i)).val
  | 0, _, i => i.elim0
  | n + 1, a, i =>
    Fin.lastCases (by
      dsimp only [tupleDigit, tupleToFin, Fin.val_last]
      have hsub : n + 1 - 1 - n = 0 := by omega
      rw [hsub, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (optionFinSuccEquiv k (a (Fin.last n))).isLt])
      (fun j ↦ by
        dsimp only [tupleDigit, tupleToFin, Fin.val_castSucc]
        have hsub : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
        rw [hsub, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.succ_pos k),
          Nat.div_eq_of_lt (optionFinSuccEquiv k (a (Fin.last n))).isLt, Nat.zero_add]
        exact tupleToFin_digit k n (a ∘ Fin.castSucc) j) i

private theorem tupleToFin_finToTuple (k : ℕ) :
    ∀ (n : ℕ) (x : Fin ((k + 1) ^ n)), tupleToFin k n (finToTuple k n x) = x
  | 0, ⟨x, hx⟩ => by
    apply Fin.ext
    dsimp only [tupleToFin]
    rw [pow_zero] at hx
    omega
  | n + 1, ⟨x, hx⟩ => by
    apply Fin.ext
    dsimp only [tupleToFin]
    have hdivlt : x / (k + 1) < (k + 1) ^ n := by
      rw [Nat.pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hcomp : finToTuple k (n + 1) ⟨x, hx⟩ ∘ Fin.castSucc =
        finToTuple k n ⟨x / (k + 1), hdivlt⟩ := by
      funext j
      simp only [Function.comp_apply, finToTuple]
      congr 1
      apply Fin.ext
      dsimp only [tupleDigit, Fin.val_castSucc]
      have hsub : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
      rw [hsub, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hcomp, tupleToFin_finToTuple k n]
    simp only [finToTuple, tupleDigit, Fin.val_last, Equiv.apply_symm_apply]
    have hsub : n + 1 - 1 - n = 0 := by omega
    rw [hsub, pow_zero, Nat.div_one, Nat.mod_add_div]

/-- Canonical base-`(k + 1)` bijection `(Fin n → Option (Fin k)) ≃ Fin ((k + 1) ^ n)` with
`Fin.last n` as the least-significant digit. -/
def tupleOptionFinEquiv (k n : ℕ) : (Fin n → Option (Fin k)) ≃ Fin ((k + 1) ^ n) where
  toFun := tupleToFin k n
  invFun := finToTuple k n
  left_inv a := funext fun i ↦ by
    simp only [finToTuple]
    have h : (⟨tupleDigit k n (tupleToFin k n a).val i.val,
        Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = optionFinSuccEquiv k (a i) :=
      Fin.ext (tupleToFin_digit k n a i)
    rw [h, Equiv.symm_apply_apply]
  right_inv := tupleToFin_finToTuple k n

/-- Coordinate extraction for `(tupleOptionFinEquiv k n).symm`. -/
theorem tupleOptionFinEquiv_symm_digit (k n : ℕ) (x : Fin ((k + 1) ^ n)) (i : Fin n) :
    (optionFinSuccEquiv k ((tupleOptionFinEquiv k n).symm x i)).val =
      tupleDigit k n x.val i.val := by
  simp [tupleOptionFinEquiv, finToTuple]

/-- Zero-digit characterization for `optionFinSuccEquiv`. -/
theorem optionFinSuccEquiv_val_eq_zero_iff (k : ℕ) (o : Option (Fin k)) :
    (optionFinSuccEquiv k o).val = 0 ↔ o = none := by
  cases o <;> simp

/-- `Fin.snoc` shifts the prefix index by `k + 1` and adds the last digit. -/
theorem tupleOptionFinEquiv_snoc (k n : ℕ) (a : Fin n → Option (Fin k)) (b : Option (Fin k)) :
    (tupleOptionFinEquiv k (n + 1) (Fin.snoc a b)).val =
      (optionFinSuccEquiv k b).val + (k + 1) * (tupleOptionFinEquiv k n a).val := by
  change (optionFinSuccEquiv k ((Fin.snoc a b : Fin (n + 1) → Option (Fin k)) (Fin.last n))).val +
      (k + 1) * (tupleToFin k n ((Fin.snoc a b : Fin (n + 1) → Option (Fin k)) ∘ Fin.castSucc)).val
      = _
  have hc : (Fin.snoc a b : Fin (n + 1) → Option (Fin k)) ∘ Fin.castSucc = a :=
    funext fun j ↦ by simp
  rw [hc, Fin.snoc_last]; rfl

/-- The all-`none` tuple maps to `0`. -/
theorem tupleOptionFinEquiv_allNone (k : ℕ) :
    ∀ n : ℕ, (tupleOptionFinEquiv k n (fun _ ↦ none)).val = 0
  | 0 => rfl
  | n + 1 => by
    change (optionFinSuccEquiv k none).val +
      (k + 1) * (tupleOptionFinEquiv k n (fun _ ↦ none)).val = 0
    rw [optionFinSuccEquiv_none, Fin.val_zero, tupleOptionFinEquiv_allNone k n]
    simp

/-- A unary tail letter `Fin.snoc (fun _ ↦ none) (some c)` maps to `c.val + 1`. -/
theorem tupleOptionFinEquiv_snoc_none_some (k n : ℕ) (c : Fin k) :
    (tupleOptionFinEquiv k (n + 1) (Fin.snoc (fun _ ↦ none) (some c))).val = c.val + 1 := by
  rw [tupleOptionFinEquiv_snoc, tupleOptionFinEquiv_allNone, Nat.mul_zero, Nat.add_zero,
    optionFinSuccEquiv_some, Fin.val_succ]

/-- The last coordinate of `(tupleOptionFinEquiv k (n + 1)).symm x` has digit `x.val % (k + 1)`. -/
theorem tupleOptionFinEquiv_symm_last (k n : ℕ) (x : Fin ((k + 1) ^ (n + 1))) :
    (optionFinSuccEquiv k ((tupleOptionFinEquiv k (n + 1)).symm x (Fin.last n))).val =
      x.val % (k + 1) := by
  rw [tupleOptionFinEquiv_symm_digit, tupleDigit, Fin.val_last]
  have hsub : n + 1 - 1 - n = 0 := by omega
  rw [hsub, pow_zero, Nat.div_one]

/-- All coordinates are `none` iff the tuple index is `0`. -/
theorem all_isNone_tupleOptionFinEquiv_symm (k n : ℕ) (x : Fin ((k + 1) ^ n)) :
    ((List.finRange n).all fun i ↦ ((tupleOptionFinEquiv k n).symm x i).isNone) =
      decide (x.val = 0) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    have ha : (tupleOptionFinEquiv k n).symm x = fun _ ↦ none :=
      funext fun i ↦ Option.isNone_iff_eq_none.mp (hall i (List.mem_finRange i))
    have hx : x = tupleOptionFinEquiv k n (fun _ ↦ none) := by
      rw [← ha, Equiv.apply_symm_apply]
    rw [hx, tupleOptionFinEquiv_allNone]
  · intro hx0 i _
    have hx : x = tupleOptionFinEquiv k n (fun _ ↦ none) :=
      Fin.ext (hx0.trans (tupleOptionFinEquiv_allNone k n).symm)
    rw [hx, Equiv.symm_apply_apply]; rfl

end TupleEncoding

section ListAndTableLemmas

/-- Mapping over `List.range N` agrees with `List.ofFn`. -/
theorem list_map_range_eq_ofFn {α : Type*} (N : ℕ) (f : ℕ → α) (g : Fin N → α)
    (h : ∀ q : Fin N, f q.val = g q) :
    (List.range N).map f = List.ofFn g :=
  List.ext_getElem (by simp) fun i hi1 _ ↦ by
    simp [h ⟨i, by simpa using hi1⟩]

/-- State count of a table code recovers `M.stateCount`. -/
theorem tcStates_tcode {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α) :
    (FinDFA.equivTableCodeOfEquiv e M).1.1 = M.stateCount := by
  rw [FinDFA.equivTableCodeOfEquiv_val]

/-- Start state of a table code recovers `M.start.val`. -/
theorem tcStart_tcode {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α) :
    tcStart (FinDFA.equivTableCodeOfEquiv e M).1 = M.start.val := by
  rw [tcStart, FinDFA.equivTableCodeOfEquiv_val]

/-- Acceptance list of a table code recovers `List.ofFn M.accept`. -/
theorem tcAcceptList_tcode {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α) :
    (FinDFA.equivTableCodeOfEquiv e M).1.2.2.2 = List.ofFn M.accept := by
  rw [FinDFA.equivTableCodeOfEquiv_val]

/-- Acceptance lookup on a table code recovers `M.accept`. -/
theorem tcAccept_tcode {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α) (q : Fin M.stateCount) :
    tcAccept (FinDFA.equivTableCodeOfEquiv e M).1 q.val = M.accept q := by
  simp [tcAccept, FinDFA.equivTableCodeOfEquiv_val, List.getD_eq_getElem?_getD, q.isLt]

/-- Transition lookup on a table code recovers `M.step`. -/
theorem tcStep_tcode {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α)
    (q : Fin M.stateCount) (j : Fin A) :
    tcStep (FinDFA.equivTableCodeOfEquiv e M).1 q.val j.val = (M.step q (e.symm j)).val := by
  simp [tcStep, FinDFA.equivTableCodeOfEquiv_val, List.getD_eq_getElem?_getD, q.isLt, j.isLt]

/-- Componentwise characterization of equality with `(FinDFA.equivTableCodeOfEquiv e M).1`. -/
theorem eq_tcode_of_components {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α)
    (f : ℕ → ℕ → ℕ) (s : ℕ) (g : ℕ → Bool)
    (hstep : ∀ (q : Fin M.stateCount) (j : Fin A), f q.val j.val = (M.step q (e.symm j)).val)
    (hstart : s = M.start.val)
    (hacc : ∀ q : Fin M.stateCount, g q.val = M.accept q) :
    (M.stateCount,
      (List.range M.stateCount).map (fun q ↦ (List.range A).map (f q)),
      s,
      (List.range M.stateCount).map g) =
      (FinDFA.equivTableCodeOfEquiv e M).1 := by
  rw [FinDFA.equivTableCodeOfEquiv_val]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hstart ?_))
  · exact list_map_range_eq_ofFn M.stateCount _ _ fun q ↦
      list_map_range_eq_ofFn A (f q.val) _ fun j ↦ hstep q j
  · exact list_map_range_eq_ofFn M.stateCount g M.accept hacc

/-- `boolListToMask` on a mapped range equals `(FinDFA.boolFunEquivFin N S).val`. -/
theorem boolListToMask_map_range (N : ℕ) (f : ℕ → Bool) (S : Fin N → Bool)
    (h : ∀ i : Fin N, f i.val = S i) :
    boolListToMask ((List.range N).map f) = (FinDFA.boolFunEquivFin N S).val := by
  rw [list_map_range_eq_ofFn N f S h, FinDFA.val_boolFunEquivFin]; rfl

/-- The all-`false` bitmask encodes to `0`. -/
theorem val_boolFunEquivFin_false (n : ℕ) :
    (FinDFA.boolFunEquivFin n (fun _ ↦ false)).val = 0 := by
  rw [FinDFA.val_boolFunEquivFin]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih]; rfl

/-- Folding addition over a mapped `List.range N` equals `∑ i : Fin N`. -/
theorem list_foldl_add_map_range :
    ∀ (N : ℕ) (f : ℕ → ℕ) (g : Fin N → ℕ), (∀ i : Fin N, f i.val = g i) →
      ((List.range N).map f).foldl (· + ·) 0 = ∑ i : Fin N, g i
  | 0, _, _, _ => by simp
  | N + 1, f, g, h => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
    have hlast : f N = g (Fin.last N) := h (Fin.last N)
    rw [list_foldl_add_map_range N f (fun i ↦ g i.castSucc) (fun i ↦ h i.castSucc), hlast]

/-- Folding addition over a mapped `List.range N` equals `∑ i ∈ Finset.range N`. -/
theorem list_foldl_add_map_range_finset (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).foldl (· + ·) 0 = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ih]

/-- Folding a constant step function over `List.range m` equals `f^[m]`. -/
theorem list_foldl_range_const {α : Type*} (f : α → α) (x : α) :
    ∀ m : ℕ, (List.range m).foldl (fun acc _ ↦ f acc) x = f^[m] x
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      list_foldl_range_const f x m, Function.iterate_succ_apply']

end ListAndTableLemmas

section CoreCombinators

/-- Table code for the 1-state empty automaton over `(Fin n → Option (Fin k))`. -/
def falsumTCode (k n : ℕ) : TCode :=
  (1, [(List.range ((k + 1) ^ n)).map (fun _ ↦ 0)], 0, [false])

/-- `falsumTCode` is primitive recursive. -/
theorem primrec₂_falsumTCode : Primrec₂ falsumTCode := by
  refine Primrec₂.mk ?_
  have hrow : Primrec fun p : ℕ × ℕ ↦ (List.range ((p.1 + 1) ^ p.2)).map (fun _ ↦ 0) :=
    Primrec.list_map (Primrec.list_range.comp (primrec_pow_succ Primrec.fst Primrec.snd))
      (Primrec₂.const 0)
  have hnil : Primrec fun _ : ℕ × ℕ ↦ ([] : List (List ℕ)) := Primrec.const []
  exact primrec_mkTCode (Primrec.const 1) (Primrec.list_cons.comp hrow hnil)
    (Primrec.const 0) (Primrec.const [false])

/-- `falsumTCode` matches the table code of the 1-state empty `FinDFA`. -/
theorem falsumTCode_eq (k n : ℕ) :
    falsumTCode k n =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n)
        (⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩ : FinDFA (Fin n → Option (Fin k)))).1 := by
  have h := eq_tcode_of_components (tupleOptionFinEquiv k n)
    (⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩ : FinDFA (Fin n → Option (Fin k)))
    (fun _ _ ↦ 0) 0 (fun _ ↦ false)
    (fun q _ ↦ (Fin.eq_zero q).symm ▸ rfl) rfl (fun _ ↦ rfl)
  rw [← h]; rfl

private def prodCell (c₁ c₂ : TCode) (q j : ℕ) : ℕ :=
  tcStep c₂ (q % c₂.1) j + c₂.1 * tcStep c₁ (q / c₂.1) j

private theorem primrec_prodCell :
    Primrec fun y : ((ℕ × TCode × TCode) × ℕ) × ℕ ↦
      prodCell y.1.1.2.1 y.1.1.2.2 y.1.2 y.2 := by
  let Y := ((ℕ × TCode × TCode) × ℕ) × ℕ
  have hc₁ : Primrec fun y : Y ↦ y.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc₂ : Primrec fun y : Y ↦ y.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hn₂ : Primrec fun y : Y ↦ y.1.1.2.2.1 := primrec_tcStates.comp hc₂
  have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hj : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hs2 := primrec_tcStep.comp (Primrec.pair hc₂ (Primrec.pair (Primrec.nat_mod.comp hq hn₂) hj))
  have hs1 := primrec_tcStep.comp (Primrec.pair hc₁ (Primrec.pair (Primrec.nat_div.comp hq hn₂) hj))
  exact Primrec.nat_add.comp hs2 (Primrec.nat_mul.comp hn₂ hs1)

/-- Synchronous product table code with Boolean acceptance combiner `op`. -/
def prodTCode (A : ℕ) (op : Bool → Bool → Bool) (c₁ c₂ : TCode) : TCode :=
  let n := c₁.1 * c₂.1
  (n,
    (List.range n).map (fun q ↦ (List.range A).map (prodCell c₁ c₂ q)),
    tcStart c₂ + c₂.1 * tcStart c₁,
    (List.range n).map fun q ↦ op (tcAccept c₁ (q / c₂.1)) (tcAccept c₂ (q % c₂.1)))

/-- `prodTCode` is primitive recursive for every Boolean combiner `op`. -/
theorem primrec_prodTCode (op : Bool → Bool → Bool) :
    Primrec fun x : ℕ × TCode × TCode ↦ prodTCode x.1 op x.2.1 x.2.2 := by
  let X := ℕ × TCode × TCode
  have hA : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hc₁ : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hc₂ : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hn₂ : Primrec fun x : X ↦ x.2.2.1 := primrec_tcStates.comp hc₂
  have hn : Primrec fun x : X ↦ x.2.1.1 * x.2.2.1 :=
    Primrec.nat_mul.comp (primrec_tcStates.comp hc₁) hn₂
  have htbl := primrec_tableMap (cell := fun (x : X) q j ↦ prodCell x.2.1 x.2.2 q j)
    hn hA primrec_prodCell
  have hstart := Primrec.nat_add.comp (primrec_tcStart.comp hc₂)
    (Primrec.nat_mul.comp hn₂ (primrec_tcStart.comp hc₁))
  have haccBit : Primrec fun y : X × ℕ ↦
      op (tcAccept y.1.2.1 (y.2 / y.1.2.2.1)) (tcAccept y.1.2.2 (y.2 % y.1.2.2.1)) :=
    (Primrec.dom_bool₂ op).comp
      (primrec_tcAccept.comp (hc₁.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (hn₂.comp Primrec.fst)))
      (primrec_tcAccept.comp (hc₂.comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd (hn₂.comp Primrec.fst)))
  have hacc := Primrec.list_map (Primrec.list_range.comp hn) (Primrec.to₂ haccBit)
  exact (primrec_mkTCode hn htbl hstart hacc).of_eq fun _ ↦ rfl

/-- `prodTCode` matches `FinDFA.prod` verbatim under `equivTableCodeOfEquiv`. -/
theorem prodTCode_eq {α : Type*} {A : ℕ} (e : α ≃ Fin A) (op : Bool → Bool → Bool)
    (M₁ M₂ : FinDFA α) :
    prodTCode A op (FinDFA.equivTableCodeOfEquiv e M₁).1 (FinDFA.equivTableCodeOfEquiv e M₂).1 =
      (FinDFA.equivTableCodeOfEquiv e
        (M₁.prod M₂ fun q₁ q₂ ↦ op (M₁.accept q₁) (M₂.accept q₂))).1 := by
  have h1 : (FinDFA.equivTableCodeOfEquiv e M₁).1.1 = M₁.stateCount := tcStates_tcode e M₁
  have h2 : (FinDFA.equivTableCodeOfEquiv e M₂).1.1 = M₂.stateCount := tcStates_tcode e M₂
  have hs1 : tcStart (FinDFA.equivTableCodeOfEquiv e M₁).1 = M₁.start.val := tcStart_tcode e M₁
  have hs2 : tcStart (FinDFA.equivTableCodeOfEquiv e M₂).1 = M₂.start.val := tcStart_tcode e M₂
  have h := eq_tcode_of_components e
    (M₁.prod M₂ fun q₁ q₂ ↦ op (M₁.accept q₁) (M₂.accept q₂))
    (prodCell (FinDFA.equivTableCodeOfEquiv e M₁).1 (FinDFA.equivTableCodeOfEquiv e M₂).1)
    (M₂.start.val + M₂.stateCount * M₁.start.val)
    (fun q ↦ op
      (tcAccept (FinDFA.equivTableCodeOfEquiv e M₁).1 (q / M₂.stateCount))
      (tcAccept (FinDFA.equivTableCodeOfEquiv e M₂).1 (q % M₂.stateCount)))
    (fun q j ↦ by
      unfold prodCell
      rw [h2]
      have hdiv : q.val / M₂.stateCount = (finProdFinEquiv.symm q).1.val := rfl
      have hmod : q.val % M₂.stateCount = (finProdFinEquiv.symm q).2.val := rfl
      rw [hdiv, hmod, tcStep_tcode, tcStep_tcode]; rfl)
    rfl
    (fun q ↦ by
      have hdiv : q.val / M₂.stateCount = (finProdFinEquiv.symm q).1.val := rfl
      have hmod : q.val % M₂.stateCount = (finProdFinEquiv.symm q).2.val := rfl
      rw [hdiv, hmod, tcAccept_tcode, tcAccept_tcode]; rfl)
  rw [← h]; unfold prodTCode
  rw [FinDFA.prod_def]
  simp only [h1, h2, hs1, hs2]

/-- Intersection table code matching `FinDFA.prodInter`. -/
@[expose] def prodInterTCode (A : ℕ) (c₁ c₂ : TCode) : TCode := prodTCode A (· && ·) c₁ c₂

/-- Set-difference table code matching `FinDFA.sdiff`. -/
@[expose] def sdiffTCode (A : ℕ) (c₁ c₂ : TCode) : TCode :=
  prodTCode A (fun b₁ b₂ ↦ b₁ && !b₂) c₁ c₂

/-- Implication table code matching `FinDFA.prod` with `!b₁ || b₂`. -/
@[expose] def impTCode (A : ℕ) (c₁ c₂ : TCode) : TCode :=
  prodTCode A (fun b₁ b₂ ↦ !b₁ || b₂) c₁ c₂

/-- `prodInterTCode` matches `FinDFA.prodInter`. -/
theorem prodInterTCode_eq {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M₁ M₂ : FinDFA α) :
    prodInterTCode A (FinDFA.equivTableCodeOfEquiv e M₁).1
        (FinDFA.equivTableCodeOfEquiv e M₂).1 =
      (FinDFA.equivTableCodeOfEquiv e (M₁.prodInter M₂)).1 :=
  prodTCode_eq e (· && ·) M₁ M₂

/-- `sdiffTCode` matches `FinDFA.sdiff`. -/
theorem sdiffTCode_eq {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M₁ M₂ : FinDFA α) :
    sdiffTCode A (FinDFA.equivTableCodeOfEquiv e M₁).1
        (FinDFA.equivTableCodeOfEquiv e M₂).1 =
      (FinDFA.equivTableCodeOfEquiv e (M₁.sdiff M₂)).1 :=
  prodTCode_eq e (fun b₁ b₂ ↦ b₁ && !b₂) M₁ M₂

/-- Pullback of a table code along an explicit alphabet index list `fIdx`. -/
def comapTCode (fIdx : List ℕ) (c : TCode) : TCode :=
  (c.1, (List.range c.1).map (fun q ↦ fIdx.map (fun idx ↦ tcStep c q idx)), c.2.2.1, c.2.2.2)

/-- `comapTCode` is primitive recursive. -/
theorem primrec₂_comapTCode : Primrec₂ comapTCode := by
  refine Primrec₂.mk ?_
  have hcell : Primrec fun y : ((List ℕ × TCode) × ℕ) × ℕ ↦ tcStep y.1.1.2 y.1.2 y.2 :=
    primrec_tcStep.comp (Primrec.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hrow : Primrec fun y : (List ℕ × TCode) × ℕ ↦ y.1.1.map (fun idx ↦ tcStep y.1.2 y.2 idx) :=
    Primrec.list_map (Primrec.fst.comp Primrec.fst) (Primrec.to₂ hcell)
  have htbl := Primrec.list_map (Primrec.list_range.comp (primrec_tcStates.comp Primrec.snd))
    (Primrec.to₂ hrow)
  exact primrec_mkTCode (primrec_tcStates.comp Primrec.snd) htbl
    (primrec_tcStart.comp Primrec.snd)
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd)

/-- `comapTCode` matches `FinDFA.comap` verbatim under `equivTableCodeOfEquiv`. -/
theorem comapTCode_eq {α β : Type*} {A B : ℕ} (eA : α ≃ Fin A) (eB : β ≃ Fin B)
    (f : β → α) (M : FinDFA α) (fIdx : List ℕ)
    (hf : fIdx = List.ofFn fun j : Fin B ↦ (eA (f (eB.symm j))).val) :
    comapTCode fIdx (FinDFA.equivTableCodeOfEquiv eA M).1 =
      (FinDFA.equivTableCodeOfEquiv eB (M.comap f)).1 := by
  rw [FinDFA.comap_def, comapTCode, tcStates_tcode, tcAcceptList_tcode,
    show (FinDFA.equivTableCodeOfEquiv eA M).1.2.2.1 = M.start.val from tcStart_tcode eA M]
  conv_rhs => rw [FinDFA.equivTableCodeOfEquiv_val]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
  refine list_map_range_eq_ofFn M.stateCount _ _ fun q ↦ ?_
  rw [hf, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  have hst := tcStep_tcode eA M q (eA (f (eB.symm j)))
  rw [Equiv.symm_apply_apply] at hst
  exact hst

/-- Table code for `FinDFA.liftOption` from `Equiv.refl (Fin k)` to `optionFinSuccEquiv k`. -/
def liftOptionTCode (k : ℕ) (c : TCode) : TCode :=
  (c.1,
    (List.range c.1).map fun q ↦
      (List.range (k + 1)).map fun j ↦ if j = 0 then q else tcStep c q (j - 1),
    c.2.2.1,
    c.2.2.2)

/-- `liftOptionTCode` is primitive recursive. -/
theorem primrec₂_liftOptionTCode : Primrec₂ liftOptionTCode := by
  refine Primrec₂.mk ?_
  have hcell : Primrec fun y : ((ℕ × TCode) × ℕ) × ℕ ↦
      if y.2 = 0 then y.1.2 else tcStep y.1.1.2 y.1.2 (y.2 - 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.snd.comp Primrec.fst)
      (primrec_tcStep.comp (Primrec.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pred.comp Primrec.snd))))
  have htbl := primrec_tableMap
    (cell := fun (p : ℕ × TCode) q j ↦ if j = 0 then q else tcStep p.2 q (j - 1))
    (primrec_tcStates.comp Primrec.snd) (Primrec.succ.comp Primrec.fst) hcell
  exact (primrec_mkTCode (primrec_tcStates.comp Primrec.snd) htbl
    (primrec_tcStart.comp Primrec.snd)
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd)).of_eq fun _ ↦ rfl

/-- `liftOptionTCode` matches `FinDFA.liftOption` verbatim. -/
theorem liftOptionTCode_eq (k : ℕ) (M : FinDFA (Fin k)) :
    liftOptionTCode k (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (optionFinSuccEquiv k) M.liftOption).1 := by
  rw [FinDFA.liftOption_def, liftOptionTCode, tcStates_tcode, tcAcceptList_tcode,
    show (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k)) M).1.2.2.1 = M.start.val from
      tcStart_tcode _ M]
  conv_rhs => rw [FinDFA.equivTableCodeOfEquiv_val]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
  refine list_map_range_eq_ofFn M.stateCount _ _ fun q ↦
    list_map_range_eq_ofFn (k + 1) _ _ fun j ↦ ?_
  refine Fin.cases (by simp) (fun d ↦ ?_) j
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, optionFinSuccEquiv_symm_succ]
  exact tcStep_tcode (Equiv.refl (Fin k)) M q d

private def pairReindexCell (k n i j : ℕ) (pairC : TCode) (q x : ℕ) : ℕ :=
  let di := tupleDigit k n x i
  let dj := tupleDigit k n x j
  if di = 0 ∧ dj = 0 then q else tcStep pairC q (dj + (k + 1) * di)

private theorem primrec_pairReindexCell :
    Primrec fun y : (((ℕ × ℕ × ℕ × ℕ) × TCode) × ℕ) × ℕ ↦
      pairReindexCell y.1.1.1.1 y.1.1.1.2.1 y.1.1.1.2.2.1 y.1.1.1.2.2.2 y.1.1.2 y.1.2 y.2 := by
  let Y := (((ℕ × ℕ × ℕ × ℕ) × TCode) × ℕ) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec fun y : Y ↦ y.1.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hi : Primrec fun y : Y ↦ y.1.1.1.2.2.1 :=
    Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hj : Primrec fun y : Y ↦ y.1.1.1.2.2.2 :=
    Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hc : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hdi := primrec_tupleDigit.comp (Primrec.pair (Primrec.pair hk hn) (Primrec.pair hx hi))
  have hdj := primrec_tupleDigit.comp (Primrec.pair (Primrec.pair hk hn) (Primrec.pair hx hj))
  have hcond := (Primrec.eq.comp hdi (Primrec.const 0)).and (Primrec.eq.comp hdj (Primrec.const 0))
  have hidx := Primrec.nat_add.comp hdj (Primrec.nat_mul.comp (Primrec.succ.comp hk) hdi)
  exact (Primrec.ite hcond hq
    (primrec_tcStep.comp (Primrec.pair hc (Primrec.pair hq hidx)))).of_eq fun _ ↦ rfl

/-- Table code for `reindexCoords ![i, j] (M.comap fun f ↦ (f 0, f 1))`. -/
def pairReindexTCode (k n i j : ℕ) (pairC : TCode) : TCode :=
  (pairC.1,
    (List.range pairC.1).map
      (fun q ↦ (List.range ((k + 1) ^ n)).map (pairReindexCell k n i j pairC q)),
    pairC.2.2.1,
    pairC.2.2.2)

/-- `pairReindexTCode` is primitive recursive. -/
theorem primrec_pairReindexTCode :
    Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × TCode ↦
      pairReindexTCode p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  let P := (ℕ × ℕ × ℕ × ℕ) × TCode
  have hk : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun p : P ↦ p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun p : P ↦ p.2 := Primrec.snd
  have htbl := primrec_tableMap
    (cell := fun (p : P) q x ↦ pairReindexCell p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 q x)
    (primrec_tcStates.comp hc) (primrec_pow_succ hk hn) primrec_pairReindexCell
  exact (primrec_mkTCode (primrec_tcStates.comp hc) htbl (primrec_tcStart.comp hc)
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp hc)).of_eq fun _ ↦ rfl

/-- `pairReindexTCode` matches `reindexCoords ![i, j] (M.comap fun f ↦ (f 0, f 1))` verbatim. -/
theorem pairReindexTCode_eq {k n : ℕ} (i j : Fin n)
    (M : FinDFA (Option (Fin k) × Option (Fin k))) :
    pairReindexTCode k n i.val j.val (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n)
        (reindexCoords ![i, j] (M.comap fun f ↦ (f 0, f 1)))).1 := by
  rw [reindexCoords_def, FinDFA.comap_def, pairReindexTCode, tcStates_tcode, tcAcceptList_tcode,
    show (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) M).1.2.2.1 = M.start.val from
      tcStart_tcode _ M]
  conv_rhs => rw [FinDFA.equivTableCodeOfEquiv_val]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
  refine list_map_range_eq_ofFn M.stateCount _ _ fun q ↦
    list_map_range_eq_ofFn ((k + 1) ^ n) _ _ fun x ↦ ?_
  unfold pairReindexCell
  set a := (tupleOptionFinEquiv k n).symm x
  have hdi : tupleDigit k n x.val i.val = (optionFinSuccEquiv k (a i)).val :=
    (tupleOptionFinEquiv_symm_digit k n x i).symm
  have hdj : tupleDigit k n x.val j.val = (optionFinSuccEquiv k (a j)).val :=
    (tupleOptionFinEquiv_symm_digit k n x j).symm
  have hall : ((List.finRange 2).all fun r ↦ (a (![i, j] r)).isNone) =
      decide ((optionFinSuccEquiv k (a i)).val = 0 ∧ (optionFinSuccEquiv k (a j)).val = 0) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq,
      optionFinSuccEquiv_val_eq_zero_iff, optionFinSuccEquiv_val_eq_zero_iff]
    constructor
    · intro h2
      exact ⟨Option.isNone_iff_eq_none.mp (h2 0 (List.mem_finRange 0)),
        Option.isNone_iff_eq_none.mp (h2 1 (List.mem_finRange 1))⟩
    · rintro ⟨hi0, hj0⟩ r _
      fin_cases r
      · simp [hi0]
      · simp [hj0]
  dsimp only
  rw [hdi, hdj, hall]
  by_cases h0 : (optionFinSuccEquiv k (a i)).val = 0 ∧ (optionFinSuccEquiv k (a j)).val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hpair : (optionFinSuccEquiv k (a j)).val + (k + 1) * (optionFinSuccEquiv k (a i)).val =
        (pairOptionFinEquiv k (a i, a j)).val := by
      rw [pairOptionFinEquiv_def]; rfl
    rw [hpair]
    have hst := tcStep_tcode (pairOptionFinEquiv k) M q (pairOptionFinEquiv k (a i, a j))
    rw [Equiv.symm_apply_apply] at hst
    exact hst

end CoreCombinators

section ConvWordAndLlex

private def convWordBad (k n m x : ℕ) : Bool :=
  decide (x = 0) ||
    (List.range n).any fun i ↦ m.testBit i && decide (tupleDigit k n x i ≠ 0)

private def convWordNextMask (k n m x : ℕ) : ℕ :=
  boolListToMask ((List.range n).map fun i ↦ m.testBit i || decide (tupleDigit k n x i = 0))

private def convWordStepVal (k n q x : ℕ) : ℕ :=
  if q = 0 then 0
  else if convWordBad k n (q - 1) x then 0
  else 1 + convWordNextMask k n (q - 1) x

/-- Table code matching `Computability.convWordDFA (Fin k) n`. -/
def convWordTCode (k n : ℕ) : TCode :=
  (2 ^ n + 1,
    (List.range (2 ^ n + 1)).map fun q ↦
      (List.range ((k + 1) ^ n)).map fun x ↦ convWordStepVal k n q x,
    1,
    (List.range (2 ^ n + 1)).map fun q ↦ decide (q ≠ 0))

private theorem primrec_convWordBad :
    Primrec fun y : (ℕ × ℕ) × ℕ × ℕ ↦ convWordBad y.1.1 y.1.2 y.2.1 y.2.2 := by
  let Y := (ℕ × ℕ) × ℕ × ℕ
  have hkn : Primrec fun y : Y ↦ y.1 := Primrec.fst
  have hn : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hm : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hitem : Primrec₂ fun (y : Y) (i : ℕ) ↦
      y.2.1.testBit i && decide (tupleDigit y.1.1 y.1.2 y.2.2 i ≠ 0) :=
    Primrec.to₂ (Primrec.and.comp
      (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
      ((Primrec.eq.comp
        (primrec_tupleDigit.comp (Primrec.pair (hkn.comp Primrec.fst)
          (Primrec.pair (hx.comp Primrec.fst) Primrec.snd)))
        (Primrec.const 0)).not.decide))
  exact Primrec.or.comp (Primrec.eq.comp hx (Primrec.const 0)).decide
    (primrec_list_any (Primrec.list_range.comp hn) hitem)

private theorem primrec_convWordNextMask :
    Primrec fun y : (ℕ × ℕ) × ℕ × ℕ ↦ convWordNextMask y.1.1 y.1.2 y.2.1 y.2.2 := by
  let Y := (ℕ × ℕ) × ℕ × ℕ
  have hkn : Primrec fun y : Y ↦ y.1 := Primrec.fst
  have hn : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hm : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hbit : Primrec₂ fun (y : Y) (i : ℕ) ↦
      y.2.1.testBit i || decide (tupleDigit y.1.1 y.1.2 y.2.2 i = 0) :=
    Primrec.to₂ (Primrec.or.comp
      (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
      ((Primrec.eq.comp
        (primrec_tupleDigit.comp (Primrec.pair (hkn.comp Primrec.fst)
          (Primrec.pair (hx.comp Primrec.fst) Primrec.snd)))
        (Primrec.const 0)).decide))
  exact primrec_boolListToMask.comp (Primrec.list_map (Primrec.list_range.comp hn) hbit)

private theorem primrec_convWordStepVal :
    Primrec fun y : ((ℕ × ℕ) × ℕ) × ℕ ↦ convWordStepVal y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  let Y := ((ℕ × ℕ) × ℕ) × ℕ
  have hkn : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have harg : Primrec fun y : Y ↦ (y.1.1, y.1.2 - 1, y.2) :=
    Primrec.pair hkn (Primrec.pair (Primrec.pred.comp hq) hx)
  exact Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (primrec_convWordBad.comp harg) (Primrec.const true))
      (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.const 1) (primrec_convWordNextMask.comp harg)))

/-- `convWordTCode` is primitive recursive. -/
theorem primrec₂_convWordTCode : Primrec₂ convWordTCode := by
  refine Primrec₂.mk ?_
  have hN : Primrec fun p : ℕ × ℕ ↦ 2 ^ p.2 + 1 :=
    Primrec.succ.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)
  have htbl := primrec_tableMap (cell := fun (p : ℕ × ℕ) q x ↦ convWordStepVal p.1 p.2 q x)
    hN (primrec_pow_succ Primrec.fst Primrec.snd) primrec_convWordStepVal
  have hacc := Primrec.list_map (Primrec.list_range.comp hN)
    (Primrec.to₂ (Primrec.eq.comp Primrec.snd (Primrec.const 0)).not.decide)
  exact (primrec_mkTCode hN htbl (Primrec.const 1) hacc).of_eq fun _ ↦ rfl

/-- `convWordTCode` matches `Computability.convWordDFA (Fin k) n` verbatim. -/
theorem convWordTCode_eq (k n : ℕ) :
    convWordTCode k n =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (convWordDFA (Fin k) n)).1 := by
  let eQ : Option (Fin n → Bool) ≃ Fin (2 ^ n + 1) :=
    (Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans (optionFinSuccEquiv (2 ^ n))
  have heQ0 : eQ.symm 0 = none := by
    rw [Equiv.symm_trans_apply, optionFinSuccEquiv_symm_zero]; rfl
  have heQs : ∀ m : Fin (2 ^ n), eQ.symm m.succ = some (fun i : Fin n ↦ m.val.testBit i.val) := by
    intro m
    rw [Equiv.symm_trans_apply, optionFinSuccEquiv_symm_succ, ← Equiv.optionCongr_symm,
      Equiv.optionCongr_apply, Option.map_some]
    congr 1
    funext i
    exact FinDFA.boolFunEquivFin_symm_apply n m i
  rw [convWordDFA_def, FinDFA.ofEquiv_def]
  exact eq_tcode_of_components (tupleOptionFinEquiv k n)
    ⟨2 ^ n + 1, fun q a ↦ eQ (convWordStep (eQ.symm q) a),
      eQ (some fun _ ↦ false), fun q ↦ (eQ.symm q).isSome⟩
    (convWordStepVal k n) 1 (fun q ↦ decide (q ≠ 0))
    (fun q x ↦ Fin.cases (by
        dsimp only
        rw [heQ0, convWordStep_none]
        unfold convWordStepVal
        simp [eQ])
      (fun m ↦ by
        set a := (tupleOptionFinEquiv k n).symm x
        have hdigit : ∀ i : Fin n, tupleDigit k n x.val i.val = (optionFinSuccEquiv k (a i)).val :=
          fun i ↦ (tupleOptionFinEquiv_symm_digit k n x i).symm
        have hany : ((List.range n).any fun i ↦
            m.val.testBit i && decide (tupleDigit k n x.val i ≠ 0)) =
            ((List.finRange n).any fun i ↦ m.val.testBit i.val && (a i).isSome) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          constructor
          · rintro ⟨i, hi, hbit⟩
            rw [List.mem_range] at hi
            refine ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
            rw [hdigit ⟨i, hi⟩] at hbit
            cases hai : a ⟨i, hi⟩
            · simp [hai] at hbit
            · simpa [hai] using hbit
          · rintro ⟨i, _, hbit⟩
            refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
            rw [hdigit i]
            cases hai : a i
            · simp [hai] at hbit
            · simpa [hai] using hbit
        have hbad_eq : convWordBad k n m.val x.val =
            (((List.finRange n).all fun i ↦ (a i).isNone) ||
              ((List.finRange n).any fun i ↦ m.val.testBit i.val && (a i).isSome)) := by
          unfold convWordBad
          rw [all_isNone_tupleOptionFinEquiv_symm, hany]
        dsimp only
        rw [heQs m, convWordStep_some]
        unfold convWordStepVal
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hbad_eq]
        split_ifs with hbad
        · simp [eQ]
        · have hmask : convWordNextMask k n m.val x.val =
              (FinDFA.boolFunEquivFin n
                (fun i : Fin n ↦ m.val.testBit i.val || (a i).isNone)).val :=
            boolListToMask_map_range n _ _ fun i ↦ by
              rw [hdigit i]
              cases hai : a i <;> simp
          rw [hmask]
          simp [eQ, Nat.add_comm]) q)
    (by
      change 1 = (eQ (some fun _ ↦ false)).val
      simp only [eQ, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
        optionFinSuccEquiv_some, Fin.val_succ, val_boolFunEquivFin_false])
    (fun q ↦ Fin.cases (by dsimp only; rw [heQ0]; rfl)
      (fun m ↦ by dsimp only; rw [heQs m]; simp) q)

private def llexStepVal (k q x : ℕ) : ℕ :=
  let d₁ := x / (k + 1)
  let d₂ := x % (k + 1)
  if d₁ = 0 ∧ d₂ ≠ 0 then if q < 4 then 3 else 4
  else if d₁ ≠ 0 ∧ d₂ ≠ 0 then
    if q = 0 then if d₁ < d₂ then 1 else if d₁ = d₂ then 0 else 2
    else if q = 1 then 1
    else if q = 2 then 2
    else 4
  else 4

/-- Table code matching `Computability.llexLtDFA k` under `pairOptionFinEquiv k`. -/
def llexLtTCode (k : ℕ) : TCode :=
  (5,
    (List.range 5).map fun q ↦
      (List.range ((k + 1) * (k + 1))).map fun x ↦ llexStepVal k q x,
    0,
    (List.range 5).map fun q ↦ decide (q = 1 ∨ q = 3))

private theorem primrec_llexStepVal :
    Primrec fun y : (ℕ × ℕ) × ℕ ↦ llexStepVal y.1.1 y.1.2 y.2 := by
  let Y := (ℕ × ℕ) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hd₁ := Primrec.nat_div.comp hx (Primrec.succ.comp hk)
  have hd₂ := Primrec.nat_mod.comp hx (Primrec.succ.comp hk)
  have h01 := (Primrec.eq.comp hd₁ (Primrec.const 0)).and
    (Primrec.eq.comp hd₂ (Primrec.const 0)).not
  have h11 := (Primrec.eq.comp hd₁ (Primrec.const 0)).not.and
    (Primrec.eq.comp hd₂ (Primrec.const 0)).not
  have hq0 := Primrec.ite (Primrec.nat_lt.comp hd₁ hd₂) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp hd₁ hd₂) (Primrec.const 0) (Primrec.const 2))
  have hbranch2 := Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) hq0
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 1)) (Primrec.const 1)
      (Primrec.ite (Primrec.eq.comp hq (Primrec.const 2)) (Primrec.const 2) (Primrec.const 4)))
  exact (Primrec.ite h01
    (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 4)) (Primrec.const 3) (Primrec.const 4))
    (Primrec.ite h11 hbranch2 (Primrec.const 4))).of_eq fun _ ↦ rfl

/-- `llexLtTCode` is primitive recursive. -/
theorem primrec_llexLtTCode : Primrec llexLtTCode := by
  have htbl := primrec_tableMap (cell := llexStepVal) (Primrec.const 5)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.id) (Primrec.succ.comp Primrec.id))
    primrec_llexStepVal
  exact (primrec_mkTCode (Primrec.const 5) htbl (Primrec.const 0)
    (Primrec.const ((List.range 5).map fun q ↦ decide (q = 1 ∨ q = 3)))).of_eq fun _ ↦ rfl

/-- `llexLtTCode` matches `Computability.llexLtDFA k` verbatim under `pairOptionFinEquiv k`. -/
theorem llexLtTCode_eq (k : ℕ) :
    llexLtTCode k = (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) (llexLtDFA k)).1 := by
  rw [llexLtDFA_def]
  exact eq_tcode_of_components (pairOptionFinEquiv k)
    ⟨5, llexStep k, 0, fun q ↦ q == 1 || q == 3⟩
    (llexStepVal k) 0 (fun q ↦ decide (q = 1 ∨ q = 3))
    (fun q x ↦ by
      set ab := (pairOptionFinEquiv k).symm x
      have hx : x = pairOptionFinEquiv k ab := (Equiv.apply_symm_apply _ x).symm
      have hxval : x.val = (optionFinSuccEquiv k ab.2).val +
          (k + 1) * (optionFinSuccEquiv k ab.1).val := by
        rw [hx, pairOptionFinEquiv_def]; rfl
      have hd₁ : x.val / (k + 1) = (optionFinSuccEquiv k ab.1).val := by
        rw [hxval, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
          Nat.div_eq_of_lt (optionFinSuccEquiv k ab.2).isLt, Nat.zero_add]
      have hd₂ : x.val % (k + 1) = (optionFinSuccEquiv k ab.2).val := by
        rw [hxval, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (optionFinSuccEquiv k ab.2).isLt]
      change llexStepVal k q.val x.val = (llexStep k q ab).val
      unfold llexStepVal
      rw [hd₁, hd₂, llexStep_def]
      rcases ab with ⟨o₁, o₂⟩
      fin_cases q <;> rcases o₁ with _ | a <;> rcases o₂ with _ | b
      all_goals
        simp only [optionFinSuccEquiv_none, optionFinSuccEquiv_some, Fin.val_zero, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ne_eq, not_false_eq_true, and_true,
          ↓reduceIte, and_self, Order.lt_add_one_iff, Order.add_one_le_iff, Fin.val_fin_lt,
          Nat.add_right_cancel_iff, Fin.isValue, not_true_eq_false, Nat.reduceLT, Nat.reduceEqDiff]
      all_goals try rfl
      by_cases hlt : a < b
      · simp [hlt]
      · by_cases heq : a = b
        · simp [heq]
        · have hne : a.val ≠ b.val := fun h ↦ heq (Fin.ext h)
          simp [hlt, heq, hne])
    rfl
    (fun q ↦ by fin_cases q <;> rfl)

end ConvWordAndLlex

end Papers.arxiv_2409_03113
