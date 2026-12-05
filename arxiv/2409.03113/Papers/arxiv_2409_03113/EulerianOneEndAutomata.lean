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
public import Mathlib.Computability.Partrec
public import Papers.arxiv_2409_03113.Defs

import Papers.arxiv_2409_03113.EulerianOneEndAutomataBase
import Papers.arxiv_2409_03113.EulerianOneEndAutomataProj

/-!
# Effective Counting First-Order Decidability on Automatic Graphs

This module formalizes Lemma 5.4 (`\label{lem:automatic}`,
`main.tex`, L2003-L2005): there is a uniform computable (in fact
primitive recursive) decision procedure which, given an automatic presentation of a graph $G$ and
a closed sentence $\sigma$ of first-order logic extended with $\exists^{\mathrm{even}}$,
$\exists^{\mathrm{odd}}$, and $\exists^\infty$ quantifiers, returns the exact truth value of
$G \models \sigma$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_03113.CodedCountingFOSentence`,
  `Papers.arxiv_2409_03113.formulaToPostfix`,
  `Papers.arxiv_2409_03113.formulaStackStep`,
  `Papers.arxiv_2409_03113.isValidFormulaPostfix`,
  `Papers.arxiv_2409_03113.formulaEquivPostfix`,
  `Papers.arxiv_2409_03113.instPrimcodableCodedCountingFOSentence`: transparent postfix coding
  and `Primcodable` wrapper for closed `Computability.CountingFOSentence` formulas.
* `Papers.arxiv_2409_03113.compileCountingFormula`,
  `Papers.arxiv_2409_03113.evalBool_compileCountingFormula_padTuple`,
  `Papers.arxiv_2409_03113.decideAutomaticSentence`,
  `Papers.arxiv_2409_03113.decideAutomaticSentence_eq_true_iff`: effective automaton compiler
  over `Computability.canonicalDomainDFA` and soundness on arbitrary automatic presentations.
* `Papers.arxiv_2409_03113.primrec_decideAutomaticSentence`,
  `Papers.arxiv_2409_03113.computable_decideAutomaticSentence`,
  `Papers.arxiv_2409_03113.computable_decideAutomaticSentence_const`,
  `Papers.arxiv_2409_03113.lemma_5_4_automatic`: uniform primitive recursiveness, uniform
  computability, fixed-sentence computability on `Σ k, AutomaticPresentationCode k`, and Lemma 5.4.

## Source correspondence

* `main.tex`:
  - Section 5, Lemma 5.4 (`\label{lem:automatic}`, L2003-L2005):
    `CodedCountingFOSentence`, `compileCountingFormula`, `decideAutomaticSentence`,
    `decideAutomaticSentence_eq_true_iff`, `primrec_decideAutomaticSentence`,
    `computable_decideAutomaticSentence`, `computable_decideAutomaticSentence_const`,
    `lemma_5_4_automatic`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2409_03113

open Computability

section PostfixCoding

/-- Serializes a `CountingFOFormula n` in postfix order as four-tuples `(tag, arity, i, j)`. -/
def formulaToPostfix : {n : ℕ} → CountingFOFormula n → List (ℕ × ℕ × ℕ × ℕ)
  | n, .falsum => [(0, n, 0, 0)]
  | n, .eq i j => [(1, n, i.val, j.val)]
  | n, .adj i j => [(2, n, i.val, j.val)]
  | n, .imp φ ψ => formulaToPostfix φ ++ formulaToPostfix ψ ++ [(3, n, 0, 0)]
  | n, .ex φ => formulaToPostfix φ ++ [(4, n, 0, 0)]
  | n, .exInf φ => formulaToPostfix φ ++ [(5, n, 0, 0)]
  | n, .exEven φ => formulaToPostfix φ ++ [(6, n, 0, 0)]
  | n, .exOdd φ => formulaToPostfix φ ++ [(7, n, 0, 0)]

/-- Single-step arity-stack validator for postfix streams of `CountingFOFormula`. -/
def formulaStackStep : Option (List ℕ) → (ℕ × ℕ × ℕ × ℕ) → Option (List ℕ)
  | none, _ => none
  | some stk, (t, m, a, b) =>
    if t = 0 then if a = 0 ∧ b = 0 then some (m :: stk) else none
    else if t = 1 ∨ t = 2 then if a < m ∧ b < m then some (m :: stk) else none
    else if t = 3 then
      if 2 ≤ stk.length ∧ (a = 0 ∧ b = 0) ∧ stk.getD 1 0 = m ∧ stk.getD 0 0 = m then
        some (m :: stk.tail.tail) else none
    else if (t = 4 ∨ t = 5) ∨ (t = 6 ∨ t = 7) then
      if 1 ≤ stk.length ∧ (a = 0 ∧ b = 0) ∧ stk.getD 0 0 = m + 1 then some (m :: stk.tail)
      else none
    else none

/-- Boolean validity test for postfix token streams encoding `CountingFOFormula n`. -/
def isValidFormulaPostfix (n : ℕ) (toks : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (toks.foldl formulaStackStep (some []) = some [n])

private theorem primrec₂_formulaStackStep : Primrec₂ formulaStackStep := by
  let X := (Option (List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × List ℕ
  have ht : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec fun x : X ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ha : Primrec fun x : X ↦ x.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hb : Primrec fun x : X ↦ x.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hlen : Primrec fun x : X ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hg0 : Primrec fun x : X ↦ x.2.getD 0 0 :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
  have hg1 : Primrec fun x : X ↦ x.2.getD 1 0 :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1)
  have htl1 : Primrec fun x : X ↦ x.2.tail := Primrec.list_tail.comp Primrec.snd
  have htl2 : Primrec fun x : X ↦ x.2.tail.tail := Primrec.list_tail.comp htl1
  have haz : PrimrecPred fun x : X ↦ x.1.2.2.2.1 = 0 ∧ x.1.2.2.2.2 = 0 :=
    (Primrec.eq.comp ha (Primrec.const 0)).and (Primrec.eq.comp hb (Primrec.const 0))
  have hablt : PrimrecPred fun x : X ↦ x.1.2.2.2.1 < x.1.2.2.1 ∧ x.1.2.2.2.2 < x.1.2.2.1 :=
    (Primrec.nat_lt.comp ha hm).and (Primrec.nat_lt.comp hb hm)
  have hpush : Primrec fun x : X ↦ some (x.1.2.2.1 :: x.2) :=
    Primrec.option_some.comp (Primrec.list_cons.comp hm Primrec.snd)
  have hbin := Primrec.ite ((Primrec.nat_le.comp (Primrec.const 2) hlen).and
    (haz.and ((Primrec.eq.comp hg1 hm).and (Primrec.eq.comp hg0 hm))))
    (Primrec.option_some.comp (Primrec.list_cons.comp hm htl2)) (Primrec.const none)
  have hunary := Primrec.ite ((Primrec.nat_le.comp (Primrec.const 1) hlen).and
    (haz.and (Primrec.eq.comp hg0 (Primrec.succ.comp hm))))
    (Primrec.option_some.comp (Primrec.list_cons.comp hm htl1)) (Primrec.const none)
  have hsome : Primrec fun x : X ↦ formulaStackStep (some x.2) x.1.2 :=
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.ite haz hpush (Primrec.const none))
      (Primrec.ite ((Primrec.eq.comp ht (Primrec.const 1)).or
          (Primrec.eq.comp ht (Primrec.const 2))) (Primrec.ite hablt hpush (Primrec.const none))
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) hbin
          (Primrec.ite (((Primrec.eq.comp ht (Primrec.const 4)).or
              (Primrec.eq.comp ht (Primrec.const 5))).or
            ((Primrec.eq.comp ht (Primrec.const 6)).or
              (Primrec.eq.comp ht (Primrec.const 7)))) hunary (Primrec.const none))))).of_eq
      fun ⟨⟨_, _, _, _, _⟩, _⟩ ↦ rfl
  have hall : Primrec fun p : Option (List ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦ formulaStackStep p.1 p.2 :=
    (Primrec.option_casesOn Primrec.fst (Primrec.const none) (Primrec.to₂ hsome)).of_eq
      fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> rfl
  exact Primrec.to₂ hall

/-- `isValidFormulaPostfix n toks = true` is a primitive recursive predicate. -/
theorem primrecPred_isValidFormulaPostfix (n : ℕ) :
    PrimrecPred fun toks : List (ℕ × ℕ × ℕ × ℕ) ↦ isValidFormulaPostfix n toks = true :=
  (Primrec.eq.comp
    (Primrec.list_foldl Primrec.id (Primrec.const (some []))
      (Primrec.to₂ (primrec₂_formulaStackStep.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))))
    (Primrec.const (some [n]))).of_eq fun toks ↦ by
      simp [isValidFormulaPostfix]

private def parseStep :
    Option (List (Σ m : ℕ, CountingFOFormula m)) → (ℕ × ℕ × ℕ × ℕ) →
      Option (List (Σ m : ℕ, CountingFOFormula m))
  | none, _ => none
  | some stk, (t, m, a, b) =>
    if t = 0 then if a = 0 ∧ b = 0 then some (⟨m, .falsum⟩ :: stk) else none
    else if t = 1 then if h : a < m ∧ b < m then some (⟨m, .eq ⟨a, h.1⟩ ⟨b, h.2⟩⟩ :: stk) else none
    else if t = 2 then if h : a < m ∧ b < m then some (⟨m, .adj ⟨a, h.1⟩ ⟨b, h.2⟩⟩ :: stk) else none
    else if t = 3 then
      match stk with
      | ⟨m₂, ψ⟩ :: ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m ∧ m₂ = m then
          some (⟨m, (h.2.2.1 ▸ φ).imp (h.2.2.2 ▸ ψ)⟩ :: rest)
        else none
      | _ => none
    else if t = 4 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).ex⟩ :: rest) else none
      | _ => none
    else if t = 5 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exInf⟩ :: rest) else none
      | _ => none
    else if t = 6 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exEven⟩ :: rest) else none
      | _ => none
    else if t = 7 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exOdd⟩ :: rest) else none
      | _ => none
    else none

private theorem foldl_parseStep_formulaToPostfix {n : ℕ} (φ : CountingFOFormula n)
    (stk : List (Σ m : ℕ, CountingFOFormula m)) :
    (formulaToPostfix φ).foldl parseStep (some stk) = some (⟨n, φ⟩ :: stk) := by
  induction φ generalizing stk with
  | falsum => rfl
  | eq i j | adj i j => simp [formulaToPostfix, parseStep, i.isLt, j.isLt]
  | imp φ ψ ihφ ihψ =>
    simp [formulaToPostfix, List.foldl_append, ihφ, ihψ, parseStep]
  | ex φ ih | exInf φ ih | exEven φ ih | exOdd φ ih =>
    simp [formulaToPostfix, List.foldl_append, ih, parseStep]

private theorem parseStep_one (init : List (Σ m : ℕ, CountingFOFormula m))
    (tok : ℕ × ℕ × ℕ × ℕ) :
    (parseStep (some init) tok).map (List.map Sigma.fst) =
      formulaStackStep (some (init.map Sigma.fst)) tok ∧
    (∀ stk, parseStep (some init) tok = some stk →
      (stk.reverse.flatMap fun x ↦ formulaToPostfix x.2) =
        (init.reverse.flatMap fun x ↦ formulaToPostfix x.2) ++ [tok]) := by
  rcases tok with ⟨t, m, a, b⟩; dsimp only [parseStep, formulaStackStep]
  by_cases h0 : t = 0
  · subst h0
    by_cases hz : a = 0 ∧ b = 0
    · rcases hz with ⟨rfl, rfl⟩; simp [formulaToPostfix]
    · simp [hz]
  · by_cases h12 : t = 1 ∨ t = 2
    · rcases h12 with rfl | rfl <;>
        (by_cases hl : a < m ∧ b < m <;> simp [hl, formulaToPostfix])
    · by_cases h3 : t = 3
      · subst h3; rcases init with _ | ⟨⟨m₂, ψ⟩, _ | ⟨⟨m₁, φ⟩, rest⟩⟩
        · simp
        · simp
        · by_cases hc : a = 0 ∧ b = 0 ∧ m₁ = m ∧ m₂ = m
          · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            simp [formulaToPostfix, List.append_assoc]
          · have hc' : ¬ ((a = 0 ∧ b = 0) ∧ m₁ = m ∧ m₂ = m) := by tauto
            simp [hc, hc']
      · by_cases h47 : (t = 4 ∨ t = 5) ∨ (t = 6 ∨ t = 7)
        · rcases h47 with (rfl | rfl) | (rfl | rfl) <;>
            (rcases init with _ | ⟨⟨m₁, φ⟩, rest⟩
             · simp
             · by_cases hc : a = 0 ∧ b = 0 ∧ m₁ = m + 1
               · rcases hc with ⟨rfl, rfl, rfl⟩
                 simp [formulaToPostfix, List.append_assoc]
               · have hc' : ¬ ((a = 0 ∧ b = 0) ∧ m₁ = m + 1) := by tauto
                 simp [hc, hc'])
        · have hb : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 := by tauto
          rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩; simp [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem foldl_parseStep_none :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), l.foldl parseStep none = none
  | [] => rfl | _ :: l => foldl_parseStep_none l

private theorem foldl_formulaStackStep_none :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), l.foldl formulaStackStep none = none
  | [] => rfl | _ :: l => foldl_formulaStackStep_none l

private theorem parseStep_foldl :
    ∀ (toks : List (ℕ × ℕ × ℕ × ℕ)) (init : List (Σ m : ℕ, CountingFOFormula m)),
      (toks.foldl parseStep (some init)).map (List.map Sigma.fst) =
        toks.foldl formulaStackStep (some (init.map Sigma.fst)) ∧
      (∀ stk, toks.foldl parseStep (some init) = some stk →
        (stk.reverse.flatMap fun x ↦ formulaToPostfix x.2) =
          (init.reverse.flatMap fun x ↦ formulaToPostfix x.2) ++ toks)
  | [], init => ⟨rfl, fun stk h ↦ by cases h; simp⟩
  | tok :: toks, init => by
    obtain ⟨h1, h2⟩ := parseStep_one init tok
    rw [List.foldl_cons, List.foldl_cons, ← h1]
    cases hp : parseStep (some init) tok with
    | none => simp [foldl_parseStep_none, foldl_formulaStackStep_none]
    | some mid =>
      obtain ⟨ih1, ih2⟩ := parseStep_foldl toks mid
      exact ⟨ih1, fun stk hfin ↦ by rw [ih2 stk hfin, h2 mid hp, List.append_assoc]; rfl⟩

private def decodeAux {n : ℕ} :
    (res : Option (List (Σ m : ℕ, CountingFOFormula m))) →
      res.map (List.map Sigma.fst) = some [n] → CountingFOFormula n
  | some [⟨_, φ⟩], hm => (List.head_eq_of_cons_eq (Option.some.inj hm)) ▸ φ
  | none, hm | some [], hm | some (_ :: _ :: _), hm => nomatch hm

/-- Computable bijection between `CountingFOFormula n` and validated postfix token streams. -/
def formulaEquivPostfix (n : ℕ) :
    CountingFOFormula n ≃ { toks : List (ℕ × ℕ × ℕ × ℕ) // isValidFormulaPostfix n toks = true }
where
  toFun φ := ⟨formulaToPostfix φ, by
    have h := (parseStep_foldl (formulaToPostfix φ) []).1
    rw [foldl_parseStep_formulaToPostfix] at h
    exact decide_eq_true h.symm⟩
  invFun c := decodeAux (c.1.foldl parseStep (some [])) (by
    have h := (parseStep_foldl c.1 []).1
    simp only [List.map_nil] at h
    exact h.trans (of_decide_eq_true c.2))
  left_inv φ := by
    dsimp only; generalize_proofs hm; revert hm
    rw [foldl_parseStep_formulaToPostfix]; intro _; rfl
  right_inv := by
    rintro ⟨toks, hcode⟩; apply Subtype.ext; dsimp only; generalize_proofs hm; revert hm
    have hinv := (parseStep_foldl toks []).2
    rcases hp : toks.foldl parseStep (some []) with _ | ⟨_ | ⟨⟨m, φ⟩, _ | _⟩⟩
    · intro hm; nomatch hm
    · intro hm; nomatch hm
    · intro hm; have hmn : m = n := List.head_eq_of_cons_eq (Option.some.inj hm); subst hmn
      dsimp only [decodeAux]; simpa using hinv [⟨m, φ⟩] hp
    · intro hm; nomatch hm

/-- Thin wrapper around `Computability.CountingFOSentence` equipped with a transparent postfix
`Primcodable` encoding. -/
structure CodedCountingFOSentence where
  /-- Underlying closed $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}},
  \exists^\infty)$ sentence. -/
  val : CountingFOSentence
  deriving DecidableEq

/-- Equivalence between `CodedCountingFOSentence` and validated postfix sentence codes. -/
def codedSentenceEquivPostfix :
    CodedCountingFOSentence ≃
      { toks : List (ℕ × ℕ × ℕ × ℕ) // isValidFormulaPostfix 0 toks = true } where
  toFun s := formulaEquivPostfix 0 s.val
  invFun c := ⟨(formulaEquivPostfix 0).symm c⟩
  left_inv s := by cases s; simp
  right_inv c := by simp

/-- Transparent postfix `Primcodable` instance on `CodedCountingFOSentence`. -/
instance instPrimcodableCodedCountingFOSentence : Primcodable CodedCountingFOSentence :=
  @Primcodable.ofEquiv _ CodedCountingFOSentence
    (Primcodable.subtype (primrecPred_isValidFormulaPostfix 0)) codedSentenceEquivPostfix

end PostfixCoding

section CompilerAndSoundness

/-- Effective automaton compiler for `CountingFOFormula n` over an `AutomaticPresentationCode k`,
restricting every quantified coordinate to `Computability.canonicalDomainDFA P`. -/
def compileCountingFormula {k : ℕ} (P : AutomaticPresentationCode k) :
    {n : ℕ} → CountingFOFormula n → FinDFA (Fin n → Option (Fin k))
  | _, .falsum => ⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩
  | _, .eq i j => reindexCoords ![i, j] (P.eqDFA.comap fun f ↦ (f 0, f 1))
  | _, .adj i j => reindexCoords ![i, j] (P.adjDFA.comap fun f ↦ (f 0, f 1))
  | _, .imp φ ψ =>
    (compileCountingFormula P φ).prod (compileCountingFormula P ψ)
      fun q₁ q₂ ↦
        !(compileCountingFormula P φ).accept q₁ || (compileCountingFormula P ψ).accept q₂
  | n, .ex φ =>
    projLastDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileCountingFormula P φ))
  | n, .exInf φ =>
    projInfDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileCountingFormula P φ))
  | n, .exEven φ =>
    projEvenDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileCountingFormula P φ))
  | n, .exOdd φ =>
    projOddDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileCountingFormula P φ))

private noncomputable def fiberEquiv {V : Type u} {G : SimpleGraph V} {k n : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) (φ : CountingFOFormula (n + 1))
    (u : Fin n → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true})
    (ih : ∀ u' : Fin (n + 1) → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true},
      (compileCountingFormula P φ).evalBool (padTuple fun i ↦ (u' i).1) = true ↔
        φ.Realize G (canonicalEquiv hP ∘ u')) :
    ({w : List (Fin k) |
      (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
        (compileCountingFormula P φ)).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) =
          true} : Set _) ≃
      ({x : V | φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) x)} : Set V) := by
  let C := {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}
  have hiff : ∀ w : List (Fin k),
      (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
        (compileCountingFormula P φ)).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) = true ↔
      ∃ hw : (canonicalDomainDFA P).evalBool w = true,
        φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP ⟨w, hw⟩)) := fun w ↦ by
    rw [FinDFA.evalBool_prodInter, Bool.and_eq_true, FinDFA.evalBool_comap,
      FinDFA.evalBool_liftOption, List.filterMap_map]
    change (canonicalDomainDFA P).evalBool
        ((padTuple (Fin.snoc (fun i ↦ (u i).1) w)).filterMap fun a ↦ a (Fin.last n)) = true ∧ _ ↔ _
    rw [filterMap_padTuple, Fin.snoc_last]
    have hbody : ∀ hw : (canonicalDomainDFA P).evalBool w = true,
        (compileCountingFormula P φ).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) = true ↔
          φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP ⟨w, hw⟩)) := fun hw ↦ by
      let w' : C := ⟨w, hw⟩
      have hsnoc : Fin.snoc (fun i ↦ (u i).1) w =
          fun i ↦ (@Fin.snoc n (fun _ ↦ C) u w' i).1 :=
        funext fun i ↦ Fin.lastCases (by simp [w']) (fun _ ↦ by simp) i
      have henv : canonicalEquiv hP ∘ @Fin.snoc n (fun _ ↦ C) u w' =
          Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP w') :=
        funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      rw [hsnoc, ih, henv]
    exact ⟨fun ⟨hw, hc⟩ ↦ ⟨hw, (hbody hw).mp hc⟩, fun ⟨hw, hr⟩ ↦ ⟨hw, (hbody hw).mpr hr⟩⟩
  exact (Equiv.subtypeEquivRight hiff).trans
    { toFun := fun w ↦ ⟨canonicalEquiv hP ⟨w.1, w.2.1⟩, w.2.2⟩
      invFun := fun x ↦
        let w := (canonicalEquiv hP).symm x.1
        ⟨w.1, w.2, by
          have hw : canonicalEquiv hP ⟨w.1, w.2⟩ = x.1 := (canonicalEquiv hP).apply_symm_apply x.1
          rw [hw]; exact x.2⟩
      left_inv := fun ⟨w, hw, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((canonicalEquiv hP).symm_apply_apply ⟨w, hw⟩)
      right_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext; dsimp only; exact (canonicalEquiv hP).apply_symm_apply x }

/-- Exact soundness and completeness of `compileCountingFormula` on canonical representatives. -/
theorem evalBool_compileCountingFormula_padTuple {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) {n : ℕ} (φ : CountingFOFormula n)
    (u : Fin n → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}) :
    (compileCountingFormula P φ).evalBool (padTuple fun i ↦ (u i).1) = true ↔
      φ.Realize G (canonicalEquiv hP ∘ u) := by
  induction φ with
  | falsum => simp [compileCountingFormula, FinDFA.evalBool_def]
  | @eq m i j =>
    have hcomp : ((fun r : Fin m ↦ (u r).1) ∘ ![i, j]) = ![(u i).1, (u j).1] :=
      funext fun r ↦ Fin.cases rfl (fun s ↦ Fin.cases rfl (fun t ↦ nomatch t) s) r
    simp only [compileCountingFormula, evalBool_reindexCoords_padTuple, FinDFA.evalBool_comap,
      hcomp, ← padPair_eq_map_padTuple, eqDFA_evalBool_padPair_canonical_iff hP,
      CountingFOFormula.realize_eq, Function.comp_apply, (canonicalEquiv hP).injective.eq_iff]
  | @adj m i j =>
    have hcomp : ((fun r : Fin m ↦ (u r).1) ∘ ![i, j]) = ![(u i).1, (u j).1] :=
      funext fun r ↦ Fin.cases rfl (fun s ↦ Fin.cases rfl (fun t ↦ nomatch t) s) r
    simp only [compileCountingFormula, evalBool_reindexCoords_padTuple, FinDFA.evalBool_comap,
      hcomp, ← padPair_eq_map_padTuple, ← adj_canonicalEquiv_iff hP, CountingFOFormula.realize_adj,
      Function.comp_apply]
  | imp φ ψ ihφ ihψ =>
    simp only [compileCountingFormula, FinDFA.evalBool_prod, ← FinDFA.evalBool_def,
      CountingFOFormula.realize_imp, ← ihφ u, ← ihψ u]
    cases (compileCountingFormula P φ).evalBool (padTuple fun i ↦ (u i).1) <;>
      cases (compileCountingFormula P ψ).evalBool (padTuple fun i ↦ (u i).1) <;> simp
  | ex φ ih =>
    simp only [compileCountingFormula, evalBool_projLastDFA_padTuple, CountingFOFormula.realize_ex]
    exact ((nonempty_subtype).symm.trans (fiberEquiv hP φ u ih).nonempty_congr).trans
      nonempty_subtype
  | exInf φ ih =>
    simp only [compileCountingFormula, evalBool_projInfDFA_padTuple,
      CountingFOFormula.realize_exInf, ← Set.infinite_coe_iff]
    exact (fiberEquiv hP φ u ih).infinite_iff
  | exEven φ ih =>
    let e := fiberEquiv hP φ u ih
    simp only [compileCountingFormula, evalBool_projEvenDFA_padTuple,
      CountingFOFormula.realize_exEven, ← Set.finite_coe_iff]
    rw [Set.ncard_congr' e]; exact and_congr_left' e.finite_iff
  | exOdd φ ih =>
    let e := fiberEquiv hP φ u ih
    simp only [compileCountingFormula, evalBool_projOddDFA_padTuple,
      CountingFOFormula.realize_exOdd, ← Set.finite_coe_iff]
    rw [Set.ncard_congr' e]; exact and_congr_left' e.finite_iff

/-- Effective decision procedure for closed $\mathrm{FO}(\exists^{\mathrm{even}},
\exists^{\mathrm{odd}}, \exists^\infty)$ sentences on an `AutomaticPresentationCode`. -/
def decideAutomaticSentence {k : ℕ} (P : AutomaticPresentationCode k)
    (σ : CountingFOSentence) : Bool :=
  (compileCountingFormula P σ).evalBool []

/-- Definitional unfolding of `decideAutomaticSentence`. -/
theorem decideAutomaticSentence_def {k : ℕ} (P : AutomaticPresentationCode k)
    (σ : CountingFOSentence) :
    decideAutomaticSentence P σ = (compileCountingFormula P σ).evalBool [] := (rfl)

/-- Soundness and completeness of `decideAutomaticSentence` on any automatic presentation. -/
theorem decideAutomaticSentence_eq_true_iff {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) (σ : CountingFOSentence) :
    decideAutomaticSentence P σ = true ↔ CountingFOSentence.Realize G σ := by
  let u₀ : Fin 0 → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true} := Fin.elim0
  have hu : ([] : List (Fin 0 → Option (Fin k))) = padTuple (fun i : Fin 0 ↦ (u₀ i).1) :=
    (padTuple_zero _).symm
  have henv : (canonicalEquiv hP ∘ u₀ : Fin 0 → V) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [decideAutomaticSentence_def, hu, evalBool_compileCountingFormula_padTuple hP σ u₀, henv,
    CountingFOSentence.realize_def]

end CompilerAndSoundness

section PostfixEvaluation

private abbrev PresEnv := ℕ × TCode × TCode × TCode

private def defaultTCode : TCode := (1, [[]], 0, [false])

private def compileStackStep (env : PresEnv) (stk : List TCode)
    (tok : ℕ × ℕ × ℕ × ℕ) : List TCode :=
  let k := env.1
  let canLiftC := env.2.1
  let eqC := env.2.2.1
  let adjC := env.2.2.2
  let t := tok.1
  let n := tok.2.1
  let i := tok.2.2.1
  let j := tok.2.2.2
  if t = 0 then falsumTCode k n :: stk
  else if t = 1 then pairReindexTCode k n i j eqC :: stk
  else if t = 2 then pairReindexTCode k n i j adjC :: stk
  else if t = 3 then
    impTCode ((k + 1) ^ n) (stk.getD 1 defaultTCode) (stk.getD 0 defaultTCode) :: stk.tail.tail
  else if t = 4 then
    projLastTCode k n (restrictLastTCode k n canLiftC (stk.getD 0 defaultTCode)) :: stk.tail
  else if t = 5 then
    projInfTCode k n (restrictLastTCode k n canLiftC (stk.getD 0 defaultTCode)) :: stk.tail
  else if t = 6 then
    projEvenTCode k n (restrictLastTCode k n canLiftC (stk.getD 0 defaultTCode)) :: stk.tail
  else if t = 7 then
    projOddTCode k n (restrictLastTCode k n canLiftC (stk.getD 0 defaultTCode)) :: stk.tail
  else stk

private theorem primrec₂_compileStackStep :
    Primrec₂ fun (env : PresEnv) (stktok : List TCode × (ℕ × ℕ × ℕ × ℕ)) ↦
      compileStackStep env stktok.1 stktok.2 := by
  let Z := PresEnv × (List TCode × (ℕ × ℕ × ℕ × ℕ))
  refine Primrec₂.mk ?_
  have hk : Primrec fun z : Z ↦ z.1.1 := Primrec.fst.comp Primrec.fst
  have hcan : Primrec fun z : Z ↦ z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have heq : Primrec fun z : Z ↦ z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hadj : Primrec fun z : Z ↦ z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hstk : Primrec fun z : Z ↦ z.2.1 := Primrec.fst.comp Primrec.snd
  have ht : Primrec fun z : Z ↦ z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec fun z : Z ↦ z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec fun z : Z ↦ z.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hj : Primrec fun z : Z ↦ z.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hc0 := (Primrec.list_getD defaultTCode).comp hstk (Primrec.const 0)
  have hc1 := (Primrec.list_getD defaultTCode).comp hstk (Primrec.const 1)
  have htl1 := Primrec.list_tail.comp hstk
  have htl2 := Primrec.list_tail.comp htl1
  have hkn := Primrec.pair hk hn
  have hknij := Primrec.pair hk (Primrec.pair hn (Primrec.pair hi hj))
  have hrest := primrec_restrictLastTCode.comp (Primrec.pair hkn (Primrec.pair hcan hc0))
  have hb0 := Primrec.list_cons.comp (primrec₂_falsumTCode.comp hk hn) hstk
  have hb1 := Primrec.list_cons.comp (primrec_pairReindexTCode.comp (Primrec.pair hknij heq)) hstk
  have hb2 := Primrec.list_cons.comp (primrec_pairReindexTCode.comp (Primrec.pair hknij hadj)) hstk
  have hb3 := Primrec.list_cons.comp
    ((primrec_prodTCode (fun b₁ b₂ ↦ !b₁ || b₂)).comp
      (Primrec.pair (primrec_pow_succ hk hn) (Primrec.pair hc1 hc0)))
    htl2
  have hb4 := Primrec.list_cons.comp (primrec_projLastTCode.comp (Primrec.pair hkn hrest)) htl1
  have hb5 := Primrec.list_cons.comp (primrec_projInfTCode.comp (Primrec.pair hkn hrest)) htl1
  have hb6 := Primrec.list_cons.comp (primrec_projEvenTCode.comp (Primrec.pair hkn hrest)) htl1
  have hb7 := Primrec.list_cons.comp (primrec_projOddTCode.comp (Primrec.pair hkn hrest)) htl1
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) hb0
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) hb1
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) hb2
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) hb3
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) hb4
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) hb5
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) hb6
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) hb7 hstk)))))))).of_eq
    fun _ ↦ rfl

private def mkPresEnv (raw : ℕ × TCode × TCode × TCode) : PresEnv :=
  (raw.1, liftOptionTCode raw.1 (canonicalDomainTCode raw.1 raw.2.1 raw.2.2.1),
    raw.2.2.1, raw.2.2.2)

private theorem primrec_mkPresEnv : Primrec mkPresEnv := by
  have hk : Primrec fun raw : ℕ × TCode × TCode × TCode ↦ raw.1 := Primrec.fst
  have hdom : Primrec fun raw : ℕ × TCode × TCode × TCode ↦ raw.2.1 :=
    Primrec.fst.comp Primrec.snd
  have heq : Primrec fun raw : ℕ × TCode × TCode × TCode ↦ raw.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hadj : Primrec fun raw : ℕ × TCode × TCode × TCode ↦ raw.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcan := primrec₂_liftOptionTCode.comp hk
    (primrec_canonicalDomainTCode.comp (Primrec.pair hk (Primrec.pair hdom heq)))
  exact (Primrec.pair hk (Primrec.pair hcan (Primrec.pair heq hadj))).of_eq fun _ ↦ rfl

private theorem mkPresEnv_eq {k : ℕ} (P : AutomaticPresentationCode k) :
    mkPresEnv (equivSigmaPresentationTable ⟨k, P⟩).1 =
      (k,
        (FinDFA.equivTableCodeOfEquiv (optionFinSuccEquiv k)
          (canonicalDomainDFA P).liftOption).1,
        (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) P.eqDFA).1,
        (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) P.adjDFA).1) := by
  unfold mkPresEnv
  simp only [equivSigmaPresentationTable_val]
  rw [canonicalDomainTCode_eq P, liftOptionTCode_eq k (canonicalDomainDFA P)]

private theorem foldl_compileStackStep_formulaToPostfix {k : ℕ} (P : AutomaticPresentationCode k) :
    ∀ {n : ℕ} (φ : CountingFOFormula n) (stk : List TCode),
      (formulaToPostfix φ).foldl
          (compileStackStep (mkPresEnv (equivSigmaPresentationTable ⟨k, P⟩).1)) stk =
        (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n)
          (compileCountingFormula P φ)).1 :: stk
  | n, .falsum, stk => by
    simp only [formulaToPostfix, List.foldl_cons, List.foldl_nil, compileStackStep,
      mkPresEnv_eq, ↓reduceIte, compileCountingFormula]
    exact congrArg (· :: stk) (falsumTCode_eq k n)
  | n, .eq i j, stk => by
    simp only [formulaToPostfix, List.foldl_cons, List.foldl_nil, compileStackStep,
      mkPresEnv_eq, one_ne_zero, ↓reduceIte, compileCountingFormula]
    exact congrArg (· :: stk) (pairReindexTCode_eq i j P.eqDFA)
  | n, .adj i j, stk => by
    simp only [formulaToPostfix, List.foldl_cons, List.foldl_nil, compileStackStep,
      mkPresEnv_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, compileCountingFormula]
    exact congrArg (· :: stk) (pairReindexTCode_eq i j P.adjDFA)
  | n, .imp φ ψ, stk => by
    rw [formulaToPostfix, List.foldl_append, List.foldl_append,
      foldl_compileStackStep_formulaToPostfix P φ stk,
      foldl_compileStackStep_formulaToPostfix P ψ _]
    simp only [List.foldl_cons, List.foldl_nil, compileStackStep, mkPresEnv_eq,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
      List.getD_cons_succ, List.tail_cons, compileCountingFormula]
    exact congrArg (· :: stk)
      (prodTCode_eq (tupleOptionFinEquiv k n) (fun b₁ b₂ ↦ !b₁ || b₂) _ _)
  | n, .ex φ, stk => by
    rw [formulaToPostfix, List.foldl_append, foldl_compileStackStep_formulaToPostfix P φ stk]
    simp only [List.foldl_cons, List.foldl_nil, compileStackStep, mkPresEnv_eq,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
      List.tail_cons, compileCountingFormula]
    rw [restrictLastTCode_eq P (compileCountingFormula P φ), projLastTCode_eq]
  | n, .exInf φ, stk => by
    rw [formulaToPostfix, List.foldl_append, foldl_compileStackStep_formulaToPostfix P φ stk]
    simp only [List.foldl_cons, List.foldl_nil, compileStackStep, mkPresEnv_eq,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
      List.tail_cons, compileCountingFormula]
    rw [restrictLastTCode_eq P (compileCountingFormula P φ), projInfTCode_eq]
  | n, .exEven φ, stk => by
    rw [formulaToPostfix, List.foldl_append, foldl_compileStackStep_formulaToPostfix P φ stk]
    simp only [List.foldl_cons, List.foldl_nil, compileStackStep, mkPresEnv_eq,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
      List.tail_cons, compileCountingFormula]
    rw [restrictLastTCode_eq P (compileCountingFormula P φ), projEvenTCode_eq]
  | n, .exOdd φ, stk => by
    rw [formulaToPostfix, List.foldl_append, foldl_compileStackStep_formulaToPostfix P φ stk]
    simp only [List.foldl_cons, List.foldl_nil, compileStackStep, mkPresEnv_eq,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
      List.tail_cons, compileCountingFormula]
    rw [restrictLastTCode_eq P (compileCountingFormula P φ), projOddTCode_eq]

private def decideFromCodes (raw : ℕ × TCode × TCode × TCode)
    (toks : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let top := (toks.foldl (compileStackStep (mkPresEnv raw)) []).getD 0 defaultTCode
  tcAccept top (tcStart top)

private theorem primrec₂_decideFromCodes : Primrec₂ decideFromCodes := by
  refine Primrec₂.mk ?_
  let P := (ℕ × TCode × TCode × TCode) × List (ℕ × ℕ × ℕ × ℕ)
  have hstep : Primrec₂ fun (p : P) (stktok : List TCode × (ℕ × ℕ × ℕ × ℕ)) ↦
      compileStackStep (mkPresEnv p.1) stktok.1 stktok.2 :=
    Primrec₂.mk ((primrec₂_compileStackStep.comp
      (primrec_mkPresEnv.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).of_eq fun _ ↦ rfl)
  have hfold := Primrec.list_foldl (Primrec.snd : Primrec fun p : P ↦ p.2)
    (Primrec.const ([] : List TCode)) hstep
  have htop := (Primrec.list_getD defaultTCode).comp hfold (Primrec.const 0)
  exact (primrec_tcAccept.comp htop (primrec_tcStart.comp htop)).of_eq fun _ ↦ rfl

end PostfixEvaluation

/-- Uniform primitive recursiveness of `decideAutomaticSentence` over bundled automatic graph
presentations and coded $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}},
\exists^\infty)$ sentences. -/
theorem primrec_decideAutomaticSentence :
    Primrec (fun q : (Σ k : ℕ, AutomaticPresentationCode k) × CodedCountingFOSentence ↦
      decideAutomaticSentence q.1.2 q.2.val) := by
  let _ : Primcodable { x // IsPresentationTableCode x } :=
    Primcodable.subtype primrecPred_isPresentationTableCode
  let _ : Primcodable { toks : List (ℕ × ℕ × ℕ × ℕ) // isValidFormulaPostfix 0 toks = true } :=
    Primcodable.subtype (primrecPred_isValidFormulaPostfix 0)
  have hraw1 : Primrec (equivSigmaPresentationTable :
      (Σ k : ℕ, AutomaticPresentationCode k) → { x // IsPresentationTableCode x }) :=
    @Primrec.of_equiv { x // IsPresentationTableCode x } _
      (Σ k : ℕ, AutomaticPresentationCode k) equivSigmaPresentationTable
  have hraw : Primrec fun q : (Σ k : ℕ, AutomaticPresentationCode k) × CodedCountingFOSentence ↦
      (equivSigmaPresentationTable q.1).1 :=
    (Primrec.subtype_val.comp (hraw1.comp Primrec.fst)).of_eq fun _ ↦ rfl
  have htoks1 : Primrec (codedSentenceEquivPostfix :
      CodedCountingFOSentence →
        { toks : List (ℕ × ℕ × ℕ × ℕ) // isValidFormulaPostfix 0 toks = true }) :=
    @Primrec.of_equiv _ _ CodedCountingFOSentence codedSentenceEquivPostfix
  have htoks : Primrec fun q : (Σ k : ℕ, AutomaticPresentationCode k) × CodedCountingFOSentence ↦
      formulaToPostfix q.2.val :=
    (Primrec.subtype_val.comp (htoks1.comp Primrec.snd)).of_eq fun _ ↦ rfl
  refine (primrec₂_decideFromCodes.comp hraw htoks).of_eq fun ⟨⟨k, P⟩, ⟨σ⟩⟩ ↦ ?_
  unfold decideFromCodes
  dsimp only
  rw [foldl_compileStackStep_formulaToPostfix P σ [], List.getD_cons_zero, tcStart_tcode,
    tcAccept_tcode]
  rfl

/-- Uniform computability of `decideAutomaticSentence` over bundled automatic graph presentations
and coded $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}}, \exists^\infty)$
sentences. -/
theorem computable_decideAutomaticSentence :
    Computable (fun q : (Σ k : ℕ, AutomaticPresentationCode k) × CodedCountingFOSentence ↦
      decideAutomaticSentence q.1.2 q.2.val) :=
  primrec_decideAutomaticSentence.to_comp

/-- For any fixed sentence `σ : CountingFOSentence`, deciding `σ` on a bundled automatic graph
presentation is computable directly on `Σ k, AutomaticPresentationCode k`. -/
theorem computable_decideAutomaticSentence_const (σ : CountingFOSentence) :
    Computable (fun s : Σ k : ℕ, AutomaticPresentationCode k ↦ decideAutomaticSentence s.2 σ) :=
  (primrec_decideAutomaticSentence.comp
    (Primrec.pair Primrec.id (Primrec.const (⟨σ⟩ : CodedCountingFOSentence)))).to_comp

/-- There is a computable decision procedure which, given an automatic presentation of a graph and
a coded closed sentence of first-order logic with $\exists^{\mathrm{even}}$,
$\exists^{\mathrm{odd}}$, and $\exists^\infty$ quantifiers, returns the exact truth value of the
sentence in the graph. -/
theorem lemma_5_4_automatic :
    ∃ decide : (Σ k : ℕ, AutomaticPresentationCode k) × CodedCountingFOSentence → Bool,
      Computable decide ∧
        ∀ {V : Type u} (G : SimpleGraph V) (k : ℕ)
          (P : AutomaticPresentationCode k)
          (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V),
          IsAutomaticPresentation G P h →
          ∀ σ : CodedCountingFOSentence,
            decide (⟨k, P⟩, σ) = true ↔ CountingFOSentence.Realize G σ.val :=
  ⟨fun q ↦ decideAutomaticSentence q.1.2 q.2.val,
    computable_decideAutomaticSentence,
    fun _ _ _ _ hP σ ↦ decideAutomaticSentence_eq_true_iff hP σ.val⟩

end Papers.arxiv_2409_03113
