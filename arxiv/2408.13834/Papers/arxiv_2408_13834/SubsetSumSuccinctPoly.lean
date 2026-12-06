module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13834.SubsetSumComplexity
public import Papers.arxiv_2408_13834.SubsetSumSuccinctGame

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Polynomial-Time Computability of `rawSubsetSumSuccinctGame`

This module proves that the succinct compiler `rawSubsetSumSuccinctGame` runs in polynomial time
under `encodeSubsetSumTuple` and `encSuccinctOccupationGame`
(`computableInPolyTime_rawSubsetSumSuccinctGame`), using `CslibFrontier` multi-tape polynomial-time
certificates for De Morgan circuit synthesis (`ltGates`, `shiftGates`, `intervalCircuit`,
`unionIntervalCircuit`, `constCircuit`, `movesFormulaCircuit`) and `PaperLib.Computability` encoding
bridges.

## Main declarations

- `Papers.arxiv_2408_13834.computableInPolyTime_rawSubsetSumSuccinctGame`
-/

public section

namespace Papers.arxiv_2408_13834

open Cslib.Circuits Turing.MultiTapeTM PaperLib.Computability

/-! ### 1. Encoding bridge for `encodeSubsetSumTuple` -/

private lemma to_cslib_subsetSumTuple :
    _root_.Computability.ComputableInPolyTime encodeSubsetSumTuple
      (encPair (encList encNat) encNat) id := by
  have hlist : HasCslibEncoding _root_.Computability.encodeBinaryNatList (encList encNat) :=
    HasCslibEncoding.of_framedList fun xs ↦ by
      rw [_root_.Computability.encodeBinaryNatList_def]
      congr 1; funext x; rw [_root_.Computability.encodeBinaryNat_def]; rfl
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List ℕ ↦ (l.tail, l.headD 0))
      (encList encNat) (encPair (encList encNat) encNat) := by
    fun_prop
  have h0 : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeBinaryNatList (encPair (encList encNat) encNat)
      (fun l : List ℕ ↦ (l.tail, l.headD 0)) :=
    hlist.to_cslib.comp (computableInPolyTime_of_multiTape hstep)
  exact computableInPolyTime_reencode_along h0 (fun p : List ℕ × ℕ ↦ p.2 :: p.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### 2. Multi-tape polynomial-time circuit-builder certificates -/

private lemma multiTape_of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {encRaw : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encIn encRaw)
    (heq : ∀ a, encOut (g a) = encRaw (f a)) :
    Turing.MultiTapeTM.ComputableInPolyTime g encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a ↦ ?_⟩
  rw [heq a]
  exact htm a

section SuccinctPolyHelpers
open Turing.MultiTapeTM.ComputableInPolyTime

private lemma poly_cardAtom {α : Type} {enc : α ↪ List Bool}
    {l r : α → Σ m, Circuit Boolean.signature m 1} {c₁ c₂ : α → ℕ}
    (hl : Turing.MultiTapeTM.ComputableInPolyTime l enc (Boolean.encCircuit 1))
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r enc (Boolean.encCircuit 1))
    (hc₁ : Turing.MultiTapeTM.ComputableInPolyTime c₁ enc encNat)
    (hc₂ : Turing.MultiTapeTM.ComputableInPolyTime c₂ enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ CardAtom.mk (l a) (r a) (c₁ a) (c₂ a)) enc encCardAtom :=
  encCardAtom_mk_polyTime hl hr hc₁ hc₂

private lemma poly_succinctSetFamily {α : Type} {enc : α ↪ List Bool}
    {atoms : α → List CardAtom} {formula : α → Σ m, Circuit Boolean.signature m 1}
    (hatoms : Turing.MultiTapeTM.ComputableInPolyTime atoms enc (encList encCardAtom))
    (hform : Turing.MultiTapeTM.ComputableInPolyTime formula enc (Boolean.encCircuit 1)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ SuccinctSetFamily.mk (atoms a) (formula a)) enc encSuccinctSetFamily :=
  encSuccinctSetFamily_mk_polyTime hatoms hform

private lemma poly_succinctOccupationGame {α : Type} {enc : α ↪ List Bool}
    {bits elems : α → ℕ} {pos : α → Σ m, Circuit Boolean.signature m 1}
    {st mv : α → SuccinctSetFamily}
    (hbits : Turing.MultiTapeTM.ComputableInPolyTime bits enc encUnary)
    (helems : Turing.MultiTapeTM.ComputableInPolyTime elems enc encNat)
    (hpos : Turing.MultiTapeTM.ComputableInPolyTime pos enc (Boolean.encCircuit 1))
    (hst : Turing.MultiTapeTM.ComputableInPolyTime st enc encSuccinctSetFamily)
    (hmv : Turing.MultiTapeTM.ComputableInPolyTime mv enc encSuccinctSetFamily) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ SuccinctOccupationGame.mk (bits a) (elems a) (pos a) (st a) (mv a))
      enc encSuccinctOccupationGame :=
  encSuccinctOccupationGame_mk_polyTime hbits helems hpos hst hmv

private lemma poly_ltGates {α : Type} {enc : α ↪ List Bool}
    {k c : α → ℕ}
    (hk_u : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary)
    (hc_b : Turing.MultiTapeTM.ComputableInPolyTime c enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ ltGates (k a) (c a)) enc
      (encList Boolean.encGate) := by
  have hk_b : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat := unary_to_binary.comp hk_u
  have hhead : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : α ↦ [(Boolean.Op.const false, ([] : List ℕ))]) enc (encList Boolean.encGate) :=
    const _
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ℕ ↦
        [(Boolean.Op.not, [q.2]),
         (if (c q.1).testBit q.2 then Boolean.Op.or else Boolean.Op.and,
          [k q.1 + 2 * q.2 + 1, k q.1 + 2 * q.2])])
      (encPair enc encUnary) (encList Boolean.encGate) := by
    have hm_b : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ q.2)
        (encPair enc encUnary) encNat := unary_to_binary.comp (snd enc encUnary)
    have hk_q : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ k q.1)
        (encPair enc encUnary) encNat := hk_b.comp (fst enc encUnary)
    have hc_q : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ c q.1)
        (encPair enc encUnary) encNat := hc_b.comp (fst enc encUnary)
    have hbit : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ (c q.1).testBit q.2)
        (encPair enc encUnary) encBool := binary_testBit hc_q (snd enc encUnary)
    have hop : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ if (c q.1).testBit q.2 then Boolean.Op.or else Boolean.Op.and)
        (encPair enc encUnary) Boolean.encOp :=
      hbit.ite' (const Boolean.Op.or) (const Boolean.Op.and)
    have hwire0 : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ k q.1 + 2 * q.2)
        (encPair enc encUnary) encNat :=
      binary_add' hk_q (binary_mul' (const 2) hm_b)
    have hwire1 : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ k q.1 + 2 * q.2 + 1)
        (encPair enc encUnary) encNat :=
      binary_add' hwire0 (const 1)
    have hg1 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ (Boolean.Op.not, [q.2]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.not).prod (cons' hm_b (const []))
    have hg2 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦
          (if (c q.1).testBit q.2 then Boolean.Op.or else Boolean.Op.and,
           [k q.1 + 2 * q.2 + 1, k q.1 + 2 * q.2]))
        (encPair enc encUnary) Boolean.encGate :=
      hop.prod (cons' hwire1 (cons' hwire0 (const [])))
    exact cons' hg1 (cons' hg2 (const []))
  exact listAppend' hhead (flatMapWithInput (range.comp hk_u) hbody)

private lemma poly_shiftGates {α : Type} {enc : α ↪ List Bool}
    {off k : α → ℕ} {gates : α → List (Boolean.Op × List ℕ)}
    (hoff : Turing.MultiTapeTM.ComputableInPolyTime off enc encNat)
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat)
    (hgates : Turing.MultiTapeTM.ComputableInPolyTime gates enc (encList Boolean.encGate)) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ shiftGates (off a) (k a) (gates a))
      enc (encList Boolean.encGate) := by
  simp_rw [shiftGates_eq]
  refine mapWithInput hgates ?_
  have hop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × (Boolean.Op × List ℕ) ↦ p.2.1)
      (encPair enc Boolean.encGate) Boolean.encOp :=
    (fst Boolean.encOp (encList encNat)).comp (snd enc Boolean.encGate)
  have hws : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × (Boolean.Op × List ℕ) ↦ p.2.2)
      (encPair enc Boolean.encGate) (encList encNat) :=
    (snd Boolean.encOp (encList encNat)).comp (snd enc Boolean.encGate)
  have hmap_ws : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × (Boolean.Op × List ℕ) ↦
        p.2.2.map fun w ↦ if w < k p.1 then w else w + off p.1)
      (encPair enc Boolean.encGate) (encList encNat) := by
    refine mapWithInput hws ?_
    have hw : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (α × (Boolean.Op × List ℕ)) × ℕ ↦ q.2)
        (encPair (encPair enc Boolean.encGate) encNat) encNat :=
      snd (encPair enc Boolean.encGate) encNat
    have ha : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (α × (Boolean.Op × List ℕ)) × ℕ ↦ q.1.1)
        (encPair (encPair enc Boolean.encGate) encNat) enc :=
      (fst enc Boolean.encGate).comp (fst (encPair enc Boolean.encGate) encNat)
    have hcond : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (α × (Boolean.Op × List ℕ)) × ℕ ↦ decide (q.2 < k q.1.1))
        (encPair (encPair enc Boolean.encGate) encNat) encBool :=
      binary_lt' hw (hk.comp ha)
    exact multiTape_of_enc_eq (hcond.ite' hw (binary_add' hw (hoff.comp ha))) fun q ↦ by
      simp only [decide_eq_true_eq, Function.comp_apply]
  exact hop.prod hmap_ws

private lemma poly_intervalGates {α : Type} {enc : α ↪ List Bool}
    {k lo hi : α → ℕ}
    (hk_u : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary)
    (hlo : Turing.MultiTapeTM.ComputableInPolyTime lo enc encNat)
    (hhi : Turing.MultiTapeTM.ComputableInPolyTime hi enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ intervalGates (k a) (lo a) (hi a)) enc
      (encList Boolean.encGate) := by
  have hk_b : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat := unary_to_binary.comp hk_u
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ ltGates (k a) (lo a)) enc
      (encList Boolean.encGate) := poly_ltGates hk_u hlo
  have h2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ shiftGates (1 + 2 * k a) (k a) (ltGates (k a) (hi a))) enc
      (encList Boolean.encGate) :=
    poly_shiftGates (binary_add' (const 1) (binary_mul' (const 2) hk_b)) hk_b
      (poly_ltGates hk_u hhi)
  have hw0 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ k a + 2 * k a) enc encNat :=
    binary_add' hk_b (binary_mul' (const 2) hk_b)
  have hw1 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ k a + 2 * (1 + 2 * k a)) enc encNat :=
    binary_add' hk_b (binary_mul' (const 2) (binary_add' (const 1) (binary_mul' (const 2) hk_b)))
  have hw2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ k a + 2 * k a + (1 + 2 * k a)) enc encNat :=
    binary_add' hw0 (binary_add' (const 1) (binary_mul' (const 2) hk_b))
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦
        [(Boolean.Op.not, [k a + 2 * k a]),
         (Boolean.Op.and, [k a + 2 * (1 + 2 * k a), k a + 2 * k a + (1 + 2 * k a)])])
      enc (encList Boolean.encGate) :=
    cons' ((const Boolean.Op.not).prod (cons' hw0 (const [])))
      (cons' ((const Boolean.Op.and).prod (cons' hw1 (cons' hw2 (const [])))) (const []))
  exact listAppend' (listAppend' h1 h2) htail

private lemma poly_intervalCircuit {α : Type} {enc : α ↪ List Bool}
    {k lo hi : α → ℕ}
    (hk_u : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary)
    (hlo : Turing.MultiTapeTM.ComputableInPolyTime lo enc encNat)
    (hhi : Turing.MultiTapeTM.ComputableInPolyTime hi enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (⟨k a, intervalCircuit (k a) (lo a) (hi a)⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) := by
  have hk_b : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat := unary_to_binary.comp hk_u
  have hout :
      Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ [5 * k a + 3]) enc (encList encNat) :=
    cons' (binary_add' (binary_mul' (const 5) hk_b) (const 3)) (const [])
  have hraw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (k a, (intervalGates (k a) (lo a) (hi a), [5 * k a + 3])))
      enc (encPair encUnary Boolean.encCode) :=
    hk_u.prod ((poly_intervalGates hk_u hlo hhi).prod hout)
  exact multiTape_of_enc_eq hraw fun a ↦ by
    rw [Boolean.encCircuit_apply, intervalCircuit_code]

private lemma poly_unionIntervalCircuit {α : Type} {enc : α ↪ List Bool}
    {k lo₁ hi₁ lo₂ hi₂ : α → ℕ}
    (hk_u : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary)
    (hlo₁ : Turing.MultiTapeTM.ComputableInPolyTime lo₁ enc encNat)
    (hhi₁ : Turing.MultiTapeTM.ComputableInPolyTime hi₁ enc encNat)
    (hlo₂ : Turing.MultiTapeTM.ComputableInPolyTime lo₂ enc encNat)
    (hhi₂ : Turing.MultiTapeTM.ComputableInPolyTime hi₂ enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (⟨k a, unionIntervalCircuit (k a) (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a)⟩ :
        Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) := by
  have hk_b : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat := unary_to_binary.comp hk_u
  have h4 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 4 * k a + 4) enc encNat :=
    binary_add' (binary_mul' (const 4) hk_b) (const 4)
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ intervalGates (k a) (lo₁ a) (hi₁ a))
      enc (encList Boolean.encGate) := poly_intervalGates hk_u hlo₁ hhi₁
  have h2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ shiftGates (4 * k a + 4) (k a) (intervalGates (k a) (lo₂ a) (hi₂ a))) enc
      (encList Boolean.encGate) :=
    poly_shiftGates h4 hk_b (poly_intervalGates hk_u hlo₂ hhi₂)
  have hw1 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 5 * k a + 3) enc encNat :=
    binary_add' (binary_mul' (const 5) hk_b) (const 3)
  have hw2 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 5 * k a + 3 + (4 * k a + 4))
      enc encNat :=
    binary_add' hw1 h4
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ [(Boolean.Op.or, [5 * k a + 3, 5 * k a + 3 + (4 * k a + 4)])])
      enc (encList Boolean.encGate) :=
    cons' ((const Boolean.Op.or).prod (cons' hw1 (cons' hw2 (const [])))) (const [])
  have hgates : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ unionIntervalGates (k a) (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a))
      enc (encList Boolean.encGate) :=
    listAppend' (listAppend' h1 h2) htail
  have hout :
      Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ [9 * k a + 8]) enc (encList encNat) :=
    cons' (binary_add' (binary_mul' (const 9) hk_b) (const 8)) (const [])
  exact multiTape_of_enc_eq (hk_u.prod (hgates.prod hout)) fun a ↦ by
    rw [Boolean.encCircuit_apply, unionIntervalCircuit_code]

private lemma poly_constCircuit {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} (b : Bool)
    (hk_u : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (⟨k a, constCircuit (k a) b⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) := by
  have hk_b : Turing.MultiTapeTM.ComputableInPolyTime k enc encNat := unary_to_binary.comp hk_u
  have hraw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (k a, ([(Boolean.Op.const b, ([] : List ℕ))], [k a])))
      enc (encPair encUnary Boolean.encCode) :=
    hk_u.prod ((const [(Boolean.Op.const b, [])]).prod (cons' hk_b (const [])))
  exact multiTape_of_enc_eq hraw fun a ↦ by
    rw [Boolean.encCircuit_apply, constCircuit_code]

private lemma poly_movesFormulaCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ}
    (hn_u : Turing.MultiTapeTM.ComputableInPolyTime n enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (⟨9 + 4 * n a, movesFormulaCircuit (n a)⟩ :
        Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) := by
  have hn_b : Turing.MultiTapeTM.ComputableInPolyTime n enc encNat := unary_to_binary.comp hn_u
  have hm_u : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a) enc encUnary := by
    fun_prop
  have hm_b : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a) enc encNat :=
    unary_to_binary.comp hm_u
  have hbaseGates : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ movesFormulaGatesAux (9 + 4 * n a) 0) enc (encList Boolean.encGate) := by
    have hm2 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a + 2) enc encNat :=
      binary_add' hm_b (const 2)
    have hm3 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a + 3) enc encNat :=
      binary_add' hm_b (const 3)
    have hm4 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a + 4) enc encNat :=
      binary_add' hm_b (const 4)
    have g0 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : α ↦ (Boolean.Op.and, [0, 1])) enc Boolean.encGate := const _
    have g1 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a ↦ (Boolean.Op.and, [9 + 4 * n a, 2])) enc Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' hm_b (const [2]))
    have g2 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : α ↦ (Boolean.Op.and, [4, 5])) enc Boolean.encGate := const _
    have g3 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a ↦ (Boolean.Op.and, [9 + 4 * n a + 2, 6])) enc Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' hm2 (const [6]))
    have g4 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a ↦ (Boolean.Op.and, [9 + 4 * n a + 3, 7])) enc Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' hm3 (const [7]))
    have g5 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a ↦ (Boolean.Op.and, [9 + 4 * n a + 4, 8])) enc Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' hm4 (const [8]))
    have g6 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : α ↦ (Boolean.Op.const false, ([] : List ℕ))) enc Boolean.encGate := const _
    exact cons' g0 (cons' g1 (cons' g2 (cons' g3 (cons' g4 (cons' g5 (cons' g6 (const [])))))))
  have hbodyGates : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ℕ ↦ movesFormulaBody (9 + 4 * n q.1) q.2)
      (encPair enc encUnary) (encList Boolean.encGate) := by
    have hi_b : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ q.2)
        (encPair enc encUnary) encNat := unary_to_binary.comp (snd enc encUnary)
    have hm_q : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ 9 + 4 * n q.1)
        (encPair enc encUnary) encNat := hm_b.comp (fst enc encUnary)
    have h4i : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ 9 + 4 * q.2)
        (encPair enc encUnary) encNat :=
      binary_add' (const 9) (binary_mul' (const 4) hi_b)
    have h4i1 : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ 9 + 4 * q.2 + 1)
        (encPair enc encUnary) encNat := binary_add' h4i (const 1)
    have h4i2 : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ 9 + 4 * q.2 + 2)
        (encPair enc encUnary) encNat := binary_add' h4i (const 2)
    have h4i3 : Turing.MultiTapeTM.ComputableInPolyTime (fun q : α × ℕ ↦ 9 + 4 * q.2 + 3)
        (encPair enc encUnary) encNat := binary_add' h4i (const 3)
    have hbase : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ 9 + 4 * n q.1 + 7 + 5 * q.2) (encPair enc encUnary) encNat :=
      binary_add' (binary_add' hm_q (const 7)) (binary_mul' (const 5) hi_b)
    have hbase1 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ 9 + 4 * n q.1 + 7 + 5 * q.2 + 1) (encPair enc encUnary) encNat :=
      binary_add' hbase (const 1)
    have hbase2 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ 9 + 4 * n q.1 + 7 + 5 * q.2 + 2) (encPair enc encUnary) encNat :=
      binary_add' hbase (const 2)
    have hbase3 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ 9 + 4 * n q.1 + 7 + 5 * q.2 + 3) (encPair enc encUnary) encNat :=
      binary_add' hbase (const 3)
    have hprev : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ 9 + 4 * n q.1 + 6 + 5 * q.2) (encPair enc encUnary) encNat :=
      binary_add' (binary_add' hm_q (const 6)) (binary_mul' (const 5) hi_b)
    have g0 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ (Boolean.Op.and, [9 + 4 * q.2 + 2, 9 + 4 * q.2 + 3]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' h4i2 (cons' h4i3 (const [])))
    have g1 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ (Boolean.Op.or, [9 + 4 * n q.1 + 7 + 5 * q.2, 3]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.or).prod (cons' hbase (const [3]))
    have g2 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦ (Boolean.Op.and, [9 + 4 * q.2, 9 + 4 * q.2 + 1]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' h4i (cons' h4i1 (const [])))
    have g3 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦
          (Boolean.Op.and, [9 + 4 * n q.1 + 7 + 5 * q.2 + 2, 9 + 4 * n q.1 + 7 + 5 * q.2 + 1]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.and).prod (cons' hbase2 (cons' hbase1 (const [])))
    have g4 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : α × ℕ ↦
          (Boolean.Op.or, [9 + 4 * n q.1 + 6 + 5 * q.2, 9 + 4 * n q.1 + 7 + 5 * q.2 + 3]))
        (encPair enc encUnary) Boolean.encGate :=
      (const Boolean.Op.or).prod (cons' hprev (cons' hbase3 (const [])))
    exact cons' g0 (cons' g1 (cons' g2 (cons' g3 (cons' g4 (const [])))))
  have hm1 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a + 1) enc encNat :=
    binary_add' hm_b (const 1)
  have hm5 : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ 9 + 4 * n a + 5) enc encNat :=
    binary_add' hm_b (const 5)
  have hm65n : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ 9 + 4 * n a + 6 + 5 * n a) enc encNat :=
    binary_add' (binary_add' hm_b (const 6)) (binary_mul' (const 5) hn_b)
  have hm75n : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ 9 + 4 * n a + 7 + 5 * n a) enc encNat :=
    binary_add' (binary_add' hm_b (const 7)) (binary_mul' (const 5) hn_b)
  have hm85n : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ 9 + 4 * n a + 8 + 5 * n a) enc encNat :=
    binary_add' (binary_add' hm_b (const 8)) (binary_mul' (const 5) hn_b)
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦
        [(Boolean.Op.and, [9 + 4 * n a + 1, 9 + 4 * n a + 6 + 5 * n a]),
         (Boolean.Op.or, [9 + 4 * n a + 7 + 5 * n a, 9 + 4 * n a + 5])])
      enc (encList Boolean.encGate) :=
    cons' ((const Boolean.Op.and).prod (cons' hm1 (cons' hm65n (const []))))
      (cons' ((const Boolean.Op.or).prod (cons' hm75n (cons' hm5 (const [])))) (const []))
  have hgates : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ movesFormulaGates (n a)) enc (encList Boolean.encGate) :=
    listAppend' (listAppend' hbaseGates (flatMapWithInput (range.comp hn_u) hbodyGates)) htail
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ [9 + 4 * n a + 8 + 5 * n a]) enc (encList encNat) :=
    cons' hm85n (const [])
  exact multiTape_of_enc_eq (hm_u.prod (hgates.prod hout)) fun a ↦ by
    rw [Boolean.encCircuit_apply, movesFormulaCircuit_code]

/-- The succinct compiler `rawSubsetSumSuccinctGame` is computable in polynomial time under
`encodeSubsetSumTuple` and `encSuccinctOccupationGame`. -/
theorem computableInPolyTime_rawSubsetSumSuccinctGame :
    _root_.Computability.ComputableInPolyTime encodeSubsetSumTuple encSuccinctOccupationGame
      rawSubsetSumSuccinctGame := by
  let enc := encPair (encList encNat) encNat
  have hts : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1)
      enc (encList encNat) := fst (encList encNat) encNat
  have ht : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.2)
      enc encNat := snd (encList encNat) encNat
  have hn_u : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.length)
      enc encUnary := (length_list encNat).comp hts
  have hn_b : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.length)
      enc encNat := unary_to_binary.comp hn_u
  have h2n : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List ℕ × ℕ ↦ 2 * p.1.length)
      enc encNat := binary_mul' (const 2) hn_b
  have hyBase : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ 2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1))
      enc encNat :=
    binary_add' h2n (binary_sub' (binary_add' (binary_mul' h2n ht) hn_b) (const 1))
  have hnumElems : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ 2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum)
      enc encNat :=
    binary_add' hyBase (binary_sum.comp hts)
  have hk_u : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size)
      enc encUnary :=
    binary_size.comp hnumElems
  have hemptyC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          constCircuit _ false⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_constCircuit false hk_u
  have hfullC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          constCircuit _ true⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_constCircuit true hk_u
  have hvC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          intervalCircuit _ 0 p.1.length⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_intervalCircuit hk_u (const 0) hn_b
  have hwC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          intervalCircuit _ p.1.length (2 * p.1.length)⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_intervalCircuit hk_u hn_b h2n
  have hlC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          intervalCircuit _ (2 * p.1.length)
            (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1))⟩ :
          Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_intervalCircuit hk_u h2n hyBase
  have hyC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          intervalCircuit _ (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1))
            (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum)⟩ :
          Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_intervalCircuit hk_u hyBase hnumElems
  have hyvC : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨(2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum).size,
          unionIntervalCircuit _ (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1))
            (2 * p.1.length + (2 * p.1.length * p.2 + p.1.length - 1) + p.1.sum)
            0 p.1.length⟩ :
          Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_unionIntervalCircuit hk_u hyBase hnumElems (const 0) hn_b
  have hstateFormula : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : List ℕ × ℕ ↦ (⟨2, statesFormulaCircuit⟩ : Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    const _
  have hstatesAtoms :=
    cons' (poly_cardAtom hvC hwC (const 0) (const 0))
      (cons' (poly_cardAtom hwC hvC (const 0) (const 1)) (const []))
  have hstates : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p ↦ (rawSubsetSumSuccinctGame p).states) enc encSuccinctSetFamily :=
    poly_succinctSetFamily hstatesAtoms hstateFormula
  have hbaseMoveAtoms :=
    cons' (poly_cardAtom hwC hemptyC (const 0) (const 0))
      (cons' (poly_cardAtom hvC hemptyC (const 0) (const 1))
      (cons' (poly_cardAtom hemptyC hvC (const 1) (const 0))
      (cons' (poly_cardAtom hlC hemptyC (const 0) (const 0))
      (cons' (poly_cardAtom hyvC hemptyC (const 0) (const 0))
      (cons' (poly_cardAtom hwC hemptyC (const 0) (const 1))
      (cons' (poly_cardAtom hemptyC hwC (const 1) (const 0))
      (cons' (poly_cardAtom hlC hemptyC (const 0) (const 1))
      (cons' (poly_cardAtom hemptyC hlC (const 1) (const 0)) (const [])))))))))
  have hblockMoveAtoms : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        let ts := p.1
        let t := p.2
        let n := ts.length
        let yBase := 2 * n + (2 * n * t + n - 1)
        let numElems := yBase + ts.sum
        let k := numElems.size
        let emptyC : Σ m, Circuit Boolean.signature m 1 := ⟨k, constCircuit k false⟩
        let lC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k (2 * n) yBase⟩
        let yC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k yBase numElems⟩
        (List.range n).flatMap fun i ↦
          let d := ts.getD i 0
          let ys := yStart ts t i
          let yiC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k ys (ys + d)⟩
          [⟨yC, emptyC, 0, d⟩,
           ⟨emptyC, yiC, d, 0⟩,
           ⟨lC, emptyC, 0, 2 * n * d⟩,
           ⟨emptyC, lC, 2 * n * d, 0⟩])
      enc (encList encCardAtom) := by
    refine flatMapWithInput (range.comp hn_u) ?_
    have hp : Turing.MultiTapeTM.ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.1)
        (encPair enc encUnary) enc := fst enc encUnary
    have hi_u : Turing.MultiTapeTM.ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.2)
        (encPair enc encUnary) encUnary := snd enc encUnary
    have hts_q := hts.comp hp
    have h2n_q := h2n.comp hp
    have hyBase_q := hyBase.comp hp
    have hk_q := hk_u.comp hp
    have hd : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1.getD q.2 0) (encPair enc encUnary) encNat :=
      listGetDWithInput hts_q hi_u 0
    have h2nd := binary_mul' h2n_q hd
    have hys : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ ↦ yStart q.1.1 q.1.2 q.2)
        (encPair enc encUnary) encNat :=
      binary_add' hyBase_q (binary_sum.comp (listTakeWithInput hts_q hi_u))
    have hyiC : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ ↦
          (⟨(2 * q.1.1.length + (2 * q.1.1.length * q.1.2 + q.1.1.length - 1) +
              q.1.1.sum).size,
            intervalCircuit _ (yStart q.1.1 q.1.2 q.2)
              (yStart q.1.1 q.1.2 q.2 + q.1.1.getD q.2 0)⟩ :
            Σ m, Circuit Boolean.signature m 1))
        (encPair enc encUnary) (Boolean.encCircuit 1) :=
      poly_intervalCircuit hk_q hys (binary_add' hys hd)
    have hempty_q := hemptyC.comp hp
    have hl_q := hlC.comp hp
    have hy_q := hyC.comp hp
    exact cons' (poly_cardAtom hy_q hempty_q (const 0) hd)
      (cons' (poly_cardAtom hempty_q hyiC hd (const 0))
      (cons' (poly_cardAtom hl_q hempty_q (const 0) h2nd)
      (cons' (poly_cardAtom hempty_q hl_q h2nd (const 0)) (const []))))
  have hmoveFormula : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (⟨9 + 4 * p.1.length, movesFormulaCircuit p.1.length⟩ :
          Σ m, Circuit Boolean.signature m 1))
      enc (Boolean.encCircuit 1) :=
    poly_movesFormulaCircuit hn_u
  have hmoves : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p ↦ (rawSubsetSumSuccinctGame p).moves) enc encSuccinctSetFamily :=
    poly_succinctSetFamily (listAppend' hbaseMoveAtoms hblockMoveAtoms) hmoveFormula
  have hmain : Turing.MultiTapeTM.ComputableInPolyTime rawSubsetSumSuccinctGame enc
      encSuccinctOccupationGame :=
    poly_succinctOccupationGame hk_u hnumElems hfullC hstates hmoves
  exact to_cslib_subsetSumTuple.comp (computableInPolyTime_of_multiTape hmain)

end SuccinctPolyHelpers

end Papers.arxiv_2408_13834
