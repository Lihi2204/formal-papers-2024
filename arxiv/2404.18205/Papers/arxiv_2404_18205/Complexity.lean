module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18205.PropositionalEncoding
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import Mathlib.Tactic.Linarith

/-!
# coNP-Completeness of Theoremhood for Åqvist's Logics

This module formalizes Section 4.2 (`lem:finite_characterization`, `main.tex:1663-1684`) of Dmitry
Rozplokhas, *LEGO-like Small-Model Constructions for Åqvist's Logics* (`arXiv:2404.18205`),
establishing full Turing-machine-backed `coNP`-completeness of theoremhood for all four Åqvist
logics (**E**, **F**, **F+(CM)**, and **G**) with respect to the prefix-token binary encoding
`encFormula : Formula ℕ ↪ List Bool`.

## Main definitions

* `Papers.arxiv_2404_18205.AqvistTheorem`: the theoremhood decision problem
  `{ φ : Formula ℕ | IsValidIn.{0, 0} L φ }` for each Åqvist logic `L`.
* `Papers.arxiv_2404_18205.formulaOfCNF`: classical embedding of `Cslib.Logic.PL.CNF ℕ` into
  `Formula ℕ`.

## Main results

* `Papers.arxiv_2404_18205.computableInPolyTime_encodeCountermodel`: the Appendix C encoding
  `encodeCountermodel L` (`F_L(φ)`) is computable in polynomial time on a multi-tape Turing machine.
* `Papers.arxiv_2404_18205.aqvistTheorem_reducible_TAUTOLOGY` and
  `Papers.arxiv_2404_18205.aqvistTheorem_mem_coNP`: polynomial-time many-one reduction from
  `AqvistTheorem L` to `Cslib.Complexity.TAUTOLOGY`, yielding `AqvistTheorem L ∈ coNP encFormula`.
* `Papers.arxiv_2404_18205.UNSAT_reducible_aqvistTheorem` and
  `Papers.arxiv_2404_18205.aqvistTheorem_coNPHard`: polynomial-time many-one reduction from
  `Cslib.Complexity.UNSAT` to `AqvistTheorem L`, yielding `coNPHard encFormula (AqvistTheorem L)`
  via the Cook–Levin theorem (`Cslib.Complexity.CookLevin.UNSAT_coNPComplete`).
* `Papers.arxiv_2404_18205.aqvistTheorem_coNPComplete` (`lem:finite_characterization`):
  theoremhood is `coNP`-complete for every Åqvist logic `L ∈ {E, F, F+(CM), G}`.
* `Papers.arxiv_2404_18205.aqvistTheorem_nonempty_and_ne_univ`,
  `Papers.arxiv_2404_18205.isValidIn_mono_*`, and
  `Papers.arxiv_2404_18205.smc_joint_nonvacuity_witness`: monotonicity and concrete
  non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2404_18205

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Decision Problem Definition -/

/-- The theoremhood decision problem for Åqvist's logic `L` over propositional variables `ℕ`. -/
def AqvistTheorem (L : Logic) : Set (Formula ℕ) :=
  { φ | IsValidIn.{0, 0} L φ }

theorem mem_aqvistTheorem_iff (L : Logic) (φ : Formula ℕ) :
    φ ∈ AqvistTheorem L ↔ IsValidIn.{0, 0} L φ := Iff.rfl

/-! ### Polynomial-Time Computability of the Appendix C Encoding -/

private abbrev encNodeRec : NodeRec ↪ List Bool :=
  encPair encFormulaToken (encPair encUnary (encPair encUnary encUnary))

@[fun_prop]
private theorem computableInPolyTime_formulaTokens :
    ComputableInPolyTime Formula.tokens encFormula (encList encFormulaToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_formula_of_tokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Formula ℕ} {l : γ → List (FormulaKind × ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encFormulaToken))
    (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encFormula :=
  hl.of_enc_eq fun x => by rw [encFormula_apply, h]

@[fun_prop]
private theorem computableInPolyTime_formulaSize :
    ComputableInPolyTime Formula.size encFormula encUnary := by
  have h : ComputableInPolyTime (fun φ : Formula ℕ => φ.tokens.length) encFormula encUnary := by
    fun_prop
  simpa only [Formula.length_tokens] using h

@[fun_prop]
private theorem computableInPolyTime_smallModelBound :
    ComputableInPolyTime smallModelBound encFormula encUnary := by
  have heq : (smallModelBound : Formula ℕ → ℕ) = fun φ => 5 * φ.size ^ 2 :=
    funext smallModelBound_eq
  rw [heq]
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_binary_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hleft : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 * p.2 + p.1)
      (encPair encNat encNat) encNat := by fun_prop
  have hright : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.1 + p.1 + p.2)
      (encPair encNat encNat) encNat := by fun_prop
  simpa [Nat.pair] using ite_decide binary_lt hleft hright

@[fun_prop]
private theorem computableInPolyTime_pVar {γ : Type} {encIn : γ ↪ List Bool} {i j : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => pVar (i x) (j x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => pVar (i x) (j x)) encIn encUnary := by
    simp only [pVar_eq]
    fun_prop
  exact unary_to_binary.comp h

@[fun_prop]
private theorem computableInPolyTime_tVar {γ : Type} {encIn : γ ↪ List Bool} {i j : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => tVar (i x) (j x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => tVar (i x) (j x)) encIn encUnary := by
    simp only [tVar_eq]
    fun_prop
  exact unary_to_binary.comp h

@[fun_prop]
private theorem computableInPolyTime_subVar {γ : Type} {encIn : γ ↪ List Bool} {i k : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => subVar (i x) (k x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => subVar (i x) (k x)) encIn encUnary := by
    simp only [subVar_eq]
    fun_prop
  exact unary_to_binary.comp h

@[fun_prop]
private theorem computableInPolyTime_valVar {γ : Type} {encIn : γ ↪ List Bool} {i x : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => valVar (i a) (x a)) encIn encNat := by
  have hi_bin : ComputableInPolyTime i encIn encNat := unary_to_binary.comp hi
  have hpair : ComputableInPolyTime (fun a => Nat.pair (i a) (x a)) encIn encNat :=
    computableInPolyTime_binary_pair.comp (hi_bin.prod hx)
  exact binary_add' (binary_mul' (const 4) hpair) (const 2)

@[fun_prop]
private theorem computableInPolyTime_qbfDisj {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List (QBF ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encQBF)) :
    ComputableInPolyTime (fun x => qbfDisj (l x)) encIn encQBF :=
  TQBF.computableInPolyTime_of_tokens
    (l := fun x => (l x).flatMap (fun φ => (QBF.Kind.or, 0) :: φ.tokens) ++ [(.bot, 0)])
    (by fun_prop) fun _ => tokens_qbfDisj _

private theorem parseEdgeStepAt_pt (kind : FormulaKind) :
    ComputableInPolyTime
      (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt kind p.2.1.2 p.2.2 p.1)
      (encPair (encPair (encList encUnary) (encList encNodeRec))
        (encPair encFormulaToken encUnary))
      (encPair (encList encUnary) (encList encNodeRec)) := by
  cases kind with
  | var =>
    have h : (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt .var p.2.1.2 p.2.2 p.1) =
        fun p => (p.2.2 :: p.1.1, ((.var, p.2.1.2), (p.2.2, (0, 0))) :: p.1.2) :=
      funext fun ⟨⟨st, es⟩, ⟨⟨_, _⟩, _⟩⟩ => parseEdgeStepAt_var _ _ st es
    rw [h]; fun_prop
  | neg =>
    have h : (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt .neg p.2.1.2 p.2.2 p.1) =
        fun p => (p.2.2 :: p.1.1.tail, ((.neg, p.2.1.2), (p.2.2, (p.1.1.headD 0, 0))) :: p.1.2) :=
      funext fun ⟨⟨st, es⟩, ⟨⟨_, _⟩, _⟩⟩ => parseEdgeStepAt_neg _ _ st es
    rw [h]; fun_prop
  | and =>
    have h : (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt .and p.2.1.2 p.2.2 p.1) =
        fun p => (p.2.2 :: p.1.1.tail.tail,
          ((.and, p.2.1.2), (p.2.2, (p.1.1.headD 0, p.1.1.tail.headD 0))) :: p.1.2) :=
      funext fun ⟨⟨st, es⟩, ⟨⟨_, _⟩, _⟩⟩ => parseEdgeStepAt_and _ _ st es
    rw [h]; fun_prop
  | box =>
    have h : (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt .box p.2.1.2 p.2.2 p.1) =
        fun p => (p.2.2 :: p.1.1.tail, ((.box, p.2.1.2), (p.2.2, (p.1.1.headD 0, 0))) :: p.1.2) :=
      funext fun ⟨⟨st, es⟩, ⟨⟨_, _⟩, _⟩⟩ => parseEdgeStepAt_box _ _ st es
    rw [h]; fun_prop
  | ob =>
    have h : (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStepAt .ob p.2.1.2 p.2.2 p.1) =
        fun p => (p.2.2 :: p.1.1.tail.tail,
          ((.ob, p.2.1.2), (p.2.2, (p.1.1.headD 0, p.1.1.tail.headD 0))) :: p.1.2) :=
      funext fun ⟨⟨st, es⟩, ⟨⟨_, _⟩, _⟩⟩ => parseEdgeStepAt_ob _ _ st es
    rw [h]; fun_prop

private theorem parseEdgeStep_pt :
    ComputableInPolyTime
      (fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) =>
        parseEdgeStep p.1 p.2)
      (encPair (encPair (encList encUnary) (encList encNodeRec))
        (encPair encFormulaToken encUnary))
      (encPair (encList encUnary) (encList encNodeRec)) :=
  finite_cases (tagEncoding := encFormulaKind)
    (tag := fun p : (List ℕ × List NodeRec) × ((FormulaKind × ℕ) × ℕ) => p.2.1.1)
    (branch := fun kind p => parseEdgeStepAt kind p.2.1.2 p.2.2 p.1)
    (by fun_prop) parseEdgeStepAt_pt

private theorem headD_zero_le {l : List ℕ} {B : ℕ} (h : ∀ m ∈ l, m ≤ B) :
    l.headD 0 ≤ B := by
  cases l with
  | nil => simp
  | cons a t => exact h a List.mem_cons_self

private theorem mem_tail_of_mem {α : Type*} {l : List α} {a : α} (h : a ∈ l.tail) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons b t => exact List.mem_cons_of_mem b h

private theorem length_tail_le {α : Type*} (l : List α) : l.tail.length ≤ l.length := by
  cases l <;> simp

@[fun_prop]
private theorem computableInPolyTime_parseEdges :
    ComputableInPolyTime parseEdges encFormula (encList encNodeRec) := by
  let inv : Formula ℕ → List ((FormulaKind × ℕ) × ℕ) → (List ℕ × List NodeRec) → Prop :=
    fun φ consumed state =>
      state.1.length ≤ consumed.length ∧
      (∀ m ∈ state.1, m ≤ φ.tokens.length) ∧
      state.2.length ≤ consumed.length ∧
      ∀ r ∈ state.2,
        r.1 ∈ φ.tokens ∧ r.2.1 ≤ φ.tokens.length ∧
        r.2.2.1 ≤ φ.tokens.length ∧ r.2.2.2 ≤ φ.tokens.length
  have hfold := (foldl_spec (encIn := encFormula) (encA := encPair encFormulaToken encUnary)
    (encL := encList (encPair encFormulaToken encUnary))
    (encB := encPair (encList encUnary) (encList encNodeRec))
    (list := fun φ : Formula ℕ => (φ.tokens.zipIdx 0).reverse)
    (init := fun _ => ([], []))
    (step := parseEdgeStep)
    (by fun_prop) (const ([], [])) parseEdgeStep_pt inv
    (fun _ => ⟨le_rfl, by simp, le_rfl, by simp⟩)
    (fun φ consumed state value hpref hinv => by
      rcases state with ⟨st, es⟩
      rcases value with ⟨⟨kind, x⟩, k⟩
      dsimp only [inv] at hinv
      obtain ⟨hst_len, hst_bound, hes_len, hes_bound⟩ := hinv
      have hmem_rev : ((kind, x), k) ∈ (φ.tokens.zipIdx 0).reverse := hpref.subset (by simp)
      have hmem_zip : ((kind, x), k) ∈ φ.tokens.zipIdx 0 := List.mem_reverse.mp hmem_rev
      obtain ⟨hlt, hget⟩ := List.mem_zipIdx' hmem_zip
      have hval1_mem : (kind, x) ∈ φ.tokens := hget ▸ List.getElem_mem hlt
      have hval2_le : k ≤ φ.tokens.length := Nat.le_of_lt hlt
      have hhd1 : st.headD 0 ≤ φ.tokens.length := headD_zero_le hst_bound
      have hhd2 : st.tail.headD 0 ≤ φ.tokens.length :=
        headD_zero_le fun m hm => hst_bound m (mem_tail_of_mem hm)
      simp only [parseEdgeStep_eq]
      cases kind with
      | var =>
        simp only [parseEdgeStepAt_var, inv, List.length_cons, List.length_append,
          List.length_nil, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, ⟨hval2_le, hst_bound⟩, by omega,
          ⟨⟨hval1_mem, hval2_le, Nat.zero_le _, Nat.zero_le _⟩, hes_bound⟩⟩
      | neg =>
        simp only [parseEdgeStepAt_neg, inv, List.length_cons, List.length_append,
          List.length_nil, List.mem_cons, forall_eq_or_imp]
        exact ⟨by have := length_tail_le st; omega,
          ⟨hval2_le, fun m hm => hst_bound m (mem_tail_of_mem hm)⟩, by omega,
          ⟨⟨hval1_mem, hval2_le, hhd1, Nat.zero_le _⟩, hes_bound⟩⟩
      | and =>
        simp only [parseEdgeStepAt_and, inv, List.length_cons, List.length_append,
          List.length_nil, List.mem_cons, forall_eq_or_imp]
        exact ⟨by have := length_tail_le st; have := length_tail_le st.tail; omega,
          ⟨hval2_le, fun m hm => hst_bound m (mem_tail_of_mem (mem_tail_of_mem hm))⟩, by omega,
          ⟨⟨hval1_mem, hval2_le, hhd1, hhd2⟩, hes_bound⟩⟩
      | box =>
        simp only [parseEdgeStepAt_box, inv, List.length_cons, List.length_append,
          List.length_nil, List.mem_cons, forall_eq_or_imp]
        exact ⟨by have := length_tail_le st; omega,
          ⟨hval2_le, fun m hm => hst_bound m (mem_tail_of_mem hm)⟩, by omega,
          ⟨⟨hval1_mem, hval2_le, hhd1, Nat.zero_le _⟩, hes_bound⟩⟩
      | ob =>
        simp only [parseEdgeStepAt_ob, inv, List.length_cons, List.length_append,
          List.length_nil, List.mem_cons, forall_eq_or_imp]
        exact ⟨by have := length_tail_le st; have := length_tail_le st.tail; omega,
          ⟨hval2_le, fun m hm => hst_bound m (mem_tail_of_mem (mem_tail_of_mem hm))⟩, by omega,
          ⟨⟨hval1_mem, hval2_le, hhd1, hhd2⟩, hes_bound⟩⟩)
    (size := fun φ => 28 * ((encFormula φ).length + 1) ^ 2)
    (PolyBounded.of_forall_le 28 2 fun _ => le_rfl)
    (fun φ consumed state hpref hinv => by
      obtain ⟨hst_len, hst_bound, hes_len, hes_bound⟩ := hinv
      set n := (encFormula φ).length
      have htok_le : φ.tokens.length ≤ n :=
        length_le_length_encList encFormulaToken φ.tokens
      have hcons_le : consumed.length ≤ n := by
        have h1 : consumed.length ≤ (φ.tokens.zipIdx 0).reverse.length := hpref.length_le
        simp only [List.length_reverse, List.length_zipIdx] at h1
        exact h1.trans htok_le
      have hst_enc : (encList encUnary state.1).length ≤ n * (2 * n + 1) := by
        have h1 := length_encList_le encUnary state.1 (b := n) fun m hm => by
          simp only [encUnary_apply, List.length_replicate]
          exact (hst_bound m hm).trans htok_le
        exact h1.trans (Nat.mul_le_mul_right _ (hst_len.trans hcons_le))
      have hes_enc : (encList encNodeRec state.2).length ≤ n * (14 * n + 7) := by
        have h1 := length_encList_le encNodeRec state.2 (b := 7 * n + 3) fun r hr => by
          obtain ⟨hr1, hrk, hrc1, hrc2⟩ := hes_bound r hr
          have ht1 : (encFormulaToken r.1).length ≤ n :=
            length_le_encList_of_mem encFormulaToken hr1
          have ht1_eq : (encFormulaToken r.1).length =
              2 * (encFormulaKind r.1.1).length + 1 + (encNat r.1.2).length :=
            length_encPair r.1
          have hk : r.2.1 ≤ n := hrk.trans htok_le
          have hc1 : r.2.2.1 ≤ n := hrc1.trans htok_le
          have hc2 : r.2.2.2 ≤ n := hrc2.trans htok_le
          simp only [encNodeRec, length_encPair, encUnary_apply, List.length_replicate]
          omega
        have hmul : 2 * (7 * n + 3) + 1 = 14 * n + 7 := by omega
        rw [hmul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (hes_len.trans hcons_le))
      simp only [length_encPair]
      nlinarith)).1
  exact (snd _ _).comp hfold

private theorem nodeClausesAt_pt_kind (kind : FormulaKind) :
    ComputableInPolyTime
      (fun p : ℕ × NodeRec =>
        nodeClausesAt p.1 kind p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary encNodeRec) (encList encQBF) := by
  cases kind with
  | var => simp only [nodeClausesAt_var]; fun_prop
  | neg => simp only [nodeClausesAt_neg]; fun_prop
  | and => simp only [nodeClausesAt_and]; fun_prop
  | box => simp only [nodeClausesAt_box]; fun_prop
  | ob => simp only [nodeClausesAt_ob]; fun_prop

@[fun_prop]
private theorem computableInPolyTime_nodeClausesAt :
    ComputableInPolyTime
      (fun p : ℕ × NodeRec =>
        nodeClausesAt p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary encNodeRec) (encList encQBF) :=
  finite_cases (tagEncoding := encFormulaKind)
    (tag := fun p : ℕ × NodeRec => p.2.1.1)
    (branch := fun kind p => nodeClausesAt p.1 kind p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (by fun_prop) nodeClausesAt_pt_kind

@[fun_prop]
private theorem computableInPolyTime_clausesEv {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {φ : γ → Formula ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => clausesEv (N x) (φ x)) encIn (encList encQBF) := by
  simp only [clausesEv_eq]
  exact flatMapWith computableInPolyTime_nodeClausesAt hN
    (computableInPolyTime_parseEdges.comp hφ)

@[fun_prop]
private theorem computableInPolyTime_clausesTrans {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun x => clausesTrans (N x)) encIn (encList encQBF) := by
  simp only [clausesTrans_eq]
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_clausesTotal {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun x => clausesTotal (N x)) encIn (encList encQBF) := by
  simp only [clausesTotal_eq]
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_clausesAcyclic {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun x => clausesAcyclic (N x)) encIn (encList encQBF) := by
  simp only [clausesAcyclic_eq]
  fun_prop

/-- **Polynomial-Time Encoding Theorem (`main.tex:1678,1874-1880`):**
For every Åqvist logic `L`, the Appendix C propositional countermodel encoding
`encodeCountermodel L : Formula ℕ → QBF ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_encodeCountermodel (L : Logic) :
    ComputableInPolyTime (encodeCountermodel L) encFormula encQBF := by
  cases L with
  | E =>
    have h : encodeCountermodel .E = fun φ =>
        QBF.and (QBF.not (QBF.var (subVar 0 0)))
          (QBF.conj (clausesEv (smallModelBound φ) φ)) := funext encodeCountermodel_E
    rw [h]
    fun_prop
  | F =>
    have h : encodeCountermodel .F = fun φ =>
        QBF.and
          (QBF.and (QBF.not (QBF.var (subVar 0 0)))
            (QBF.conj (clausesEv (smallModelBound φ) φ)))
          (QBF.conj (clausesAcyclic (smallModelBound φ))) := funext encodeCountermodel_F
    rw [h]
    fun_prop
  | FCM =>
    have h : encodeCountermodel .FCM = fun φ =>
        QBF.and
          (QBF.and (QBF.not (QBF.var (subVar 0 0)))
            (QBF.conj (clausesEv (smallModelBound φ) φ)))
          (QBF.conj (clausesTrans (smallModelBound φ))) := funext encodeCountermodel_FCM
    rw [h]
    fun_prop
  | G =>
    have h : encodeCountermodel .G = fun φ =>
        QBF.and
          (QBF.and (QBF.not (QBF.var (subVar 0 0)))
            (QBF.conj (clausesEv (smallModelBound φ) φ)))
          (QBF.and (QBF.conj (clausesTrans (smallModelBound φ)))
            (QBF.conj (clausesTotal (smallModelBound φ)))) := funext encodeCountermodel_G
    rw [h]
    fun_prop

/-- Negated countermodel encoding `φ ↦ ¬F_L(φ)` is computable in polynomial time. -/
theorem computableInPolyTime_not_encodeCountermodel (L : Logic) :
    ComputableInPolyTime (fun φ => (encodeCountermodel L φ).not) encFormula encQBF :=
  TQBF.computableInPolyTime_not (computableInPolyTime_encodeCountermodel L)

/-- **Polynomial-time many-one reduction from theoremhood in `L` to `TAUTOLOGY`.** -/
theorem aqvistTheorem_reducible_TAUTOLOGY (L : Logic) :
    PolyTimeReducible encFormula encQBF (AqvistTheorem L) TAUTOLOGY :=
  ⟨fun φ => (encodeCountermodel L φ).not, computableInPolyTime_not_encodeCountermodel L,
    isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY L⟩

/-- **Upper bound (`AqvistTheorem L ∈ coNP`):**
For every Åqvist logic `L`, theoremhood is in `coNP` under `encFormula`. -/
theorem aqvistTheorem_mem_coNP (L : Logic) :
    AqvistTheorem L ∈ coNP encFormula :=
  (aqvistTheorem_reducible_TAUTOLOGY L).mem_coNP TAUTOLOGY_mem_coNP

/-! ### Classical CNF Embedding and coNP-Hardness via Cook–Levin `UNSAT` -/

/-- Propositional falsehood `x₀ ∧ ¬x₀` in `Formula ℕ`. -/
@[expose] def formulaBot : Formula ℕ :=
  .and (.var 0) (.neg (.var 0))

/-- Propositional truth `¬(x₀ ∧ ¬x₀)` in `Formula ℕ`. -/
@[expose] def formulaTop : Formula ℕ :=
  .neg formulaBot

/-- Negated classical literal inside `Formula ℕ`: `¬x` for positive `(x, true)`, `x` for negative
`(x, false)`. -/
@[expose] def formulaNegLit (l : Literal ℕ) : Formula ℕ :=
  if l.2 then .neg (.var l.1) else .var l.1

/-- Conjunction of negated literals of a clause `c`, satisfied iff `c` evaluates to `false`. -/
@[expose] def formulaNegClause : Clause ℕ → Formula ℕ
  | [] => formulaTop
  | l :: c => .and (formulaNegLit l) (formulaNegClause c)

/-- Classical clause embedded into `Formula ℕ` via De Morgan: `¬(⋀_{l ∈ c} ¬l)`. -/
@[expose] def formulaClause (c : Clause ℕ) : Formula ℕ :=
  .neg (formulaNegClause c)

/-- Classical CNF formula embedded into `Formula ℕ`. -/
@[expose] def formulaOfCNF : CNF ℕ → Formula ℕ
  | [] => formulaTop
  | c :: ψ => .and (formulaClause c) (formulaOfCNF ψ)

private theorem sat_formulaTop {W : Type*} (M : PreferenceModel ℕ W) (w : W) :
    M.Sat w formulaTop := by
  simp [formulaTop, formulaBot]

private theorem sat_formulaNegLit_iff {W : Type*} (M : PreferenceModel ℕ W) (w : W)
    (l : Literal ℕ) :
    M.Sat w (formulaNegLit l) ↔
      Literal.eval (fun v => by classical exact decide (M.Sat w (.var v))) l = false := by
  classical
  rcases l with ⟨v, b⟩
  cases b <;> simp [formulaNegLit, Literal.eval]

private theorem sat_formulaNegClause_iff {W : Type*} (M : PreferenceModel ℕ W) (w : W)
    (c : Clause ℕ) :
    M.Sat w (formulaNegClause c) ↔
      c.eval (fun v => by classical exact decide (M.Sat w (.var v))) = false := by
  induction c with
  | nil => simp [formulaNegClause, sat_formulaTop]
  | cons l c ih =>
    simp only [formulaNegClause, PreferenceModel.sat_and, sat_formulaNegLit_iff, ih,
      Clause.eval_cons, Bool.or_eq_false_iff]

private theorem sat_formulaClause_iff {W : Type*} (M : PreferenceModel ℕ W) (w : W)
    (c : Clause ℕ) :
    M.Sat w (formulaClause c) ↔
      c.eval (fun v => by classical exact decide (M.Sat w (.var v))) = true := by
  rw [formulaClause, PreferenceModel.sat_neg, sat_formulaNegClause_iff, Bool.eq_false_iff, not_not]

/-- Satisfaction of `formulaOfCNF ψ` at any world `w` agrees with classical CNF evaluation under
the propositional valuation at `w`. -/
theorem sat_formulaOfCNF_iff {W : Type*} (M : PreferenceModel ℕ W) (w : W) (ψ : CNF ℕ) :
    M.Sat w (formulaOfCNF ψ) ↔
      ψ.eval (fun v => by classical exact decide (M.Sat w (.var v))) = true := by
  induction ψ with
  | nil => simp [formulaOfCNF, sat_formulaTop, CNF.eval]
  | cons c ψ ih =>
    simp only [formulaOfCNF, PreferenceModel.sat_and, sat_formulaClause_iff, ih,
      CNF.eval, List.all_cons, Bool.and_eq_true]

/-- A CNF formula `ψ` is unsatisfiable iff `¬(formulaOfCNF ψ)` is a theorem of logic `L`. -/
theorem unsat_iff_neg_formulaOfCNF_isValidIn (L : Logic) (ψ : CNF ℕ) :
    ψ ∈ UNSAT ↔ (formulaOfCNF ψ).neg ∈ AqvistTheorem L := by
  rw [mem_UNSAT, mem_aqvistTheorem_iff, isValidIn_iff]
  constructor
  · intro hunsat W M _
    rw [M.validates_iff]
    intro w
    rw [PreferenceModel.sat_neg, sat_formulaOfCNF_iff]
    intro hev
    exact hunsat ⟨fun v => by classical exact decide (M.Sat w (.var v)), hev⟩
  · intro hthm ⟨σ, hσ⟩
    let M : PreferenceModel ℕ PUnit :=
      { pref := fun _ _ => True
        val := fun v => { _w | σ v = true }
        nonempty := ⟨PUnit.unit⟩ }
    have hnostrict : ∀ a b : PUnit, ¬M.strictPref a b := fun a b h =>
      ((M.strictPref_iff).mp h).2 trivial
    have hsmooth : M.IsSmooth := by
      rw [M.isSmooth_iff]
      intro α w hw
      exact ⟨w, (M.mem_maximalSet_iff).mpr ⟨hw, fun u _ => hnostrict u w⟩, Or.inl rfl⟩
    have hL : M.SatisfiesLogic L := by
      cases L with
      | E => exact (M.satisfiesLogic_E).mpr trivial
      | F => exact (M.satisfiesLogic_F).mpr (PreferenceModel.isLimited_of_isSmooth hsmooth)
      | FCM =>
        exact (M.satisfiesLogic_FCM).mpr
          ⟨hsmooth, (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial⟩
      | G =>
        exact (M.satisfiesLogic_G).mpr
          ⟨hsmooth, (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial,
            (M.isTotal_iff).mpr fun _ _ => Or.inl trivial⟩
    have hnsat : ¬M.Sat PUnit.unit (formulaOfCNF ψ) :=
      (PreferenceModel.sat_neg M PUnit.unit _).mp
        ((M.validates_iff).mp (hthm PUnit M hL) PUnit.unit)
    rw [sat_formulaOfCNF_iff] at hnsat
    have hval : (fun v => by classical exact decide (M.Sat PUnit.unit (.var v))) = σ := by
      funext v
      classical
      simp [PreferenceModel.sat_var, M]
    rw [hval] at hnsat
    exact hnsat hσ

private theorem tokens_formulaNegClause (c : Clause ℕ) :
    (formulaNegClause c).tokens =
      c.flatMap (fun l => (.and, 0) :: (formulaNegLit l).tokens) ++ formulaTop.tokens := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [formulaNegClause, ih, List.append_assoc]

private theorem tokens_formulaOfCNF (ψ : CNF ℕ) :
    (formulaOfCNF ψ).tokens =
      ψ.flatMap (fun c => (.and, 0) :: (.neg, 0) ::
        (c.flatMap (fun l => (.and, 0) :: (formulaNegLit l).tokens) ++ formulaTop.tokens)) ++
        formulaTop.tokens := by
  induction ψ with
  | nil => rfl
  | cons c ψ ih =>
    simp [formulaOfCNF, formulaClause, tokens_formulaNegClause, ih, List.append_assoc]

private theorem computableInPolyTime_formulaNegLit_tokens :
    ComputableInPolyTime (fun l : Literal ℕ => (formulaNegLit l).tokens)
      (encPair encNat encBool) (encList encFormulaToken) := by
  have h : ∀ l : Literal ℕ, (formulaNegLit l).tokens =
      if l.2 then [(.neg, 0), (.var, l.1)] else [(.var, l.1)] := by
    rintro ⟨v, b⟩
    cases b <;> rfl
  simp only [h]
  have hvarTok : ComputableInPolyTime (fun l : ℕ × Bool => (FormulaKind.var, l.1))
      (encPair encNat encBool) encFormulaToken := (const FormulaKind.var).prod (fst encNat encBool)
  have hfalse : ComputableInPolyTime (fun l : ℕ × Bool => [(FormulaKind.var, l.1)])
      (encPair encNat encBool) (encList encFormulaToken) :=
    (cons encFormulaToken).comp (hvarTok.prod (const []))
  have htrue : ComputableInPolyTime
      (fun l : ℕ × Bool => [(FormulaKind.neg, 0), (FormulaKind.var, l.1)])
      (encPair encNat encBool) (encList encFormulaToken) :=
    (cons encFormulaToken).comp ((const (FormulaKind.neg, 0)).prod hfalse)
  exact (snd encNat encBool).ite' htrue hfalse

private theorem computableInPolyTime_formulaNegClause_tokens :
    ComputableInPolyTime (fun c : Clause ℕ => (formulaNegClause c).tokens)
      (encList (encPair encNat encBool)) (encList encFormulaToken) := by
  simp only [tokens_formulaNegClause]
  have hlitStep : ComputableInPolyTime
      (fun p : Bool × Literal ℕ => (FormulaKind.and, 0) :: (formulaNegLit p.2).tokens)
      (encPair encBool (encPair encNat encBool)) (encList encFormulaToken) :=
    (cons encFormulaToken).comp ((const (FormulaKind.and, 0)).prod
      (computableInPolyTime_formulaNegLit_tokens.comp (snd encBool (encPair encNat encBool))))
  exact (listAppend encFormulaToken).comp
    ((flatMapWith hlitStep (const false) id').prod (const formulaTop.tokens))

private theorem computableInPolyTime_neg_formulaOfCNF :
    ComputableInPolyTime (fun ψ : CNF ℕ => (formulaOfCNF ψ).neg) encCNF encFormula := by
  unfold encCNF
  have hclauseStep : ComputableInPolyTime
      (fun p : Bool × Clause ℕ =>
        (FormulaKind.and, 0) :: (FormulaKind.neg, 0) :: (formulaNegClause p.2).tokens)
      (encPair encBool (encList (encPair encNat encBool))) (encList encFormulaToken) :=
    (cons encFormulaToken).comp ((const (FormulaKind.and, 0)).prod
      ((cons encFormulaToken).comp ((const (FormulaKind.neg, 0)).prod
        (computableInPolyTime_formulaNegClause_tokens.comp
          (snd encBool (encList (encPair encNat encBool)))))))
  have hflat : ComputableInPolyTime
      (fun ψ : CNF ℕ =>
        ψ.flatMap (fun c => (FormulaKind.and, 0) :: (FormulaKind.neg, 0) ::
          (formulaNegClause c).tokens))
      (encList (encList (encPair encNat encBool))) (encList encFormulaToken) :=
    flatMapWith hclauseStep (const false) id'
  have htoks : ComputableInPolyTime
      (fun ψ : CNF ℕ =>
        (FormulaKind.neg, 0) ::
          (ψ.flatMap (fun c => (FormulaKind.and, 0) :: (FormulaKind.neg, 0) ::
            (formulaNegClause c).tokens) ++ formulaTop.tokens))
      (encList (encList (encPair encNat encBool))) (encList encFormulaToken) :=
    (cons encFormulaToken).comp ((const (FormulaKind.neg, 0)).prod
      ((listAppend encFormulaToken).comp (hflat.prod (const formulaTop.tokens))))
  exact computableInPolyTime_formula_of_tokens htoks fun ψ => by
    simp [tokens_formulaOfCNF, tokens_formulaNegClause]

/-- **Polynomial-time many-one reduction from `UNSAT` to theoremhood in `L`.** -/
theorem UNSAT_reducible_aqvistTheorem (L : Logic) :
    PolyTimeReducible encCNF encFormula UNSAT (AqvistTheorem L) :=
  ⟨fun ψ => (formulaOfCNF ψ).neg, computableInPolyTime_neg_formulaOfCNF,
    unsat_iff_neg_formulaOfCNF_isValidIn L⟩

/-- **Lower bound (`coNPHard`):**
Theoremhood is `coNP`-hard for every Åqvist logic `L`. -/
theorem aqvistTheorem_coNPHard (L : Logic) :
    coNPHard encFormula (AqvistTheorem L) :=
  CookLevin.UNSAT_coNPComplete.2.trans (UNSAT_reducible_aqvistTheorem L)

/-- **Theorem (`lem:finite_characterization`, `main.tex:1670-1673`):**
Theoremhood is `coNP`-complete for every Åqvist logic `L ∈ {E, F, F+(CM), G}`. -/
theorem aqvistTheorem_coNPComplete (L : Logic) :
    coNPComplete encFormula (AqvistTheorem L) :=
  ⟨aqvistTheorem_mem_coNP L, aqvistTheorem_coNPHard L⟩

/-! ### Monotonicity and Joint Non-Vacuity Witnesses -/

/-- Every theorem of **E** is a theorem of **F**. -/
theorem isValidIn_mono_E_F.{u, v} {Var : Type u} {φ : Formula Var}
    (h : IsValidIn.{u, v} .E φ) : IsValidIn.{u, v} .F φ := by
  rw [isValidIn_iff] at h ⊢
  intro W M _
  exact h W M ((M.satisfiesLogic_E).mpr trivial)

/-- Every theorem of **F** is a theorem of **F+(CM)**. -/
theorem isValidIn_mono_F_FCM.{u, v} {Var : Type u} {φ : Formula Var}
    (h : IsValidIn.{u, v} .F φ) : IsValidIn.{u, v} .FCM φ := by
  rw [isValidIn_iff] at h ⊢
  intro W M hFCM
  exact h W M ((M.satisfiesLogic_F).mpr
    (PreferenceModel.isLimited_of_isSmooth ((M.satisfiesLogic_FCM).mp hFCM).1))

/-- Every theorem of **F+(CM)** is a theorem of **G**. -/
theorem isValidIn_mono_FCM_G.{u, v} {Var : Type u} {φ : Formula Var}
    (h : IsValidIn.{u, v} .FCM φ) : IsValidIn.{u, v} .G φ := by
  rw [isValidIn_iff] at h ⊢
  intro W M hG
  have hG' := (M.satisfiesLogic_G).mp hG
  exact h W M ((M.satisfiesLogic_FCM).mpr ⟨hG'.1, hG'.2.1⟩)

/-- Non-triviality witness: for every Åqvist logic `L`, `AqvistTheorem L` contains a concrete
tautology (`formulaTop`) and excludes a concrete non-theorem (`Formula.var 0`). -/
theorem aqvistTheorem_nonempty_and_ne_univ (L : Logic) :
    formulaTop ∈ AqvistTheorem L ∧ Formula.var 0 ∉ AqvistTheorem L := by
  constructor
  · rw [mem_aqvistTheorem_iff, isValidIn_iff]
    intro W M _
    exact (M.validates_iff).mpr fun w => sat_formulaTop M w
  · rw [mem_aqvistTheorem_iff, isValidIn_iff]
    intro h
    let M : PreferenceModel ℕ PUnit :=
      { pref := fun _ _ => True
        val := fun _ => ∅
        nonempty := ⟨PUnit.unit⟩ }
    have hnostrict : ∀ a b : PUnit, ¬M.strictPref a b := fun a b h =>
      ((M.strictPref_iff).mp h).2 trivial
    have hsmooth : M.IsSmooth := by
      rw [M.isSmooth_iff]
      intro α w hw
      exact ⟨w, (M.mem_maximalSet_iff).mpr ⟨hw, fun u _ => hnostrict u w⟩, Or.inl rfl⟩
    have hL : M.SatisfiesLogic L := by
      cases L with
      | E => exact (M.satisfiesLogic_E).mpr trivial
      | F => exact (M.satisfiesLogic_F).mpr (PreferenceModel.isLimited_of_isSmooth hsmooth)
      | FCM =>
        exact (M.satisfiesLogic_FCM).mpr
          ⟨hsmooth, (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial⟩
      | G =>
        exact (M.satisfiesLogic_G).mpr
          ⟨hsmooth, (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial,
            (M.isTotal_iff).mpr fun _ _ => Or.inl trivial⟩
    have hsat := ((M.validates_iff).mp (h PUnit M hL)) PUnit.unit
    simp [PreferenceModel.sat_var, M] at hsat

/-- Joint non-vacuity witness for the four small-model constructions (`smcE`, `smcF`, `smcFCM`,
`smcG`) and the propositional encoding `encodeCountermodel`: on the genuine conditional obligation
formula `φ = ○(x₁ | x₀)` and a 2-world strictly ordered preference model `0 ≻ 1` satisfying all
four logics simultaneously, `φ` is falsified (because world `0` is the unique `x₀`-maximal world
and falsifies `x₁`), all four small-model theorems fire, and `encodeCountermodel L φ` is
satisfiable for every `L`. -/
theorem smc_joint_nonvacuity_witness :
    let φ : Formula ℕ := .ob (.var 1) (.var 0)
    ∃ M : PreferenceModel ℕ (Fin 2),
      (∀ L : Logic, M.SatisfiesLogic L) ∧ ¬M.Validates φ ∧
      (∀ L : Logic, ∃ σ : ℕ → Bool, (encodeCountermodel L φ).eval σ = true) := by
  let φ : Formula ℕ := .ob (.var 1) (.var 0)
  let M : PreferenceModel ℕ (Fin 2) :=
    { pref := fun i j => i.val ≤ j.val
      val := fun x => if x = 0 then Set.univ else if x = 1 then {1} else ∅
      nonempty := ⟨0⟩ }
  have htr : M.IsTransitive := (M.isTransitive_iff).mpr fun _ _ _ h1 h2 => le_trans h1 h2
  have hto : M.IsTotal := (M.isTotal_iff).mpr fun a b => le_total a.val b.val
  have hsm : M.IsSmooth := PreferenceModel.isSmooth_of_finite_transitive htr
  have hL : ∀ L : Logic, M.SatisfiesLogic L := fun L => by
    cases L with
    | E => exact (M.satisfiesLogic_E).mpr trivial
    | F => exact (M.satisfiesLogic_F).mpr (PreferenceModel.isLimited_of_isSmooth hsm)
    | FCM => exact (M.satisfiesLogic_FCM).mpr ⟨hsm, htr⟩
    | G => exact (M.satisfiesLogic_G).mpr ⟨hsm, htr, hto⟩
  have hnot : ¬M.Validates φ := by
    intro hval
    have h0 := (M.sat_ob_iff 0 (.var 1) (.var 0)).mp ((M.validates_iff).mp hval 0)
    have h0max : (0 : Fin 2) ∈ M.maximalSet (M.truthSet (.var 0)) := by
      refine (M.mem_maximalSet_iff).mpr ⟨(M.mem_truthSet_iff).mpr (by simp [M]), fun u _ hst => ?_⟩
      have hst' := (M.strictPref_iff).mp hst
      have hle : u.val ≤ 0 := hst'.1
      have hnotle : ¬(0 ≤ u.val) := hst'.2
      omega
    have hx1 := (M.mem_truthSet_iff).mp (h0 h0max)
    simp [PreferenceModel.sat_var, M] at hx1
  refine ⟨M, hL, hnot, fun L => ?_⟩
  rw [encodeCountermodel_sat_iff]
  exact exists_exact_size_countermodel (hL L) hnot

end Papers.arxiv_2404_18205
