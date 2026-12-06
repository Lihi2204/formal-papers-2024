module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.ValueTree
public import Papers.arxiv_2405_16997.Compiler
import PaperLib.Computability.TuringDegree.PostTheorem
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Program Synthesis is $\Sigma_3^0$-Complete

This module formalizes Section 4 (`def:synth-def`, `Eq:synth-def`, `Eq:synth-output-replaced`)
and Section 5 (`5completeness.tex`: Lemma `lem:halting-pa`, Equations `Eq:cof-pa-def`–
`Eq:cof-synth-def`, and Theorems `thm:sic-3`, `thm:sic-3-hard`, and `thm:sic-3-complete`) of
Jinwoo Kim, *"Program Synthesis is $\Sigma_3^0$-Complete"* (`arXiv:2405.16997`).

## Main definitions

* `Papers.arxiv_2405_16997.PrimCode`: syntactic codes for primitive-recursive functions
  `ℕ → ℕ`, with total computable universal evaluator `PrimCode.eval` and currying
  `PrimCode.curry`.
* `Papers.arxiv_2405_16997.PrimSpec`: primitive-recursive ($\Sigma_0^0 = \Pi_0^0$) program
  specifications $\phi(\sigma, f, \pi)$.
* `Papers.arxiv_2405_16997.Realizable`: realizability of a synthesis problem over a regular
  tree grammar `G`, input domain `D`, and specification `φ` (`def:synth-def`).
* `Papers.arxiv_2405_16997.SYNTH`, `synthImp`: the decision problems of program synthesis
  over arbitrary `IMP` subgrammars and over the full grammar `gImp` (`5completeness.tex`).

## Main results

* `Papers.arxiv_2405_16997.realizable_iff_firstOrder_beta`, `realizable_iff_completeBinary_beta`
  (`Eq:synth-output-replaced`).
* `Papers.arxiv_2405_16997.halting_pa_iff` (`lem:halting-pa`).
* `Papers.arxiv_2405_16997.cof_imp_iff_firstOrder_beta` (`Eq:cof-pa-def`, `Eq:cof-sem-def`).
* `Papers.arxiv_2405_16997.inSigma_three_synth`, `inSigma_three_synth_imp` (`thm:sic-3`).
* `Papers.arxiv_2405_16997.manyOneReducible_cof_synth_imp`, `sigmaHard_three_synth_imp`,
  `sigmaHard_three_synth` (`thm:sic-3-hard`).
* `Papers.arxiv_2405_16997.sigmaComplete_three_synth_imp`, `sigmaComplete_three_synth`
  (`thm:sic-3-complete`).
-/

public section

open Encodable Denumerable PaperLib.Computability TauCeti.ArithmeticalHierarchy

namespace Papers.arxiv_2405_16997

/-! ### Primitive-recursive specification codes (`PrimCode`, `PrimSpec`) -/

/-- Syntactic codes for primitive-recursive functions `ℕ → ℕ`, mirroring `Nat.Primrec`. -/
inductive PrimCode : Type
  /-- Constant zero function. -/
  | zero
  /-- Successor function `n ↦ n + 1`. -/
  | succ
  /-- Left unpairing `n ↦ n.unpair.1`. -/
  | left
  /-- Right unpairing `n ↦ n.unpair.2`. -/
  | right
  /-- Pairing `n ↦ Nat.pair (f n) (g n)`. -/
  | pair (cf cg : PrimCode)
  /-- Composition `n ↦ f (g n)`. -/
  | comp (cf cg : PrimCode)
  /-- Primitive recursion on the right component of an unpaired argument. -/
  | prec (cf cg : PrimCode)
  deriving DecidableEq, Repr

/-- Gödel encoding of `PrimCode`. -/
@[expose]
def encodePrimCode : PrimCode → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .pair cf cg => 3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 4
  | .comp cf cg => 3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 5
  | .prec cf cg => 3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 6

/-- Decoder inverse to `encodePrimCode`. -/
@[expose]
def decodePrimCode : ℕ → PrimCode
  | 0 => .zero
  | 1 => .succ
  | 2 => .left
  | 3 => .right
  | m + 4 =>
    let q := m / 3
    have hq : q < m + 4 := by omega
    have _h1 : q.unpair.1 < m + 4 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < m + 4 := lt_of_le_of_lt q.unpair_right_le hq
    match m % 3 with
    | 0 => .pair (decodePrimCode q.unpair.1) (decodePrimCode q.unpair.2)
    | 1 => .comp (decodePrimCode q.unpair.1) (decodePrimCode q.unpair.2)
    | _ => .prec (decodePrimCode q.unpair.1) (decodePrimCode q.unpair.2)

/-- `decodePrimCode` is left-inverse to `encodePrimCode`. -/
theorem decodePrimCode_encodePrimCode (c : PrimCode) :
    decodePrimCode (encodePrimCode c) = c := by
  induction c with
  | zero | succ | left | right => simp [encodePrimCode, decodePrimCode]
  | pair cf cg ihf ihg =>
    change decodePrimCode (3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 4) = _
    rw [decodePrimCode]
    have hq : 3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) / 3 =
        Nat.pair (encodePrimCode cf) (encodePrimCode cg) := by omega
    have hr : 3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) % 3 = 0 := by omega
    simp [hq, hr, ihf, ihg]
  | comp cf cg ihf ihg =>
    change decodePrimCode ((3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 1) + 4) = _
    rw [decodePrimCode]
    have hq : (3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 1) / 3 =
        Nat.pair (encodePrimCode cf) (encodePrimCode cg) := by omega
    have hr : (3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 1) % 3 = 1 := by omega
    simp [hq, hr, ihf, ihg]
  | prec cf cg ihf ihg =>
    change decodePrimCode ((3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 2) + 4) = _
    rw [decodePrimCode]
    have hq : (3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 2) / 3 =
        Nat.pair (encodePrimCode cf) (encodePrimCode cg) := by omega
    have hr : (3 * Nat.pair (encodePrimCode cf) (encodePrimCode cg) + 2) % 3 = 2 := by omega
    simp [hq, hr, ihf, ihg]

/-- `encodePrimCode` is right-inverse to `decodePrimCode`. -/
theorem encodePrimCode_decodePrimCode (n : ℕ) :
    encodePrimCode (decodePrimCode n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp [decodePrimCode, encodePrimCode]
    | m + 4 =>
      have hq : m / 3 < m + 4 := by omega
      have h1 : (m / 3).unpair.1 < m + 4 := lt_of_le_of_lt (m / 3).unpair_left_le hq
      have h2 : (m / 3).unpair.2 < m + 4 := lt_of_le_of_lt (m / 3).unpair_right_le hq
      rw [decodePrimCode]
      have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hcases with hr | hr | hr <;>
        simp [hr, encodePrimCode, ih _ h1, ih _ h2] <;> omega

/-- Canonical `Denumerable` instance on `PrimCode`. -/
instance instDenumerablePrimCode : Denumerable PrimCode :=
  Denumerable.mk'
    { toFun := encodePrimCode
      invFun := decodePrimCode
      left_inv := decodePrimCode_encodePrimCode
      right_inv := encodePrimCode_decodePrimCode }

/-- Total evaluation of a primitive-recursive code. -/
@[expose]
def PrimCode.eval : PrimCode → ℕ → ℕ
  | .zero, _ => 0
  | .succ, n => n + 1
  | .left, n => n.unpair.1
  | .right, n => n.unpair.2
  | .pair cf cg, n => Nat.pair (cf.eval n) (cg.eval n)
  | .comp cf cg, n => cf.eval (cg.eval n)
  | .prec cf cg, n =>
    let a := n.unpair.1
    let k := n.unpair.2
    k.rec (cf.eval a) fun j ih ↦ cg.eval (Nat.pair a (Nat.pair j ih))

/-- Evaluation of `PrimCode.zero`. -/
@[simp]
theorem PrimCode.eval_zero (n : ℕ) : PrimCode.zero.eval n = 0 := rfl

/-- Evaluation of `PrimCode.succ`. -/
@[simp]
theorem PrimCode.eval_succ (n : ℕ) : PrimCode.succ.eval n = n + 1 := rfl

/-- Evaluation of `PrimCode.left`. -/
@[simp]
theorem PrimCode.eval_left (n : ℕ) : PrimCode.left.eval n = n.unpair.1 := rfl

/-- Evaluation of `PrimCode.right`. -/
@[simp]
theorem PrimCode.eval_right (n : ℕ) : PrimCode.right.eval n = n.unpair.2 := rfl

/-- Evaluation of `PrimCode.pair`. -/
@[simp]
theorem PrimCode.eval_pair (cf cg : PrimCode) (n : ℕ) :
    (PrimCode.pair cf cg).eval n = Nat.pair (cf.eval n) (cg.eval n) := rfl

/-- Evaluation of `PrimCode.comp`. -/
@[simp]
theorem PrimCode.eval_comp (cf cg : PrimCode) (n : ℕ) :
    (PrimCode.comp cf cg).eval n = cf.eval (cg.eval n) := rfl

/-- Embedding of `PrimCode` into Mathlib's `Nat.Partrec.Code`. -/
@[expose]
def PrimCode.toPartrec : PrimCode → Nat.Partrec.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair cf cg => .pair cf.toPartrec cg.toPartrec
  | .comp cf cg => .comp cf.toPartrec cg.toPartrec
  | .prec cf cg => .prec cf.toPartrec cg.toPartrec

/-- `PrimCode.toPartrec` evaluates totally to `PrimCode.eval`. -/
theorem PrimCode.toPartrec_eval (c : PrimCode) (n : ℕ) :
    c.toPartrec.eval n = Part.some (c.eval n) := by
  induction c generalizing n with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair cf cg ihf ihg =>
    simp [toPartrec, Nat.Partrec.Code.eval, ihf, ihg, Seq.seq, Functor.map]
  | comp cf cg ihf ihg =>
    change (cg.toPartrec.eval n).bind (fun z ↦ cf.toPartrec.eval z) =
      Part.some (cf.eval (cg.eval n))
    rw [ihg n, Part.bind_some, ihf]
  | prec cf cg ihf ihg =>
    simp only [toPartrec, eval, Nat.Partrec.Code.eval, Nat.unpaired]
    induction n.unpair.2 with
    | zero => exact ihf n.unpair.1
    | succ k ih =>
      change (Nat.rec (motive := fun _ ↦ Part ℕ) (cf.toPartrec.eval n.unpair.1)
          (fun y IH ↦ do let i ← IH; cg.toPartrec.eval (Nat.pair n.unpair.1 (Nat.pair y i)))
          k >>= fun i ↦ cg.toPartrec.eval (Nat.pair n.unpair.1 (Nat.pair k i))) = _
      rw [ih]
      exact (Part.bind_some _ _).trans (ihg _)

/-- `PrimCode.pair` is primitive recursive. -/
theorem primrec_primCode_pair : Primrec₂ PrimCode.pair := by
  have h : Primrec (fun p : PrimCode × PrimCode ↦
      3 * Nat.pair (encodePrimCode p.1) (encodePrimCode p.2) + 4) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4)
  exact Primrec.encode_iff.1 h

/-- `PrimCode.comp` is primitive recursive. -/
theorem primrec_primCode_comp : Primrec₂ PrimCode.comp := by
  have h : Primrec (fun p : PrimCode × PrimCode ↦
      3 * Nat.pair (encodePrimCode p.1) (encodePrimCode p.2) + 5) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 5)
  exact Primrec.encode_iff.1 h

/-- Code for the constant function `x ↦ n`. -/
@[expose]
def PrimCode.const : ℕ → PrimCode
  | 0 => .zero
  | n + 1 => .comp .succ (PrimCode.const n)

/-- `PrimCode.const n` evaluates to `n` on every input. -/
theorem PrimCode.eval_const (n x : ℕ) : (PrimCode.const n).eval x = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [PrimCode.const, ih]

/-- `PrimCode.const` is primitive recursive. -/
theorem primrec_primCode_const : Primrec PrimCode.const := by
  have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × PrimCode) ↦ PrimCode.comp .succ p.2) :=
    primrec_primCode_comp.comp (Primrec.const PrimCode.succ) (Primrec.snd.comp Primrec.snd)
  exact ((Primrec.nat_rec (Primrec.const PrimCode.zero) hstep).comp
    (Primrec.const ()) Primrec.id).of_eq fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih => exact congrArg (PrimCode.comp .succ) ih

/-- Code for the identity function `x ↦ x`. -/
@[expose]
def PrimCode.id : PrimCode :=
  .pair .left .right

/-- `PrimCode.id` evaluates to the identity function. -/
theorem PrimCode.eval_id (x : ℕ) : PrimCode.id.eval x = x := by
  simp [PrimCode.id]

/-- Currying a primitive-recursive code at first paired argument `k`. -/
@[expose]
def PrimCode.curry (c : PrimCode) (k : ℕ) : PrimCode :=
  .comp c (.pair (PrimCode.const k) PrimCode.id)

/-- Evaluation of `PrimCode.curry`. -/
theorem PrimCode.eval_curry (c : PrimCode) (k x : ℕ) :
    (c.curry k).eval x = c.eval (Nat.pair k x) := by
  simp [PrimCode.curry, PrimCode.eval_const, PrimCode.eval_id]

/-- `PrimCode.curry` is primitive recursive. -/
theorem primrec_primCode_curry : Primrec₂ PrimCode.curry :=
  primrec_primCode_comp.comp Primrec.fst
    (primrec_primCode_pair.comp (primrec_primCode_const.comp Primrec.snd)
      (Primrec.const PrimCode.id))

/-- `PrimCode.toPartrec` is primitive recursive. -/
theorem primrec_primCode_toPartrec : Primrec PrimCode.toPartrec := by
  have hnat : Primrec (fun n : ℕ ↦ (decodePrimCode n).toPartrec) := by
    let g : Unit → List Nat.Partrec.Code → Option Nat.Partrec.Code := fun _ prev ↦
      match prev.length with
      | 0 => some .zero
      | 1 => some .succ
      | 2 => some .left
      | 3 => some .right
      | m + 4 =>
        let q := m / 3
        let cf := (prev[q.unpair.1]?).getD .zero
        let cg := (prev[q.unpair.2]?).getD .zero
        match m % 3 with
        | 0 => some (.pair cf cg)
        | 1 => some (.comp cf cg)
        | _ => some (.prec cf cg)
    have hg : Primrec₂ g := by
      have hlen : Primrec (fun p : Unit × List Nat.Partrec.Code ↦ p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hm := Primrec.nat_sub.comp hlen (Primrec.const 4)
      have hq := Primrec.nat_div.comp hm (Primrec.const 3)
      have hr := Primrec.nat_mod.comp hm (Primrec.const 3)
      have hcf := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const Nat.Partrec.Code.zero)
      have hcg := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const Nat.Partrec.Code.zero)
      have hpair : Primrec (fun p : Unit × List Nat.Partrec.Code ↦
          Nat.Partrec.Code.pair
            ((p.2[((p.2.length - 4) / 3).unpair.1]?).getD .zero)
            ((p.2[((p.2.length - 4) / 3).unpair.2]?).getD .zero)) :=
        Nat.Partrec.Code.primrec₂_pair.comp hcf hcg
      have hcomp : Primrec (fun p : Unit × List Nat.Partrec.Code ↦
          Nat.Partrec.Code.comp
            ((p.2[((p.2.length - 4) / 3).unpair.1]?).getD .zero)
            ((p.2[((p.2.length - 4) / 3).unpair.2]?).getD .zero)) :=
        Nat.Partrec.Code.primrec₂_comp.comp hcf hcg
      have hprec : Primrec (fun p : Unit × List Nat.Partrec.Code ↦
          Nat.Partrec.Code.prec
            ((p.2[((p.2.length - 4) / 3).unpair.1]?).getD .zero)
            ((p.2[((p.2.length - 4) / 3).unpair.2]?).getD .zero)) :=
        Nat.Partrec.Code.primrec₂_prec.comp hcf hcg
      have h4 := Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hpair
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hcomp hprec)
      have hbody :=
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const Nat.Partrec.Code.zero)
          (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1))
            (Primrec.const Nat.Partrec.Code.succ)
            (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2))
              (Primrec.const Nat.Partrec.Code.left)
              (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 3))
                (Primrec.const Nat.Partrec.Code.right) h4)))
      refine (Primrec.option_some.comp hbody).of_eq fun ⟨_, prev⟩ ↦ ?_
      dsimp only [g]
      match prev.length with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 =>
        have h0 : m + 4 ≠ 0 := by omega
        have h1 : m + 4 ≠ 1 := by omega
        have h2 : m + 4 ≠ 2 := by omega
        have h3 : m + 4 ≠ 3 := by omega
        simp only [h0, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
        have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hcases with h | h | h <;> simp [h]
    have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ (decodePrimCode n).toPartrec)
      hg fun _ n ↦ by
        simp only [g, List.length_map, List.length_range]
        match n with
        | 0 | 1 | 2 | 3 => simp [decodePrimCode, PrimCode.toPartrec]
        | m + 4 =>
          have hq : m / 3 < m + 4 := by omega
          have h1 : (m / 3).unpair.1 < m + 4 := lt_of_le_of_lt (m / 3).unpair_left_le hq
          have h2 : (m / 3).unpair.2 < m + 4 := lt_of_le_of_lt (m / 3).unpair_right_le hq
          rw [decodePrimCode]
          have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hcases with hr | hr | hr <;>
            simp [hr, List.getElem?_map, List.getElem?_range h1, List.getElem?_range h2,
              PrimCode.toPartrec]
    exact hrec.comp (Primrec.const ()) Primrec.id
  exact (hnat.comp Primrec.encode).of_eq fun c ↦ by
    change (decodePrimCode (encodePrimCode c)).toPartrec = c.toPartrec
    rw [decodePrimCode_encodePrimCode]

/-- Universal evaluation of primitive-recursive codes `PrimCode.eval` is computable. -/
theorem computable₂_primCode_eval : Computable₂ PrimCode.eval := by
  have hpart : Partrec (fun p : PrimCode × ℕ ↦ p.1.toPartrec.eval p.2) :=
    Nat.Partrec.Code.eval_part.comp (primrec_primCode_toPartrec.to_comp.comp Computable.fst)
      Computable.snd
  exact hpart.of_eq fun p ↦ p.1.toPartrec_eval p.2

/-- Every `Nat.Primrec` function `ℕ → ℕ` is realized by some `PrimCode`. -/
theorem PrimCode.exists_code {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : PrimCode, ∀ n, c.eval n = f n := by
  induction hf with
  | zero => exact ⟨.zero, fun _ ↦ rfl⟩
  | succ => exact ⟨.succ, fun _ ↦ rfl⟩
  | left => exact ⟨.left, fun _ ↦ rfl⟩
  | right => exact ⟨.right, fun _ ↦ rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    exact ⟨.pair cf cg, fun n ↦ by simp [hcf, hcg]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    exact ⟨.comp cf cg, fun n ↦ by simp [hcf, hcg]⟩
  | prec _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    refine ⟨.prec cf cg, fun n ↦ ?_⟩
    simp only [PrimCode.eval, Nat.unpaired]
    induction n.unpair.2 with
    | zero => exact hcf _
    | succ k ih =>
      change cg.eval (Nat.pair n.unpair.1 (Nat.pair k _)) = _
      rw [ih, hcg]

/-- Realize any primitive-recursive Boolean predicate `p : α → Bool` as a `PrimCode` returning
`1` on `true` and `0` on `false` at `encode a`. -/
theorem PrimCode.exists_code_bool {α : Type*} [Primcodable α] {p : α → Bool} (hp : Primrec p) :
    ∃ c : PrimCode, ∀ a : α, (c.eval (encode a) ≠ 0) ↔ p a = true := by
  let g : ℕ → ℕ := fun n ↦
    match decode (α := α) n with
    | some a => bif p a then 1 else 0
    | none => 0
  have hg : Primrec g := by
    have hopt : Primrec (fun n : ℕ ↦ (decode (α := α) n).map (fun a ↦ bif p a then 1 else 0)) :=
      Primrec.option_map Primrec.decode
        ((Primrec.cond (hp.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).to₂)
    exact (Primrec.option_getD.comp hopt (Primrec.const 0)).of_eq fun n ↦ by
      cases h : decode (α := α) n <;> simp [g, h]
  obtain ⟨c, hc⟩ := PrimCode.exists_code (Primrec.nat_iff.1 hg)
  refine ⟨c, fun a ↦ ?_⟩
  rw [hc (encode a)]
  simp only [g, encodek]
  cases p a <;> simp

/-- Realize a parameterized primitive-recursive Boolean predicate `p : α → β → Bool` as a
primitive-recursive family of `PrimCode`s. -/
theorem PrimCode.exists_primrec_family {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → β → Bool} (hp : Primrec₂ p) :
    ∃ F : α → PrimCode, Primrec F ∧
      ∀ a b, ((F a).eval (encode b) ≠ 0) ↔ p a b = true := by
  obtain ⟨c, hc⟩ := PrimCode.exists_code_bool hp
  refine ⟨fun a ↦ c.curry (encode a),
    primrec_primCode_curry.comp (Primrec.const c) Primrec.encode, fun a b ↦ ?_⟩
  rw [PrimCode.eval_curry]
  simpa [encode_prod_val] using hc (a, b)

/-! ### Specifications and synthesis problems (`def:synth-def`, `Eq:synth-output-replaced`) -/

/-- A primitive-recursive specification $\phi(\sigma, f, \pi)$ represented as a `PrimCode`
applied to `Nat.pair (encode σ) (Nat.pair (encode f) (encode π))` (`4fo.tex`). -/
@[ext]
structure PrimSpec where
  /-- Primitive-recursive code deciding $\phi(\sigma, f, \pi)$. -/
  code : PrimCode
  deriving DecidableEq, Repr

/-- Canonical `Denumerable` instance on `PrimSpec`. -/
instance instDenumerablePrimSpec : Denumerable PrimSpec :=
  Denumerable.ofEquiv PrimCode
    { toFun := PrimSpec.code
      invFun := PrimSpec.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `PrimSpec.code` is primitive recursive. -/
theorem primrec_primSpec_code : Primrec PrimSpec.code :=
  Primrec.encode_iff.1 Primrec.encode

/-- `PrimSpec.mk` is primitive recursive. -/
theorem primrec_primSpec_mk : Primrec PrimSpec.mk :=
  Primrec.encode_iff.1 Primrec.encode

/-- Semantic truth of specification `φ` on `(σ, f, π)` (`def:synth-def`). -/
@[expose]
def PrimSpec.holds (φ : PrimSpec) (σ : State) (f : Stmt) (π : State) : Prop :=
  φ.code.eval (Nat.pair (encode σ) (Nat.pair (encode f) (encode π))) ≠ 0

/-- Characterization of `PrimSpec.holds`. -/
theorem PrimSpec.holds_iff (φ : PrimSpec) (σ : State) (f : Stmt) (π : State) :
    φ.holds σ f π ↔ φ.code.eval (Nat.pair (encode σ) (Nat.pair (encode f) (encode π))) ≠ 0 :=
  Iff.rfl

/-- Boolean evaluation of `φ.holds σ f π`. -/
@[expose]
def PrimSpec.evalBool (φ : PrimSpec) (σ : State) (f : Stmt) (π : State) : Bool :=
  decide (φ.code.eval (Nat.pair (encode σ) (Nat.pair (encode f) (encode π))) ≠ 0)

/-- `φ.evalBool σ f π = true` iff `φ.holds σ f π`. -/
theorem PrimSpec.evalBool_eq_true_iff (φ : PrimSpec) (σ : State) (f : Stmt) (π : State) :
    φ.evalBool σ f π = true ↔ φ.holds σ f π := by
  simp [PrimSpec.evalBool, PrimSpec.holds]

/-- Surjective primitive-recursive decoding `ℕ → State` with `decodeState (encode σ) = σ`. -/
@[expose]
def decodeState (n : ℕ) : State :=
  (decode (α := State) n).getD State.empty

/-- `decodeState` is left-inverse to `encode`. -/
theorem decodeState_encode (σ : State) : decodeState (encode σ) = σ := by
  simp [decodeState]

/-- `decodeState` is primitive recursive. -/
theorem primrec_decodeState : Primrec decodeState :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const State.empty)

/-- Surjective primitive-recursive decoding `ℕ → List α` with `decodeList (encode xs) = xs`. -/
@[expose]
def decodeList {α : Type*} [Primcodable α] (n : ℕ) : List α :=
  (decode (α := List α) n).getD []

/-- `decodeList` is left-inverse to `encode`. -/
theorem decodeList_encode {α : Type*} [Primcodable α] (xs : List α) :
    decodeList (encode xs) = xs := by
  simp [decodeList]

/-- `decodeList` is primitive recursive. -/
theorem primrec_decodeList {α : Type*} [Primcodable α] : Primrec (decodeList (α := α)) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- `PrimSpec.evalBool` is computable in `(φ, σ, f, π)`. -/
theorem computable_primSpec_evalBool :
    Computable (fun p : (PrimSpec × State) × (Stmt × State) ↦
      p.1.1.evalBool p.1.2 p.2.1 p.2.2) := by
  have harg : Primrec (fun p : (PrimSpec × State) × (Stmt × State) ↦
      Nat.pair (encode p.1.2) (Nat.pair (encode p.2.1) (encode p.2.2))) :=
    Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  have hcode : Computable (fun p : (PrimSpec × State) × (Stmt × State) ↦ p.1.1.code) :=
    (primrec_primSpec_code.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have heval := computable₂_primCode_eval.comp hcode harg.to_comp
  have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
  exact (hne0.to_comp.comp heval).of_eq fun p ↦ by simp [PrimSpec.evalBool]

/-- **Definition `def:synth-def` (`4fo.tex:69-88`)**: A synthesis problem `(G, D, φ)` is
**realizable** if there exists a program `f ∈ L(G)` such that for every input state `σ ∈ D`,
`f` terminates on `σ` with an output state `π` satisfying `φ(σ, f, π)`. -/
@[expose]
def Realizable (G : RTG) (D : Set State) (φ : PrimSpec) : Prop :=
  ∃ f : Stmt, G.mem f ∧ ∀ σ ∈ D, ∃ π : State, EvalStmt f σ π ∧ φ.holds σ f π

/-- Characterization of `Realizable`. -/
theorem realizable_iff (G : RTG) (D : Set State) (φ : PrimSpec) :
    Realizable G D φ ↔
      ∃ f : Stmt, G.mem f ∧ ∀ σ ∈ D, ∃ π : State, EvalStmt f σ π ∧ φ.holds σ f π := by rfl

/-- The general program synthesis decision problem `SYNTH` over arbitrary `IMP` regular tree
grammars (`4fo.tex`, `5completeness.tex`). -/
@[expose]
def SYNTH : Problem (RTG × PrimSpec) :=
  fun p ↦ Realizable p.1 Set.univ p.2

/-- Characterization of `SYNTH`. -/
theorem synth_iff (G : RTG) (φ : PrimSpec) : SYNTH (G, φ) ↔ Realizable G Set.univ φ := by rfl

/-- Program synthesis `synthImp` with grammar fixed to `gImp` (`5completeness.tex:14-30`). -/
@[expose]
def synthImp : Problem PrimSpec :=
  fun φ ↦ Realizable gImp Set.univ φ

/-- **First-order representation (`Eq:synth-output-replaced`, `4-3loops.tex`,
`5completeness.tex:20-24`)**: realizability is equivalent to a $\Sigma_3^0$ formula quantifying
over syntax `f`, input `σ`, and Gödel-$\beta$-encoded 2-nested value-tree witnesses `(π, av, bv)`
verified via `checkSemBeta` (see also `realizable_iff_completeBinary_beta`). -/
theorem realizable_iff_firstOrder_beta (G : RTG) (D : Set State) (φ : PrimSpec) :
    Realizable G D φ ↔
      ∃ f : Stmt, G.mem f ∧ ∀ σ ∈ D, ∃ π : State, ∃ av bv : ℕ,
        checkSemBeta f σ π av bv = true ∧ φ.holds σ f π := by
  simp only [Realizable, evalStmt_iff_exists_checkSemBeta]
  constructor
  · rintro ⟨f, hG, hf⟩
    refine ⟨f, hG, fun σ hσ ↦ ?_⟩
    obtain ⟨π, ⟨av, bv, hchk⟩, hφ⟩ := hf σ hσ
    exact ⟨π, av, bv, hchk, hφ⟩
  · rintro ⟨f, hG, hf⟩
    refine ⟨f, hG, fun σ hσ ↦ ?_⟩
    obtain ⟨π, av, bv, hchk, hφ⟩ := hf σ hσ
    exact ⟨π, ⟨av, bv, hchk⟩, hφ⟩

/-- **Complete-binary-form first-order representation (`Eq:synth-output-replaced`,
`4-2semantics.tex:186-237`, `4-3loops.tex:138-162`)**: realizability over `G` is equivalent
to the existence of a Gödel-$\beta$-encoded complete binary syntax tree `(h, ap, bp)` in
`G_bin` (decoded via `decodeBinTermBeta`) and, for every `σ ∈ D`, a Gödel-$\beta$-encoded
2-nested sequence value tree `(π, av, bv)` verified by `checkBinSemBeta`. -/
theorem realizable_iff_completeBinary_beta (G : RTG) (D : Set State) (φ : PrimSpec) :
    Realizable G D φ ↔
      ∃ h ap bp : ℕ,
        (∃ t : BinTerm, decodeBinTermBeta h ap bp = some t ∧
          t.InCompleteBinaryForm G ∧ t.IsCompleteBinary h) ∧
        ∀ σ ∈ D, ∃ π : State, ∃ av bv : ℕ,
          checkBinSemBeta h ap bp σ π av bv = true ∧
          ∀ f : Stmt, (decodeBinTermBeta h ap bp).bind stripStmt = some f → φ.holds σ f π := by
  constructor
  · intro hreal
    obtain ⟨f, hfG, hf⟩ := (realizable_iff_firstOrder_beta G D φ).1 hreal
    obtain ⟨hcb, hstrip⟩ := embedStmt_spec (h := f.height) (s := f) le_rfl
    obtain ⟨ap, bp, hdec⟩ := exists_decodeBinTermBeta_of_isCompleteBinary hcb
    refine ⟨f.height + 1, ap, bp,
      ⟨embedStmt f.height f, hdec, inCompleteBinaryForm_iff.2 ⟨f, hstrip, hfG⟩, hcb⟩,
      fun σ hσ ↦ ?_⟩
    obtain ⟨π, av, bv, hchk, hφ⟩ := hf σ hσ
    have hbind : (decodeBinTermBeta (f.height + 1) ap bp).bind stripStmt = some f := by
      simp [hdec, hstrip]
    refine ⟨π, av, bv, checkBinSemBeta_eq_true_iff.2 ⟨f, hbind, hchk⟩, fun f' hf' ↦ ?_⟩
    rw [hbind] at hf'
    cases hf'
    exact hφ
  · rintro ⟨h, ap, bp, ⟨t, hdec, htG, _⟩, hf⟩
    obtain ⟨f, hstrip, hfG⟩ := inCompleteBinaryForm_iff.1 htG
    refine (realizable_iff_firstOrder_beta G D φ).2 ⟨f, hfG, fun σ hσ ↦ ?_⟩
    obtain ⟨π, av, bv, hchk, hφ⟩ := hf σ hσ
    have hbind : (decodeBinTermBeta h ap bp).bind stripStmt = some f := by
      simp [hdec, hstrip]
    obtain ⟨f', hf', hchk'⟩ := checkBinSemBeta_eq_true_iff.1 hchk
    rw [hbind] at hf'
    cases hf'
    exact ⟨π, av, bv, hchk', hφ f hbind⟩

/-- **Lemma `lem:halting-pa` (`5completeness.tex:150-162`)**: Halting and non-halting of an
`IMP` term `f` on input `x` expressed via first-order Gödel-$\beta$ semantic verification. -/
theorem halting_pa_iff (f : Stmt) (x : ℕ) :
    (ImpHalts f x ↔ ∃ π : State, ∃ av bv : ℕ,
      checkSemBeta f (State.initNat x) π av bv = true) ∧
    (¬ImpHalts f x ↔ ∀ π : State, ∀ av bv : ℕ,
      checkSemBeta f (State.initNat x) π av bv = false) := by
  have h1 : ImpHalts f x ↔ ∃ π : State, ∃ av bv : ℕ,
      checkSemBeta f (State.initNat x) π av bv = true := by
    simp only [impHalts_iff, evalStmt_iff_exists_checkSemBeta]
  refine ⟨h1, ?_⟩
  rw [h1]
  push Not
  simp

/-- **Equations `Eq:cof-pa-def` and `Eq:cof-sem-def` (`5completeness.tex:176-204`)**:
First-order prenex representation of `cofImp` via `checkSemBeta`. -/
theorem cof_imp_iff_firstOrder_beta (g : Stmt) :
    cofImp g ↔ ∃ x : ℕ, ∀ y : ℕ, ∃ π : State, ∃ av bv : ℕ,
      y ≤ x ∨ checkSemBeta g (State.initNat y) π av bv = true := by
  rw [cof_imp_iff_bddAbove]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun y ↦ ?_⟩
    by_cases hy : y ≤ x
    · exact ⟨State.empty, 0, 0, Or.inl hy⟩
    · have hhalt : ImpHalts g y := by
        by_contra hnh
        have := hx y hnh; omega
      obtain ⟨π, av, bv, hchk⟩ := (halting_pa_iff g y).1.1 hhalt
      exact ⟨π, av, bv, Or.inr hchk⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun y hnh ↦ ?_⟩
    obtain ⟨π, av, bv, hdisj⟩ := hx y
    rcases hdisj with hle | hchk
    · exact hle
    · exact absurd ((halting_pa_iff g y).1.2 ⟨π, av, bv, hchk⟩) hnh

/-! ### Theorem `thm:sic-3`: Program synthesis lies in $\Sigma_3^0$ -/

/-- **Theorem `thm:sic-3` (`5completeness.tex:89-94`)**: Program synthesis over arbitrary
`IMP` regular tree grammars (`SYNTH`) lies in $\Sigma_3^0$. -/
theorem inSigma_three_synth : InSigma 3 SYNTH := by
  let check : ((((RTG × PrimSpec) × ℕ) × ℕ) × ℕ) → Bool := fun p ↦
    let G := p.1.1.1.1
    let φ := p.1.1.1.2
    let f : Stmt := ofNat Stmt p.1.1.2
    let σ : State := decodeState p.1.2
    let π : State := decodeState p.2.unpair.1
    let av := p.2.unpair.2.unpair.1
    let bv := p.2.unpair.2.unpair.2
    G.memBool f && checkSemBeta f σ π av bv && φ.evalBool σ f π
  have hcheck : Computable check := by
    have hG : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hφ : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hf : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ ofNat Stmt p.1.1.2) :=
      (Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hσ : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ decodeState p.1.2) :=
      primrec_decodeState.comp (Primrec.snd.comp Primrec.fst)
    have hπ : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ decodeState p.2.unpair.1) :=
      primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hav : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ p.2.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hbv : Primrec (fun p : (((RTG × PrimSpec) × ℕ) × ℕ) × ℕ ↦ p.2.unpair.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hmem := primrec_rtg_memBool.comp hG hf
    have hsem := primrec_checkSemBeta.comp (((hf.pair hσ).pair hπ).pair (hav.pair hbv))
    have hms := (Primrec.and.comp hmem hsem).to_comp
    have hspec := computable_primSpec_evalBool.comp (((hφ.pair hσ).pair (hf.pair hπ)).to_comp)
    exact Primrec.and.to_comp.comp hms hspec
  have hsig1 : InSigma 1 (fun q : ((RTG × PrimSpec) × ℕ) × ℕ ↦ ∃ w : ℕ, check (q, w) = true) :=
    isSigma_one_iff.2 ⟨check, computableIn_empty_iff.2 hcheck, fun _ ↦ Iff.rfl⟩
  have hpi2 : InPi 2 (fun q : (RTG × PrimSpec) × ℕ ↦
      ∀ σCode : ℕ, ∃ w : ℕ, check ((q, σCode), w) = true) :=
    isPi_succ_iff.2 ⟨_, hsig1, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hpi2, fun ⟨G, φ⟩ ↦ ?_⟩
  rw [SYNTH, realizable_iff_firstOrder_beta]
  constructor
  · rintro ⟨f, hG, hf⟩
    refine ⟨encode f, fun σCode ↦ ?_⟩
    obtain ⟨π, av, bv, hchk, hφ⟩ := hf (decodeState σCode) trivial
    refine ⟨Nat.pair (encode π) (Nat.pair av bv), ?_⟩
    have hmem : G.memBool f = true := hG
    simp [check, hmem, hchk, decodeState_encode, PrimSpec.evalBool_eq_true_iff, hφ]
  · rintro ⟨fCode, hf⟩
    have h0 := hf 0
    obtain ⟨w0, hw0⟩ := h0
    simp only [check, Bool.and_eq_true] at hw0
    refine ⟨ofNat Stmt fCode, hw0.1.1, fun σ _ ↦ ?_⟩
    obtain ⟨w, hw⟩ := hf (encode σ)
    simp only [check, decodeState_encode, Bool.and_eq_true, PrimSpec.evalBool_eq_true_iff] at hw
    exact ⟨decodeState w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2, hw.1.2, hw.2⟩

/-- **Theorem `thm:sic-3` (fixed-grammar form)**: `synthImp` lies in $\Sigma_3^0$. -/
theorem inSigma_three_synth_imp : InSigma 3 synthImp :=
  inSigma_three_synth.preimage
    ((Computable.const gImp).pair Computable.id |> computableIn_empty_iff.2)

/-! ### Theorem `thm:sic-3-hard`: $\Sigma_3^0$-hardness via `cofImp` and quines -/

/-- Helper statement clamping negative `x₀` to `0`, leaving nonnegative `x₀` unchanged. -/
private def clamp0 : Stmt :=
  .ifThen (.lt (.var 0) .zero) (.assign 0 .zero)

/-- `clamp0` terminates on every state `σ` with output `x₀ = (σ.get 0).toNat`. -/
private theorem evalStmt_clamp0 (σ : State) :
    ∃ τ : State, EvalStmt clamp0 σ τ ∧ τ.get 0 = ((σ.get 0).toNat : ℤ) := by
  by_cases h : σ.get 0 < 0
  · have hb : evalBExp σ (.lt (.var 0) .zero) = true := by simp [h]
    refine ⟨σ.set 0 0, EvalStmt.ifTrue hb (EvalStmt.assign 0 .zero σ), ?_⟩
    have hto : (σ.get 0).toNat = 0 := Int.toNat_of_nonpos (le_of_lt h)
    simp [hto]
  · have hb : evalBExp σ (.lt (.var 0) .zero) = false := by simp [h]
    refine ⟨σ, EvalStmt.ifFalse hb, ?_⟩
    exact (Int.toNat_of_nonneg (not_lt.1 h)).symm

/-- Primitive-recursive specification predicate for reducing `cofImp` to `synthImp`
(`Eq:cof-synth-def`, `5completeness.tex:212-220`): on `(σ, f, π)` with `y = (σ.get 0).toNat` and
`π.get 0 = Nat.pair q t`, requires `π.get 0 ≥ 0`, `q = encode f`, and either `y ≤ q` or
`g` halts on `y` within `t` steps. -/
private def cofSpecPred (g : Stmt) (p : State × (Stmt × State)) : Bool :=
  let σ := p.1
  let f := p.2.1
  let π := p.2.2
  let y := (σ.get 0).toNat
  let z := π.get 0
  let out := z.toNat
  let q := out.unpair.1
  let t := out.unpair.2
  decide (0 ≤ z ∧ q = encode f) &&
    (decide (y ≤ q) || (execStmt t g (State.initNat y)).isSome)

/-- `Int.toNat` is primitive recursive. -/
theorem primrec_int_toNat : Primrec Int.toNat := by
  refine (Primrec.cond (Primrec.nat_bodd.comp (Primrec.encode (α := ℤ)))
    (Primrec.const 0)
    (Primrec.nat_div2.comp (Primrec.encode (α := ℤ)))).of_eq fun z ↦ ?_
  cases z with
  | ofNat n =>
    change cond (2 * n).bodd 0 (2 * n).div2 = n
    simp [Nat.div2_val]
  | negSucc n =>
    change cond (2 * n + 1).bodd 0 (2 * n + 1).div2 = 0
    simp

/-- `Int.le` is primitive recursive as a Boolean predicate. -/
theorem primrec_int_le : Primrec₂ (fun a b : ℤ ↦ decide (a ≤ b)) := by
  refine (Primrec.not.comp
    (primrec_int_lt.comp (Primrec.snd.pair Primrec.fst))).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a ≤ b
  · simp [h, not_lt.2 h]
  · simp [h, lt_of_not_ge h]

private theorem primrec_cofSpecPred : Primrec₂ cofSpecPred := by
  have hg : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.1) := Primrec.fst
  have hσ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hπ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hy := primrec_int_toNat.comp (primrec_state_get.comp hσ (Primrec.const 0))
  have hz := primrec_state_get.comp hπ (Primrec.const 0)
  have hout := primrec_int_toNat.comp hz
  have hq := Primrec.fst.comp (Primrec.unpair.comp hout)
  have ht := Primrec.snd.comp (Primrec.unpair.comp hout)
  have h1 := Primrec.and.comp (primrec_int_le.comp (Primrec.const (0 : ℤ)) hz)
    (Primrec.eq.comp hq (Primrec.encode.comp hf)).decide
  have h2 := (Primrec.nat_le.comp hy hq).decide
  have h3 := Primrec.option_isSome.comp
    (primrec_execStmt.comp (ht.pair (hg.pair (primrec_state_initNat.comp hy))))
  refine (Primrec.and.comp h1 (Primrec.or.comp h2 h3)).of_eq fun ⟨g, σ, f, π⟩ ↦ ?_
  by_cases h0 : 0 ≤ π.get 0 <;> by_cases heq : (π.get 0).toNat.unpair.1 = encode f <;>
    simp [cofSpecPred, h0, heq]

/-- **Reduction `cofImp ≤ₘ synthImp` (`thm:sic-3-hard`, `5completeness.tex:105-288`)**. -/
theorem manyOneReducible_cof_synth_imp : ManyOneReducible cofImp synthImp := by
  obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family primrec_cofSpecPred
  refine ⟨fun g ↦ ⟨F g⟩, (primrec_primSpec_mk.comp hF_prim).to_comp, fun g ↦ ?_⟩
  have hholds : ∀ σ f π, (⟨F g⟩ : PrimSpec).holds σ f π ↔ cofSpecPred g (σ, f, π) = true := by
    intro σ f π
    simpa [PrimSpec.holds, encode_prod_val] using hF_spec g (σ, f, π)
  constructor
  · intro hg
    rw [cof_imp_iff_bddAbove] at hg
    obtain ⟨m, hm⟩ := hg
    -- Build partial computable `findFuel (q, y)` returning `Nat.pair q 0` if `y ≤ q`, else
    -- `Nat.pair q t` where `t` is the least fuel making `g` halt on `State.initNat y`.
    let haltsCheck : ℕ → ℕ → Bool := fun p t ↦
      let q := p.unpair.1
      let y := p.unpair.2
      decide (y ≤ q) || (execStmt t g (State.initNat y)).isSome
    have hhaltsCheck : Primrec₂ haltsCheck := by
      have hq : Primrec (fun u : ℕ × ℕ ↦ u.1.unpair.1) :=
        Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
      have hy : Primrec (fun u : ℕ × ℕ ↦ u.1.unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
      have hle := (Primrec.nat_le.comp hy hq).decide
      have hex := Primrec.option_isSome.comp
        (primrec_execStmt.comp
          (Primrec.snd.pair ((Primrec.const g).pair (primrec_state_initNat.comp hy))))
      exact Primrec.or.comp hle hex
    have hrfind : Partrec (fun p : ℕ ↦
        Nat.rfind fun t ↦ Part.some (haltsCheck p t)) :=
      Partrec.rfind (hhaltsCheck.to_comp.of_eq fun _ ↦ rfl)
    have hpairOut : Partrec (fun p : ℕ ↦
        (Nat.rfind fun t ↦ Part.some (haltsCheck p t)).map (fun t ↦ Nat.pair p.unpair.1 t)) :=
      Partrec.map hrfind
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          Primrec.snd).to_comp
    obtain ⟨cFuel, hcFuel⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hpairOut)
    let wrap : Nat.Partrec.Code → Stmt := fun c ↦ padStmt m (.seq clamp0 (compile c))
    have hwrap : Primrec wrap :=
      primrec_padStmt.comp (Primrec.const m)
        (primrec_stmt_seq.comp (Primrec.const clamp0) primrec_compile)
    let R : Nat.Partrec.Code → Nat.Partrec.Code := fun c ↦ cFuel.curry (encode (wrap c))
    have hR : Computable R :=
      Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cFuel)
        (Primrec.encode.comp hwrap).to_comp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point hR
    let f : Stmt := wrap c
    have hm_le : m ≤ encode f := le_encode_padStmt m _
    refine ⟨f, mem_gImp f, fun σ _ ↦ ?_⟩
    set y : ℕ := (σ.get 0).toNat
    have hex_t : ∃ t, haltsCheck (Nat.pair (encode f) y) t = true := by
      by_cases hy : y ≤ encode f
      · exact ⟨0, by simp [haltsCheck, hy]⟩
      · have hhalt : ImpHalts g y := by
          by_contra hnh
          have := hm y hnh; omega
        obtain ⟨πg, hπg⟩ := hhalt
        obtain ⟨t, ht⟩ := evalStmt_iff_exists_execStmt.1 hπg
        exact ⟨t, by simp [haltsCheck, ht]⟩
    have hdom_rf : (Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t)).Dom :=
      Nat.rfind_dom.2 ⟨hex_t.choose, by simp [hex_t.choose_spec], fun _ ↦ trivial⟩
    set t := (Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t)).get hdom_rf
    have ht_mem : t ∈ Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t) :=
      Part.get_mem hdom_rf
    have ht_ok : haltsCheck (Nat.pair (encode f) y) t = true := by
      have h1 := (Nat.mem_rfind.1 ht_mem).1
      simpa using h1
    have hout_mem : Nat.pair (encode f) t ∈ c.eval y := by
      rw [← hc]
      simp only [R, Nat.Partrec.Code.eval_curry, hcFuel, Part.mem_map_iff]
      exact ⟨t, ht_mem, by simp [f]⟩
    obtain ⟨τ, hτ_clamp, hτ0⟩ := evalStmt_clamp0 σ
    obtain ⟨π, hπ_eval, hπ0⟩ := (compile_correct c τ y hτ0).1 (Nat.pair (encode f) t) hout_mem
    refine ⟨π, (evalStmt_padStmt_iff m _ σ π).2 (EvalStmt.seq hτ_clamp hπ_eval), ?_⟩
    rw [hholds]
    simp only [cofSpecPred, hπ0, Int.natCast_nonneg, Int.toNat_natCast, Nat.unpair_pair,
      and_self, decide_true, Bool.true_and]
    simpa [haltsCheck, y] using ht_ok
  · intro hreal
    obtain ⟨f, -, hf⟩ := hreal
    rw [cof_imp_iff_bddAbove]
    refine ⟨encode f, fun y hnh ↦ ?_⟩
    obtain ⟨π, -, hφ⟩ := hf (State.initNat y) trivial
    rw [hholds] at hφ
    simp only [cofSpecPred, State.get_initNat, Int.toNat_natCast, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hφ
    rcases hφ with ⟨⟨-, hq⟩, hle | hex⟩
    · omega
    · exact absurd (by
        obtain ⟨πg, hπg⟩ := Option.isSome_iff_exists.1 hex
        exact ⟨πg, evalStmt_iff_exists_execStmt.2 ⟨_, hπg⟩⟩) hnh

/-- **Theorem `thm:sic-3-hard` (fixed-grammar form, `5completeness.tex:105-110`)**:
`synthImp` is $\Sigma_3^0$-hard. -/
theorem sigmaHard_three_synth_imp : SigmaHard 3 synthImp :=
  fun _ hQ ↦ (sigmaComplete_three_cof_imp.2 _ hQ).trans manyOneReducible_cof_synth_imp

/-- **Theorem `thm:sic-3-hard` (general-grammar form)**: `SYNTH` is $\Sigma_3^0$-hard. -/
theorem sigmaHard_three_synth : SigmaHard 3 SYNTH := by
  intro Q hQ
  have hred : ManyOneReducible synthImp SYNTH :=
    ⟨fun φ ↦ (gImp, φ), (Computable.const gImp).pair Computable.id, fun _ ↦ Iff.rfl⟩
  exact (sigmaHard_three_synth_imp Q hQ).trans hred

/-- **Theorem `thm:sic-3-complete` (`5completeness.tex:294-299`)**: Program synthesis over
the full grammar `gImp` (`synthImp`) is $\Sigma_3^0$-complete. -/
theorem sigmaComplete_three_synth_imp : SigmaComplete 3 synthImp :=
  ⟨inSigma_three_synth_imp, sigmaHard_three_synth_imp⟩

/-- **Theorem `thm:sic-3-complete` (general-grammar form)**: Program synthesis over arbitrary
`IMP` regular tree grammars (`SYNTH`) is $\Sigma_3^0$-complete. -/
theorem sigmaComplete_three_synth : SigmaComplete 3 SYNTH :=
  ⟨inSigma_three_synth, sigmaHard_three_synth⟩

/-- Corollary: `synthImp` is not in $\Pi_3^0$ (and hence not in $\Delta_3^0$ or $\Sigma_2^0$). -/
theorem not_inPi_three_synth_imp : ¬InPi 3 synthImp :=
  not_isPi_of_manyOneHard_sigma sigmaHard_three_synth_imp

/-- Corollary: `SYNTH` is not in $\Pi_3^0$. -/
theorem not_inPi_three_synth : ¬InPi 3 SYNTH :=
  not_isPi_of_manyOneHard_sigma sigmaHard_three_synth

/-- Corollary: `synthImp` is not in $\Sigma_2^0$. -/
theorem not_inSigma_two_synth_imp : ¬InSigma 2 synthImp :=
  fun h ↦ not_inPi_three_synth_imp h.pi_succ

/-- Corollary: `SYNTH` is not in $\Sigma_2^0$. -/
theorem not_inSigma_two_synth : ¬InSigma 2 SYNTH :=
  fun h ↦ not_inPi_three_synth h.pi_succ

end Papers.arxiv_2405_16997
