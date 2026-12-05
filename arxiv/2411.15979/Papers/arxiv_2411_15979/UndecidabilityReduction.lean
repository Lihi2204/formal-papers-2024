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

public import PaperLib.Computability.Halting.EffectiveInseparability
public import Papers.arxiv_2411_15979.BinaryEncoding
public import Papers.arxiv_2411_15979.MachineCompleteness
public import Papers.arxiv_2411_15979.MinskySimulation

import all Papers.arxiv_2411_15979.BinaryEncoding
import all Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# Computable Binary Reduction, Undecidability, and `\Sigma^0_1`-Completeness

This module formalizes the computable binary completeness reduction `\eta`, the general
undecidability theorem, and the `\Sigma^0_1`-completeness / creativity theorem of
`arXiv:2411.15979v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.encodeDoubleSymNatExpr`,
  `Papers.arxiv_2411_15979.machineLeftExprNat`,
  `Papers.arxiv_2411_15979.machineRightExprNat`,
  `Papers.arxiv_2411_15979.binaryCompletenessPair`,
  `Papers.arxiv_2411_15979.primrec₂_binaryCompletenessPair`: computable binary completeness
  terms `(e_L, e_R)` for any finite two-counter machine and input, with soundness and completeness
  correspondences.
* `Papers.arxiv_2411_15979.etaReduction`,
  `Papers.arxiv_2411_15979.computable_etaReduction`,
  `Papers.arxiv_2411_15979.not_computablePred_eq_of_factor_langHom`,
  `Papers.arxiv_2411_15979.not_computable_factor_langHom_of_primcodable`,
  `Papers.arxiv_2411_15979.exists_factor_langHom_nat`,
  `Papers.arxiv_2411_15979.not_computablePred_freePreKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.not_computablePred_freeKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.not_computablePred_regLang_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.isManyOneComplete_eq_of_factor_langHom`,
  `Papers.arxiv_2411_15979.isCreative_eq_of_factor_langHom`: undecidability, impossibility of
  computable canonical factorization through `[Primcodable X]` (with non-vacuity witness on `ℕ`),
  and `\Sigma^0_1`-completeness (and creativity) of equality on every computably coded
  intermediate algebra between `\mathcal{T}\ddot{\Sigma}` and `\mathcal{L}\ddot{\Sigma}`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`\label{thm:undecidability}`, Footnote 1,
  `main.tex:830–836, 878–947`): `binaryCompletenessPair`, `etaReduction`,
  `not_computablePred_eq_of_factor_langHom`, `not_computable_factor_langHom_of_primcodable`,
  `exists_factor_langHom_nat`, `not_computablePred_freePreKA_binaryDouble_eq`,
  `not_computablePred_freeKA_binaryDouble_eq`, and `not_computablePred_regLang_binaryDouble_eq`.
* `arXiv:2411.15979v1`, Section 3 (Theorem Complexity, `main.tex:954–984`):
  `isManyOneComplete_eq_of_factor_langHom` and `isCreative_eq_of_factor_langHom`.
-/

public section

namespace Papers.arxiv_2411_15979

open Encodable
open scoped Computability Papers.arxiv_2411_15979

/-! ### Section 1: Computable Binary Completeness Pair `binaryCompletenessPair` -/

section BinaryCompletenessPair

private theorem regExpr_map_eq_regSubst {α β : Type*} (f : α → β) (r : RegularExpression α) :
    r.map f = regSubst (fun a ↦ .char (f a)) r := by
  induction r with
  | zero =>
      change (0 : RegularExpression α).map f = regSubst _ 0
      rw [regExpr_map_zero, regSubst_zero]
  | epsilon =>
      change (1 : RegularExpression α).map f = regSubst _ 1
      rw [regExpr_map_one, regSubst_one]
  | char a => rw [regExpr_map_char, regSubst_char]
  | plus p q ihp ihq => rw [RegularExpression.plus_def, regExpr_map_add, regSubst_add, ihp, ihq]
  | comp p q ihp ihq => rw [RegularExpression.comp_def, regExpr_map_mul, regSubst_mul, ihp, ihq]
  | star p ihp => rw [regExpr_map_star, regSubst_star, ihp]

private theorem primrec_regExpr_map {γ α β : Type*} [Primcodable γ] [Primcodable α]
    [Primcodable β] {f : γ → α → β} (hf : Primrec₂ f) :
    Primrec₂ fun (c : γ) (r : RegularExpression α) ↦ r.map (f c) :=
  (primrec_regSubst (primrec_regExpr_char.comp (hf.comp Primrec.fst Primrec.snd)).to₂).of_eq
    fun c r ↦ (regExpr_map_eq_regSubst (f c) r).symm

/-- Binary prefix-free encoding of a doubled `MachineSym ℕ` symbol into
`RegularExpression binaryCommSet.double.carrier`. -/
def encodeDoubleSymNatExpr :
    (machineCommSet ℕ).double.carrier → RegularExpression binaryCommSet.double.carrier
  | .inl s => (encodeNatRegExpr (symCodeNat s)).map Sum.inl
  | .inr s => (encodeNatRegExpr (symCodeNat s)).map Sum.inr

@[simp] theorem encodeDoubleSymNatExpr_inl (s : MachineSym ℕ) :
    encodeDoubleSymNatExpr (.inl s) = (encodeNatRegExpr (symCodeNat s)).map Sum.inl := by rfl

@[simp] theorem encodeDoubleSymNatExpr_inr (s : MachineSym ℕ) :
    encodeDoubleSymNatExpr (.inr s) = (encodeNatRegExpr (symCodeNat s)).map Sum.inr := by rfl

private theorem primrec_symCodeNat : Primrec symCodeNat := by
  have h2 : Primrec fun v : Unit ⊕ Bool ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) v (fun _ ↦ 1) (fun b ↦ if b then 3 else 2) :=
    Primrec.sumCasesOn Primrec.id (Primrec₂.mk <| Primrec.const (1 : ℕ))
      (Primrec₂.mk <| Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const true))
        (Primrec.const 3) (Primrec.const 2))
  have h1 : Primrec fun v : Unit ⊕ Unit ⊕ Bool ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) v (fun _ ↦ 0) fun w ↦
        Sum.casesOn (motive := fun _ ↦ ℕ) w (fun _ ↦ 1) (fun b ↦ if b then 3 else 2) :=
    Primrec.sumCasesOn Primrec.id (Primrec₂.mk <| Primrec.const (0 : ℕ)) (h2.comp Primrec.snd).to₂
  have h0 := Primrec.sumCasesOn (Primrec.of_equiv (β := MachineSym ℕ))
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 4)).to₂ (h1.comp Primrec.snd).to₂
  refine h0.of_eq fun s ↦ ?_
  cases s with
  | state _ | symA | symB => rfl
  | haltSym b => cases b <;> rfl

theorem primrec_encodeDoubleSymNatExpr : Primrec encodeDoubleSymNatExpr := by
  have hinl : Primrec₂ fun (_ : Unit) (b : Bool) ↦ (Sum.inl b : binaryCommSet.double.carrier) :=
    Primrec₂.mk <| Primrec.sumInl.comp Primrec.snd
  have hinr : Primrec₂ fun (_ : Unit) (b : Bool) ↦ (Sum.inr b : binaryCommSet.double.carrier) :=
    Primrec₂.mk <| Primrec.sumInr.comp Primrec.snd
  have hmapInl : Primrec fun r : RegularExpression Bool ↦
      r.map (Sum.inl : Bool → binaryCommSet.double.carrier) :=
    (primrec_regExpr_map hinl).comp (Primrec.const ()) Primrec.id
  have hmapInr : Primrec fun r : RegularExpression Bool ↦
      r.map (Sum.inr : Bool → binaryCommSet.double.carrier) :=
    (primrec_regExpr_map hinr).comp (Primrec.const ()) Primrec.id
  have hL : Primrec₂ fun (_ : (machineCommSet ℕ).double.carrier) (s : MachineSym ℕ) ↦
      (encodeNatRegExpr (symCodeNat s)).map (Sum.inl : Bool → binaryCommSet.double.carrier) :=
    Primrec₂.mk <|
      hmapInl.comp (primrec_encodeNatRegExpr.comp (primrec_symCodeNat.comp Primrec.snd))
  have hR : Primrec₂ fun (_ : (machineCommSet ℕ).double.carrier) (s : MachineSym ℕ) ↦
      (encodeNatRegExpr (symCodeNat s)).map (Sum.inr : Bool → binaryCommSet.double.carrier) :=
    Primrec₂.mk <|
      hmapInr.comp (primrec_encodeNatRegExpr.comp (primrec_symCodeNat.comp Primrec.snd))
  refine (Primrec.sumCasesOn (Primrec.id : Primrec fun x : MachineSym ℕ ⊕ MachineSym ℕ ↦ x)
    hL hR).of_eq fun x ↦ by cases x <;> rfl

theorem regSubst_encodeDoubleSymNatExpr_map {k : ℕ}
    (r : RegularExpression (machineCommSet (Fin (k + 1))).double.carrier) :
    regSubst encodeDoubleSymNatExpr (r.map liftMachineDouble) = encodeDoubleRegExpr r := by
  induction r with
  | zero | epsilon => rfl
  | char x => cases x <;> rfl
  | plus p q ihp ihq =>
      rw [RegularExpression.plus_def, regExpr_map_add, regSubst_add, ihp, ihq]; rfl
  | comp p q ihp ihq =>
      rw [RegularExpression.comp_def, regExpr_map_mul, regSubst_mul, ihp, ihq]; rfl
  | star p ihp =>
      rw [regExpr_map_star, regSubst_star, ihp]; rfl

private def charPowExpr {α : Type*} (a : α) : ℕ → RegularExpression α
  | 0 => 1
  | n + 1 => .char a * charPowExpr a n

private theorem charPowExpr_zero {α : Type*} (a : α) : charPowExpr a 0 = 1 := rfl
private theorem charPowExpr_succ {α : Type*} (a : α) (n : ℕ) :
    charPowExpr a (n + 1) = .char a * charPowExpr a n := rfl

private abbrev mInl {Q : Type*} (s : MachineSym Q) : (machineCommSet Q).double.carrier :=
  (Sum.inl (s : (machineCommSet Q).carrier) : (machineCommSet Q).double.carrier)

private abbrev mInr {Q : Type*} (s : MachineSym Q) : (machineCommSet Q).double.carrier :=
  (Sum.inr (s : (machineCommSet Q).carrier) : (machineCommSet Q).double.carrier)

private def configInrExpr {Q : Type*} (n : ℕ) (q : Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  charPowExpr (mInr .symA) n * RegularExpression.char (mInr (.state q))

/-- Syntactic expression `(Σ_M^diag)^*` matching equal left and right traces. -/
def diagAllTraceExpr {Q : Type*} (qs : List Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  (sumRegExpr ((machineSymList qs).map fun s ↦
    diagExpr (X := machineCommSet Q) (s : (machineCommSet Q).carrier))).star

/-- Syntactic expression `(a_r)^* (b_r)^* (∑ Q_r) + (✓_r)` for valid configurations. -/
def runningOrHaltTrueInrExpr {Q : Type*} (qs : List Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  (RegularExpression.char (mInr .symA)).star * (RegularExpression.char (mInr .symB)).star *
    sumRegExpr (qs.map fun q ↦ RegularExpression.char (mInr (.state q))) +
    RegularExpression.char (mInr (.haltSym true))

/-- Syntactic expression `Σ_M^{≠}` matching pairs of distinct symbols on left/right. -/
def neqExpr {Q : Type*} [DecidableEq Q] (qs : List Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  let syms := machineSymList qs
  sumRegExpr (syms.flatMap fun x ↦ syms.flatMap fun y ↦
    if y = x then [] else [RegularExpression.char (mInl x) * RegularExpression.char (mInr y)])

/-- Syntactic left-hand expression `e_L` over `(machineCommSet ℕ).double` for `(M, n)`. -/
def machineLeftExprNat (M : FinTwoCounterMachine) (n : ℕ) :
    RegularExpression (machineCommSet ℕ).double.carrier :=
  configInrExpr n M.rawTuple.2.1 * (transitionExprOfInstrs M.rawTuple.2.2).star

/-- Syntactic right-hand expression `e_R` over `(machineCommSet ℕ).double` for `(M, n)`. -/
def machineRightExprNat (M : FinTwoCounterMachine) (_ : ℕ) :
    RegularExpression (machineCommSet ℕ).double.carrier :=
  let raw := M.rawTuple
  let qs := List.range (raw.1 + 1)
  diagAllTraceExpr qs * runningOrHaltTrueInrExpr qs +
    diagAllTraceExpr qs * neqExpr qs * residueExprNat raw.1 raw.2.2

/-- Computable binary completeness pair `(e_L, e_R)` over `binaryCommSet.double` for `(M, n)`. -/
def binaryCompletenessPair (M : FinTwoCounterMachine) (n : ℕ) :
    RegularExpression binaryCommSet.double.carrier ×
      RegularExpression binaryCommSet.double.carrier :=
  (regSubst encodeDoubleSymNatExpr (machineLeftExprNat M n),
    regSubst encodeDoubleSymNatExpr (machineRightExprNat M n))

/-- Definitional unfolding lemma for `binaryCompletenessPair`. -/
theorem binaryCompletenessPair_def (M : FinTwoCounterMachine) (n : ℕ) :
    binaryCompletenessPair M n =
      (regSubst encodeDoubleSymNatExpr (machineLeftExprNat M n),
        regSubst encodeDoubleSymNatExpr (machineRightExprNat M n)) := by rfl

private theorem primrec_charPowExpr {α : Type*} [Primcodable α] (a : α) :
    Primrec (charPowExpr a) := by
  have hstep : Primrec₂ fun (_ : ℕ) (acc : RegularExpression α) ↦
      RegularExpression.char a * acc :=
    Primrec₂.mk <| primrec₂_regExpr_comp.comp
      (Primrec.const (RegularExpression.char a)) Primrec.snd
  refine (Primrec.nat_iterate Primrec.id (Primrec.const (1 : RegularExpression α)) hstep).of_eq
    fun n ↦ ?_
  dsimp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', charPowExpr_succ, ih]

theorem primrec_diagAllTraceExprNat : Primrec (diagAllTraceExpr (Q := ℕ)) := by
  have hdiag : Primrec (diagExpr (X := machineCommSet ℕ)) :=
    (primrec₂_regExpr_comp.comp
      (primrec_regExpr_char.comp (Primrec.sumInl : Primrec fun s : (machineCommSet ℕ).carrier ↦
        (Sum.inl s : (machineCommSet ℕ).double.carrier)))
      (primrec_regExpr_char.comp (Primrec.sumInr : Primrec fun s : (machineCommSet ℕ).carrier ↦
        (Sum.inr s : (machineCommSet ℕ).double.carrier)))).of_eq fun s ↦ (diagExpr_def s).symm
  exact primrec_regExpr_star.comp (primrec_sumRegExpr.comp
    (Primrec.list_map primrec_machineSymListNat (Primrec₂.mk <| (hdiag.comp Primrec.snd :
      Primrec fun p : List ℕ × MachineSym ℕ ↦ diagExpr (X := machineCommSet ℕ) p.2))))

theorem primrec_runningOrHaltTrueInrExprNat :
    Primrec (runningOrHaltTrueInrExpr (Q := ℕ)) := by
  let R := RegularExpression (machineCommSet ℕ).double.carrier
  let pfx : R := (RegularExpression.char (Sum.inr .symA)).star *
    (RegularExpression.char (Sum.inr .symB)).star
  have hq : Primrec₂ fun (_ : List ℕ) (q : ℕ) ↦
      (RegularExpression.char (Sum.inr (.state q)) : R) :=
    Primrec₂.mk <| primrec_regExpr_char.comp
      (Primrec.sumInr.comp (primrec_machineSymState.comp Primrec.snd))
  exact primrec₂_regExpr_plus.comp
    (primrec₂_regExpr_comp.comp (Primrec.const pfx)
      (primrec_sumRegExpr.comp (Primrec.list_map Primrec.id hq)))
    (Primrec.const (RegularExpression.char (Sum.inr (.haltSym true)) : R))

theorem primrec_neqExprNat : Primrec (neqExpr (Q := ℕ)) := by
  let R := RegularExpression (machineCommSet ℕ).double.carrier
  have hcons : Primrec fun a : (List ℕ × MachineSym ℕ) × MachineSym ℕ ↦
      ([RegularExpression.char (Sum.inl a.1.2 : (machineCommSet ℕ).double.carrier) *
        RegularExpression.char (Sum.inr a.2 : (machineCommSet ℕ).double.carrier)] : List R) :=
    Primrec.list_cons.comp
      (primrec₂_regExpr_comp.comp
        (primrec_regExpr_char.comp (Primrec.sumInl.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_regExpr_char.comp (Primrec.sumInr.comp Primrec.snd)))
      (Primrec.const ([] : List R))
  have hpair : Primrec₂ fun (p : List ℕ × MachineSym ℕ) (y : MachineSym ℕ) ↦
      if y = p.2 then ([] : List R)
      else [RegularExpression.char (Sum.inl p.2 : (machineCommSet ℕ).double.carrier) *
        RegularExpression.char (Sum.inr y : (machineCommSet ℕ).double.carrier)] :=
    Primrec₂.mk <| Primrec.ite
      (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const ([] : List R)) hcons
  have hinner : Primrec₂ fun (qs : List ℕ) (x : MachineSym ℕ) ↦
      (machineSymList qs).flatMap fun y ↦
        if y = x then ([] : List R)
        else [RegularExpression.char (Sum.inl x : (machineCommSet ℕ).double.carrier) *
          RegularExpression.char (Sum.inr y : (machineCommSet ℕ).double.carrier)] :=
    Primrec₂.mk <| Primrec.list_flatMap (primrec_machineSymListNat.comp Primrec.fst) hpair
  exact primrec_sumRegExpr.comp (Primrec.list_flatMap primrec_machineSymListNat hinner)

/-- `binaryCompletenessPair` is primitive recursive in `(M, n)`. -/
theorem primrec₂_binaryCompletenessPair : Primrec₂ binaryCompletenessPair := by
  refine Primrec₂.mk ?_
  have hraw : Primrec fun p : FinTwoCounterMachine × ℕ ↦ p.1.rawTuple :=
    primrec_finTwoCounterMachine_rawTuple.comp Primrec.fst
  have hk : Primrec fun p : FinTwoCounterMachine × ℕ ↦ p.1.rawTuple.1 := Primrec.fst.comp hraw
  have hinit : Primrec fun p : FinTwoCounterMachine × ℕ ↦ p.1.rawTuple.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hraw)
  have hinstrs : Primrec fun p : FinTwoCounterMachine × ℕ ↦ p.1.rawTuple.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hraw)
  have hL : Primrec fun p : FinTwoCounterMachine × ℕ ↦ machineLeftExprNat p.1 p.2 :=
    primrec₂_regExpr_comp.comp
      (primrec₂_regExpr_comp.comp
        ((primrec_charPowExpr
          (Sum.inr (MachineSym.symA : MachineSym ℕ) :
            (machineCommSet ℕ).double.carrier)).comp Primrec.snd)
        (primrec_regExpr_char.comp (Primrec.sumInr.comp (primrec_machineSymState.comp hinit))))
      (primrec_regExpr_star.comp (primrec_transitionExprOfInstrs.comp hinstrs))
  have hqs : Primrec fun p : FinTwoCounterMachine × ℕ ↦ List.range (p.1.rawTuple.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp hk)
  have hdiag := primrec_diagAllTraceExprNat.comp hqs
  have hR : Primrec fun p : FinTwoCounterMachine × ℕ ↦ machineRightExprNat p.1 p.2 :=
    primrec₂_regExpr_plus.comp
      (primrec₂_regExpr_comp.comp hdiag (primrec_runningOrHaltTrueInrExprNat.comp hqs))
      (primrec₂_regExpr_comp.comp
        (primrec₂_regExpr_comp.comp hdiag (primrec_neqExprNat.comp hqs))
        (primrec₂_residueExprNat.comp hk hinstrs))
  have henc : Primrec₂ fun (_ : Unit) (x : (machineCommSet ℕ).double.carrier) ↦
      encodeDoubleSymNatExpr x := Primrec₂.mk <| primrec_encodeDoubleSymNatExpr.comp Primrec.snd
  have hsubst : Primrec fun r : RegularExpression (machineCommSet ℕ).double.carrier ↦
      regSubst encodeDoubleSymNatExpr r :=
    (primrec_regSubst henc).comp (Primrec.const ()) Primrec.id
  exact (hsubst.comp hL).pair (hsubst.comp hR)

private theorem machineSym_map_injective {Q Q' : Type*} {f : Q → Q'} (hf : Function.Injective f) :
    Function.Injective (MachineSym.map f) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp_all [hf.eq_iff]

private theorem charPowExpr_map {α β : Type*} (f : α → β) (a : α) (n : ℕ) :
    (charPowExpr a n).map f = charPowExpr (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [charPowExpr_succ, charPowExpr_succ, regExpr_map_mul, regExpr_map_char, ih]

theorem diagAllTraceExpr_range (k : ℕ) :
    diagAllTraceExpr (List.range (k + 1)) =
      (diagAllTraceExpr (List.finRange (k + 1))).map liftMachineDouble := by
  rw [diagAllTraceExpr, diagAllTraceExpr, regExpr_map_star, ← sumRegExpr_map,
    ← list_map_val_finRange, machineSymList_map]
  congr 2
  exact (List.map_map (g := diagExpr (X := machineCommSet ℕ))
      (f := MachineSym.map Fin.val) (l := machineSymList (List.finRange (k + 1)))).trans <|
    (List.map_congr_left fun s _ ↦
      (diagExpr_map (X := machineCommSet (Fin (k + 1))) (Y := machineCommSet ℕ)
        (MachineSym.map Fin.val) s).symm).trans
      (List.map_map (g := RegularExpression.map liftMachineDouble)
        (f := diagExpr (X := machineCommSet (Fin (k + 1))))
        (l := machineSymList (List.finRange (k + 1)))).symm

theorem runningOrHaltTrueInrExpr_range (k : ℕ) :
    runningOrHaltTrueInrExpr (List.range (k + 1)) =
      (runningOrHaltTrueInrExpr (List.finRange (k + 1))).map liftMachineDouble := by
  dsimp only [runningOrHaltTrueInrExpr]
  rw [regExpr_map_add, regExpr_map_mul, regExpr_map_mul, regExpr_map_star, regExpr_map_star,
    regExpr_map_char, regExpr_map_char, regExpr_map_char, ← sumRegExpr_map,
    ← list_map_val_finRange, List.map_map, List.map_map]
  rfl

theorem neqExpr_range (k : ℕ) :
    neqExpr (List.range (k + 1)) = (neqExpr (List.finRange (k + 1))).map liftMachineDouble := by
  dsimp only [neqExpr]
  rw [← sumRegExpr_map, ← list_map_val_finRange, machineSymList_map,
    List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun x _ ↦ ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun y _ ↦ ?_
  have hiff := (machineSym_map_injective Fin.val_injective).eq_iff (a := y) (b := x)
  by_cases h : y = x
  · simp [h]
  · simp only [h, ↓reduceIte, show y.map Fin.val ≠ x.map Fin.val from fun heq ↦ h (hiff.mp heq),
      List.map_cons, List.map_nil, regExpr_map_mul, regExpr_map_char]
    rfl

private theorem mem_machineSymList_of_mem {Q : Type*} {qs : List Q} (hqs : ∀ q : Q, q ∈ qs)
    (sym : MachineSym Q) : sym ∈ machineSymList qs := by
  cases sym with
  | state q => rw [machineSymList_def]; exact List.mem_append_left _ (List.mem_map_of_mem (hqs q))
  | symA | symB => simp [machineSymList_def]
  | haltSym x => cases x <;> simp [machineSymList_def]

private theorem mk_charPowExpr_inr {Q : Type*} (s : (machineCommSet Q).carrier) (n : ℕ) :
    FreePreKA.mk (X := (machineCommSet Q).double) (charPowExpr (mInr s) n) =
      inrT (FreePreKA.ofS ((TraceMonoid.of (X := machineCommSet Q) s) ^ n)) := by
  let sr : (machineCommSet Q).double.carrier := mInr s
  change FreePreKA.mk (X := (machineCommSet Q).double) (charPowExpr sr n) = _
  induction n with
  | zero => rw [charPowExpr_zero, pow_zero, map_one, map_one, FreePreKA.mk_one]
  | succ n ih =>
      rw [charPowExpr_succ, FreePreKA.mk_mul, FreePreKA.mk_char, ih, pow_succ', map_mul, map_mul,
        FreePreKA.ofS_of, inrT_of]

private theorem mk_configInrExpr {Q : Type*} (n : ℕ) (q : Q) :
    FreePreKA.mk (configInrExpr n q) = inrT (FreePreKA.ofS (configTrace n 0 q)) := by
  let a : RegularExpression (machineCommSet Q).double.carrier := charPowExpr (mInr .symA) n
  let sq : (machineCommSet Q).carrier := MachineSym.state q
  let b : RegularExpression (machineCommSet Q).double.carrier := RegularExpression.char (mInr sq)
  change FreePreKA.mk (a * b) = inrT (FreePreKA.ofS (configTrace n 0 q))
  rw [FreePreKA.mk_mul, configTrace_def, pow_zero, mul_one, map_mul, map_mul]
  congr 1
  · exact mk_charPowExpr_inr (MachineSym.symA : (machineCommSet Q).carrier) n
  · exact (FreePreKA.mk_char (X := (machineCommSet Q).double) (mInr sq)).trans
      ((inrT_of sq).symm.trans (congrArg inrT (FreePreKA.ofS_of sq).symm))

theorem mk_diagAllTraceExpr {Q : Type*} [Fintype Q] [DecidableEq Q]
    {qs : List Q} (hqs : ∀ q : Q, q ∈ qs) :
    FreePreKA.mk (diagAllTraceExpr qs) = diagT (allTrace (machineCommSet Q)) := by
  rw [diagAllTraceExpr, allTrace_def, allCharTerm_def, FreePreKA.mk_star, diagT.map_kstar,
    preKleeneHom_map_finset_sum]
  congr 1
  have mk_diag : ∀ s : (machineCommSet Q).carrier,
      FreePreKA.mk (diagExpr (X := machineCommSet Q) s) = diagT (FreePreKA.of s) := fun s ↦ by
    rw [diagExpr_def, FreePreKA.mk_mul,
      FreePreKA.mk_char (X := (machineCommSet Q).double) (Sum.inl s),
      FreePreKA.mk_char (X := (machineCommSet Q).double) (Sum.inr s),
      diagT_of, inlT_of, inrT_of]
  refine le_antisymm ?_ ?_
  · rw [mk_sumRegExpr_le_iff]
    intro r hr; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    rw [mk_diag]
    exact le_finset_sum_of_mem (f := fun i : (machineCommSet Q).carrier ↦ diagT (FreePreKA.of i))
      (Finset.mem_univ (s : (machineCommSet Q).carrier))
  · refine finset_sum_le_iff.mpr fun s _ ↦ ?_
    rw [← mk_diag s]
    exact mk_le_sumRegExpr_of_mem (List.mem_map.mpr ⟨s, mem_machineSymList_of_mem hqs s, rfl⟩)

theorem mk_runningOrHaltTrueInrExpr {Q : Type*} [Fintype Q]
    {qs : List Q} (hqs : ∀ q : Q, q ∈ qs) :
    FreePreKA.mk (runningOrHaltTrueInrExpr qs) =
      inrT (runningConfigs Q +
        FreePreKA.of (MachineSym.haltSym true : (machineCommSet Q).carrier)) := by
  let ra : RegularExpression (machineCommSet Q).double.carrier :=
    RegularExpression.char (mInr .symA)
  let rb : RegularExpression (machineCommSet Q).double.carrier :=
    RegularExpression.char (mInr .symB)
  let rq : RegularExpression (machineCommSet Q).double.carrier :=
    sumRegExpr (qs.map fun q ↦ RegularExpression.char (mInr (.state q)))
  let rh : RegularExpression (machineCommSet Q).double.carrier :=
    RegularExpression.char (mInr (.haltSym true))
  change FreePreKA.mk (ra.star * rb.star * rq + rh) = _
  rw [runningConfigs_def, termA_def, termB_def,
    FreePreKA.mk_add, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_star, FreePreKA.mk_star,
    map_add, map_mul, map_mul, inrT.map_kstar, inrT.map_kstar, preKleeneHom_map_finset_sum]
  have ha : FreePreKA.mk ra = inrT (FreePreKA.of (MachineSym.symA : (machineCommSet Q).carrier)) :=
    (FreePreKA.mk_char _).trans (inrT_of _).symm
  have hb : FreePreKA.mk rb = inrT (FreePreKA.of (MachineSym.symB : (machineCommSet Q).carrier)) :=
    (FreePreKA.mk_char _).trans (inrT_of _).symm
  have hh : FreePreKA.mk rh =
      inrT (FreePreKA.of (MachineSym.haltSym true : (machineCommSet Q).carrier)) :=
    (FreePreKA.mk_char _).trans (inrT_of _).symm
  rw [ha, hb, hh]
  congr 2
  refine le_antisymm ?_ ?_
  · rw [mk_sumRegExpr_le_iff]
    intro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    have hq : FreePreKA.mk (RegularExpression.char (mInr (.state q))) =
        inrT (FreePreKA.of (MachineSym.state q : (machineCommSet Q).carrier)) :=
      (FreePreKA.mk_char _).trans (inrT_of _).symm
    rw [hq]
    exact le_finset_sum_of_mem
      (f := fun j : Q ↦
        inrT (FreePreKA.of (X := machineCommSet Q) (MachineSym.state j)))
      (Finset.mem_univ q)
  · refine finset_sum_le_iff.mpr fun q _ ↦ ?_
    have hq : inrT (FreePreKA.of (MachineSym.state q : (machineCommSet Q).carrier)) =
        FreePreKA.mk (RegularExpression.char (mInr (.state q))) :=
      (inrT_of _).trans (FreePreKA.mk_char _).symm
    rw [hq]
    exact mk_le_sumRegExpr_of_mem (List.mem_map.mpr ⟨q, hqs q, rfl⟩)

theorem mk_neqExpr {Q : Type*} [Fintype Q] [DecidableEq Q]
    {qs : List Q} (hqs : ∀ q : Q, q ∈ qs) :
    FreePreKA.mk (neqExpr qs) = neqTerm (machineCommSet Q) := by
  rw [neqExpr]
  refine le_antisymm ?_ ?_
  · rw [mk_sumRegExpr_le_iff]
    intro r hr
    obtain ⟨x, _, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨y, _, hr''⟩ := List.mem_flatMap.mp hr'
    by_cases hxy : y = x
    · simp [hxy] at hr''
    · simp only [hxy, ↓reduceIte] at hr''
      rw [List.mem_singleton] at hr''
      subst hr''
      have hm : FreePreKA.mk (RegularExpression.char (mInl x) * RegularExpression.char (mInr y)) =
          FreePreKA.of (mInl x) * FreePreKA.of (mInr y) := by
        rw [FreePreKA.mk_mul, FreePreKA.mk_char, FreePreKA.mk_char]
      rw [hm]
      exact of_neq_le_neqTerm (X := machineCommSet Q) (x := x) (y := y) (Ne.symm hxy)
  · rw [neqTerm_def]
    refine finset_sum_le_iff.mpr fun x _ ↦ finset_sum_le_iff.mpr fun y hy ↦ ?_
    have hne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hm : FreePreKA.of (Sum.inl x : (machineCommSet Q).double.carrier) *
        FreePreKA.of (Sum.inr y : (machineCommSet Q).double.carrier) =
        FreePreKA.mk (RegularExpression.char (mInl x) * RegularExpression.char (mInr y)) := by
      rw [FreePreKA.mk_mul, FreePreKA.mk_char, FreePreKA.mk_char]
    rw [hm]
    refine mk_le_sumRegExpr_of_mem (List.mem_flatMap.mpr
      ⟨x, mem_machineSymList_of_mem hqs x, List.mem_flatMap.mpr
        ⟨y, mem_machineSymList_of_mem hqs y, by
          split_ifs with h
          · exact absurd h hne
          · exact List.mem_singleton.mpr rfl⟩⟩)

/-- The first component of `binaryCompletenessPair M n` represents the binary encoding of
`s_r R_M^*` in `FreePreKA binaryCommSet.double`. -/
theorem mk_binaryCompletenessPair_fst (M : FinTwoCounterMachine) (n : ℕ) :
    FreePreKA.mk (binaryCompletenessPair M n).1 =
      encodeDoubleHom
        (inrT (FreePreKA.ofS (configTrace n 0 M.machine.init)) * (M.machine.transitionRel)∗) := by
  let eL : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier :=
    configInrExpr n M.machine.init *
      (machineTransitionExpr (List.finRange (M.numStates + 1)) M.machine).star
  have hinit : M.rawTuple.2.1 = M.machine.init.1 := by rw [FinTwoCounterMachine.rawTuple_def]
  have hcfg : configInrExpr n M.rawTuple.2.1 =
      (configInrExpr n M.machine.init).map liftMachineDouble := by
    let p1 : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier :=
      charPowExpr (mInr .symA) n
    let p2 : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier :=
      RegularExpression.char (mInr (.state M.machine.init))
    change charPowExpr (mInr .symA) n * RegularExpression.char (mInr (.state M.rawTuple.2.1)) =
      (p1 * p2).map liftMachineDouble
    rw [hinit, regExpr_map_mul, charPowExpr_map, regExpr_map_char]
    rfl
  have hmap : machineLeftExprNat M n = eL.map liftMachineDouble := by
    rw [machineLeftExprNat, regExpr_map_mul, regExpr_map_star, transitionExprOfInstrs_rawTuple,
      hcfg]
  rw [binaryCompletenessPair_def, hmap, regSubst_encodeDoubleSymNatExpr_map,
    mk_encodeDoubleRegExpr]
  congr 1
  rw [FreePreKA.mk_mul, FreePreKA.mk_star, mk_configInrExpr,
    mk_machineTransitionExpr M.machine (fun q ↦ List.mem_finRange q)]

/-- The second component of `binaryCompletenessPair M n` represents the binary encoding of the
completeness upper bound in `FreePreKA binaryCommSet.double`. -/
theorem mk_binaryCompletenessPair_snd (M : FinTwoCounterMachine) (n : ℕ) :
    FreePreKA.mk (binaryCompletenessPair M n).2 =
      encodeDoubleHom
        (diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            inrT (runningConfigs (Fin (M.numStates + 1)) +
              FreePreKA.of (MachineSym.haltSym true :
                (machineCommSet (Fin (M.numStates + 1))).carrier)) +
          diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            neqTerm (machineCommSet (Fin (M.numStates + 1))) *
            FreePreKA.mk
              (TwoCounterMachine.machineResidueExpr (List.finRange (M.numStates + 1))
                M.machine)) := by
  let qs := List.finRange (M.numStates + 1)
  let eR : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier :=
    diagAllTraceExpr qs * runningOrHaltTrueInrExpr qs +
      diagAllTraceExpr qs * neqExpr qs * TwoCounterMachine.machineResidueExpr qs M.machine
  have hmap : machineRightExprNat M n = eR.map liftMachineDouble := by
    have hk : M.rawTuple.1 = M.numStates := by rw [FinTwoCounterMachine.rawTuple_def]
    have hres := residueExprNat_eq_map M
    rw [hk] at hres
    rw [machineRightExprNat, hk, regExpr_map_add, regExpr_map_mul, regExpr_map_mul,
      regExpr_map_mul, diagAllTraceExpr_range, runningOrHaltTrueInrExpr_range, neqExpr_range,
      hres]
  rw [binaryCompletenessPair_def, hmap, regSubst_encodeDoubleSymNatExpr_map,
    mk_encodeDoubleRegExpr]
  congr 1
  have hqs : ∀ q : Fin (M.numStates + 1), q ∈ qs := fun q ↦ List.mem_finRange q
  rw [FreePreKA.mk_add, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
    mk_diagAllTraceExpr hqs, mk_runningOrHaltTrueInrExpr hqs, mk_neqExpr hqs]

/-- Completeness direction of the binary pair: if `M` accepts `n` (`HaltsWith n true`), then
`e_L ≤ e_R` holds in `FreePreKA binaryCommSet.double`. -/
theorem binaryCompletenessPair_le_of_haltsWith_true {M : FinTwoCounterMachine} {n : ℕ}
    (h : M.machine.HaltsWith n true) :
    FreePreKA.mk (binaryCompletenessPair M n).1 ≤
      FreePreKA.mk (binaryCompletenessPair M n).2 := by
  rw [mk_binaryCompletenessPair_fst, mk_binaryCompletenessPair_snd]
  exact encodeDoubleHom.mono
    (TwoCounterMachine.completeness_halt_expr M.machine (List.finRange (M.numStates + 1))
      (fun q ↦ List.mem_finRange q) (ofS_configTrace_le_allConfigs n 0 M.machine.init)
      (TwoCounterMachine.haltsWith_iff.mp h))

/-- Equational form of completeness: if `M` accepts `n`, then `e_L + e_R = e_R` in
`FreePreKA binaryCommSet.double`. -/
theorem binaryCompletenessPair_add_eq_of_haltsWith_true {M : FinTwoCounterMachine} {n : ℕ}
    (h : M.machine.HaltsWith n true) :
    FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2) =
      FreePreKA.mk (binaryCompletenessPair M n).2 := by
  rw [FreePreKA.mk_add]
  exact sup_eq_right.mpr (binaryCompletenessPair_le_of_haltsWith_true h)

/-- Soundness direction of the binary pair: if `M` rejects `n` (`HaltsWith n false`), then
`langHom (e_L + e_R) ≠ langHom e_R` in `RegLang binaryCommSet.double`. -/
theorem not_langHom_binaryCompletenessPair_eq_of_haltsWith_false {M : FinTwoCounterMachine}
    {n : ℕ} (h : M.machine.HaltsWith n false) :
    langHom (FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2)) ≠
      langHom (FreePreKA.mk (binaryCompletenessPair M n).2) := by
  intro heq
  have hle : langHom (FreePreKA.mk (binaryCompletenessPair M n).1) ≤
      langHom (FreePreKA.mk (binaryCompletenessPair M n).2) := by
    rw [FreePreKA.mk_add, map_add] at heq; exact sup_eq_right.mp heq
  rw [mk_binaryCompletenessPair_fst, mk_binaryCompletenessPair_snd,
    langHom_encodeDoubleHom, langHom_encodeDoubleHom,
    regMonoidLang_map_encodeDoubleTraceHom_le_iff] at hle
  have hres :
      langHom (FreePreKA.mk
        (TwoCounterMachine.machineResidueExpr (List.finRange (M.numStates + 1)) M.machine)) ≤
      langHom (allTrace (machineCommSet (Fin (M.numStates + 1))).double) :=
    RegMonoidLang.le_iff_subset.mpr (by rw [langHom_allTrace]; exact Set.subset_univ _)
  have hle' :
      langHom
        (inrT (FreePreKA.ofS (configTrace n 0 M.machine.init)) * (M.machine.transitionRel)∗) ≤
      langHom
        (diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            inrT (runningConfigs (Fin (M.numStates + 1)) +
              FreePreKA.of (MachineSym.haltSym true :
                (machineCommSet (Fin (M.numStates + 1))).carrier)) +
          diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            neqTerm (machineCommSet (Fin (M.numStates + 1))) *
            allTrace (machineCommSet (Fin (M.numStates + 1))).double) := by
    refine hle.trans ?_
    simp only [map_add, map_mul]
    exact add_le_add le_rfl (mul_right_mono hres)
  exact Bool.noConfusion
    (TwoCounterMachine.soundness_halt M.machine (ofS_configTrace_le_allConfigs n 0 M.machine.init)
      hle' (TwoCounterMachine.haltsWith_iff.mp h))

end BinaryCompletenessPair

/-! ### Section 2: Reduction `etaReduction`, Undecidability, and Complexity -/

section UndecidabilityAndComplexity

/-- The computable reduction `\eta : \mathbb{N} \to \mathrm{codeX} \times \mathrm{codeX}`
mapping an encoded machine-input pair `\langle M, n \rangle` to `(l'(e_L + e_R), l'(e_R))` and
every non-encoding natural number to `(l'(0), l'(1))`. -/
def etaReduction {codeX : Type*}
    (l'Code : RegularExpression binaryCommSet.double.carrier → codeX) (s : ℕ) : codeX × codeX :=
  match Encodable.decode₂ (FinTwoCounterMachine × ℕ) s with
  | some (M, n) =>
      let p := binaryCompletenessPair M n
      (l'Code (p.1 + p.2), l'Code p.2)
  | none => (l'Code 0, l'Code 1)

/-- Definitional unfolding lemma for `etaReduction`. -/
theorem etaReduction_def {codeX : Type*}
    (l'Code : RegularExpression binaryCommSet.double.carrier → codeX) (s : ℕ) :
    etaReduction l'Code s =
      match Encodable.decode₂ (FinTwoCounterMachine × ℕ) s with
      | some (M, n) =>
          let p := binaryCompletenessPair M n
          (l'Code (p.1 + p.2), l'Code p.2)
      | none => (l'Code 0, l'Code 1) := by rfl

/-- `etaReduction l'Code` is computable whenever `l'Code` is computable. -/
theorem computable_etaReduction {codeX : Type*} [Primcodable codeX]
    {l'Code : RegularExpression binaryCommSet.double.carrier → codeX}
    (hl' : Computable l'Code) : Computable (etaReduction l'Code) := by
  have hdec := (Primrec.decode₂ (α := FinTwoCounterMachine × ℕ)).to_comp
  have hpair : Computable fun p : FinTwoCounterMachine × ℕ ↦ binaryCompletenessPair p.1 p.2 :=
    primrec₂_binaryCompletenessPair.to_comp
  have hsome : Computable₂ fun (_ : ℕ) (p : FinTwoCounterMachine × ℕ) ↦
      (l'Code ((binaryCompletenessPair p.1 p.2).1 + (binaryCompletenessPair p.1 p.2).2),
        l'Code (binaryCompletenessPair p.1 p.2).2) :=
    Computable₂.mk <|
      (hl'.comp (primrec₂_regExpr_plus.to_comp.comp
        (Computable.fst.comp (hpair.comp Computable.snd))
        (Computable.snd.comp (hpair.comp Computable.snd)))).pair
        (hl'.comp (Computable.snd.comp (hpair.comp Computable.snd)))
  exact (Computable.option_casesOn hdec (Computable.const (l'Code 0, l'Code 1)) hsome).of_eq
    fun s ↦ by rw [etaReduction_def]; cases Encodable.decode₂ (FinTwoCounterMachine × ℕ) s <;> rfl

/-- `langHom 0 ≠ langHom 1` over `binaryCommSet.double`. -/
theorem langHom_zero_ne_one_binaryDouble :
    (langHom (X := binaryCommSet.double) 0) ≠ langHom 1 := by
  intro h
  have h1 : (1 : TraceMonoid binaryCommSet.double) ∈ langHom (X := binaryCommSet.double) 1 := by
    rw [map_one]; exact RegMonoidLang.mem_one.mpr rfl
  rw [← h, map_zero] at h1
  exact RegMonoidLang.notMem_zero 1 h1

private theorem etaReduction_mem_iff {X codeX : Type*} {decodeX : codeX → X}
    {l' : FreePreKA binaryCommSet.double → X} {u : X → RegLang binaryCommSet.double}
    {l'Code : RegularExpression binaryCommSet.double.carrier → codeX}
    (hcomm : ∀ t, u (l' t) = langHom t)
    (hcode : ∀ r, decodeX (l'Code r) = l' (FreePreKA.mk r)) (s : ℕ) :
    decodeX (etaReduction l'Code s).1 = decodeX (etaReduction l'Code s).2 ↔
      ∃ M n, encode (M, n) = s ∧
        l' (FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2)) =
          l' (FreePreKA.mk (binaryCompletenessPair M n).2) := by
  rw [etaReduction_def]
  cases hdec : Encodable.decode₂ (FinTwoCounterMachine × ℕ) s with
  | none =>
      simp only [hcode, FreePreKA.mk_zero, FreePreKA.mk_one]
      refine ⟨fun h01 ↦ ?_, ?_⟩
      · exact False.elim (langHom_zero_ne_one_binaryDouble (by rw [← hcomm 0, ← hcomm 1, h01]))
      · rintro ⟨M, n, henc, _⟩
        have hsome := (Encodable.decode₂_eq_some (α := FinTwoCounterMachine × ℕ)).mpr henc
        rw [hdec] at hsome; cases hsome
  | some p =>
      rcases p with ⟨M, n⟩
      have henc : encode (M, n) = s :=
        (Encodable.decode₂_eq_some (α := FinTwoCounterMachine × ℕ)).mp hdec
      simp only [hcode]
      refine ⟨fun heq ↦ ⟨M, n, henc, heq⟩, ?_⟩
      rintro ⟨M', n', henc', heq'⟩
      cases encode_injective (henc'.trans henc.symm)
      exact heq'

private theorem reduction_sep_properties {X codeX : Type*} {decodeX : codeX → X}
    {l' : FreePreKA binaryCommSet.double → X} {u : X → RegLang binaryCommSet.double}
    {l'Code : RegularExpression binaryCommSet.double.carrier → codeX}
    (hcomm : ∀ t, u (l' t) = langHom t)
    (hcode : ∀ r, decodeX (l'Code r) = l' (FreePreKA.mk r)) :
    let A' : Set ℕ := {s | ∃ M n, encode (M, n) = s ∧
      l' (FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2)) =
        l' (FreePreKA.mk (binaryCompletenessPair M n).2)}
    encodedAcceptsOneSet ⊆ A' ∧ Disjoint A' encodedAcceptsZeroSet ∧
      ∀ s, s ∈ A' ↔ decodeX (etaReduction l'Code s).1 = decodeX (etaReduction l'Code s).2 := by
  refine ⟨?_, ?_, fun s ↦ (etaReduction_mem_iff hcomm hcode s).symm⟩
  · intro s hs
    obtain ⟨⟨M, n⟩, hM, rfl⟩ := mem_encodedAcceptsOneSet.mp hs
    exact ⟨M, n, rfl, congrArg l'
      (binaryCompletenessPair_add_eq_of_haltsWith_true (mem_acceptsOneSet.mp hM))⟩
  · refine Set.disjoint_left.mpr fun s hsA' hs0 ↦ ?_
    obtain ⟨M, n, henc, heq⟩ := hsA'
    obtain ⟨⟨M', n'⟩, hM', henc'⟩ := mem_encodedAcceptsZeroSet.mp hs0
    cases encode_injective (henc'.trans henc.symm)
    exact not_langHom_binaryCompletenessPair_eq_of_haltsWith_false (mem_acceptsZeroSet.mp hM')
      (by rw [← hcomm, ← hcomm, heq])

/-- **Undecidability**: for any intermediate set `X` with computable coding `l'Code` factoring
`langHom : FreePreKA binaryCommSet.double → RegLang binaryCommSet.double` as `u ∘ l'`, equality of
coded elements of `X` is undecidable. -/
theorem not_computablePred_eq_of_factor_langHom {X codeX : Type*} [Primcodable codeX]
    (decodeX : codeX → X)
    (l' : FreePreKA binaryCommSet.double → X) (u : X → RegLang binaryCommSet.double)
    (l'Code : RegularExpression binaryCommSet.double.carrier → codeX)
    (hcomm : ∀ t, u (l' t) = langHom t)
    (hcode : ∀ r, decodeX (l'Code r) = l' (FreePreKA.mk r))
    (hl'_comp : Computable l'Code) :
    ¬ ComputablePred fun p : codeX × codeX ↦ decodeX p.1 = decodeX p.2 := by
  intro hdec
  obtain ⟨hsub, hdisj, hiff⟩ := reduction_sep_properties (decodeX := decodeX) (l' := l') (u := u)
    (l'Code := l'Code) hcomm hcode
  let A' : Set ℕ := {s | ∃ M n, encode (M, n) = s ∧
    l' (FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2)) =
      l' (FreePreKA.mk (binaryCompletenessPair M n).2)}
  have hcompA' : ComputablePred (· ∈ A') := by
    rcases hdec with ⟨hinst, hcomp⟩
    exact ⟨fun s ↦ @decidable_of_iff _ _ (hiff s).symm (hinst (etaReduction l'Code s)),
      (hcomp.comp (computable_etaReduction hl'_comp)).of_eq fun s ↦
        decide_eq_decide.mpr (hiff s).symm⟩
  have hci :=
    encodedAcceptsOneSet_effectivelyInseparable_encodedAcceptsZeroSet.computablyInseparable
  obtain ⟨s, hsA', hs0⟩ := hci.inter_nonempty A' hcompA' hsub
  exact Set.disjoint_left.mp hdisj hsA' hs0

/-- If an intermediate carrier `X` already has canonical primitive-recursive coding
(`[Primcodable X]`), equality on `X` is decidable (`Primrec.eq`), so no factorization
`u ∘ l' = langHom` can make `r ↦ l' (FreePreKA.mk r)` computable (`main.tex:830–836`,
Footnote 1). Thus the multi-representative coding `decodeX : codeX → X` in
`not_computablePred_eq_of_factor_langHom` is essential. -/
theorem not_computable_factor_langHom_of_primcodable {X : Type*} [Primcodable X]
    (l' : FreePreKA binaryCommSet.double → X) (u : X → RegLang binaryCommSet.double)
    (hcomm : ∀ t, u (l' t) = langHom t) :
    ¬ Computable fun r : RegularExpression binaryCommSet.double.carrier ↦
      l' (FreePreKA.mk r) :=
  fun hl'_comp ↦ not_computablePred_eq_of_factor_langHom id l' u
    (fun r ↦ l' (FreePreKA.mk r)) hcomm (fun _ ↦ rfl) hl'_comp
    (PrimrecPred.computablePred (Primrec.eq (α := X)))

/-- Non-vacuity witness for `not_computable_factor_langHom_of_primcodable`: `langHom` factors
through `ℕ` (`[Primcodable ℕ]`) via non-computable `l'`, `u`. -/
theorem exists_factor_langHom_nat :
    ∃ (l' : FreePreKA binaryCommSet.double → ℕ)
      (u : ℕ → RegLang binaryCommSet.double),
      ∀ t, u (l' t) = langHom t := by
  have hsurj :
      Function.Surjective
        (fun r : RegularExpression binaryCommSet.double.carrier ↦
          langHom (FreePreKA.mk r)) :=
    (langHom_surjective (X := binaryCommSet.double)).comp
      (FreePreKA.mk_surjective (X := binaryCommSet.double))
  let enc : Encodable (RegLang binaryCommSet.double) :=
    @Encodable.ofCountable (RegLang binaryCommSet.double) hsurj.countable
  let l' : FreePreKA binaryCommSet.double → ℕ :=
    fun t ↦ @Encodable.encode _ enc (langHom t)
  let u : ℕ → RegLang binaryCommSet.double :=
    fun n ↦ (@Encodable.decode _ enc n).getD 0
  refine ⟨l', u, fun t ↦ ?_⟩
  dsimp only [l', u]
  rw [@Encodable.encodek _ enc, Option.getD_some]

/-- Equality in `FreePreKA binaryCommSet.double` (`\mathcal{T}\ddot{\Sigma}`) is undecidable. -/
theorem not_computablePred_freePreKA_binaryDouble_eq :
    ¬ ComputablePred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      FreePreKA.mk p.1 = FreePreKA.mk p.2 :=
  not_computablePred_eq_of_factor_langHom FreePreKA.mk id langHom id
    (fun _ ↦ rfl) (fun _ ↦ rfl) Computable.id

private theorem toFreeKA_mk {X : CommSet} (r : RegularExpression X.carrier) :
    FreePreKA.toFreeKA (FreePreKA.mk r) = FreeKA.mk r := by
  induction r with
  | zero => exact map_zero FreePreKA.toFreeKA
  | epsilon => exact map_one FreePreKA.toFreeKA
  | char x => exact FreePreKA.toFreeKA_of x
  | plus p q ihp ihq =>
      change FreePreKA.toFreeKA (FreePreKA.mk p + FreePreKA.mk q) = FreeKA.mk p + FreeKA.mk q
      rw [map_add, ihp, ihq]
  | comp p q ihp ihq =>
      change FreePreKA.toFreeKA (FreePreKA.mk p * FreePreKA.mk q) = FreeKA.mk p * FreeKA.mk q
      rw [map_mul, ihp, ihq]
  | star p ihp =>
      change FreePreKA.toFreeKA ((FreePreKA.mk p)∗) = (FreeKA.mk p)∗
      rw [FreePreKA.toFreeKA.map_kstar, ihp]

/-- Equality in `FreeKA binaryCommSet.double` (`\mathcal{K}\ddot{\Sigma}`) is undecidable. -/
theorem not_computablePred_freeKA_binaryDouble_eq :
    ¬ ComputablePred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      FreeKA.mk p.1 = FreeKA.mk p.2 :=
  not_computablePred_eq_of_factor_langHom FreeKA.mk FreePreKA.toFreeKA freeKAToRegLang id
    (fun t ↦ by
      have h := DFunLike.congr_fun (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) t
      rwa [PreKleeneHom.comp_apply] at h)
    (fun r ↦ (toFreeKA_mk r).symm) Computable.id

/-- Equality in `RegLang binaryCommSet.double` (`\mathcal{L}\ddot{\Sigma}`) is undecidable. -/
theorem not_computablePred_regLang_binaryDouble_eq :
    ¬ ComputablePred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      langHom (FreePreKA.mk p.1) = langHom (FreePreKA.mk p.2) :=
  not_computablePred_eq_of_factor_langHom (fun r ↦ langHom (FreePreKA.mk r)) langHom id id
    (fun _ ↦ rfl) (fun _ ↦ rfl) Computable.id

/-- **Complexity (many-one completeness)**: if equality of coded elements of `X` is computably
enumerable (`REPred`), then it is `\Sigma^0_1`-complete (`REPred.IsManyOneComplete`). -/
theorem isManyOneComplete_eq_of_factor_langHom {X codeX : Type*} [Primcodable codeX]
    (decodeX : codeX → X)
    (l' : FreePreKA binaryCommSet.double → X) (u : X → RegLang binaryCommSet.double)
    (l'Code : RegularExpression binaryCommSet.double.carrier → codeX)
    (hcomm : ∀ t, u (l' t) = langHom t)
    (hcode : ∀ r, decodeX (l'Code r) = l' (FreePreKA.mk r))
    (hl'_comp : Computable l'Code)
    (hre : REPred fun p : codeX × codeX ↦ decodeX p.1 = decodeX p.2) :
    REPred.IsManyOneComplete fun p : codeX × codeX ↦ decodeX p.1 = decodeX p.2 := by
  obtain ⟨hsub, hdisj, hiff⟩ := reduction_sep_properties (decodeX := decodeX) (l' := l') (u := u)
    (l'Code := l'Code) hcomm hcode
  let A' : Set ℕ := {s | ∃ M n, encode (M, n) = s ∧
    l' (FreePreKA.mk ((binaryCompletenessPair M n).1 + (binaryCompletenessPair M n).2)) =
      l' (FreePreKA.mk (binaryCompletenessPair M n).2)}
  have hred : (· ∈ A') ≤₀ (fun p : codeX × codeX ↦ decodeX p.1 = decodeX p.2) :=
    ⟨etaReduction l'Code, computable_etaReduction hl'_comp, hiff⟩
  have hreA' : REPred (· ∈ A') := REPred.of_manyOneReducible hred hre
  have hei := encodedAcceptsOneSet_effectivelyInseparable_encodedAcceptsZeroSet
  have hcompA' : REPred.IsManyOneComplete (· ∈ A') :=
    hei.isManyOneComplete_superset_left hsub Set.Subset.rfl hdisj hreA' rePred_encodedAcceptsZeroSet
  exact REPred.isManyOneComplete_iff.mpr
    ⟨hre, fun p hp ↦ (hcompA'.manyOneReducible hp).trans hred⟩

/-- **Complexity (creativity)**: if equality of coded elements of `X` is computably enumerable,
then `{p : codeX × codeX | decodeX p.1 = decodeX p.2}` is creative. -/
theorem isCreative_eq_of_factor_langHom {X codeX : Type*} [Primcodable codeX]
    (decodeX : codeX → X)
    (l' : FreePreKA binaryCommSet.double → X) (u : X → RegLang binaryCommSet.double)
    (l'Code : RegularExpression binaryCommSet.double.carrier → codeX)
    (hcomm : ∀ t, u (l' t) = langHom t)
    (hcode : ∀ r, decodeX (l'Code r) = l' (FreePreKA.mk r))
    (hl'_comp : Computable l'Code)
    (hre : REPred fun p : codeX × codeX ↦ decodeX p.1 = decodeX p.2) :
    ({p : codeX × codeX | decodeX p.1 = decodeX p.2}).IsCreative :=
  (isManyOneComplete_eq_of_factor_langHom decodeX l' u l'Code hcomm hcode hl'_comp hre).isCreative

end UndecidabilityAndComplexity

end Papers.arxiv_2411_15979
