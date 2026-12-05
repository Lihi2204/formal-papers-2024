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

public import Papers.arxiv_2411_15979.AntimirovBound
public import Papers.arxiv_2411_15979.BinaryEncoding

import all Papers.arxiv_2411_15979.BinaryEncoding

/-!
# Scoped Carrier Instances and Antimirov Bound Primitive Recursiveness

This module provides scoped `Primcodable`, `Fintype`, and `DecidableEq` carrier instances on
`MachineSym` and `CommSet` constructs, together with primitive recursiveness and functoriality of
`antimirovExprs` and `antimirovBound`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.instPrimcodableMachineSym`,
  `Papers.arxiv_2411_15979.instPrimcodableCommSetDiscrete`,
  `Papers.arxiv_2411_15979.instPrimcodableCommSetOplus`,
  `Papers.arxiv_2411_15979.instFintypeCommSetDiscrete`,
  `Papers.arxiv_2411_15979.instDecidableEqCommSetDiscrete`,
  `Papers.arxiv_2411_15979.instFintypeCommSetOplus`: scoped computability and finiteness
  instances on `MachineSym` and `CommSet` carriers.
* `Papers.arxiv_2411_15979.primrec_antimirovExprs`,
  `Papers.arxiv_2411_15979.primrec_antimirovBound`,
  `Papers.arxiv_2411_15979.antimirovExprs_map`,
  `Papers.arxiv_2411_15979.antimirovBound_map`: primitive recursiveness via reverse-Polish
  stack evaluation and `RegularExpression.map` functoriality for `antimirovExprs` and
  `antimirovBound`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 and Section 4.1
  (`antimirovBound` computability & functoriality).
-/

public section

namespace Papers.arxiv_2411_15979

open Encodable
open scoped Computability

universe u

section CarrierInstances

/-- Scoped `Primcodable` instance on `MachineSym Q`. -/
scoped instance instPrimcodableMachineSym {Q : Type} [Primcodable Q] :
    Primcodable (MachineSym Q) :=
  Primcodable.ofEquiv (Q ⊕ Unit ⊕ Unit ⊕ Bool)
    { toFun := fun
        | .state q => .inl q
        | .symA => .inr (.inl ())
        | .symB => .inr (.inr (.inl ()))
        | .haltSym x => .inr (.inr (.inr x))
      invFun := fun
        | .inl q => .state q
        | .inr (.inl ()) => .symA
        | .inr (.inr (.inl ())) => .symB
        | .inr (.inr (.inr x)) => .haltSym x
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun v ↦ by rcases v with q | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | x <;> rfl }

/-- Scoped `Primcodable` instance on `(CommSet.discrete α).carrier`. -/
scoped instance instPrimcodableCommSetDiscrete {α : Type} [Primcodable α] :
    Primcodable (CommSet.discrete α).carrier := inferInstanceAs (Primcodable α)

/-- Scoped `Primcodable` instance on `(X.oplus Y).carrier`. -/
scoped instance instPrimcodableCommSetOplus {X Y : CommSet.{0}} [Primcodable X.carrier]
    [Primcodable Y.carrier] : Primcodable (X.oplus Y).carrier :=
  inferInstanceAs (Primcodable (X.carrier ⊕ Y.carrier))

/-- Scoped `Fintype` instance on `(CommSet.discrete α).carrier`. -/
scoped instance instFintypeCommSetDiscrete {α : Type u} [Fintype α] :
    Fintype (CommSet.discrete α).carrier := inferInstanceAs (Fintype α)

/-- Scoped `DecidableEq` instance on `(CommSet.discrete α).carrier`. -/
scoped instance instDecidableEqCommSetDiscrete {α : Type u} [DecidableEq α] :
    DecidableEq (CommSet.discrete α).carrier := inferInstanceAs (DecidableEq α)

/-- Scoped `Fintype` instance on `(X.oplus Y).carrier`. -/
scoped instance instFintypeCommSetOplus {X Y : CommSet.{u}} [Fintype X.carrier]
    [Fintype Y.carrier] : Fintype (X.oplus Y).carrier :=
  inferInstanceAs (Fintype (X.carrier ⊕ Y.carrier))

end CarrierInstances

open scoped Papers.arxiv_2411_15979

section AntimirovPrimrec

private abbrev AntimirovEntry (α : Type*) := RegularExpression α × List (RegularExpression α)
private abbrev AntimirovStack (α : Type*) := List (AntimirovEntry α)

private def antimirovRPNStep {α : Type*} (stk : AntimirovStack α) :
    RegTok α → AntimirovStack α
  | .zero => (0, []) :: stk
  | .epsilon => (1, []) :: stk
  | .char a => (.char a, [.char a]) :: stk
  | .plus =>
      match stk with
      | (q, lq) :: (p, lp) :: rest => (p + q, (p + q) :: (lp ++ lq)) :: rest
      | _ => stk
  | .comp =>
      match stk with
      | (q, lq) :: (p, lp) :: rest => (p * q, (p * q) :: (lp.map (· * q) ++ lq)) :: rest
      | _ => stk
  | .star =>
      match stk with
      | (p, lp) :: rest => (p.star, p.star :: lp.map (· * p.star)) :: rest
      | _ => stk

private theorem toRPN_zero {α : Type*} : RegTok.toRPN (0 : RegularExpression α) = [.zero] := rfl
private theorem toRPN_one {α : Type*} : RegTok.toRPN (1 : RegularExpression α) = [.epsilon] := rfl
private theorem toRPN_char {α : Type*} (a : α) : RegTok.toRPN (.char a) = [.char a] := rfl
private theorem toRPN_add {α : Type*} (p q : RegularExpression α) :
    RegTok.toRPN (p + q) = RegTok.toRPN p ++ RegTok.toRPN q ++ [.plus] := rfl
private theorem toRPN_mul {α : Type*} (p q : RegularExpression α) :
    RegTok.toRPN (p * q) = RegTok.toRPN p ++ RegTok.toRPN q ++ [.comp] := rfl
private theorem toRPN_star {α : Type*} (p : RegularExpression α) :
    RegTok.toRPN p.star = RegTok.toRPN p ++ [.star] := rfl

private theorem foldl_antimirovRPNStep_toRPN {α : Type*} (r : RegularExpression α)
    (stk : AntimirovStack α) :
    (RegTok.toRPN r).foldl antimirovRPNStep stk = (r, antimirovExprs r) :: stk := by
  induction r generalizing stk with
  | zero => simp [toRPN_zero, antimirovRPNStep, antimirovExprs_zero]
  | epsilon => simp [toRPN_one, antimirovRPNStep, antimirovExprs_one]
  | char a => simp [toRPN_char, antimirovRPNStep, antimirovExprs_char]
  | plus p q ihp ihq =>
      simp only [RegularExpression.plus_def, toRPN_add, List.foldl_append, ihp, ihq,
        List.foldl_cons, List.foldl_nil, antimirovRPNStep, antimirovExprs_plus]
  | comp p q ihp ihq =>
      simp only [RegularExpression.comp_def, toRPN_mul, List.foldl_append, ihp, ihq,
        List.foldl_cons, List.foldl_nil, antimirovRPNStep, antimirovExprs_comp]
  | star p ihp =>
      simp only [toRPN_star, List.foldl_append, ihp, List.foldl_cons, List.foldl_nil,
        antimirovRPNStep, antimirovExprs_star]

private def antimirovPlusStep {α : Type*} (stk : AntimirovStack α) : AntimirovStack α :=
  List.casesOn stk stk fun hd₁ tl₁ ↦ List.casesOn tl₁ stk fun hd₂ rest ↦
    (hd₂.1 + hd₁.1, (hd₂.1 + hd₁.1) :: (hd₂.2 ++ hd₁.2)) :: rest

private def antimirovCompStep {α : Type*} (stk : AntimirovStack α) : AntimirovStack α :=
  List.casesOn stk stk fun hd₁ tl₁ ↦ List.casesOn tl₁ stk fun hd₂ rest ↦
    (hd₂.1 * hd₁.1, (hd₂.1 * hd₁.1) :: (hd₂.2.map (· * hd₁.1) ++ hd₁.2)) :: rest

private def antimirovStarStep {α : Type*} (stk : AntimirovStack α) : AntimirovStack α :=
  List.casesOn stk stk fun hd₁ rest ↦
    (hd₁.1.star, hd₁.1.star :: hd₁.2.map (· * hd₁.1.star)) :: rest

private theorem primrec_antimirovPlusStep {α : Type*} [Primcodable α] :
    Primrec (@antimirovPlusStep α) := by
  let A := AntimirovStack α × AntimirovEntry α × AntimirovStack α
  let X := A × AntimirovEntry α × AntimirovStack α
  have hq : Primrec fun x : X ↦ x.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hlq : Primrec fun x : X ↦ x.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hp : Primrec fun x : X ↦ x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hlp : Primrec fun x : X ↦ x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hpq := primrec₂_regExpr_plus.comp hp hq
  have hinner : Primrec₂ fun (a : A) (b : AntimirovEntry α × AntimirovStack α) ↦
      ((b.1.1 + a.2.1.1, (b.1.1 + a.2.1.1) :: (b.1.2 ++ a.2.1.2)) :: b.2 : AntimirovStack α) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      (hpq.pair (Primrec.list_cons.comp hpq (Primrec.list_append.comp hlp hlq)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_casesOn Primrec.id Primrec.id
    (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) Primrec.fst hinner).to₂

private theorem primrec_antimirovCompStep {α : Type*} [Primcodable α] :
    Primrec (@antimirovCompStep α) := by
  let A := AntimirovStack α × AntimirovEntry α × AntimirovStack α
  let X := A × AntimirovEntry α × AntimirovStack α
  have hq : Primrec fun x : X ↦ x.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hlq : Primrec fun x : X ↦ x.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hp : Primrec fun x : X ↦ x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hlp : Primrec fun x : X ↦ x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hpq := primrec₂_regExpr_comp.comp hp hq
  have hmap : Primrec fun x : X ↦ x.2.1.2.map (· * x.1.2.1.1) :=
    Primrec.list_map hlp
      (primrec₂_regExpr_comp.comp Primrec.snd (hq.comp Primrec.fst)).to₂
  have hinner : Primrec₂ fun (a : A) (b : AntimirovEntry α × AntimirovStack α) ↦
      ((b.1.1 * a.2.1.1, (b.1.1 * a.2.1.1) :: (b.1.2.map (· * a.2.1.1) ++ a.2.1.2)) :: b.2 :
        AntimirovStack α) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      (hpq.pair (Primrec.list_cons.comp hpq (Primrec.list_append.comp hmap hlq)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_casesOn Primrec.id Primrec.id
    (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) Primrec.fst hinner).to₂

private theorem primrec_antimirovStarStep {α : Type*} [Primcodable α] :
    Primrec (@antimirovStarStep α) := by
  let X := AntimirovStack α × AntimirovEntry α × AntimirovStack α
  have hps : Primrec fun x : X ↦ x.2.1.1.star :=
    primrec_regExpr_star.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hmap : Primrec fun x : X ↦ x.2.1.2.map (· * x.2.1.1.star) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (primrec₂_regExpr_comp.comp Primrec.snd (hps.comp Primrec.fst)).to₂
  exact Primrec.list_casesOn Primrec.id Primrec.id
    (Primrec.list_cons.comp (hps.pair (Primrec.list_cons.comp hps hmap))
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec₂_antimirovRPNStep {α : Type*} [Primcodable α] :
    Primrec₂ (@antimirovRPNStep α) := by
  let S := AntimirovStack α
  have h3 : Primrec fun q : S × (Unit ⊕ Unit) ↦
      Sum.casesOn (motive := fun _ ↦ S) q.2
        (fun _ ↦ antimirovCompStep q.1) (fun _ ↦ antimirovStarStep q.1) :=
    Primrec.sumCasesOn Primrec.snd
      (primrec_antimirovCompStep.comp (Primrec.fst.comp Primrec.fst)).to₂
      (primrec_antimirovStarStep.comp (Primrec.fst.comp Primrec.fst)).to₂
  have h2 : Primrec fun q : S × (Unit ⊕ Unit ⊕ Unit) ↦
      Sum.casesOn (motive := fun _ ↦ S) q.2 (fun _ ↦ antimirovPlusStep q.1) fun v ↦
        Sum.casesOn (motive := fun _ ↦ S) v
          (fun _ ↦ antimirovCompStep q.1) (fun _ ↦ antimirovStarStep q.1) :=
    Primrec.sumCasesOn Primrec.snd
      (primrec_antimirovPlusStep.comp (Primrec.fst.comp Primrec.fst)).to₂
      (h3.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have h1a : Primrec₂ fun (q : S × (α ⊕ Unit ⊕ Unit ⊕ Unit)) (a : α) ↦
      ((.char a, [.char a]) :: q.1 : S) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      ((primrec_regExpr_char.comp Primrec.snd).pair
        (Primrec.list_cons.comp (primrec_regExpr_char.comp Primrec.snd) (Primrec.const [])))
      (Primrec.fst.comp Primrec.fst)
  have h1 : Primrec fun q : S × (α ⊕ Unit ⊕ Unit ⊕ Unit) ↦
      Sum.casesOn (motive := fun _ ↦ S) q.2 (fun a ↦ (.char a, [.char a]) :: q.1) fun v ↦
        Sum.casesOn (motive := fun _ ↦ S) v (fun _ ↦ antimirovPlusStep q.1) fun w ↦
          Sum.casesOn (motive := fun _ ↦ S) w
            (fun _ ↦ antimirovCompStep q.1) (fun _ ↦ antimirovStarStep q.1) :=
    Primrec.sumCasesOn Primrec.snd h1a
      (h2.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have h0a : Primrec₂ fun (q : S × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit)) (_ : Unit) ↦
      (((1 : RegularExpression α), ([] : List (RegularExpression α))) :: q.1 : S) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      (Primrec.const ((1 : RegularExpression α), ([] : List (RegularExpression α))))
      (Primrec.fst.comp Primrec.fst)
  have h0 : Primrec fun q : S × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit) ↦
      Sum.casesOn (motive := fun _ ↦ S) q.2 (fun _ ↦ (1, []) :: q.1) fun v ↦
        Sum.casesOn (motive := fun _ ↦ S) v (fun a ↦ (.char a, [.char a]) :: q.1) fun w ↦
          Sum.casesOn (motive := fun _ ↦ S) w (fun _ ↦ antimirovPlusStep q.1) fun z ↦
            Sum.casesOn (motive := fun _ ↦ S) z
              (fun _ ↦ antimirovCompStep q.1) (fun _ ↦ antimirovStarStep q.1) :=
    Primrec.sumCasesOn Primrec.snd h0a
      (h1.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have hza : Primrec₂ fun (q : S × RegTok α) (_ : Unit) ↦
      (((0 : RegularExpression α), ([] : List (RegularExpression α))) :: q.1 : S) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      (Primrec.const ((0 : RegularExpression α), ([] : List (RegularExpression α))))
      (Primrec.fst.comp Primrec.fst)
  have hall := Primrec.sumCasesOn
    ((Primrec.of_equiv (β := RegTok α)).comp (Primrec.snd : Primrec fun q : S × RegTok α ↦ q.2))
    hza (h0.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  refine Primrec₂.mk (hall.of_eq fun ⟨stk, t⟩ ↦ ?_)
  cases t with
  | zero | epsilon | char => rfl
  | plus | comp => rcases stk with _ | ⟨hd₁, _ | ⟨hd₂, rest⟩⟩ <;> rfl
  | star => rcases stk with _ | ⟨hd₁, rest⟩ <;> rfl

/-- `antimirovExprs` is primitive recursive via a single RPN stack pass. -/
theorem primrec_antimirovExprs {α : Type*} [Primcodable α] : Primrec (@antimirovExprs α) := by
  have hrpn : Primrec fun r : RegularExpression α ↦ (regExprEquivRPN α r).1 :=
    (Primrec.subtype_val (hp := primrecPred_rpnValid)).comp
      (Primrec.of_equiv (β := RegularExpression α))
  have hstep : Primrec₂ fun (_ : RegularExpression α) (p : AntimirovStack α × RegTok α) ↦
      antimirovRPNStep p.1 p.2 :=
    (primrec₂_antimirovRPNStep.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hfold : Primrec fun r : RegularExpression α ↦ (RegTok.toRPN r).foldl antimirovRPNStep [] :=
    (Primrec.list_foldl hrpn (Primrec.const ([] : AntimirovStack α)) hstep).of_eq fun _ ↦ rfl
  have hextract : Primrec fun r : RegularExpression α ↦
      Option.casesOn (motive := fun _ ↦ List (RegularExpression α))
        ((RegTok.toRPN r).foldl antimirovRPNStep []).head? [] Prod.snd :=
    Primrec.option_casesOn (Primrec.list_head?.comp hfold) (Primrec.const [])
      (Primrec.snd.comp Primrec.snd).to₂
  refine hextract.of_eq fun r ↦ ?_
  rw [foldl_antimirovRPNStep_toRPN r []]
  rfl

/-- `antimirovBound` is primitive recursive. -/
theorem primrec_antimirovBound {α : Type*} [Primcodable α] : Primrec (@antimirovBound α) :=
  (primrec₂_regExpr_plus.comp (Primrec.const (1 : RegularExpression α))
    (primrec_sumRegExpr.comp primrec_antimirovExprs)).of_eq fun r ↦ (antimirovBound_def r).symm

theorem regExpr_map_zero {α β : Type*} (f : α → β) : (0 : RegularExpression α).map f = 0 := by rfl
theorem regExpr_map_one {α β : Type*} (f : α → β) : (1 : RegularExpression α).map f = 1 := by rfl
theorem regExpr_map_char {α β : Type*} (f : α → β) (a : α) :
    (RegularExpression.char a).map f = .char (f a) := by rfl
theorem regExpr_map_add {α β : Type*} (f : α → β) (p q : RegularExpression α) :
    (p + q).map f = p.map f + q.map f := by rfl
theorem regExpr_map_mul {α β : Type*} (f : α → β) (p q : RegularExpression α) :
    (p * q).map f = p.map f * q.map f := by rfl
theorem regExpr_map_star {α β : Type*} (f : α → β) (p : RegularExpression α) :
    p.star.map f = (p.map f).star := by rfl

theorem sumRegExpr_map {α β : Type*} (f : α → β) (rs : List (RegularExpression α)) :
    sumRegExpr (rs.map (RegularExpression.map f)) = (sumRegExpr rs).map f := by
  induction rs with
  | nil => simp [sumRegExpr_nil, regExpr_map_zero]
  | cons r rs ih => simp [sumRegExpr_cons, ih, regExpr_map_add]

/-- `antimirovExprs` commutes with `RegularExpression.map`. -/
theorem antimirovExprs_map {α β : Type*} (f : α → β) (r : RegularExpression α) :
    antimirovExprs (r.map f) = (antimirovExprs r).map (RegularExpression.map f) := by
  induction r with
  | zero =>
      change antimirovExprs ((0 : RegularExpression α).map f) =
        (antimirovExprs (0 : RegularExpression α)).map (RegularExpression.map f)
      rw [regExpr_map_zero, antimirovExprs_zero, antimirovExprs_zero, List.map_nil]
  | epsilon =>
      change antimirovExprs ((1 : RegularExpression α).map f) =
        (antimirovExprs (1 : RegularExpression α)).map (RegularExpression.map f)
      rw [regExpr_map_one, antimirovExprs_one, antimirovExprs_one, List.map_nil]
  | char a => rw [regExpr_map_char, antimirovExprs_char, antimirovExprs_char]; rfl
  | plus p q ihp ihq =>
      rw [RegularExpression.plus_def, regExpr_map_add, antimirovExprs_plus, antimirovExprs_plus,
        ihp, ihq, List.map_cons, List.map_append, regExpr_map_add]
  | comp p q ihp ihq =>
      rw [RegularExpression.comp_def, regExpr_map_mul, antimirovExprs_comp, antimirovExprs_comp,
        ihp, ihq, List.map_cons, List.map_append, List.map_map, List.map_map, regExpr_map_mul]
      rfl
  | star p ihp =>
      rw [regExpr_map_star, antimirovExprs_star, antimirovExprs_star, ihp, List.map_cons,
        List.map_map, List.map_map, regExpr_map_star]; rfl

/-- `antimirovBound` commutes with `RegularExpression.map`. -/
theorem antimirovBound_map {α β : Type*} (f : α → β) (r : RegularExpression α) :
    antimirovBound (r.map f) = (antimirovBound r).map f := by
  rw [antimirovBound_def, antimirovBound_def, antimirovExprs_map, sumRegExpr_map,
    regExpr_map_add, regExpr_map_one]

end AntimirovPrimrec

end Papers.arxiv_2411_15979
