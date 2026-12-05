module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.BinomialSemigroup
public import Mathlib.Computability.Primrec.List

import TauCeti.Computability.Primrec.List

/-!
# Primitive Recursive Binomial Gröbner and Colon Certificate Checkers

List-based binomial reduction, pure-binomial derivation chains, Buchberger Gröbner-basis
certificate checkers, `optionLex` colon-ideal slice checkers, and proofs that `IsCancelWitness`
and `NotCancelWitness` are primitive recursive (`Primrec`), using purely `ℕ` and `List` encodings.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

/-! ### 1. List-Based Binomial Arithmetic and Witness Predicates -/

/-- Componentwise divisibility test on `d`-entry exponent lists. -/
def listDivides (d : ℕ) (u e : List ℕ) : Bool :=
  (List.range d).all fun k ↦ decide (u.getD k 0 ≤ e.getD k 0)

/-- Single-rule rewrite `e - u + v` on `d`-entry exponent lists. -/
def listRewrite (d : ℕ) (e u v : List ℕ) : List ℕ :=
  (List.range d).map fun k ↦ e.getD k 0 - u.getD k 0 + v.getD k 0

/-- First applicable binomial rewrite step on `d`-entry exponent lists. -/
def listBinomStep (d : ℕ) (rules : List (List ℕ × List ℕ)) (e : List ℕ) : Option (List ℕ) :=
  (rules.find? fun p ↦ listDivides d p.1 e).map fun p ↦ listRewrite d e p.1 p.2

/-- Fueled binomial reduction on `d`-entry exponent lists. -/
def listBinomReduce (d fuel : ℕ) (rules : List (List ℕ × List ℕ)) (e : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ ↦ List ℕ) e (fun _ cur ↦ (listBinomStep d rules cur).getD cur) fuel

/-- Test whether no rule of `rules` divides `e` on the first `d` entries. -/
def isIrred (d : ℕ) (rules : List (List ℕ × List ℕ)) (e : List ℕ) : Bool :=
  rules.all fun p ↦ !listDivides d p.1 e

/-- Strict lexicographic comparison `v ≺ u` on the first `d` entries of `List ℕ`. -/
def lexLt (d : ℕ) (v u : List ℕ) : Bool :=
  match (List.range d).find? fun k ↦ decide (v.getD k 0 ≠ u.getD k 0) with
  | none => false
  | some k => decide (v.getD k 0 < u.getD k 0)

/-- The `i`-th standard basis vector of length `d`. -/
def unitVec (d i : ℕ) : List ℕ := (List.range d).map fun k ↦ if k = i then 1 else 0

/-- Componentwise sum of two `d`-entry exponent lists. -/
def listAdd (d : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range d).map fun k ↦ u.getD k 0 + v.getD k 0

/-- Boolean test whether at least one of the first `d` entries of `u` is nonzero. -/
def isNonZeroVec (d : ℕ) (u : List ℕ) : Bool :=
  (List.range d).any fun k ↦ decide (u.getD k 0 ≠ 0)

/-- One half `(u ⊔ other) - u + v` of the S-polynomial critical pair on `d`-entry lists. -/
def sPairSide (d : ℕ) (u other v : List ℕ) : List ℕ :=
  (List.range d).map fun k ↦ max (u.getD k 0) (other.getD k 0) - u.getD k 0 + v.getD k 0

/-- Single oriented monomial-multiple step between `d`-entry exponent lists using rule `r`. -/
def isRuleStep (d : ℕ) (r : List ℕ × List ℕ) (a b : List ℕ) : Bool :=
  listDivides d r.1 a && decide (listRewrite d a r.1 r.2 = b)

/-- Single symmetric binomial step between `d`-entry exponent lists from `P`. -/
def isOneStep (d : ℕ) (P : List (List ℕ × List ℕ)) (a b : List ℕ) : Bool :=
  P.any fun r ↦ isRuleStep d r a b || isRuleStep d (r.2, r.1) a b

/-- Verification of a finite derivation chain from `u` to `v` of `d`-entry vectors using `P`. -/
def isDerivChain (d : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ)
    (chain : List (List ℕ)) : Bool :=
  let endSt := chain.foldl
    (fun s w ↦ (w, s.2 && decide (w.length = d) && isOneStep d P s.1 w))
    (u, decide (u.length = d))
  endSt.2 && decide (endSt.1 = v)

/-- Filter `rels` to valid word pairs and convert them to `n`-entry exponent pairs. -/
def validPairsExpList (n : ℕ) (rels : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  (rels.filter fun p ↦ isValidWord n p.1 && isValidWord n p.2).map fun p ↦
    (wordCountExp n p.1, wordCountExp n p.2)

/-- Generators of the added-variable intersection ideal for variable `i < n` in `n + 1` vars. -/
def elimRules (n i : ℕ) (P : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  (0 :: unitVec n i, 1 :: unitVec n i) :: P.map fun p ↦ (1 :: p.1, 1 :: p.2)

/-- Extract the `t`-free slice divisible by `X_i` from `G_i` and divide out `X_i`. -/
def colonSlice (n i : ℕ) (G_i : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  (G_i.filter fun p ↦ decide (p.1.getD 0 0 = 0) && decide (p.2.getD 0 0 = 0) &&
    decide (1 ≤ p.1.getD (i + 1) 0) && decide (1 ≤ p.2.getD (i + 1) 0)).map fun p ↦
    ((List.range n).map fun j ↦ p.1.getD (j + 1) 0 - if j = i then 1 else 0,
     (List.range n).map fun j ↦ p.2.getD (j + 1) 0 - if j = i then 1 else 0)

/-- Check whether two `d`-entry vectors reduce to the same normal form under `G` within `fuel`. -/
def sameNormalForm (d fuel : ℕ) (G : List (List ℕ × List ℕ)) (a b : List ℕ) : Bool :=
  decide (listBinomReduce d fuel G a = listBinomReduce d fuel G b)

/-- Verify a Gröbner basis certificate `gCert` for `P` in `d` variables with budget `fuel`. -/
def checkGBCert (fuel d : ℕ) (P : List (List ℕ × List ℕ))
    (gCert : List ((List ℕ × List ℕ) × List (List ℕ))) : Bool :=
  let G := gCert.map Prod.fst
  gCert.all (fun e ↦ decide (e.1.1.length = d) && decide (e.1.2.length = d) &&
      lexLt d e.1.2 e.1.1 && isDerivChain d P e.1.1 e.1.2 e.2) &&
  P.all (fun p ↦ sameNormalForm d fuel G p.1 p.2) &&
  G.all fun p₁ ↦ G.all fun p₂ ↦
    sameNormalForm d fuel G (sPairSide d p₁.1 p₂.1 p₁.2) (sPairSide d p₂.1 p₁.1 p₂.2)

/-- Verify that every binomial in the colon slice `C` induces only nonzero relations in `G`. -/
def checkColonSlice (fuel n : ℕ) (G C : List (List ℕ × List ℕ)) : Bool :=
  C.all fun q ↦
    if isNonZeroVec n q.2 then sameNormalForm n fuel G q.1 q.2
    else (List.range n).all fun j ↦
      sameNormalForm n fuel G (listAdd n q.1 (unitVec n j)) (unitVec n j)

/-- Witness code type for cancellativity certificates. -/
abbrev CancelWitnessCode :=
  ℕ × List ((List ℕ × List ℕ) × List (List ℕ)) × List (List ((List ℕ × List ℕ) × List (List ℕ)))

/-- Witness code type for non-cancellativity certificates. -/
abbrev NotCancelWitnessCode :=
  ℕ × List ((List ℕ × List ℕ) × List (List ℕ)) × ℕ × List ℕ × List ℕ × List (List ℕ)

/-- Primitive recursive witness checker certifying cancellativity of
`commPresentedSemigroup p.1 p.2` from a code `w : ℕ` encoding `(fuel, gCert, elimCerts)`. -/
def IsCancelWitness (p : ℕ × List (List ℕ × List ℕ)) (w : ℕ) : Bool :=
  match Encodable.decode (α := CancelWitnessCode) w with
  | none => false
  | some (fuel, gCert, elimCerts) =>
    let n := p.1; let P := validPairsExpList n p.2; let G := gCert.map Prod.fst
    checkGBCert fuel n P gCert && decide (elimCerts.length = n) &&
    (List.range n).all fun i ↦
      let ec := elimCerts.getD i []
      checkGBCert fuel (n + 1) (elimRules n i P) ec &&
      checkColonSlice fuel n G (colonSlice n i (ec.map Prod.fst))

/-- Primitive recursive witness checker certifying non-cancellativity of
`commPresentedSemigroup p.1 p.2` from a code `w : ℕ` encoding `(fuel, gCert, i, α, β, eqChain)`. -/
def NotCancelWitness (p : ℕ × List (List ℕ × List ℕ)) (w : ℕ) : Bool :=
  match Encodable.decode (α := NotCancelWitnessCode) w with
  | none => false
  | some (fuel, gCert, i, α, β, eqChain) =>
    let n := p.1; let P := validPairsExpList n p.2; let G := gCert.map Prod.fst
    decide (i < n) && decide (α.length = n) && decide (β.length = n) &&
    isNonZeroVec n α && isNonZeroVec n β && checkGBCert fuel n P gCert &&
    isDerivChain n P (listAdd n (unitVec n i) α) (listAdd n (unitVec n i) β) eqChain &&
    isIrred n G (listBinomReduce n fuel G α) && isIrred n G (listBinomReduce n fuel G β) &&
    !sameNormalForm n fuel G α β

/-- Definitional unfolding of `listRewrite`. -/
lemma listRewrite_def (d : ℕ) (e u v : List ℕ) :
    listRewrite d e u v = (List.range d).map fun k ↦ e.getD k 0 - u.getD k 0 + v.getD k 0 := rfl

/-- Definitional unfolding of `listBinomStep`. -/
lemma listBinomStep_def (d : ℕ) (rules : List (List ℕ × List ℕ)) (e : List ℕ) :
    listBinomStep d rules e =
      (rules.find? fun p ↦ listDivides d p.1 e).map fun p ↦ listRewrite d e p.1 p.2 := rfl

/-- Definitional unfolding of `isIrred`. -/
lemma isIrred_def (d : ℕ) (rules : List (List ℕ × List ℕ)) (e : List ℕ) :
    isIrred d rules e = rules.all fun p ↦ !listDivides d p.1 e := rfl

/-- Definitional unfolding of `lexLt`. -/
lemma lexLt_def (d : ℕ) (v u : List ℕ) :
    lexLt d v u = match (List.range d).find? fun k ↦ decide (v.getD k 0 ≠ u.getD k 0) with
      | none => false
      | some k => decide (v.getD k 0 < u.getD k 0) := rfl

/-- Definitional unfolding of `unitVec`. -/
lemma unitVec_def (d i : ℕ) : unitVec d i = (List.range d).map fun k ↦ if k = i then 1 else 0 := rfl

/-- Definitional unfolding of `listAdd`. -/
lemma listAdd_def (d : ℕ) (u v : List ℕ) :
    listAdd d u v = (List.range d).map fun k ↦ u.getD k 0 + v.getD k 0 := rfl

/-- Definitional unfolding of `sPairSide`. -/
lemma sPairSide_def (d : ℕ) (u other v : List ℕ) : sPairSide d u other v =
    (List.range d).map fun k ↦ max (u.getD k 0) (other.getD k 0) - u.getD k 0 + v.getD k 0 := rfl

/-- Definitional unfolding of `elimRules`. -/
lemma elimRules_def (n i : ℕ) (P : List (List ℕ × List ℕ)) : elimRules n i P =
    (0 :: unitVec n i, 1 :: unitVec n i) :: P.map fun p ↦ (1 :: p.1, 1 :: p.2) := rfl

/-- Definitional unfolding of `colonSlice`. -/
lemma colonSlice_def (n i : ℕ) (G_i : List (List ℕ × List ℕ)) :
    colonSlice n i G_i =
      (G_i.filter fun p ↦ decide (p.1.getD 0 0 = 0) && decide (p.2.getD 0 0 = 0) &&
        decide (1 ≤ p.1.getD (i + 1) 0) && decide (1 ≤ p.2.getD (i + 1) 0)).map fun p ↦
        ((List.range n).map fun j ↦ p.1.getD (j + 1) 0 - if j = i then 1 else 0,
         (List.range n).map fun j ↦ p.2.getD (j + 1) 0 - if j = i then 1 else 0) := rfl

/-- Definitional unfolding of `sameNormalForm`. -/
lemma sameNormalForm_def (d fuel : ℕ) (G : List (List ℕ × List ℕ)) (a b : List ℕ) :
    sameNormalForm d fuel G a b =
      decide (listBinomReduce d fuel G a = listBinomReduce d fuel G b) := rfl

/-- Definitional unfolding of `checkGBCert`. -/
lemma checkGBCert_def (fuel d : ℕ) (P : List (List ℕ × List ℕ))
    (gCert : List ((List ℕ × List ℕ) × List (List ℕ))) :
    checkGBCert fuel d P gCert =
      (let G := gCert.map Prod.fst
       gCert.all (fun e ↦ decide (e.1.1.length = d) && decide (e.1.2.length = d) &&
           lexLt d e.1.2 e.1.1 && isDerivChain d P e.1.1 e.1.2 e.2) &&
       P.all (fun p ↦ sameNormalForm d fuel G p.1 p.2) &&
       G.all fun p₁ ↦ G.all fun p₂ ↦
         sameNormalForm d fuel G (sPairSide d p₁.1 p₂.1 p₁.2) (sPairSide d p₂.1 p₁.1 p₂.2)) := rfl

/-- Definitional unfolding of `checkColonSlice`. -/
lemma checkColonSlice_def (fuel n : ℕ) (G C : List (List ℕ × List ℕ)) :
    checkColonSlice fuel n G C = C.all fun q ↦
      if isNonZeroVec n q.2 then sameNormalForm n fuel G q.1 q.2
      else (List.range n).all fun j ↦
        sameNormalForm n fuel G (listAdd n q.1 (unitVec n j)) (unitVec n j) := rfl

/-- Definitional unfolding of `IsCancelWitness`. -/
lemma isCancelWitness_def (p : ℕ × List (List ℕ × List ℕ)) (w : ℕ) :
    IsCancelWitness p w = match Encodable.decode (α := CancelWitnessCode) w with
      | none => false
      | some (fuel, gCert, elimCerts) =>
        let n := p.1; let P := validPairsExpList n p.2; let G := gCert.map Prod.fst
        checkGBCert fuel n P gCert && decide (elimCerts.length = n) &&
        (List.range n).all fun i ↦
          let ec := elimCerts.getD i []
          checkGBCert fuel (n + 1) (elimRules n i P) ec &&
          checkColonSlice fuel n G (colonSlice n i (ec.map Prod.fst)) := rfl

/-- Definitional unfolding of `NotCancelWitness`. -/
lemma notCancelWitness_def (p : ℕ × List (List ℕ × List ℕ)) (w : ℕ) :
    NotCancelWitness p w = match Encodable.decode (α := NotCancelWitnessCode) w with
      | none => false
      | some (fuel, gCert, i, α, β, eqChain) =>
        let n := p.1; let P := validPairsExpList n p.2; let G := gCert.map Prod.fst
        decide (i < n) && decide (α.length = n) && decide (β.length = n) &&
        isNonZeroVec n α && isNonZeroVec n β && checkGBCert fuel n P gCert &&
        isDerivChain n P (listAdd n (unitVec n i) α) (listAdd n (unitVec n i) β) eqChain &&
        isIrred n G (listBinomReduce n fuel G α) && isIrred n G (listBinomReduce n fuel G β) &&
        !sameNormalForm n fuel G α β := rfl

/-! ### 2. Primitive Recursiveness of the Witness Checkers -/

section PrimrecCheckers
open Primrec

private lemma pr_any {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).any (fun b ↦ p (a, b))) :=
  (list_foldr hf (const false)
    (Primrec.or.comp (hp.comp (pair fst (fst.comp snd))) (snd.comp snd)).to₂).of_eq fun a ↦ by
      induction (f a) with | nil => rfl | cons b l ih => simp [ih]

private lemma pr_all {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).all (fun b ↦ p (a, b))) :=
  (Primrec.not.comp (pr_any hf (Primrec.not.comp hp))).of_eq fun a ↦ by
    induction (f a) with | nil => rfl | cons b l ih => simp [ih]

private lemma pr_filter {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).filter (fun b ↦ p (a, b))) :=
  (list_flatMap hf (Primrec.ite (Primrec.eq.comp hp (const true)) (list_cons.comp snd (const []))
    (const [])).to₂).of_eq fun a ↦ by
      induction (f a) with | nil => simp | cons b l ih => cases h : p (a, b) <;> simp [h, ih]

private lemma pr_rMap {α β : Type*} [Primcodable α] [Primcodable β] {d : α → ℕ}
    {f : α × ℕ → β} (hd : Primrec d) (hf : Primrec f) :
    Primrec (fun a ↦ (List.range (d a)).map (fun k ↦ f (a, k))) :=
  list_map (list_range.comp hd) (Primrec₂.mk (f := fun a k ↦ f (a, k)) hf)

private lemma pr_g0 {α : Type*} [Primcodable α] {l : α → List ℕ} {k : α → ℕ}
    (hl : Primrec l) (hk : Primrec k) : Primrec (fun a ↦ (l a).getD (k a) 0) :=
  (list_getD 0).comp hl hk

private lemma pr_div : Primrec (fun q : ℕ × List ℕ × List ℕ ↦ listDivides q.1 q.2.1 q.2.2) :=
  pr_all (p := fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦
      decide (r.1.2.1.getD r.2 0 ≤ r.1.2.2.getD r.2 0)) (list_range.comp fst)
    (nat_le.comp (pr_g0 (fst.comp (snd.comp fst)) snd) (pr_g0 (snd.comp (snd.comp fst)) snd)).decide

private lemma pr_rew :
    Primrec (fun q : ℕ × List ℕ × List ℕ × List ℕ ↦ listRewrite q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  pr_rMap (f := fun r : (ℕ × List ℕ × List ℕ × List ℕ) × ℕ ↦
      r.1.2.1.getD r.2 0 - r.1.2.2.1.getD r.2 0 + r.1.2.2.2.getD r.2 0) fst <|
    nat_add.comp (nat_sub.comp (pr_g0 (fst.comp (snd.comp fst)) snd)
      (pr_g0 (fst.comp (snd.comp (snd.comp fst))) snd))
      (pr_g0 (snd.comp (snd.comp (snd.comp fst))) snd)

private lemma pr_red : Primrec (fun q : ((ℕ × ℕ) × List (List ℕ × List ℕ)) × List ℕ ↦
    listBinomReduce q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let S := (ℕ × List (List ℕ × List ℕ)) × List ℕ
  have hs : Primrec (fun q : S ↦ listBinomStep q.1.1 q.1.2 q.2) :=
    option_map (list_find? (snd.comp fst) <|
      Primrec₂.mk (f := fun (q : S) (p : List ℕ × List ℕ) ↦ listDivides q.1.1 p.1 q.2) <|
        pr_div.comp (pair (fst.comp (fst.comp fst)) (pair (fst.comp snd) (snd.comp fst)))) <|
      Primrec₂.mk (f := fun (q : S) (p : List ℕ × List ℕ) ↦ listRewrite q.1.1 q.2 p.1 p.2) <|
        pr_rew.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd))
  let Q := ((ℕ × ℕ) × List (List ℕ × List ℕ)) × List ℕ
  exact nat_rec' (snd.comp (fst.comp fst)) snd <|
    Primrec₂.mk (f := fun (q : Q) (p : ℕ × List ℕ) ↦ (listBinomStep q.1.1.1 q.1.2 p.2).getD p.2) <|
      option_getD.comp (hs.comp (pair (pair (fst.comp (fst.comp (fst.comp fst)))
        (snd.comp (fst.comp fst))) (snd.comp snd))) (snd.comp snd)

private lemma pr_uvec : Primrec₂ unitVec :=
  Primrec₂.mk <| pr_rMap (f := fun r : (ℕ × ℕ) × ℕ ↦ if r.2 = r.1.2 then 1 else 0) fst <|
    ite (Primrec.eq.comp snd (snd.comp fst)) (const 1) (const 0)

private lemma pr_add : Primrec (fun q : ℕ × List ℕ × List ℕ ↦ listAdd q.1 q.2.1 q.2.2) :=
  pr_rMap (f := fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦
      r.1.2.1.getD r.2 0 + r.1.2.2.getD r.2 0) fst <|
    nat_add.comp (pr_g0 (fst.comp (snd.comp fst)) snd) (pr_g0 (snd.comp (snd.comp fst)) snd)

private lemma pr_nz : Primrec₂ isNonZeroVec :=
  Primrec₂.mk <| pr_any (p := fun r : (ℕ × List ℕ) × ℕ ↦ decide (r.1.2.getD r.2 0 ≠ 0))
    (list_range.comp fst) <| Primrec.not.comp <| Primrec.beq.comp (pr_g0 (snd.comp fst) snd)
      (const 0)

private lemma pr_chain :
    Primrec (fun q : (ℕ × List (List ℕ × List ℕ)) × (List ℕ × List ℕ × List (List ℕ)) ↦
      isDerivChain q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) := by
  let Z := ((ℕ × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)
  have hd : Primrec (fun z : Z ↦ z.1.1.1) := fst.comp (fst.comp fst)
  have ha : Primrec (fun z : Z ↦ z.1.2.1) := fst.comp (snd.comp fst)
  have hb : Primrec (fun z : Z ↦ z.1.2.2) := snd.comp (snd.comp fst)
  have h1s : Primrec (fun x : (ℕ × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) ↦
      isOneStep x.1.1 x.1.2 x.2.1 x.2.2) :=
    pr_any (p := fun z : Z ↦ isRuleStep z.1.1.1 z.2 z.1.2.1 z.1.2.2 ||
        isRuleStep z.1.1.1 (z.2.2, z.2.1) z.1.2.1 z.1.2.2) (snd.comp fst) <| Primrec.or.comp
      (Primrec.and.comp (pr_div.comp (pair hd (pair (fst.comp snd) ha)))
        (Primrec.beq.comp (pr_rew.comp (pair hd (pair ha snd))) hb))
      (Primrec.and.comp (pr_div.comp (pair hd (pair (snd.comp snd) ha)))
        (Primrec.beq.comp
          (pr_rew.comp (pair hd (pair ha (pair (snd.comp snd) (fst.comp snd))))) hb))
  let Q := (ℕ × List (List ℕ × List ℕ)) × (List ℕ × List ℕ × List (List ℕ))
  have hend := list_foldl (snd.comp (snd.comp snd))
    (pair (fst.comp snd) (Primrec.beq.comp (list_length.comp (fst.comp snd)) (fst.comp fst))) <|
    Primrec₂.mk (f := fun (q : Q) (p : (List ℕ × Bool) × List ℕ) ↦
      (p.2, p.1.2 && decide (p.2.length = q.1.1) && isOneStep q.1.1 q.1.2 p.1.1 p.2)) <|
      pair (snd.comp snd) <| Primrec.and.comp (Primrec.and.comp (snd.comp (fst.comp snd))
        (Primrec.beq.comp (list_length.comp (snd.comp snd)) (fst.comp (fst.comp fst))))
        (h1s.comp (pair (fst.comp fst) (pair (fst.comp (fst.comp snd)) (snd.comp snd))))
  exact Primrec.and.comp (snd.comp hend)
    (Primrec.beq.comp (fst.comp hend) (fst.comp (snd.comp snd)))

private lemma pr_vpel :
    Primrec (fun p : ℕ × List (List ℕ × List ℕ) ↦ validPairsExpList p.1 p.2) := by
  have hv : Primrec₂ isValidWord := Primrec₂.mk <| Primrec.and.comp
    ((Primrec.not.comp (Primrec.beq.comp (list_length.comp snd) (const 0))).of_eq fun q ↦ by
      cases q.2 <;> rfl)
    (pr_all (p := fun r : (ℕ × List ℕ) × ℕ ↦ decide (r.2 < r.1.1)) snd
      (nat_lt.comp snd (fst.comp fst)).decide)
  have hw : Primrec₂ wordCountExp := Primrec₂.mk <|
    pr_rMap (f := fun r : (ℕ × List ℕ) × ℕ ↦ r.1.2.count r.2) fst <|
      (list_length.comp (pr_filter (p := fun z : ((ℕ × List ℕ) × ℕ) × ℕ ↦ z.2 == z.1.2)
        (snd.comp fst) (Primrec.beq.comp snd (snd.comp fst)))).of_eq fun _ ↦ by
          simp [List.count, List.countP_eq_length_filter]
  exact list_map (pr_filter (p := fun r : (ℕ × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) ↦
      isValidWord r.1.1 r.2.1 && isValidWord r.1.1 r.2.2) snd <|
    Primrec.and.comp (hv.comp (fst.comp fst) (fst.comp snd))
      (hv.comp (fst.comp fst) (snd.comp snd))) <|
    Primrec₂.mk (f := fun (q : ℕ × List (List ℕ × List ℕ)) (p : List ℕ × List ℕ) ↦
      (wordCountExp q.1 p.1, wordCountExp q.1 p.2)) <|
      pair (hw.comp (fst.comp fst) (fst.comp snd)) (hw.comp (fst.comp fst) (snd.comp snd))

private lemma pr_snf :
    Primrec (fun q : ((ℕ × ℕ) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) ↦
      sameNormalForm q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) :=
  Primrec.beq.comp (pr_red.comp (pair fst (fst.comp snd))) (pr_red.comp (pair fst (snd.comp snd)))

private lemma pr_gb : Primrec (fun q : (ℕ × ℕ) × List (List ℕ × List ℕ) ×
    List ((List ℕ × List ℕ) × List (List ℕ)) ↦ checkGBCert q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hlex : Primrec (fun q : ℕ × List ℕ × List ℕ ↦ lexLt q.1 q.2.1 q.2.2) := by
    let Q := ℕ × List ℕ × List ℕ
    have ha := pr_g0 (α := Q × ℕ) (fst.comp (snd.comp fst)) snd
    have hb := pr_g0 (α := Q × ℕ) (snd.comp (snd.comp fst)) snd
    refine (option_casesOn (list_find? (list_range.comp fst) <|
      Primrec₂.mk (f := fun (q : Q) (k : ℕ) ↦ decide (q.2.1.getD k 0 ≠ q.2.2.getD k 0)) <|
        Primrec.not.comp (Primrec.beq.comp ha hb)) (const false)
      (Primrec₂.mk (f := fun (q : Q) (k : ℕ) ↦ decide (q.2.1.getD k 0 < q.2.2.getD k 0))
        (nat_lt.comp ha hb).decide)).of_eq fun q ↦ by
      dsimp only [lexLt]
      cases (List.range q.1).find? (fun k ↦ decide (q.2.1.getD k 0 ≠ q.2.2.getD k 0)) <;> rfl
  have hsp : Primrec (fun q : ℕ × List ℕ × List ℕ × List ℕ ↦
      sPairSide q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    pr_rMap (f := fun r : (ℕ × List ℕ × List ℕ × List ℕ) × ℕ ↦
        max (r.1.2.1.getD r.2 0) (r.1.2.2.1.getD r.2 0) - r.1.2.1.getD r.2 0 +
          r.1.2.2.2.getD r.2 0)
      fst <| nat_add.comp (nat_sub.comp (nat_max.comp (pr_g0 (fst.comp (snd.comp fst)) snd)
        (pr_g0 (fst.comp (snd.comp (snd.comp fst))) snd)) (pr_g0 (fst.comp (snd.comp fst)) snd))
        (pr_g0 (snd.comp (snd.comp (snd.comp fst))) snd)
  let Q := (ℕ × ℕ) × List (List ℕ × List ℕ) × List ((List ℕ × List ℕ) × List (List ℕ))
  let C := (ℕ × ℕ) × List (List ℕ × List ℕ)
  let Y := (C × (List ℕ × List ℕ)) × (List ℕ × List ℕ)
  have hctx : Primrec (fun q : Q ↦ ((q.1.2, q.1.1), q.2.2.map Prod.fst)) :=
    pair (pair (snd.comp fst) (fst.comp fst)) (list_map (snd.comp snd) (fst.comp snd).to₂)
  have h1 := pr_all (p := fun r : Q × ((List ℕ × List ℕ) × List (List ℕ)) ↦
      decide (r.2.1.1.length = r.1.1.2) && decide (r.2.1.2.length = r.1.1.2) &&
      lexLt r.1.1.2 r.2.1.2 r.2.1.1 && isDerivChain r.1.1.2 r.1.2.1 r.2.1.1 r.2.1.2 r.2.2)
    (snd.comp snd) <| Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.beq.comp (list_length.comp (fst.comp (fst.comp snd))) (snd.comp (fst.comp fst)))
      (Primrec.beq.comp (list_length.comp (snd.comp (fst.comp snd))) (snd.comp (fst.comp fst))))
      (hlex.comp (pair (snd.comp (fst.comp fst))
        (pair (snd.comp (fst.comp snd)) (fst.comp (fst.comp snd))))))
      (pr_chain.comp (pair (pair (snd.comp (fst.comp fst)) (fst.comp (snd.comp fst)))
        (pair (fst.comp (fst.comp snd)) (pair (snd.comp (fst.comp snd)) (snd.comp snd)))))
  have h2 := (pr_all (p := fun r : (C × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) ↦
      sameNormalForm r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2.1 r.2.2) snd <|
    pr_snf.comp (pair (fst.comp fst) snd)).comp (pair hctx (fst.comp snd))
  have h3 := (pr_all (p := fun r : C × (List ℕ × List ℕ) ↦ r.1.2.all fun p₂ ↦
      sameNormalForm r.1.1.1 r.1.1.2 r.1.2 (sPairSide r.1.1.1 r.2.1 p₂.1 r.2.2)
        (sPairSide r.1.1.1 p₂.1 r.2.1 p₂.2)) snd <|
    pr_all (p := fun y : Y ↦ sameNormalForm y.1.1.1.1 y.1.1.1.2 y.1.1.2
        (sPairSide y.1.1.1.1 y.1.2.1 y.2.1 y.1.2.2)
        (sPairSide y.1.1.1.1 y.2.1 y.1.2.1 y.2.2)) (snd.comp fst) <|
      pr_snf.comp (pair (fst.comp fst) <| pair
        (hsp.comp (pair (fst.comp (fst.comp (fst.comp fst)))
          (pair (fst.comp (snd.comp fst)) (pair (fst.comp snd) (snd.comp (snd.comp fst))))))
        (hsp.comp (pair (fst.comp (fst.comp (fst.comp fst)))
          (pair (fst.comp snd) (pair (fst.comp (snd.comp fst)) (snd.comp snd))))))).comp hctx
  exact (Primrec.and.comp (Primrec.and.comp h1 h2) h3).of_eq fun _ ↦ rfl

/-- `IsCancelWitness` is primitive recursive on `(ℕ × List (List ℕ × List ℕ)) × ℕ`. -/
theorem primrec_isCancelWitness :
    Primrec (fun x : (ℕ × List (List ℕ × List ℕ)) × ℕ ↦ IsCancelWitness x.1 x.2) := by
  let ER := (ℕ × ℕ) × List (List ℕ × List ℕ)
  have helim : Primrec (fun q : ER ↦ elimRules q.1.1 q.1.2 q.2) :=
    let huv := pr_uvec.comp (fst.comp fst) (snd.comp fst)
    list_cons.comp (pair (list_cons.comp (const 0) huv) (list_cons.comp (const 1) huv)) <|
      list_map (g := fun (_ : ER) (p : List ℕ × List ℕ) ↦ (1 :: p.1, 1 :: p.2)) snd <|
        Primrec₂.mk <| pair (list_cons.comp (const 1) (fst.comp snd))
          (list_cons.comp (const 1) (snd.comp snd))
  let U := ER × (List ℕ × List ℕ)
  have hsub (sel : U → List ℕ) (hsel : Primrec sel) : Primrec (fun u : U ↦
      (List.range u.1.1.1).map fun j ↦ (sel u).getD (j + 1) 0 - if j = u.1.1.2 then 1 else 0) :=
    pr_rMap (f := fun v : U × ℕ ↦ (sel v.1).getD (v.2 + 1) 0 - if v.2 = v.1.1.1.2 then 1 else 0)
      (fst.comp (fst.comp fst)) <| nat_sub.comp (pr_g0 (hsel.comp fst) (nat_add.comp snd (const 1)))
        (ite (Primrec.eq.comp snd (snd.comp (fst.comp (fst.comp fst)))) (const 1) (const 0))
  have hcol : Primrec (fun q : ER ↦ colonSlice q.1.1 q.1.2 q.2) :=
    let hi1 : Primrec (fun r : U ↦ r.1.1.2 + 1) := nat_add.comp (snd.comp (fst.comp fst)) (const 1)
    list_map (pr_filter (p := fun r : U ↦ decide (r.2.1.getD 0 0 = 0) &&
        decide (r.2.2.getD 0 0 = 0) && decide (1 ≤ r.2.1.getD (r.1.1.2 + 1) 0) &&
        decide (1 ≤ r.2.2.getD (r.1.1.2 + 1) 0)) snd <|
      Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.beq.comp (pr_g0 (fst.comp snd) (const 0)) (const 0))
        (Primrec.beq.comp (pr_g0 (snd.comp snd) (const 0)) (const 0)))
        (nat_le.comp (const 1) (pr_g0 (fst.comp snd) hi1)).decide)
        (nat_le.comp (const 1) (pr_g0 (snd.comp snd) hi1)).decide) <|
      Primrec₂.mk (f := fun (q : ER) (p : List ℕ × List ℕ) ↦
        ((List.range q.1.1).map fun j ↦ p.1.getD (j + 1) 0 - if j = q.1.2 then 1 else 0,
         (List.range q.1.1).map fun j ↦ p.2.getD (j + 1) 0 - if j = q.1.2 then 1 else 0)) <|
        pair (hsub (fun u ↦ u.2.1) (fst.comp snd)) (hsub (fun u ↦ u.2.2) (snd.comp snd))
  let CU := ((ℕ × ℕ) × List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)
  have hcs : Primrec (fun q : (ℕ × ℕ) × List (List ℕ × List ℕ) × List (List ℕ × List ℕ) ↦
      checkColonSlice q.1.1 q.1.2 q.2.1 q.2.2) :=
    let hn : Primrec (fun u : CU ↦ u.1.1.2) := snd.comp (fst.comp fst)
    let hctx : Primrec (fun u : CU ↦ ((u.1.1.2, u.1.1.1), u.1.2.1)) :=
      pair (pair hn (fst.comp (fst.comp fst))) (fst.comp (snd.comp fst))
    let huv : Primrec (fun v : CU × ℕ ↦ unitVec v.1.1.1.2 v.2) := pr_uvec.comp (hn.comp fst) snd
    pr_all (snd.comp snd) <|
      ite (Primrec.eq.comp (pr_nz.comp hn (snd.comp snd)) (const true))
        (pr_snf.comp (pair hctx snd))
        (pr_all (p := fun v : CU × ℕ ↦ sameNormalForm v.1.1.1.2 v.1.1.1.1 v.1.1.2.1
            (listAdd v.1.1.1.2 v.1.2.1 (unitVec v.1.1.1.2 v.2)) (unitVec v.1.1.1.2 v.2))
          (list_range.comp hn) <| pr_snf.comp (pair (hctx.comp fst)
            (pair (pr_add.comp (pair (hn.comp fst) (pair (fst.comp (snd.comp fst)) huv))) huv)))
  let W := ((ℕ × List (List ℕ × List ℕ)) × ℕ) × CancelWitnessCode
  have hn : Primrec (fun w : W ↦ w.1.1.1) := fst.comp (fst.comp fst)
  have hP : Primrec (fun w : W ↦ validPairsExpList w.1.1.1 w.1.1.2) := pr_vpel.comp (fst.comp fst)
  have hfuel : Primrec (fun w : W ↦ w.2.1) := fst.comp snd
  have hgCert : Primrec (fun w : W ↦ w.2.2.1) := fst.comp (snd.comp snd)
  have helims : Primrec (fun w : W ↦ w.2.2.2) := snd.comp (snd.comp snd)
  have hec : Primrec (fun y : W × ℕ ↦ y.1.2.2.2.getD y.2 []) :=
    (list_getD []).comp (helims.comp fst) snd
  have hbody := Primrec.and.comp (Primrec.and.comp
    (pr_gb.comp (pair (pair hfuel hn) (pair hP hgCert)))
    (Primrec.beq.comp (list_length.comp helims) hn))
    (pr_all (p := fun y : W × ℕ ↦
        checkGBCert y.1.2.1 (y.1.1.1.1 + 1)
          (elimRules y.1.1.1.1 y.2 (validPairsExpList y.1.1.1.1 y.1.1.1.2))
          (y.1.2.2.2.getD y.2 []) &&
        checkColonSlice y.1.2.1 y.1.1.1.1 (y.1.2.2.1.map Prod.fst)
          (colonSlice y.1.1.1.1 y.2 ((y.1.2.2.2.getD y.2 []).map Prod.fst)))
      (list_range.comp hn) <|
      Primrec.and.comp
        (pr_gb.comp (pair (pair (hfuel.comp fst) (nat_add.comp (hn.comp fst) (const 1)))
          (pair (helim.comp (pair (pair (hn.comp fst) snd) (hP.comp fst))) hec)))
        (hcs.comp (pair (pair (hfuel.comp fst) (hn.comp fst))
          (pair ((list_map hgCert (fst.comp snd).to₂).comp fst)
            (hcol.comp (pair (pair (hn.comp fst) snd) (list_map hec (fst.comp snd).to₂)))))))
  refine (option_casesOn (Primrec.decode.comp snd) (const false) hbody.to₂).of_eq fun x ↦ ?_
  dsimp only [IsCancelWitness]; cases Encodable.decode (α := CancelWitnessCode) x.2 <;> rfl

/-- `NotCancelWitness` is primitive recursive on `(ℕ × List (List ℕ × List ℕ)) × ℕ`. -/
theorem primrec_notCancelWitness :
    Primrec (fun x : (ℕ × List (List ℕ × List ℕ)) × ℕ ↦ NotCancelWitness x.1 x.2) := by
  have hirr :
      Primrec (fun q : (ℕ × List (List ℕ × List ℕ)) × List ℕ ↦ isIrred q.1.1 q.1.2 q.2) :=
    pr_all (p := fun r : ((ℕ × List (List ℕ × List ℕ)) × List ℕ) × (List ℕ × List ℕ) ↦
        !listDivides r.1.1.1 r.2.1 r.1.2) (snd.comp fst) <|
      Primrec.not.comp <|
        pr_div.comp (pair (fst.comp (fst.comp fst)) (pair (fst.comp snd) (snd.comp fst)))
  let W := ((ℕ × List (List ℕ × List ℕ)) × ℕ) × NotCancelWitnessCode
  have hn : Primrec (fun w : W ↦ w.1.1.1) := fst.comp (fst.comp fst)
  have hP : Primrec (fun w : W ↦ validPairsExpList w.1.1.1 w.1.1.2) := pr_vpel.comp (fst.comp fst)
  have hfuel : Primrec (fun w : W ↦ w.2.1) := fst.comp snd
  have hgCert : Primrec (fun w : W ↦ w.2.2.1) := fst.comp (snd.comp snd)
  have hi : Primrec (fun w : W ↦ w.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hα : Primrec (fun w : W ↦ w.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hβ : Primrec (fun w : W ↦ w.2.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have hch : Primrec (fun w : W ↦ w.2.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have hG : Primrec (fun w : W ↦ w.2.2.1.map Prod.fst) := list_map hgCert (fst.comp snd).to₂
  have hctx : Primrec (fun w : W ↦ ((w.1.1.1, w.2.1), w.2.2.1.map Prod.fst)) :=
    pair (pair hn hfuel) hG
  have hei : Primrec (fun w : W ↦ unitVec w.1.1.1 w.2.2.2.1) := pr_uvec.comp hn hi
  have hbody := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.comp hi hn).decide (Primrec.beq.comp (list_length.comp hα) hn))
      (Primrec.beq.comp (list_length.comp hβ) hn))
      (pr_nz.comp hn hα)) (pr_nz.comp hn hβ))
      (pr_gb.comp (pair (pair hfuel hn) (pair hP hgCert))))
      (pr_chain.comp (pair (pair hn hP) (pair (pr_add.comp (pair hn (pair hei hα)))
        (pair (pr_add.comp (pair hn (pair hei hβ))) hch)))))
      (hirr.comp (pair (pair hn hG) (pr_red.comp (pair hctx hα)))))
      (hirr.comp (pair (pair hn hG) (pr_red.comp (pair hctx hβ)))))
      (Primrec.not.comp (pr_snf.comp (pair hctx (pair hα hβ))))
  refine (option_casesOn (Primrec.decode.comp snd) (const false) hbody.to₂).of_eq fun x ↦ ?_
  dsimp only [NotCancelWitness]; cases Encodable.decode (α := NotCancelWitnessCode) x.2 <;> rfl

end PrimrecCheckers

/-! ### 3. Correspondence with `Fin d →₀ ℕ` Exponent Vectors and `PureBinomialEquiv` -/

section ExpCorrespondence
open MvPolynomial

/-- Convert a finitely supported exponent vector `e : Fin d →₀ ℕ` to a `d`-entry `List ℕ`. -/
def expToList (d : ℕ) (e : Fin d →₀ ℕ) : List ℕ :=
  (List.range d).map fun k ↦ if h : k < d then e ⟨k, h⟩ else 0

/-- Definitional unfolding of `expToList`. -/
lemma expToList_def (d : ℕ) (e : Fin d →₀ ℕ) :
    expToList d e = (List.range d).map fun k ↦ if h : k < d then e ⟨k, h⟩ else 0 := rfl

/-- Set of `Fin d →₀ ℕ` exponent pairs encoded by a list `P` of `List ℕ` pairs. -/
noncomputable def listPairSet (d : ℕ) (P : List (List ℕ × List ℕ)) :
    Set ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) :=
  { q | ∃ p ∈ P, q = (listToExp d p.1, listToExp d p.2) }

/-- Definitional unfolding of `listPairSet`. -/
lemma listPairSet_def (d : ℕ) (P : List (List ℕ × List ℕ)) :
    listPairSet d P = { q | ∃ p ∈ P, q = (listToExp d p.1, listToExp d p.2) } := rfl

/-- Round-trip identity `listToExp d (expToList d e) = e`. -/
lemma listToExp_expToList {d : ℕ} (e : Fin d →₀ ℕ) : listToExp d (expToList d e) = e := by
  ext i; simp [listToExp_def, expToList]

/-- Round-trip identity `expToList d (listToExp d u) = u` for lists of length `d`. -/
lemma expToList_listToExp {d : ℕ} {u : List ℕ} (hu : u.length = d) :
    expToList d (listToExp d u) = u :=
  List.ext_getElem (by simp [expToList, hu]) fun _ _ hk2 ↦ by
    simp [expToList, listToExp_def, List.getD_eq_getElem?_getD, hk2, hu ▸ hk2]

/-- Injectivity of `listToExp d` on lists of length `d`. -/
lemma listToExp_eq_iff {d : ℕ} {u v : List ℕ} (hu : u.length = d) (hv : v.length = d) :
    listToExp d u = listToExp d v ↔ u = v :=
  ⟨fun h ↦ by rw [← expToList_listToExp hu, h, expToList_listToExp hv], congrArg _⟩

/-- Characterization of `listDivides d u e = true` via `Fin d` coordinates. -/
lemma listDivides_eq_true_iff {d : ℕ} {u e : List ℕ} :
    listDivides d u e = true ↔ ∀ i : Fin d, u.getD i.1 0 ≤ e.getD i.1 0 := by
  simp only [listDivides, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h i ↦ h i.1 i.2, fun h k hk ↦ h ⟨k, hk⟩⟩

/-- `unitVec d i` decodes to the single-generator exponent vector `Finsupp.single i 1`. -/
lemma listToExp_unitVec {d : ℕ} (i : Fin d) :
    listToExp d (unitVec d i.1) = Finsupp.single i 1 := by
  ext j; simp [listToExp_def, unitVec, Finsupp.single_apply, Fin.ext_iff, eq_comm]

/-- `listAdd d u v` decodes to addition in `Fin d →₀ ℕ`. -/
lemma listToExp_listAdd {d : ℕ} (u v : List ℕ) :
    listToExp d (listAdd d u v) = listToExp d u + listToExp d v := by
  ext i; simp [listToExp_def, listAdd]

/-- `isNonZeroVec d u = true` iff `listToExp d u ≠ 0`. -/
lemma isNonZeroVec_iff {d : ℕ} {u : List ℕ} :
    isNonZeroVec d u = true ↔ listToExp d u ≠ 0 := by
  simp only [isNonZeroVec, List.any_eq_true, List.mem_range, decide_eq_true_eq, ne_eq,
    Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply, not_forall, listToExp_def,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  exact ⟨fun ⟨k, hk, hne⟩ ↦ ⟨⟨k, hk⟩, hne⟩, fun ⟨i, hne⟩ ↦ ⟨i.1, i.2, hne⟩⟩

/-- `listBinomReduce d fuel G e` preserves length `d`. -/
lemma listBinomReduce_length {d fuel : ℕ} {G : List (List ℕ × List ℕ)} {e : List ℕ}
    (he : e.length = d) : (listBinomReduce d fuel G e).length = d := by
  induction fuel with
  | zero => exact he
  | succ f ih =>
    let cur := listBinomReduce d f G e
    change ((listBinomStep d G cur).getD cur).length = d
    cases h : listBinomStep d G cur with
    | none => exact ih
    | some _ => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp [listRewrite]

/-- `validPairsExpList n rels` decodes to `validExpRels n rels`. -/
lemma listPairSet_validPairsExpList (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    listPairSet n (validPairsExpList n rels) = validExpRels n rels := by
  ext q; rw [mem_validExpRels_iff]
  simp [listPairSet, validPairsExpList, Bool.and_eq_true, and_assoc]

/-- Soundness of `isDerivChain` with respect to `PureBinomialEquiv`. -/
lemma isDerivChain_sound {d : ℕ} {P : List (List ℕ × List ℕ)} {u v : List ℕ} {ch : List (List ℕ)}
    (h : isDerivChain d P u v ch = true) :
    PureBinomialEquiv (listPairSet d P) (listToExp d u) (listToExp d v) := by
  have h1s (a b : List ℕ) (hs : isOneStep d P a b = true) :
      PureBinomialStep (listPairSet d P) (listToExp d a) (listToExp d b) := by
    simp only [isOneStep, isRuleStep, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hs
    have hdir (x y : List ℕ) (hdiv : listDivides d x a = true) (hrew : listRewrite d a x y = b) :
        listToExp d a = (listToExp d a - listToExp d x) + listToExp d x ∧
          listToExp d b = (listToExp d a - listToExp d x) + listToExp d y :=
      ⟨(tsub_add_cancel_of_le (listDivides_eq_true_iff.1 hdiv)).symm,
        by rw [← hrew]; ext i; simp [listToExp_def, listRewrite]⟩
    obtain ⟨r, hrP, ⟨hdiv, hrew⟩ | ⟨hdiv, hrew⟩⟩ := hs
    · exact ⟨_, _, ⟨r, hrP, rfl⟩, Or.inl (hdir r.1 r.2 hdiv hrew)⟩
    · exact ⟨_, _, ⟨r, hrP, rfl⟩, Or.inr (hdir r.2 r.1 hdiv hrew)⟩
  let step := fun (s : List ℕ × Bool) (w : List ℕ) ↦
    (w, s.2 && decide (w.length = d) && isOneStep d P s.1 w)
  have hfold : ∀ (l : List (List ℕ)) (s : List ℕ × Bool), (l.foldl step s).2 = true →
      s.2 = true ∧ PureBinomialEquiv (listPairSet d P) (listToExp d s.1)
        (listToExp d (l.foldl step s).1) := fun l ↦ by
    induction l with
    | nil => intro s hs; exact ⟨hs, PureBinomialEquiv.refl _ _⟩
    | cons w l ih =>
      intro s hs; obtain ⟨hsw, heq⟩ := ih (step s w) hs; simp only [step, Bool.and_eq_true] at hsw
      exact ⟨hsw.1.1, (PureBinomialEquiv.single (h1s s.1 w hsw.2)).trans heq⟩
  simp only [isDerivChain, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.2]; exact (hfold ch (u, decide (u.length = d)) h.1).2

/-- Completeness of `isDerivChain` with respect to `PureBinomialEquiv`. -/
lemma exists_isDerivChain {d : ℕ} {P : List (List ℕ × List ℕ)} {u v : Fin d →₀ ℕ}
    (h : PureBinomialEquiv (listPairSet d P) u v) :
    ∃ ch : List (List ℕ), isDerivChain d P (expToList d u) (expToList d v) ch = true := by
  have h1s (a b : Fin d →₀ ℕ) (hs : PureBinomialStep (listPairSet d P) a b) :
      isOneStep d P (expToList d a) (expToList d b) = true := by
    have hdir (w : Fin d →₀ ℕ) (x y : List ℕ) :
        isRuleStep d (x, y) (expToList d (w + listToExp d x))
          (expToList d (w + listToExp d y)) = true := by
      simp only [isRuleStep, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨listDivides_eq_true_iff.2 fun i ↦ by simp [expToList, listToExp_def], ?_⟩
      rw [← listToExp_eq_iff (d := d) (by simp [listRewrite]) (by simp [expToList]),
        listToExp_expToList]; ext i; simp [listRewrite, listToExp_def, expToList]
    obtain ⟨w, _, ⟨r, hrP, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
    · exact List.any_eq_true.2 ⟨r, hrP, by simp [hdir w r.1 r.2]⟩
    · exact List.any_eq_true.2 ⟨r, hrP, by simp [hdir w r.2 r.1]⟩
  induction h with
  | refl => exact ⟨[], by simp [isDerivChain, expToList]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ch, hch⟩ := ih; refine ⟨ch ++ [expToList d c], ?_⟩
    simp only [isDerivChain, Bool.and_eq_true, decide_eq_true_eq] at hch ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hch.1, hch.2, h1s b c hbc,
      Bool.true_and, Bool.and_true, and_true]; simp [expToList]

end ExpCorrespondence

end Papers.arxiv_2410_11292
