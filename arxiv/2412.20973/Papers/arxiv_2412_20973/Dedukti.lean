module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "A Qualitative Analysis of
   Kernel Extension for Higher Order Proof Checking", arXiv:2412.20973,
   https://arxiv.org/abs/2412.20973. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20973.DeduktiSyntax
public import Papers.arxiv_2412_20973.Equivalence
public import Papers.arxiv_2412_20973.Semantics
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Extending Holide and Dedukti Proof Checking for HOLALA

Formalization of the Dedukti proof constants (`MP`, `DISCH`, `GEN`, `SPEC`) and Holide proof
translation from Section 4.1 (`main.tex:1370-1406`) of Shuai Wang,
*A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking* (`arXiv:2412.20973`).

## Main definitions

- `DkProof`: explicit Dedukti proof terms for the extended Holide/HOLALA signature, including
  `dkMP`, repaired HOAS `dkDISCH`, repaired HOAS `dkGEN`, and `dkSPEC` (`main.tex:1373-1378`).
- `DkHasProof`: Dedukti proof-checking judgment `Γ ⊢_dk D : proof P`.
- `transDeriv`: constructive Holide proof translation `|D|` from `HOLALADeriv` to `DkProof`
  (`main.tex:1395-1406`).

## Main results

- `transDeriv_mp`, `transDeriv_disch`, `transDeriv_gen`, `transDeriv_spec`: exact Section 4.1
  proof translation equations (`main.tex:1398-1405`).
- `transDeriv_hasProof`: every HOLALA derivation translates to a well-typed Dedukti proof.
- `dkHasProof_reflect` and `dkHasProof_equiv_holala`: Dedukti proof checking in the extended
  signature is equivalent to derivability in `HOLALADeriv`.
- `dkHasProof_sound` and `dkHasProof_consistent`: semantic soundness and consistency of extended
  Dedukti proof checking.
-/

public section

namespace Papers.arxiv_2412_20973

/-- Explicit Dedukti proof terms for the extended Holide/HOLALA signature, containing the ten
HOL Light rule constants, the four newly added Section 4.1 constants `MP`, `DISCH`, `GEN`, `SPEC`
(`main.tex:1373-1378, 1398-1406`), the six HOLALA connective definitions, and optional `ETA_AX`. -/
inductive DkProof : Type where
  /-- Hypothesis reference `h : proof p`. -/
  | assume (p : DkTerm) : DkProof
  /-- `REFL A t : proof (eq A t t)`. -/
  | refl (A t : DkTerm) : DkProof
  /-- `TRANS A s t u D₁ D₂ : proof (eq A s u)`. -/
  | trans (A s t u : DkTerm) (d₁ d₂ : DkProof) : DkProof
  /-- `MK_COMB A B f g x y D₁ D₂ : proof (eq B (f x) (g y))`. -/
  | mkComb (A B f g x y : DkTerm) (d₁ d₂ : DkProof) : DkProof
  /-- `ABS A B (λ x. s) (λ x. t) (λ x. D) : proof (eq (arr A B) (λ x. s) (λ x. t))`. -/
  | abs (x : Nat) (A B s t : DkTerm) (d : DkProof) : DkProof
  /-- `BETA A B body x : proof (eq B ((λ x. body) x) body)`. -/
  | beta (x : Nat) (A B body : DkTerm) : DkProof
  /-- `EQ_MP p q D₁ D₂ : proof q`. -/
  | eqMp (p q : DkTerm) (d₁ d₂ : DkProof) : DkProof
  /-- `DEDUCT_ANTISYM p q (λ h₁. D₁) (λ h₂. D₂) : proof (eq bool p q)`. -/
  | deductAntisym (p q : DkTerm) (d₁ d₂ : DkProof) : DkProof
  /-- Term-variable instantiation `D[σ]`. -/
  | inst (σ : Nat → DkTerm → DkTerm) (d : DkProof) : DkProof
  /-- Type-variable instantiation `D[θ]`. -/
  | instType (θ : Nat → DkTerm) (d : DkProof) : DkProof
  /-- Section 4.1 constant `MP p q D₁ D₂ : proof q` (`main.tex:1373, 1398`). -/
  | dkMP (p q : DkTerm) (d₁ d₂ : DkProof) : DkProof
  /-- Repaired Section 4.1 constant `DISCH p q (λ h : proof p. D) : proof (imp p q)`
  (`main.tex:1374, 1404`). -/
  | dkDISCH (p q : DkTerm) (d : DkProof) : DkProof
  /-- Repaired Section 4.1 constant `GEN A (λ x. body) (λ x. D) : proof (forall A (λ x. body))`
  (`main.tex:1376, 1401-1402`). -/
  | dkGEN (A : DkTerm) (x : Nat) (body : DkTerm) (d : DkProof) : DkProof
  /-- Section 4.1 constant `SPEC A (λ x. body) u D : proof (body[u/x])`
  (`main.tex:1378, 1405`). -/
  | dkSPEC (A body u : DkTerm) (d : DkProof) : DkProof
  /-- HOLALA `⊤` definition axiom in Dedukti. -/
  | defTop : DkProof
  /-- HOLALA `∧` definition axiom in Dedukti. -/
  | defAnd : DkProof
  /-- Shared `∃_A` definition axiom in Dedukti. -/
  | defExists (A : DkTerm) : DkProof
  /-- Shared `∨` definition axiom in Dedukti. -/
  | defOr : DkProof
  /-- Shared `⊥` definition axiom in Dedukti. -/
  | defBot : DkProof
  /-- Shared `¬` definition axiom in Dedukti. -/
  | defNot : DkProof
  /-- Optional extensionality axiom `ETA_AX` in Dedukti. -/
  | etaAx (A B f : DkTerm) : DkProof

/-- Dedukti proof-checking judgment `Γ ⊢_dk D : proof P` for the extended Holide/HOLALA signature
(Section 4.1, `main.tex:1370-1406`), using the repaired higher-order types for `DISCH` and `GEN`. -/
inductive DkHasProof (withEta : Bool) (sig : ConstSig) :
    Finset DkTerm → DkProof → DkTerm → Prop where
  /-- Hypothesis rule `{p} ⊢ assume p : proof p`. -/
  | assume {p : DkTerm} (hp : DkHasType sig [] p (.term .bool)) :
      DkHasProof withEta sig {p} (.assume p) p
  /-- Reflexivity `∅ ⊢ refl A t : proof (eq A t t)`. -/
  | refl {A t : DkTerm} (hA : DkHasType sig [] A .typeSort)
      (ht : DkHasType sig [] t (.term A)) :
      DkHasProof withEta sig ∅ (.refl A t) (DkTerm.eqApp A t t)
  /-- Transitivity. -/
  | trans {Γ Δ : Finset DkTerm} {A s t u : DkTerm} {d₁ d₂ : DkProof}
      (h₁ : DkHasProof withEta sig Γ d₁ (DkTerm.eqApp A s t))
      (h₂ : DkHasProof withEta sig Δ d₂ (DkTerm.eqApp A t u)) :
      DkHasProof withEta sig (Γ ∪ Δ) (.trans A s t u d₁ d₂) (DkTerm.eqApp A s u)
  /-- Congruence `MK_COMB`. -/
  | mkComb {Γ Δ : Finset DkTerm} {A B f g x y : DkTerm} {d₁ d₂ : DkProof}
      (h₁ : DkHasProof withEta sig Γ d₁ (DkTerm.eqApp (.arr A B) f g))
      (h₂ : DkHasProof withEta sig Δ d₂ (DkTerm.eqApp A x y)) :
      DkHasProof withEta sig (Γ ∪ Δ) (.mkComb A B f g x y d₁ d₂)
        (DkTerm.eqApp B (.app f x) (.app g y))
  /-- Abstraction congruence `ABS`. -/
  | abs {Γ : Finset DkTerm} {x : Nat} {A B s t : DkTerm} {d : DkProof}
      (hA : DkHasType sig [] A .typeSort)
      (hfresh : (x, A) ∉ DkTerm.fvCtx Γ)
      (hd : DkHasProof withEta sig Γ d (DkTerm.eqApp B s t)) :
      DkHasProof withEta sig Γ (.abs x A B s t d)
        (DkTerm.eqApp (.arr A B) (.lam A (DkTerm.close0 x A s)) (.lam A (DkTerm.close0 x A t)))
  /-- `BETA` conversion. -/
  | beta {x : Nat} {A B body : DkTerm}
      (hA : DkHasType sig [] A .typeSort)
      (hB : DkHasType sig [] B .typeSort)
      (hbody : DkHasType sig [] body (.term B)) :
      DkHasProof withEta sig ∅ (.beta x A B body)
        (DkTerm.eqApp B (.app (.lam A (DkTerm.close0 x A body)) (.fvar x A)) body)
  /-- `EQ_MP`. -/
  | eqMp {Γ Δ : Finset DkTerm} {p q : DkTerm} {d₁ d₂ : DkProof}
      (h₁ : DkHasProof withEta sig Γ d₁ (DkTerm.eqApp .bool p q))
      (h₂ : DkHasProof withEta sig Δ d₂ p) :
      DkHasProof withEta sig (Γ ∪ Δ) (.eqMp p q d₁ d₂) q
  /-- `DEDUCT_ANTISYM`. -/
  | deductAntisym {Γ Δ : Finset DkTerm} {p q : DkTerm} {d₁ d₂ : DkProof}
      (h₁ : DkHasProof withEta sig Γ d₁ p)
      (h₂ : DkHasProof withEta sig Δ d₂ q) :
      DkHasProof withEta sig (Γ.erase q ∪ Δ.erase p) (.deductAntisym p q d₁ d₂)
        (DkTerm.eqApp .bool p q)
  /-- Term-variable instantiation `INST`. -/
  | inst {Γ : Finset DkTerm} {P : DkTerm} {d : DkProof} (σ : Nat → DkTerm → DkTerm)
      (hσ : ∀ (x : Nat) (A : DkTerm),
        DkHasType sig [] A .typeSort → DkHasType sig [] (σ x A) (.term A))
      (hd : DkHasProof withEta sig Γ d P) :
      DkHasProof withEta sig (Γ.image (DkTerm.subst σ)) (.inst σ d) (DkTerm.subst σ P)
  /-- Type-variable instantiation `INST_TYPE`. -/
  | instType {Γ : Finset DkTerm} {P : DkTerm} {d : DkProof} (θ : Nat → DkTerm)
      (hθ : ∀ α : Nat, DkHasType sig [] (θ α) .typeSort)
      (hd : DkHasProof withEta sig Γ d P) :
      DkHasProof withEta sig (Γ.image (DkTerm.instTy θ)) (.instType θ d) (DkTerm.instTy θ P)
  /-- Section 4.1 `MP`: `proof (imp p q) → proof p → proof q` (`main.tex:1373, 1398`). -/
  | dkMP {Γ Δ : Finset DkTerm} {p q : DkTerm} {d₁ d₂ : DkProof}
      (h₁ : DkHasProof withEta sig Γ d₁ (DkTerm.impApp p q))
      (h₂ : DkHasProof withEta sig Δ d₂ p) :
      DkHasProof withEta sig (Γ ∪ Δ) (.dkMP p q d₁ d₂) q
  /-- Repaired Section 4.1 `DISCH`: `(proof p → proof q) → proof (imp p q)`
  (`main.tex:1374, 1404`). -/
  | dkDISCH {Γ : Finset DkTerm} {p q : DkTerm} {d : DkProof}
      (hp : DkHasType sig [] p (.term .bool))
      (hd : DkHasProof withEta sig Γ d q) :
      DkHasProof withEta sig (Γ.erase p) (.dkDISCH p q d) (DkTerm.impApp p q)
  /-- Repaired Section 4.1 `GEN`: `(Π x : term A. proof (p' x)) → proof (forall A (λ x. p' x))`
  (`main.tex:1376, 1401-1402`). -/
  | dkGEN {Γ : Finset DkTerm} {A : DkTerm} {x : Nat} {p : DkTerm} {d : DkProof}
      (hA : DkHasType sig [] A .typeSort)
      (hfresh : (x, A) ∉ DkTerm.fvCtx Γ)
      (hd : DkHasProof withEta sig Γ d p) :
      DkHasProof withEta sig Γ (.dkGEN A x (DkTerm.close0 x A p) d)
        (DkTerm.forallAbs A (DkTerm.close0 x A p))
  /-- Section 4.1 `SPEC`: `proof (forall A (λ x. body)) → proof (body[u/x])`
  (`main.tex:1378, 1405`). -/
  | dkSPEC {Γ : Finset DkTerm} {A body u : DkTerm} {d : DkProof}
      (hA : DkHasType sig [] A .typeSort)
      (hu : DkHasType sig [] u (.term A))
      (hd : DkHasProof withEta sig Γ d (DkTerm.forallAbs A body)) :
      DkHasProof withEta sig Γ (.dkSPEC A body u d) (DkTerm.open0 u body)
  /-- HOLALA `⊤` definition axiom. -/
  | defTop : DkHasProof withEta sig ∅ .defTop
      (transTerm (HolTerm.eqApp .bool HolTerm.topConst holalaTopDef))
  /-- HOLALA `∧` definition axiom. -/
  | defAnd : DkHasProof withEta sig ∅ .defAnd
      (transTerm (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.andConst holalaAndDef))
  /-- Shared `∃_A` definition axiom. -/
  | defExists {A : HolType} : DkHasProof withEta sig ∅ (.defExists (transType A))
      (transTerm (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (HolTerm.existsConst A) (holExistsDef A)))
  /-- Shared `∨` definition axiom. -/
  | defOr : DkHasProof withEta sig ∅ .defOr
      (transTerm (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.orConst holOrDef))
  /-- Shared `⊥` definition axiom. -/
  | defBot : DkHasProof withEta sig ∅ .defBot
      (transTerm (HolTerm.eqApp .bool HolTerm.botConst holBotDef))
  /-- Shared `¬` definition axiom. -/
  | defNot : DkHasProof withEta sig ∅ .defNot
      (transTerm (HolTerm.eqApp (HolType.bool.arr .bool) HolTerm.notConst holNotDef))
  /-- Optional extensionality axiom `ETA_AX`. -/
  | etaAx (hEta : withEta = true) {A B f : DkTerm}
      (hA : DkHasType sig [] A .typeSort)
      (hB : DkHasType sig [] B .typeSort)
      (hf : DkHasType sig [] f (.term (.arr A B))) :
      DkHasProof withEta sig ∅ (.etaAx A B f)
        (DkTerm.eqApp (.arr A B) (.lam A (.app f (.bvar 0))) f)

/-- Constructive Holide proof translation `|D|` mapping every HOLALA derivation tree to an explicit
Dedukti proof term (`main.tex:1395-1406`). -/
def transDeriv {withEta : Bool} {sig : ConstSig} :
    ∀ {Γ : Finset HolTerm} {p : HolTerm}, HOLALADeriv withEta sig Γ p → DkProof
  | _, _, .assume (A := A) _ => .assume (transTerm A)
  | _, _, .refl (A := A) (t := t) _ => .refl (transType A) (transTerm t)
  | _, _, .trans (A := A) (s := s) (t := t) (u := u) d₁ d₂ =>
      .trans (transType A) (transTerm s) (transTerm t) (transTerm u) (transDeriv d₁) (transDeriv d₂)
  | _, _, .mkComb (A := A) (B := B) (f := f) (g := g) (x := x) (y := y) d₁ d₂ =>
      .mkComb (transType A) (transType B) (transTerm f) (transTerm g) (transTerm x) (transTerm y)
        (transDeriv d₁) (transDeriv d₂)
  | _, _, .abs (x := x) (A := A) (B := B) (s := s) (t := t) _ d =>
      .abs x (transType A) (transType B) (transTerm s) (transTerm t) (transDeriv d)
  | _, _, .beta (x := x) (A := A) (B := B) (body := body) _ =>
      .beta x (transType A) (transType B) (transTerm body)
  | _, _, .eqMp (p := p) (q := q) d₁ d₂ =>
      .eqMp (transTerm p) (transTerm q) (transDeriv d₁) (transDeriv d₂)
  | _, _, .deductAntisym (p := p) (q := q) d₁ d₂ =>
      .deductAntisym (transTerm p) (transTerm q) (transDeriv d₁) (transDeriv d₂)
  | _, _, .inst σ _ d => .inst (liftSubst σ) (transDeriv d)
  | _, _, .instType θ d => .instType (fun α ↦ transType (θ α)) (transDeriv d)
  | _, _, .mp (p := p) (q := q) d₁ d₂ =>
      .dkMP (transTerm p) (transTerm q) (transDeriv d₁) (transDeriv d₂)
  | _, _, .disch (p := p) (q := q) _ d =>
      .dkDISCH (transTerm p) (transTerm q) (transDeriv d)
  | _, _, .gen (x := x) (A := A) (p := p) _ d =>
      .dkGEN (transType A) x (DkTerm.close0 x (transType A) (transTerm p)) (transDeriv d)
  | _, _, .spec (A := A) (body := body) (u := u) _ d =>
      .dkSPEC (transType A) (transTerm body) (transTerm u) (transDeriv d)
  | _, _, .defTop => .defTop
  | _, _, .defAnd => .defAnd
  | _, _, .defExists A => .defExists (transType A)
  | _, _, .defOr => .defOr
  | _, _, .defBot => .defBot
  | _, _, .defNot => .defNot
  | _, _, .etaAx _ (A := A) (B := B) (f := f) _ =>
      .etaAx (transType A) (transType B) (transTerm f)

/-- Exact Section 4.1 translation equation for `MP` (`main.tex:1398`). -/
@[simp]
theorem transDeriv_mp {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (d₁ : HOLALADeriv withEta sig Γ (HolTerm.impApp p q))
    (d₂ : HOLALADeriv withEta sig Δ p) :
    transDeriv (.mp d₁ d₂) = .dkMP (transTerm p) (transTerm q) (transDeriv d₁) (transDeriv d₂) := by
  simp [transDeriv]

/-- Exact Section 4.1 translation equation for repaired HOAS `DISCH` (`main.tex:1404`). -/
@[simp]
theorem transDeriv_disch {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (d : HOLALADeriv withEta sig Γ q) :
    transDeriv (.disch hp d) = .dkDISCH (transTerm p) (transTerm q) (transDeriv d) := by
  simp [transDeriv]

/-- Exact Section 4.1 translation equation for repaired HOAS `GEN` (`main.tex:1401-1402`). -/
@[simp]
theorem transDeriv_gen {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {x : Nat}
    {A : HolType} {p : HolTerm} (hfresh : (x, A) ∉ HolTerm.fvCtx Γ)
    (d : HOLALADeriv withEta sig Γ p) :
    transDeriv (.gen hfresh d) =
      .dkGEN (transType A) x (DkTerm.close0 x (transType A) (transTerm p)) (transDeriv d) := by
  simp [transDeriv]

/-- Exact Section 4.1 translation equation for `SPEC` (`main.tex:1405`). -/
@[simp]
theorem transDeriv_spec {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A : HolType}
    {body u : HolTerm} (hu : HolTerm.WellTyped sig u A)
    (d : HOLALADeriv withEta sig Γ (HolTerm.forallAbs A body)) :
    transDeriv (.spec hu d) =
      .dkSPEC (transType A) (transTerm body) (transTerm u) (transDeriv d) := by
  simp [transDeriv]

/-- **Proof Translation Preservation (`main.tex:1395-1406`)**: Every HOLALA derivation `d` of
`Γ ⊢ p` translates via `transDeriv` to a well-typed Dedukti proof of `|Γ| ⊢ |p|`. -/
theorem transDeriv_hasProof {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLALADeriv withEta sig Γ p) :
    DkHasProof withEta sig (Γ.image transTerm) (transDeriv d) (transTerm p) := by
  induction d with
  | assume hA =>
    simpa [transDeriv] using
      DkHasProof.assume (withEta := withEta) (by simpa [transType_bool] using transTerm_hasType hA)
  | refl ht =>
    simpa [transDeriv] using DkHasProof.refl (withEta := withEta) (transType_hasType _)
      (by simpa using transTerm_hasType ht)
  | trans _ _ ih₁ ih₂ =>
    simpa [transDeriv, Finset.image_union] using
      DkHasProof.trans (by simpa using ih₁) (by simpa using ih₂)
  | mkComb _ _ ih₁ ih₂ =>
    simpa [transDeriv, Finset.image_union] using
      DkHasProof.mkComb (by simpa [transType_arr] using ih₁) (by simpa using ih₂)
  | @abs Γ x A B s t hfresh _ ih =>
    have hfr : (x, transType A) ∉ DkTerm.fvCtx (Γ.image transTerm) := by
      rwa [mem_dkFvCtx_image_transTerm]
    simpa [transDeriv, transTerm_close0, transType_arr] using
      DkHasProof.abs (transType_hasType A) hfr (by simpa using ih)
  | @beta x A B body hbody =>
    simpa [transDeriv, transTerm_close0] using
      DkHasProof.beta (withEta := withEta) (x := x) (transType_hasType A)
        (transType_hasType B) (by simpa using transTerm_hasType hbody)
  | eqMp _ _ ih₁ ih₂ =>
    simpa [transDeriv, Finset.image_union] using
      DkHasProof.eqMp (by simpa [transType_bool] using ih₁) ih₂
  | deductAntisym _ _ ih₁ ih₂ =>
    have h1 := DkHasProof.deductAntisym ih₁ ih₂
    simpa [transDeriv, transType_bool, Finset.image_union,
      Finset.image_erase transTerm_injective] using h1
  | @inst Γ p σ hσ _ ih =>
    have hσ' : ∀ (x : Nat) (A : DkTerm),
        DkHasType sig [] A .typeSort → DkHasType sig [] (liftSubst σ x A) (.term A) := by
      intro x A hA
      rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
      simpa using transTerm_hasType (hσ x A₀)
    have himg : (Γ.image (HolTerm.subst σ)).image transTerm =
        (Γ.image transTerm).image (DkTerm.subst (liftSubst σ)) := by
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨transTerm M, ⟨M, hM, rfl⟩, (transTerm_subst σ M).symm⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.subst σ M, ⟨M, hM, rfl⟩, transTerm_subst σ M⟩
    rw [himg, transTerm_subst σ]
    exact DkHasProof.inst (liftSubst σ) hσ' ih
  | @instType Γ p θ d ih =>
    have hθ' : ∀ α : Nat, DkHasType sig [] (transType (θ α)) .typeSort :=
      fun α ↦ transType_hasType (θ α)
    have himg : (Γ.image (HolTerm.instTy θ)).image transTerm =
        (Γ.image transTerm).image (DkTerm.instTy fun α ↦ transType (θ α)) := by
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨transTerm M, ⟨M, hM, rfl⟩, (transTerm_instTy θ (d.wellTyped.1 M hM)).symm⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.instTy θ M, ⟨M, hM, rfl⟩, transTerm_instTy θ (d.wellTyped.1 M hM)⟩
    rw [himg, transTerm_instTy θ d.wellTyped.2]
    exact DkHasProof.instType (fun α ↦ transType (θ α)) hθ' ih
  | mp _ _ ih₁ ih₂ =>
    simpa [transDeriv, Finset.image_union] using
      DkHasProof.dkMP (by simpa using ih₁) ih₂
  | disch hp _ ih =>
    have h1 := DkHasProof.dkDISCH (by simpa [transType_bool] using transTerm_hasType hp) ih
    simpa [transDeriv, Finset.image_erase transTerm_injective] using h1
  | @gen Γ x A p hfresh _ ih =>
    have hfr : (x, transType A) ∉ DkTerm.fvCtx (Γ.image transTerm) := by
      rwa [mem_dkFvCtx_image_transTerm]
    simpa [transDeriv, transTerm_close0] using DkHasProof.dkGEN (transType_hasType A) hfr ih
  | spec hu _ ih =>
    simpa [transDeriv, transTerm_open0] using
      DkHasProof.dkSPEC (transType_hasType _) (by simpa using transTerm_hasType hu)
        (by simpa using ih)
  | defTop => simpa [transDeriv] using DkHasProof.defTop (withEta := withEta) (sig := sig)
  | defAnd => simpa [transDeriv] using DkHasProof.defAnd (withEta := withEta) (sig := sig)
  | defExists A =>
    simpa [transDeriv] using DkHasProof.defExists (withEta := withEta) (sig := sig) (A := A)
  | defOr => simpa [transDeriv] using DkHasProof.defOr (withEta := withEta) (sig := sig)
  | defBot => simpa [transDeriv] using DkHasProof.defBot (withEta := withEta) (sig := sig)
  | defNot => simpa [transDeriv] using DkHasProof.defNot (withEta := withEta) (sig := sig)
  | etaAx hEta hf =>
    simpa [transDeriv, transType_arr] using DkHasProof.etaAx hEta (transType_hasType _)
      (transType_hasType _) (by simpa [transType_arr] using transTerm_hasType hf)

/-- **Reflection of Extended Dedukti Proof Checking**: Every Dedukti-checked proof corresponds to
an actual derivation in `HOLALADeriv`. -/
theorem dkHasProof_reflect {withEta : Bool} {sig : ConstSig} {Γ : Finset DkTerm} {D : DkProof}
    {P : DkTerm} (h : DkHasProof withEta sig Γ D P) :
    ∃ (Γ₀ : Finset HolTerm) (p₀ : HolTerm),
      Γ = Γ₀.image transTerm ∧ P = transTerm p₀ ∧ Nonempty (HOLALADeriv withEta sig Γ₀ p₀) := by
  induction h with
  | assume hp =>
    rcases dkHasType_term_reflect (B := []) (A := .bool) (by simpa [transType_bool] using hp) with
      ⟨p₀, rfl, hp₀⟩
    exact ⟨{p₀}, p₀, by simp, rfl, ⟨.assume hp₀⟩⟩
  | refl hA ht =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀) ht with ⟨t₀, rfl, ht₀⟩
    exact ⟨∅, HolTerm.eqApp A₀ t₀ t₀, by simp, by simp, ⟨.refl ht₀⟩⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨A₀, s₀, t₀, rfl, rfl, rfl, rfl⟩
    rcases transTerm_eq_eqApp_iff hp₂.symm with ⟨A₁, t₁, u₀, hA, ht, rfl, rfl⟩
    rcases transType_injective hA with rfl
    rcases transTerm_injective ht with rfl
    exact ⟨Γ₁ ∪ Γ₂, HolTerm.eqApp A₀ s₀ u₀, by simp [Finset.image_union], by simp, ⟨.trans d₁ d₂⟩⟩
  | @mkComb _ _ _ B _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨Arr₀, f₀, g₀, hArr, rfl, rfl, rfl⟩
    rcases transTerm_eq_eqApp_iff hp₂.symm with ⟨A₀, x₀, y₀, rfl, rfl, rfl, rfl⟩
    rcases transType_eq_arr_iff hArr with ⟨B₀, rfl, hBeq⟩
    refine ⟨Γ₁ ∪ Γ₂, HolTerm.eqApp B₀ (.app f₀ x₀) (.app g₀ y₀),
      by simp [Finset.image_union], ?_, ⟨.mkComb d₁ d₂⟩⟩
    simp [hBeq]
  | @abs Γ x A B s t d hA hfresh _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases ih with ⟨Γ₀, p₀, rfl, hp₀, ⟨d₀⟩⟩
    rcases transTerm_eq_eqApp_iff hp₀.symm with ⟨B₀, s₀, t₀, rfl, rfl, rfl, rfl⟩
    have hfr : (x, A₀) ∉ HolTerm.fvCtx Γ₀ := by
      rwa [← mem_dkFvCtx_image_transTerm]
    exact ⟨Γ₀, HolTerm.eqApp (A₀.arr B₀) (.abs A₀ (HolTerm.close0 x A₀ s₀))
      (.abs A₀ (HolTerm.close0 x A₀ t₀)), rfl, by simp [transTerm_close0], ⟨.abs hfr d₀⟩⟩
  | @beta x A B body hA hB hbody =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_typeSort_reflect (B := []) hB with ⟨B₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := B₀) hbody with ⟨body₀, rfl, hbody₀⟩
    exact ⟨∅, HolTerm.eqApp B₀ (.app (.abs A₀ (HolTerm.close0 x A₀ body₀)) (.fvar x A₀)) body₀,
      by simp, by simp [transTerm_close0], ⟨.beta hbody₀⟩⟩
  | eqMp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨A₀, s₀, t₀, hA, rfl, rfl, rfl⟩
    have hbool : A₀ = .bool := transType_injective (by simpa using hA.symm)
    subst hbool
    rcases transTerm_injective hp₂ with rfl
    exact ⟨Γ₁ ∪ Γ₂, t₀, by simp [Finset.image_union], rfl, ⟨.eqMp d₁ d₂⟩⟩
  | deductAntisym _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₀, rfl, rfl, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, q₀, rfl, rfl, ⟨d₂⟩⟩
    exact ⟨Γ₁.erase q₀ ∪ Γ₂.erase p₀, HolTerm.eqApp .bool p₀ q₀,
      by simp [Finset.image_union, Finset.image_erase transTerm_injective], by simp,
      ⟨.deductAntisym d₁ d₂⟩⟩
  | inst σ hσ _ ih =>
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, ⟨d₀⟩⟩
    have hex : ∀ (x : Nat) (A₀ : HolType),
        ∃ M : HolTerm, σ x (transType A₀) = transTerm M ∧ HolTerm.WellTyped sig M A₀ :=
      fun x A₀ ↦ dkHasType_term_reflect (B := []) (hσ x (transType A₀) (transType_hasType A₀))
    choose σ₀ hσEq hσWt using hex
    have hsubstEq : ∀ M : HolTerm,
        DkTerm.subst σ (transTerm M) = transTerm (HolTerm.subst σ₀ M) :=
      dkSubst_transTerm_eq hσEq
    refine ⟨Γ₀.image (HolTerm.subst σ₀), HolTerm.subst σ₀ p₀, ?_, hsubstEq p₀,
      ⟨.inst σ₀ hσWt d₀⟩⟩
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      exact ⟨HolTerm.subst σ₀ M, ⟨M, hM, rfl⟩, (hsubstEq M).symm⟩
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      exact ⟨transTerm M, ⟨M, hM, rfl⟩, hsubstEq M⟩
  | instType θ hθ _ ih =>
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, ⟨d₀⟩⟩
    have hex : ∀ α : Nat, ∃ T : HolType, θ α = transType T :=
      fun α ↦ dkHasType_typeSort_reflect (B := []) (hθ α)
    choose θ₀ hθEq using hex
    have hfun : θ = fun α ↦ transType (θ₀ α) := funext hθEq
    subst hfun
    refine ⟨Γ₀.image (HolTerm.instTy θ₀), HolTerm.instTy θ₀ p₀, ?_,
      (transTerm_instTy θ₀ d₀.wellTyped.2).symm, ⟨.instType θ₀ d₀⟩⟩
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      exact ⟨HolTerm.instTy θ₀ M, ⟨M, hM, rfl⟩, transTerm_instTy θ₀ (d₀.wellTyped.1 M hM)⟩
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      exact ⟨transTerm M, ⟨M, hM, rfl⟩, (transTerm_instTy θ₀ (d₀.wellTyped.1 M hM)).symm⟩
  | dkMP _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, ⟨d₂⟩⟩
    rcases transTerm_eq_impApp_iff hp₁.symm with ⟨p₀, q₀, rfl, rfl, rfl⟩
    rcases transTerm_injective hp₂ with rfl
    exact ⟨Γ₁ ∪ Γ₂, q₀, by simp [Finset.image_union], rfl, ⟨.mp d₁ d₂⟩⟩
  | dkDISCH hp _ ih =>
    rcases dkHasType_term_reflect (B := []) (A := .bool) (by simpa [transType_bool] using hp) with
      ⟨p₀, rfl, hp₀⟩
    rcases ih with ⟨Γ₀, q₀, rfl, rfl, ⟨d₀⟩⟩
    exact ⟨Γ₀.erase p₀, HolTerm.impApp p₀ q₀,
      by simp [Finset.image_erase transTerm_injective], by simp, ⟨.disch hp₀ d₀⟩⟩
  | @dkGEN Γ A x p d hA hfresh _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, ⟨d₀⟩⟩
    have hfr : (x, A₀) ∉ HolTerm.fvCtx Γ₀ := by
      rwa [← mem_dkFvCtx_image_transTerm]
    exact ⟨Γ₀, HolTerm.forallAbs A₀ (HolTerm.close0 x A₀ p₀), rfl,
      by simp [transTerm_close0], ⟨.gen hfr d₀⟩⟩
  | dkSPEC hA hu _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀) hu with ⟨u₀, rfl, hu₀⟩
    rcases ih with ⟨Γ₀, p₀, rfl, hp₀, ⟨d₀⟩⟩
    rcases transTerm_eq_forallAbs_iff hp₀.symm with ⟨A₁, body₀, hAeq, rfl, rfl⟩
    rcases transType_injective hAeq with rfl
    exact ⟨Γ₀, HolTerm.open0 u₀ body₀, rfl, by simp [transTerm_open0], ⟨.spec hu₀ d₀⟩⟩
  | defTop => exact ⟨∅, _, by simp, rfl, ⟨.defTop⟩⟩
  | defAnd => exact ⟨∅, _, by simp, rfl, ⟨.defAnd⟩⟩
  | defExists => exact ⟨∅, _, by simp, rfl, ⟨.defExists _⟩⟩
  | defOr => exact ⟨∅, _, by simp, rfl, ⟨.defOr⟩⟩
  | defBot => exact ⟨∅, _, by simp, rfl, ⟨.defBot⟩⟩
  | defNot => exact ⟨∅, _, by simp, rfl, ⟨.defNot⟩⟩
  | etaAx hEta hA hB hf =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_typeSort_reflect (B := []) hB with ⟨B₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀.arr B₀) (by simpa [transType_arr] using hf)
      with ⟨f₀, rfl, hf₀⟩
    exact ⟨∅, HolTerm.eqApp (A₀.arr B₀) (.abs A₀ (.app f₀ (.bvar 0))) f₀,
      by simp, by simp, ⟨.etaAx hEta hf₀⟩⟩

/-- **Equivalence of Extended Dedukti Proof Checking and HOLALA (`main.tex:1340-1406`)**:
A HOL sequent `Γ ⊢ p` has a well-typed Dedukti proof in the extended Holide signature if and only
if it is derivable in `HOLALADeriv`. -/
theorem dkHasProof_equiv_holala (withEta : Bool) (sig : ConstSig) (Γ : Finset HolTerm)
    (p : HolTerm) :
    (∃ D : DkProof, DkHasProof withEta sig (Γ.image transTerm) D (transTerm p)) ↔
      Nonempty (HOLALADeriv withEta sig Γ p) := by
  constructor
  · rintro ⟨D, hD⟩
    rcases dkHasProof_reflect hD with ⟨Γ₀, p₀, hΓ, hp, hd⟩
    rcases transTerm_injective hp with rfl
    have hΓeq : Γ = Γ₀ := by
      ext M
      constructor
      · intro hM
        have hm : transTerm M ∈ Γ₀.image transTerm := hΓ ▸ Finset.mem_image_of_mem _ hM
        rcases Finset.mem_image.mp hm with ⟨N, hN, hEq⟩
        exact transTerm_injective hEq ▸ hN
      · intro hM
        have hm : transTerm M ∈ Γ.image transTerm := hΓ.symm ▸ Finset.mem_image_of_mem _ hM
        rcases Finset.mem_image.mp hm with ⟨N, hN, hEq⟩
        exact transTerm_injective hEq ▸ hN
    subst hΓeq
    exact hd
  · rintro ⟨d⟩
    exact ⟨transDeriv d, transDeriv_hasProof d⟩

/-- **Semantic Soundness of Extended Dedukti Proof Checking (`main.tex:1340-1406`)**:
Every HOL sequent checked by Dedukti in the extended Holide/HOLALA signature is semantically valid
in every `StandardModel`. -/
theorem dkHasProof_sound {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    {D : DkProof} (h : DkHasProof withEta sig (Γ.image transTerm) D (transTerm p)) :
    Valid Γ p := by
  rcases (dkHasProof_equiv_holala withEta sig Γ p).mp ⟨D, h⟩ with ⟨d⟩
  exact holala_sound d

/-- Consistency of the extended Dedukti/Holide signature: no proof term checks `∅ ⊢ proof ⊥`. -/
theorem dkHasProof_consistent (withEta : Bool) (sig : ConstSig) (D : DkProof) :
    ¬ DkHasProof withEta sig ∅ D (transTerm HolTerm.botConst) := by
  intro h
  have h' : DkHasProof withEta sig ((∅ : Finset HolTerm).image transTerm) D
      (transTerm HolTerm.botConst) := by simpa using h
  rcases (dkHasProof_equiv_holala withEta sig ∅ HolTerm.botConst).mp ⟨D, h'⟩ with ⟨d⟩
  exact (holala_consistent withEta sig).false d

end Papers.arxiv_2412_20973
