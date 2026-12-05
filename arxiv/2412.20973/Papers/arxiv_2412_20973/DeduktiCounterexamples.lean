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

public import Papers.arxiv_2412_20973.Dedukti
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Section 4.1 Dedukti Counterexamples and Joint Non-Vacuity Witness

Formalization-note counterexamples for the two literal unparenthesized Dedukti proof-constant
signatures in Section 4.1 (`main.tex:1374-1376, 1404`), together with a joint non-degenerate
non-vacuity witness spanning HOL Light, HOLALA, Dedukti, and `StandardModel.canonical`.

## Main definitions

- `DkHasProofLiteralGen`: extended Dedukti proof checking augmented with the literal
  unparenthesized `GEN` signature from `main.tex:1376`.
- `DkHasProofLiteralDisch`: extended Dedukti proof checking with the literal unparenthesized
  `DISCH` signature from `main.tex:1374, 1404` (`proof p → proof q → proof (imp p q)`).
- `arithSig`: concrete polymorphic user signature (`zero`, `succ`, `id`, `P`) for non-vacuity.

## Main results

- `literal_dedukti_gen_unsound`: literal unparenthesized `GEN` (`main.tex:1376`) derives
  `∅ ⊢ proof ⊥` (unsound).
- `literal_dedukti_disch_inadequate` and `literal_dedukti_disch_cannot_prove_bot_imp_bot`:
  literal unparenthesized `DISCH` (`main.tex:1374, 1404`) makes `∅ ⊢ proof (imp p p)` and
  `∅ ⊢ proof (imp ⊥ ⊥)` underivable even in the full extended Dedukti/HOLALA system with `ETA_AX`.
- `repaired_dedukti_disch_derives_refl`: repaired HOAS `dkDISCH` derives `∅ ⊢ proof (imp |p| |p|)`
  for every well-typed boolean formula `p`.
- `joint_nonvacuity_witness`: non-degenerate witness inhabiting HOLALA, HOL Light, Dedukti, and
  `StandardModel.canonical` simultaneously.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Case-1 Counterexample 1: Literal Unparenthesized Dedukti `GEN` (`main.tex:1376`) -/

/-- Extended Dedukti proof checking augmented with the literal unparenthesized `GEN` signature from
`main.tex:1376`: `Π α : type. Π p' : (term α → term bool). Π x : term α. proof (p' x) →
proof (forall α (λ x. p' x))` (with the omitted type argument `α` supplied so `forall α` is
well-typed). Quantifying `x` outside the premise is unsound. -/
inductive DkHasProofLiteralGen (withEta : Bool) (sig : ConstSig) :
    Finset DkTerm → DkTerm → Prop where
  /-- Any valid extended Dedukti proof. -/
  | ofDk {Γ : Finset DkTerm} {D : DkProof} {P : DkTerm} :
      DkHasProof withEta sig Γ D P → DkHasProofLiteralGen withEta sig Γ P
  /-- `EQ_MP` closed under the extended judgment. -/
  | eqMp {Γ Δ : Finset DkTerm} {p q : DkTerm} :
      DkHasProofLiteralGen withEta sig Γ (DkTerm.eqApp .bool p q) →
      DkHasProofLiteralGen withEta sig Δ p →
      DkHasProofLiteralGen withEta sig (Γ ∪ Δ) q
  /-- Literal unparenthesized `GEN` (`main.tex:1376`): from a proof of `body[u/0]` for *any*
  single term `u : term A`, infer `forall A (λ x. body)`. -/
  | literalGen {Γ : Finset DkTerm} {A body u : DkTerm} :
      DkHasType sig [] A .typeSort →
      DkHasType sig [A] body (.term .bool) →
      DkHasType sig [] u (.term A) →
      DkHasProofLiteralGen withEta sig Γ (DkTerm.open0 u body) →
      DkHasProofLiteralGen withEta sig Γ (DkTerm.forallAbs A body)

/-- **Formalization Note Counterexample (`main.tex:1376`)**: The literal unparenthesized `GEN`
type `Π α:type. Π p':(term α → term bool). Π x:term α. proof (p' x) → proof (forall α (λ x. p' x))`
is unsound — instantiating `α = bool`, `p' = λ x. x`, and `x = ⊤` derives `∅ ⊢ proof ⊥`, which is
semantically false (`¬ Valid ∅ ⊥`). -/
theorem literal_dedukti_gen_unsound (withEta : Bool) (sig : ConstSig) :
    DkHasProofLiteralGen withEta sig ∅ (transTerm HolTerm.botConst) ∧
      ¬ Valid ∅ HolTerm.botConst := by
  constructor
  · have dTop : HOLALADeriv withEta sig ∅ HolTerm.topConst := holala_truth
    have hTop : DkHasProofLiteralGen withEta sig ∅ (transTerm HolTerm.topConst) :=
      .ofDk (by simpa using transDeriv_hasProof dTop)
    have hForall : DkHasProofLiteralGen withEta sig ∅ (DkTerm.forallAbs .bool (.bvar 0)) :=
      .literalGen .bool (.bvar rfl) .top (by simpa using hTop)
    have dBotSym : HOLALADeriv withEta sig ∅
        (HolTerm.eqApp .bool holBotDef HolTerm.botConst) := holala_sym .defBot
    have hEq : DkHasProofLiteralGen withEta sig ∅
        (DkTerm.eqApp .bool (DkTerm.forallAbs .bool (.bvar 0)) (transTerm HolTerm.botConst)) :=
      .ofDk (by simpa [transType_bool] using transDeriv_hasProof dBotSym)
    simpa using DkHasProofLiteralGen.eqMp hEq hForall
  · exact not_valid_empty_bot

/-! ### Case-1 Counterexample 2: Literal Unparenthesized Dedukti `DISCH` (`main.tex:1374, 1404`) -/

/-- Extended Dedukti proof checking with the literal unparenthesized `DISCH` rule from
`main.tex:1374` and `main.tex:1404` (`proof p → proof q → proof (imp p q)`, taking a proof of `p`
and a proof of `q` instead of a higher-order function `proof p → proof q`), keeping all 13 other
HOLALA primitive rules, all 6 HOLALA connective definitions, and optional `ETA_AX` intact. -/
inductive DkHasProofLiteralDisch (withEta : Bool) (sig : ConstSig) :
    Finset DkTerm → DkTerm → Prop where
  /-- `ASSUME`. -/
  | assume {p : DkTerm} (hp : DkHasType sig [] p (.term .bool)) :
      DkHasProofLiteralDisch withEta sig {p} p
  /-- `REFL`. -/
  | refl {A t : DkTerm} (hA : DkHasType sig [] A .typeSort)
      (ht : DkHasType sig [] t (.term A)) :
      DkHasProofLiteralDisch withEta sig ∅ (DkTerm.eqApp A t t)
  /-- `TRANS`. -/
  | trans {Γ Δ : Finset DkTerm} {A s t u : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.eqApp A s t) →
      DkHasProofLiteralDisch withEta sig Δ (DkTerm.eqApp A t u) →
      DkHasProofLiteralDisch withEta sig (Γ ∪ Δ) (DkTerm.eqApp A s u)
  /-- `MK_COMB`. -/
  | mkComb {Γ Δ : Finset DkTerm} {A B f g x y : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.eqApp (.arr A B) f g) →
      DkHasProofLiteralDisch withEta sig Δ (DkTerm.eqApp A x y) →
      DkHasProofLiteralDisch withEta sig (Γ ∪ Δ) (DkTerm.eqApp B (.app f x) (.app g y))
  /-- `ABS`. -/
  | abs {Γ : Finset DkTerm} {x : Nat} {A B s t : DkTerm} :
      DkHasType sig [] A .typeSort → (x, A) ∉ DkTerm.fvCtx Γ →
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.eqApp B s t) →
      DkHasProofLiteralDisch withEta sig Γ
        (DkTerm.eqApp (.arr A B) (.lam A (DkTerm.close0 x A s)) (.lam A (DkTerm.close0 x A t)))
  /-- `BETA`. -/
  | beta {x : Nat} {A B body : DkTerm} :
      DkHasType sig [] A .typeSort → DkHasType sig [] B .typeSort →
      DkHasType sig [] body (.term B) →
      DkHasProofLiteralDisch withEta sig ∅
        (DkTerm.eqApp B (.app (.lam A (DkTerm.close0 x A body)) (.fvar x A)) body)
  /-- `EQ_MP`. -/
  | eqMp {Γ Δ : Finset DkTerm} {p q : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.eqApp .bool p q) →
      DkHasProofLiteralDisch withEta sig Δ p →
      DkHasProofLiteralDisch withEta sig (Γ ∪ Δ) q
  /-- `DEDUCT_ANTISYM`. -/
  | deductAntisym {Γ Δ : Finset DkTerm} {p q : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ p →
      DkHasProofLiteralDisch withEta sig Δ q →
      DkHasProofLiteralDisch withEta sig (Γ.erase q ∪ Δ.erase p) (DkTerm.eqApp .bool p q)
  /-- `INST`. -/
  | inst {Γ : Finset DkTerm} {P : DkTerm} (σ : Nat → DkTerm → DkTerm) :
      (∀ (x : Nat) (A : DkTerm),
        DkHasType sig [] A .typeSort → DkHasType sig [] (σ x A) (.term A)) →
      DkHasProofLiteralDisch withEta sig Γ P →
      DkHasProofLiteralDisch withEta sig (Γ.image (DkTerm.subst σ)) (DkTerm.subst σ P)
  /-- `INST_TYPE`. -/
  | instType {Γ : Finset DkTerm} {P : DkTerm} (θ : Nat → DkTerm) :
      (∀ α : Nat, DkHasType sig [] (θ α) .typeSort) →
      DkHasProofLiteralDisch withEta sig Γ P →
      DkHasProofLiteralDisch withEta sig (Γ.image (DkTerm.instTy θ)) (DkTerm.instTy θ P)
  /-- `MP`. -/
  | dkMP {Γ Δ : Finset DkTerm} {p q : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.impApp p q) →
      DkHasProofLiteralDisch withEta sig Δ p →
      DkHasProofLiteralDisch withEta sig (Γ ∪ Δ) q
  /-- Literal unparenthesized `DISCH` (`main.tex:1374, 1404`):
  `proof p → proof q → proof (imp p q)`. -/
  | literalDisch {Γ Δ : Finset DkTerm} {p q : DkTerm} :
      DkHasProofLiteralDisch withEta sig Γ p →
      DkHasProofLiteralDisch withEta sig Δ q →
      DkHasProofLiteralDisch withEta sig (Γ ∪ Δ) (DkTerm.impApp p q)
  /-- Repaired `GEN`. -/
  | dkGEN {Γ : Finset DkTerm} {A : DkTerm} {x : Nat} {p : DkTerm} :
      DkHasType sig [] A .typeSort → (x, A) ∉ DkTerm.fvCtx Γ →
      DkHasProofLiteralDisch withEta sig Γ p →
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.forallAbs A (DkTerm.close0 x A p))
  /-- `SPEC`. -/
  | dkSPEC {Γ : Finset DkTerm} {A body u : DkTerm} :
      DkHasType sig [] A .typeSort → DkHasType sig [] u (.term A) →
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.forallAbs A body) →
      DkHasProofLiteralDisch withEta sig Γ (DkTerm.open0 u body)
  /-- HOLALA `⊤` definition axiom. -/
  | defTop : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp .bool HolTerm.topConst holalaTopDef))
  /-- HOLALA `∧` definition axiom. -/
  | defAnd : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.andConst holalaAndDef))
  /-- Shared `∃_A` definition axiom. -/
  | defExists {A : HolType} : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (HolTerm.existsConst A) (holExistsDef A)))
  /-- Shared `∨` definition axiom. -/
  | defOr : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.orConst holOrDef))
  /-- Shared `⊥` definition axiom. -/
  | defBot : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp .bool HolTerm.botConst holBotDef))
  /-- Shared `¬` definition axiom. -/
  | defNot : DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.eqApp (HolType.bool.arr .bool) HolTerm.notConst holNotDef))
  /-- Optional `ETA_AX`. -/
  | etaAx (hEta : withEta = true) {A B f : DkTerm} :
      DkHasType sig [] A .typeSort → DkHasType sig [] B .typeSort →
      DkHasType sig [] f (.term (.arr A B)) →
      DkHasProofLiteralDisch withEta sig ∅
        (DkTerm.eqApp (.arr A B) (.lam A (.app f (.bvar 0))) f)

private def impToAndConst : HolConst → HolType → HolTerm
  | .logic .imp, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] => HolTerm.andConst
  | .logic .top, .tyOp "bool" [] =>
      HolTerm.forallAbs .bool (HolTerm.andApp (.bvar 0) (.bvar 0))
  | .logic .and, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] =>
      .abs .bool (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.andApp (HolTerm.andApp (.bvar 2) (HolTerm.andApp (.bvar 1) (.bvar 0))) (.bvar 0))))
  | .logic .exists_, .tyOp "fun" [.tyOp "fun" [A, .tyOp "bool" []], .tyOp "bool" []] =>
      .abs (A.arr .bool) (HolTerm.forallAbs .bool
        (HolTerm.andApp
          (HolTerm.forallAbs A (HolTerm.andApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)))
          (.bvar 0)))
  | .logic .or, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] =>
      .abs .bool (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.andApp (HolTerm.andApp (.bvar 2) (.bvar 0))
          (HolTerm.andApp (HolTerm.andApp (.bvar 1) (.bvar 0)) (.bvar 0)))))
  | .logic .not, .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []] =>
      .abs .bool (HolTerm.andApp (.bvar 0) HolTerm.botConst)
  | c, A => .const c A

/-- Syntactic interpretation translating primitive `→` to conjunction `∧` and expanding the
derived HOLALA connectives to their corresponding `∧`-translated definitions. This interprets all
rules of `DkHasProofLiteralDisch` (including `ETA_AX`) inside `HOLLightDeriv`. -/
private def impToAnd : HolTerm → HolTerm
  | .bvar k => .bvar k
  | .fvar x A => .fvar x A
  | .const c A => impToAndConst c A
  | .abs A M => .abs A (impToAnd M)
  | .app M N => .app (impToAnd M) (impToAnd N)

private theorem impToAnd_hasType {sig : ConstSig} {B : List HolType} {M : HolTerm} {A : HolType}
    (h : HolTerm.HasType sig B M A) : HolTerm.HasType sig B (impToAnd M) A := by
  induction h with
  | bvar hk => exact .bvar hk
  | fvar => exact .fvar
  | const hc =>
    rename_i c A
    cases c with
    | user s => exact .const hc
    | logic k =>
      cases k with
      | imp => rw [ConstSig.isInstance_imp_iff.mp hc]; exact .const sig.isInstance_and
      | top =>
        rw [ConstSig.isInstance_top_iff.mp hc]
        exact .app (.const (sig.isInstance_forall .bool))
          (.abs (.app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl)))
      | and =>
        rw [ConstSig.isInstance_and_iff.mp hc]
        exact .abs (.abs (.app (.const (sig.isInstance_forall .bool))
          (.abs (.app (.app (.const sig.isInstance_and)
            (.app (.app (.const sig.isInstance_and) (.bvar rfl))
              (.app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl))))
            (.bvar rfl)))))
      | exists_ =>
        rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
        exact .abs (.app (.const (sig.isInstance_forall .bool))
          (.abs (.app (.app (.const sig.isInstance_and)
            (.app (.const (sig.isInstance_forall T))
              (.abs (.app (.app (.const sig.isInstance_and)
                (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)))))
            (.bvar rfl))))
      | or =>
        rw [ConstSig.isInstance_or_iff.mp hc]
        exact .abs (.abs (.app (.const (sig.isInstance_forall .bool))
          (.abs (.app (.app (.const sig.isInstance_and)
            (.app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl)))
            (.app (.app (.const sig.isInstance_and)
              (.app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl)))
              (.bvar rfl))))))
      | not =>
        rw [ConstSig.isInstance_not_iff.mp hc]
        exact .abs (.app (.app (.const sig.isInstance_and) (.bvar rfl))
          (.const sig.isInstance_bot))
      | eq => exact .const hc
      | forall_ => exact .const hc
      | bot => exact .const hc
  | abs _ ih => exact .abs ih
  | app _ _ ihM ihN => exact .app ihM ihN

private theorem impToAnd_openTerm (k : Nat) (u : HolTerm) :
    ∀ M : HolTerm, impToAnd (HolTerm.openTerm k u M) =
      HolTerm.openTerm k (impToAnd u) (impToAnd M)
  | .bvar j => by
    simp only [HolTerm.openTerm_bvar, impToAnd]
    split <;> rfl
  | .fvar _ _ => by simp [impToAnd]
  | .const c A => by
    simp only [HolTerm.openTerm_const, impToAnd]
    unfold impToAndConst
    split <;> simp
  | .abs A M => by simp [impToAnd, impToAnd_openTerm (k + 1) u M]
  | .app M N => by simp [impToAnd, impToAnd_openTerm k u M, impToAnd_openTerm k u N]

private theorem impToAnd_closeTerm (k x : Nat) (A : HolType) :
    ∀ M : HolTerm, impToAnd (HolTerm.closeTerm k x A M) =
      HolTerm.closeTerm k x A (impToAnd M)
  | .bvar _ => by simp [impToAnd]
  | .fvar y B => by
    simp only [HolTerm.closeTerm_fvar, impToAnd]
    split <;> rfl
  | .const c B => by
    simp only [HolTerm.closeTerm_const, impToAnd]
    unfold impToAndConst
    split <;> simp
  | .abs B M => by simp [impToAnd, impToAnd_closeTerm (k + 1) x A M]
  | .app M N => by simp [impToAnd, impToAnd_closeTerm k x A M, impToAnd_closeTerm k x A N]

private theorem impToAnd_fv : ∀ M : HolTerm, (impToAnd M).fv = M.fv
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .const c A => by
    simp only [impToAnd, HolTerm.fv_const]
    unfold impToAndConst
    split <;> simp
  | .abs _ M => by simp [impToAnd, impToAnd_fv M]
  | .app M N => by simp [impToAnd, impToAnd_fv M, impToAnd_fv N]

private theorem impToAnd_subst (σ : Nat → HolType → HolTerm) :
    ∀ M : HolTerm, impToAnd (HolTerm.subst σ M) =
      HolTerm.subst (fun x A ↦ impToAnd (σ x A)) (impToAnd M)
  | .bvar _ => by simp [impToAnd]
  | .fvar _ _ => by simp [impToAnd]
  | .const c A => by
    simp only [HolTerm.subst_const, impToAnd]
    unfold impToAndConst
    split <;> simp
  | .abs _ M => by simp [impToAnd, impToAnd_subst σ M]
  | .app M N => by simp [impToAnd, impToAnd_subst σ M, impToAnd_subst σ N]

private theorem impToAnd_instTy {sig : ConstSig} (θ : Nat → HolType) :
    ∀ {B : List HolType} {M : HolTerm} {A : HolType},
      HolTerm.HasType sig B M A →
      impToAnd (HolTerm.instTy θ M) = HolTerm.instTy θ (impToAnd M)
  | _, _, _, .bvar _ => by simp [impToAnd]
  | _, _, _, .fvar => by simp [impToAnd]
  | _, .const c A, _, .const hc => by
    rw [HolTerm.instTy_const]
    cases c with
    | user _ => simp [impToAnd, impToAndConst]
    | logic k =>
      cases k with
      | imp => rw [ConstSig.isInstance_imp_iff.mp hc]; simp [impToAnd, impToAndConst]
      | top => rw [ConstSig.isInstance_top_iff.mp hc]; simp [impToAnd, impToAndConst]
      | and => rw [ConstSig.isInstance_and_iff.mp hc]; simp [impToAnd, impToAndConst]
      | exists_ =>
        rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
        simp [impToAnd, impToAndConst]
      | or => rw [ConstSig.isInstance_or_iff.mp hc]; simp [impToAnd, impToAndConst]
      | not => rw [ConstSig.isInstance_not_iff.mp hc]; simp [impToAnd, impToAndConst]
      | eq =>
        rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
        simp [impToAnd, impToAndConst]
      | forall_ =>
        rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
        simp [impToAnd, impToAndConst]
      | bot => rw [ConstSig.isInstance_bot_iff.mp hc]; simp [impToAnd, impToAndConst]
  | _, _, _, .abs hM => by simp [impToAnd, impToAnd_instTy θ hM]
  | _, _, _, .app hM hN => by simp [impToAnd, impToAnd_instTy θ hM, impToAnd_instTy θ hN]

private theorem holLight_weaken_finset {withEta : Bool} {sig : ConstSig} (S : Finset HolTerm)
    (hwt : ∀ H ∈ S, HolTerm.WellTyped sig H .bool) {Δ : Finset HolTerm} {r : HolTerm}
    (dr : HOLLightDeriv withEta sig Δ r) :
    Nonempty (HOLLightDeriv withEta sig (Δ ∪ S) r) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨dr.castCtx (by simp)⟩
  | insert a s _ ih =>
    rcases ih (fun H hH ↦ hwt H (Finset.mem_insert_of_mem hH)) with ⟨dr'⟩
    exact ⟨(holLight_addAssum (hwt a (Finset.mem_insert_self _ _)) dr').castCtx
      (by ext t; simp)⟩

private theorem dkLiteralDisch_to_holLight {withEta : Bool} {sig : ConstSig}
    {Γ : Finset DkTerm} {P : DkTerm} (h : DkHasProofLiteralDisch withEta sig Γ P) :
    ∃ (Γ₀ : Finset HolTerm) (p₀ : HolTerm),
      Γ = Γ₀.image transTerm ∧ P = transTerm p₀ ∧
      (∀ H ∈ Γ₀, HolTerm.WellTyped sig H .bool) ∧ HolTerm.WellTyped sig p₀ .bool ∧
      Nonempty (HOLLightDeriv withEta sig (Γ₀.image impToAnd) (impToAnd p₀)) := by
  induction h with
  | assume hp =>
    rcases dkHasType_term_reflect (B := []) (A := .bool) (by simpa [transType_bool] using hp) with
      ⟨p₀, rfl, hp₀⟩
    exact ⟨{p₀}, p₀, by simp, rfl, fun H hH ↦ by simpa [Finset.mem_singleton.mp hH] using hp₀,
      hp₀, ⟨by simpa using HOLLightDeriv.assume (withEta := withEta) (impToAnd_hasType hp₀)⟩⟩
  | refl hA ht =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀) ht with ⟨t₀, rfl, ht₀⟩
    exact ⟨∅, HolTerm.eqApp A₀ t₀ t₀, by simp, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨ht₀, ht₀⟩,
      ⟨by simpa [impToAnd, impToAndConst] using
        HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType ht₀)⟩⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, hΓ₁, hp₁wt, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, hΓ₂, hp₂wt, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨A₀, s₀, t₀, rfl, rfl, rfl, rfl⟩
    rcases transTerm_eq_eqApp_iff hp₂.symm with ⟨A₁, t₁, u₀, hA, ht, rfl, rfl⟩
    rcases transType_injective hA with rfl
    rcases transTerm_injective ht with rfl
    rcases wellTyped_eqApp_iff.mp hp₁wt with ⟨hs, _⟩
    rcases wellTyped_eqApp_iff.mp hp₂wt with ⟨_, hu⟩
    exact ⟨Γ₁ ∪ Γ₂, HolTerm.eqApp A₀ s₀ u₀, by simp [Finset.image_union], by simp,
      fun H hH ↦ (Finset.mem_union.mp hH).elim (hΓ₁ H) (hΓ₂ H),
      wellTyped_eqApp_iff.mpr ⟨hs, hu⟩,
      ⟨(HOLLightDeriv.trans (by simpa [impToAnd, impToAndConst] using d₁)
        (by simpa [impToAnd, impToAndConst] using d₂)).castCtx (by simp [Finset.image_union])⟩⟩
  | @mkComb _ _ _ B _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, hΓ₁, hp₁wt, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, hΓ₂, hp₂wt, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨Arr₀, f₀, g₀, hArr, rfl, rfl, rfl⟩
    rcases transTerm_eq_eqApp_iff hp₂.symm with ⟨A₀, x₀, y₀, rfl, rfl, rfl, rfl⟩
    rcases transType_eq_arr_iff hArr with ⟨B₀, rfl, hBeq⟩
    rcases wellTyped_eqApp_iff.mp hp₁wt with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp hp₂wt with ⟨hx, hy⟩
    refine ⟨Γ₁ ∪ Γ₂, HolTerm.eqApp B₀ (.app f₀ x₀) (.app g₀ y₀),
      by simp [Finset.image_union], by simp [hBeq],
      fun H hH ↦ (Finset.mem_union.mp hH).elim (hΓ₁ H) (hΓ₂ H),
      wellTyped_eqApp_iff.mpr ⟨.app hf hx, .app hg hy⟩, ?_⟩
    exact ⟨(HOLLightDeriv.mkComb (by simpa [impToAnd, impToAndConst] using d₁)
      (by simpa [impToAnd, impToAndConst] using d₂)).castCtx (by simp [Finset.image_union])⟩
  | @abs Γ x A B s t hA hfresh _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases ih with ⟨Γ₀, p₀, rfl, hp₀, hΓ₀, hp₀wt, ⟨d₀⟩⟩
    rcases transTerm_eq_eqApp_iff hp₀.symm with ⟨B₀, s₀, t₀, rfl, rfl, rfl, rfl⟩
    have hfr : (x, A₀) ∉ HolTerm.fvCtx Γ₀ := by rwa [← mem_dkFvCtx_image_transTerm]
    have hfr' : (x, A₀) ∉ HolTerm.fvCtx (Γ₀.image impToAnd) := by
      rw [HolTerm.mem_fvCtx]; rintro ⟨_, hmem, hv⟩
      rcases Finset.mem_image.mp hmem with ⟨H, hH, rfl⟩
      rw [impToAnd_fv] at hv
      exact hfr (HolTerm.mem_fvCtx.mpr ⟨H, hH, hv⟩)
    rcases wellTyped_eqApp_iff.mp hp₀wt with ⟨hs, ht⟩
    refine ⟨Γ₀, HolTerm.eqApp (A₀.arr B₀) (.abs A₀ (HolTerm.close0 x A₀ s₀))
      (.abs A₀ (HolTerm.close0 x A₀ t₀)), rfl, by simp [transTerm_close0], hΓ₀,
      wellTyped_eqApp_iff.mpr ⟨hs.abs_close0, ht.abs_close0⟩, ?_⟩
    exact ⟨(HOLLightDeriv.abs hfr' (by simpa [impToAnd, impToAndConst] using d₀)).castConcl
      (by simp [impToAnd, impToAndConst, impToAnd_closeTerm])⟩
  | @beta x A B body hA hB hbody =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_typeSort_reflect (B := []) hB with ⟨B₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := B₀) hbody with ⟨body₀, rfl, hbody₀⟩
    refine ⟨∅, HolTerm.eqApp B₀ (.app (.abs A₀ (HolTerm.close0 x A₀ body₀)) (.fvar x A₀)) body₀,
      by simp, by simp [transTerm_close0], fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.app hbody₀.abs_close0 .fvar, hbody₀⟩, ?_⟩
    exact ⟨(HOLLightDeriv.beta (withEta := withEta) (x := x) (A := A₀)
      (impToAnd_hasType hbody₀)).castCtx (by simp) |>.castConcl
      (by simp [impToAnd, impToAndConst, impToAnd_closeTerm])⟩
  | eqMp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, hΓ₁, hp₁wt, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, hΓ₂, _, ⟨d₂⟩⟩
    rcases transTerm_eq_eqApp_iff hp₁.symm with ⟨A₀, s₀, t₀, hA, rfl, rfl, rfl⟩
    have hbool : A₀ = .bool := transType_injective (by simpa using hA.symm)
    subst hbool
    rcases transTerm_injective hp₂ with rfl
    rcases wellTyped_eqApp_iff.mp hp₁wt with ⟨_, ht⟩
    exact ⟨Γ₁ ∪ Γ₂, t₀, by simp [Finset.image_union], rfl,
      fun H hH ↦ (Finset.mem_union.mp hH).elim (hΓ₁ H) (hΓ₂ H), ht,
      ⟨(HOLLightDeriv.eqMp (by simpa [impToAnd, impToAndConst] using d₁) d₂).castCtx
        (by simp [Finset.image_union])⟩⟩
  | deductAntisym _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₀, rfl, rfl, hΓ₁, hp₀, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, q₀, rfl, rfl, hΓ₂, hq₀, ⟨d₂⟩⟩
    have hsub : (Γ₁.image impToAnd).erase (impToAnd q₀) ∪
        (Γ₂.image impToAnd).erase (impToAnd p₀) ⊆
        (Γ₁.erase q₀ ∪ Γ₂.erase p₀).image impToAnd := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_erase.mp h1 with ⟨hne, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨H, hH, rfl⟩
        exact Finset.mem_image.mpr ⟨H, Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun heq ↦ hne (heq ▸ rfl), hH⟩), rfl⟩
      · rcases Finset.mem_erase.mp h2 with ⟨hne, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨H, hH, rfl⟩
        exact Finset.mem_image.mpr ⟨H, Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨fun heq ↦ hne (heq ▸ rfl), hH⟩), rfl⟩
    have hAllWt : ∀ H ∈ (Γ₁.erase q₀ ∪ Γ₂.erase p₀).image impToAnd,
        HolTerm.WellTyped sig H .bool := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨M, hM, rfl⟩
      rcases Finset.mem_union.mp hM with h1 | h2
      · exact impToAnd_hasType (hΓ₁ M (Finset.mem_of_mem_erase h1))
      · exact impToAnd_hasType (hΓ₂ M (Finset.mem_of_mem_erase h2))
    rcases holLight_weaken_finset _ hAllWt (HOLLightDeriv.deductAntisym d₁ d₂) with ⟨dW⟩
    exact ⟨Γ₁.erase q₀ ∪ Γ₂.erase p₀, HolTerm.eqApp .bool p₀ q₀,
      by simp [Finset.image_union, Finset.image_erase transTerm_injective], by simp,
      fun H hH ↦ (Finset.mem_union.mp hH).elim (fun h ↦ hΓ₁ H (Finset.mem_of_mem_erase h))
        (fun h ↦ hΓ₂ H (Finset.mem_of_mem_erase h)),
      wellTyped_eqApp_iff.mpr ⟨hp₀, hq₀⟩,
      ⟨(dW.castCtx (Finset.union_eq_right.mpr hsub)).castConcl
        (by simp [impToAnd, impToAndConst])⟩⟩
  | inst σ hσ _ ih =>
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, hΓ₀, hp₀, ⟨d₀⟩⟩
    have hex : ∀ (x : Nat) (A₀ : HolType),
        ∃ M : HolTerm, σ x (transType A₀) = transTerm M ∧ HolTerm.WellTyped sig M A₀ :=
      fun x A₀ ↦ dkHasType_term_reflect (B := []) (hσ x (transType A₀) (transType_hasType A₀))
    choose σ₀ hσEq hσWt using hex
    have hsubstEq : ∀ M : HolTerm,
        DkTerm.subst σ (transTerm M) = transTerm (HolTerm.subst σ₀ M) :=
      dkSubst_transTerm_eq hσEq
    refine ⟨Γ₀.image (HolTerm.subst σ₀), HolTerm.subst σ₀ p₀, ?_, hsubstEq p₀,
      fun H hH ↦ by
        rcases Finset.mem_image.mp hH with ⟨M, hM, rfl⟩
        exact (hΓ₀ M hM).substTerm hσWt,
      hp₀.substTerm hσWt, ?_⟩
    · ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.subst σ₀ M, ⟨M, hM, rfl⟩, (hsubstEq M).symm⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨transTerm M, ⟨M, hM, rfl⟩, hsubstEq M⟩
    · refine ⟨(HOLLightDeriv.inst (fun x A ↦ impToAnd (σ₀ x A))
        (fun x A ↦ impToAnd_hasType (hσWt x A)) d₀).castCtx ?_ |>.castConcl
        (impToAnd_subst σ₀ p₀).symm⟩
      ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.subst σ₀ M, ⟨M, hM, rfl⟩, impToAnd_subst σ₀ M⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨impToAnd M, ⟨M, hM, rfl⟩, (impToAnd_subst σ₀ M).symm⟩
  | instType θ hθ _ ih =>
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, hΓ₀, hp₀, ⟨d₀⟩⟩
    have hex : ∀ α : Nat, ∃ T : HolType, θ α = transType T :=
      fun α ↦ dkHasType_typeSort_reflect (B := []) (hθ α)
    choose θ₀ hθEq using hex
    have hfun : θ = fun α ↦ transType (θ₀ α) := funext hθEq
    subst hfun
    refine ⟨Γ₀.image (HolTerm.instTy θ₀), HolTerm.instTy θ₀ p₀, ?_,
      (transTerm_instTy θ₀ hp₀).symm,
      fun H hH ↦ by
        rcases Finset.mem_image.mp hH with ⟨M, hM, rfl⟩
        simpa using (hΓ₀ M hM).instTy θ₀,
      by simpa using hp₀.instTy θ₀, ?_⟩
    · ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.instTy θ₀ M, ⟨M, hM, rfl⟩, transTerm_instTy θ₀ (hΓ₀ M hM)⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨transTerm M, ⟨M, hM, rfl⟩, (transTerm_instTy θ₀ (hΓ₀ M hM)).symm⟩
    · refine ⟨(HOLLightDeriv.instType θ₀ d₀).castCtx ?_ |>.castConcl
        (impToAnd_instTy θ₀ hp₀).symm⟩
      ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨HolTerm.instTy θ₀ M, ⟨M, hM, rfl⟩, impToAnd_instTy θ₀ (hΓ₀ M hM)⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨impToAnd M, ⟨M, hM, rfl⟩, (impToAnd_instTy θ₀ (hΓ₀ M hM)).symm⟩
  | dkMP _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₁, rfl, hp₁, hΓ₁, hp₁wt, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, p₂, rfl, hp₂, hΓ₂, _, ⟨d₂⟩⟩
    rcases transTerm_eq_impApp_iff hp₁.symm with ⟨p₀, q₀, rfl, rfl, rfl⟩
    rcases transTerm_injective hp₂ with rfl
    rcases wellTyped_impApp_iff.mp hp₁wt with ⟨_, hq₀⟩
    have dQ : HOLLightDeriv withEta sig (Γ₁.image impToAnd) (impToAnd q₀) :=
      holLight_conjunct2 (by simpa [impToAnd, impToAndConst] using d₁)
    rcases holLight_weaken_finset (Γ₂.image impToAnd) (fun H hH ↦ by
      rcases Finset.mem_image.mp hH with ⟨M, hM, rfl⟩; exact impToAnd_hasType (hΓ₂ M hM)) dQ
      with ⟨dQ'⟩
    exact ⟨Γ₁ ∪ Γ₂, q₀, by simp [Finset.image_union], rfl,
      fun H hH ↦ (Finset.mem_union.mp hH).elim (hΓ₁ H) (hΓ₂ H), hq₀,
      ⟨dQ'.castCtx (by simp [Finset.image_union])⟩⟩
  | literalDisch _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, p₀, rfl, rfl, hΓ₁, hp₀, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂, q₀, rfl, rfl, hΓ₂, hq₀, ⟨d₂⟩⟩
    exact ⟨Γ₁ ∪ Γ₂, HolTerm.impApp p₀ q₀, by simp [Finset.image_union], by simp,
      fun H hH ↦ (Finset.mem_union.mp hH).elim (hΓ₁ H) (hΓ₂ H),
      wellTyped_impApp_iff.mpr ⟨hp₀, hq₀⟩,
      ⟨(holLight_conj d₁ d₂).castCtx (by simp [Finset.image_union]) |>.castConcl
        (by simp [impToAnd, impToAndConst])⟩⟩
  | @dkGEN Γ A x p hA hfresh _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases ih with ⟨Γ₀, p₀, rfl, rfl, hΓ₀, hp₀, ⟨d₀⟩⟩
    have hfr : (x, A₀) ∉ HolTerm.fvCtx Γ₀ := by rwa [← mem_dkFvCtx_image_transTerm]
    have hfr' : (x, A₀) ∉ HolTerm.fvCtx (Γ₀.image impToAnd) := by
      rw [HolTerm.mem_fvCtx]; rintro ⟨_, hmem, hv⟩
      rcases Finset.mem_image.mp hmem with ⟨H, hH, rfl⟩
      rw [impToAnd_fv] at hv
      exact hfr (HolTerm.mem_fvCtx.mpr ⟨H, hH, hv⟩)
    exact ⟨Γ₀, HolTerm.forallAbs A₀ (HolTerm.close0 x A₀ p₀), rfl, by simp [transTerm_close0],
      hΓ₀, wellTyped_forallAbs_iff.mpr hp₀.close0,
      ⟨(holLight_gen hfr' d₀).castConcl (by simp [impToAnd, impToAndConst, impToAnd_closeTerm])⟩⟩
  | dkSPEC hA hu _ ih =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀) hu with ⟨u₀, rfl, hu₀⟩
    rcases ih with ⟨Γ₀, p₀, rfl, hp₀, hΓ₀, hp₀wt, ⟨d₀⟩⟩
    rcases transTerm_eq_forallAbs_iff hp₀.symm with ⟨A₁, body₀, hAeq, rfl, rfl⟩
    rcases transType_injective hAeq with rfl
    exact ⟨Γ₀, HolTerm.open0 u₀ body₀, rfl, by simp [transTerm_open0], hΓ₀,
      (wellTyped_forallAbs_iff.mp hp₀wt).open0 hu₀,
      ⟨(holLight_spec (impToAnd_hasType hu₀)
        (by simpa [impToAnd, impToAndConst] using d₀)).castConcl
        (by simp [impToAnd_openTerm])⟩⟩
  | defTop =>
    have hwt := holalaTopDef_wellTyped sig
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const sig.isInstance_top, hwt⟩,
      ⟨(HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType hwt)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | defAnd =>
    have hwt := holalaAndDef_wellTyped sig
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const sig.isInstance_and, hwt⟩,
      ⟨(HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType hwt)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | @defExists A =>
    have hwt := holExistsDef_wellTyped sig A
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_exists A), hwt⟩,
      ⟨(HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType hwt)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | defOr =>
    have hwt := holOrDef_wellTyped sig
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const sig.isInstance_or, hwt⟩,
      ⟨(HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType hwt)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | defBot =>
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const sig.isInstance_bot, holBotDef_wellTyped sig⟩,
      ⟨(HOLLightDeriv.defBot (withEta := withEta) (sig := sig)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | defNot =>
    have hwt := holNotDef_wellTyped sig
    exact ⟨∅, _, by simp, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const sig.isInstance_not, hwt⟩,
      ⟨(HOLLightDeriv.refl (withEta := withEta) (impToAnd_hasType hwt)).castCtx (by simp)
        |>.castConcl (by rfl)⟩⟩
  | etaAx hEta hA hB hf =>
    rcases dkHasType_typeSort_reflect (B := []) hA with ⟨A₀, rfl⟩
    rcases dkHasType_typeSort_reflect (B := []) hB with ⟨B₀, rfl⟩
    rcases dkHasType_term_reflect (B := []) (A := A₀.arr B₀) (by simpa [transType_arr] using hf)
      with ⟨f₀, rfl, hf₀⟩
    exact ⟨∅, HolTerm.eqApp (A₀.arr B₀) (.abs A₀ (.app f₀ (.bvar 0))) f₀,
      by simp, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.abs (.app (hf₀.weaken_append (B' := [A₀])) (.bvar rfl)), hf₀⟩,
      ⟨(HOLLightDeriv.etaAx hEta (impToAnd_hasType hf₀)).castCtx (by simp)
        |>.castConcl (by simp [impToAnd, impToAndConst])⟩⟩

/-- **Formalization Note Counterexample (`main.tex:1374, 1404`)**: With the literal unparenthesized
`DISCH` rule `proof p → proof q → proof (imp p q)`, even the full extended Dedukti/HOLALA system
(with all 13 other primitive rules, all 6 HOLALA definitions, and optional `ETA_AX`) cannot derive
`∅ ⊢ proof (imp p p)` for a boolean variable `p`. -/
theorem literal_dedukti_disch_inadequate (withEta : Bool) (sig : ConstSig) :
    ¬ DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.impApp (.fvar 0 .bool) (.fvar 0 .bool))) := by
  intro h
  rcases dkLiteralDisch_to_holLight h with ⟨Γ₀, p₀, hΓ, hp, _, _, ⟨d⟩⟩
  rcases transTerm_injective hp with rfl
  have hΓempty : Γ₀ = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have : transTerm x ∈ (∅ : Finset DkTerm) := hΓ ▸ Finset.mem_image_of_mem _ hx
    exact Finset.notMem_empty _ this
  subst hΓempty
  exact not_valid_empty_and_fvar_self (by simpa [impToAnd, impToAndConst] using holLight_sound d)

/-- Corollary of `literal_dedukti_disch_inadequate`: the literal unparenthesized `DISCH` rule also
cannot derive the closed tautology `∅ ⊢ proof (imp ⊥ ⊥)`. -/
theorem literal_dedukti_disch_cannot_prove_bot_imp_bot (withEta : Bool) (sig : ConstSig) :
    ¬ DkHasProofLiteralDisch withEta sig ∅
      (transTerm (HolTerm.impApp HolTerm.botConst HolTerm.botConst)) := by
  intro h
  rcases dkLiteralDisch_to_holLight h with ⟨Γ₀, p₀, hΓ, hp, _, _, ⟨d⟩⟩
  rcases transTerm_injective hp with rfl
  have hΓempty : Γ₀ = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have : transTerm x ∈ (∅ : Finset DkTerm) := hΓ ▸ Finset.mem_image_of_mem _ hx
    exact Finset.notMem_empty _ this
  subst hΓempty
  exact not_valid_empty_and_bot_bot (by simpa [impToAnd, impToAndConst] using holLight_sound d)

/-- Sharp repair verification: with the repaired higher-order `DISCH` rule (`dkDISCH`), extended
Dedukti derives `∅ ⊢ proof (imp |p| |p|)` for every well-typed boolean formula `p`. -/
theorem repaired_dedukti_disch_derives_refl (withEta : Bool) (sig : ConstSig) {p : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) :
    ∃ D : DkProof, DkHasProof withEta sig ∅ D (transTerm (HolTerm.impApp p p)) := by
  have d : HOLALADeriv withEta sig ∅ (HolTerm.impApp p p) :=
    (HOLALADeriv.disch hp (.assume hp)).castCtx (by simp)
  exact ⟨transDeriv d, by simpa using transDeriv_hasProof d⟩

/-! ### Joint Non-Degenerate Non-Vacuity Witness -/

/-- A concrete polymorphic arithmetic/predicate signature for non-vacuity verification:
`zero : ind`, `succ : ind → ind`, `id : α → α`, and `P : ind → bool`. -/
def arithSig : ConstSig where
  userScheme
    | "zero" => .ind
    | "succ" => HolType.ind.arr .ind
    | "id" => (HolType.tvar 0).arr (.tvar 0)
    | "P" => HolType.ind.arr .bool
    | _ => .ind

/-- **Joint Non-Degenerate Non-Vacuity Witness**: On the concrete polymorphic signature `arithSig`
and non-trivial sequent `{∀ x : ind. P x} ⊢ P (succ (id zero))`, HOLALA, HOL Light, Dedukti
proof checking (`DkHasProof`), and standard HOL semantics (`Valid`) are all jointly inhabited. -/
theorem joint_nonvacuity_witness :
    let zeroT : HolTerm := .const (.user "zero") .ind
    let succT : HolTerm := .const (.user "succ") (HolType.ind.arr .ind)
    let idInd : HolTerm := .const (.user "id") (HolType.ind.arr .ind)
    let pConst : HolTerm := .const (.user "P") (HolType.ind.arr .bool)
    let hyp : HolTerm := HolTerm.forallAbs .ind (.app pConst (.bvar 0))
    let concl : HolTerm := .app pConst (.app succT (.app idInd zeroT))
    Nonempty (HOLALADeriv false arithSig {hyp} concl) ∧
      Nonempty (HOLLightDeriv false arithSig {hyp} concl) ∧
      (Cslib.Logic.InferenceSystem.DerivableIn (HOLLightKernel true arithSig)
        (({hyp} : Finset HolTerm), concl) ↔
        Cslib.Logic.InferenceSystem.DerivableIn (HOLALAKernel true arithSig)
          (({hyp} : Finset HolTerm), concl)) ∧
      (∃ D : DkProof,
        DkHasProof false arithSig (({hyp} : Finset HolTerm).image transTerm) D
          (transTerm concl)) ∧
      Valid {hyp} concl := by
  intro zeroT succT idInd pConst hyp concl
  have hZero : HolTerm.WellTyped arithSig zeroT .ind :=
    .const ⟨HolType.tvar, by simp [arithSig]⟩
  have hSucc : HolTerm.WellTyped arithSig succT (HolType.ind.arr .ind) :=
    .const ⟨HolType.tvar, by simp [arithSig]⟩
  have hId : HolTerm.WellTyped arithSig idInd (HolType.ind.arr .ind) :=
    .const ⟨fun _ ↦ .ind, by simp [arithSig]⟩
  have hArg : HolTerm.WellTyped arithSig (.app succT (.app idInd zeroT)) .ind :=
    .app hSucc (.app hId hZero)
  have hHyp : HolTerm.WellTyped arithSig hyp .bool :=
    wellTyped_forallAbs_iff.mpr (.app (.const ⟨HolType.tvar, by simp [arithSig]⟩) (.bvar rfl))
  have dAla : HOLALADeriv false arithSig {hyp} concl :=
    (HOLALADeriv.spec hArg (.assume hHyp)).castConcl (by simp [concl, pConst])
  have dLight : HOLLightDeriv false arithSig {hyp} concl := holala_to_holLight dAla
  have hDk : DkHasProof false arithSig (({hyp} : Finset HolTerm).image transTerm)
      (transDeriv dAla) (transTerm concl) := transDeriv_hasProof dAla
  exact ⟨⟨dAla⟩, ⟨dLight⟩, holLight_equiv_holala arithSig {hyp} concl,
    ⟨transDeriv dAla, hDk⟩, dkHasProof_sound hDk⟩

end Papers.arxiv_2412_20973
