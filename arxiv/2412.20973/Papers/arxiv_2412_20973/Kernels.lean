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

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2412_20973.Syntax
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# HOL Light and HOLALA Primitive Kernels

Formalization of the ten primitive inference rules of HOL Light (Table 2, `holrules1`,
`main.tex:1260-1281`), the four added primitive inference rules of HOLALA (`MP`, `GEN`, `DISCH`,
`SPEC`; Section 3, `main.tex:1291-1300`), the Table 1 connective definitions (`tb:logicdefine`),
and the optional axiom of extensionality (`ETA_AX`, `main.tex:1329`).

Both kernels are registered as `Cslib.Logic.InferenceSystem` instances on sequents
`Finset HolTerm × HolTerm`.

## Main definitions

- `termType`: deterministic type inference helper on well-typed HOL terms.
- `HOLLightDeriv` and `HOLALADeriv`: explicit `Type`-valued derivation trees with exact rule-step
  metrics `HOLLightDeriv.size` and `HOLALADeriv.size`.
- `HOLLightKernel` and `HOLALAKernel`: `Cslib.Logic.InferenceSystem` tags for both kernels.

## Main results

- `termType_eq_some`: `termType` recovers the unique type of every well-typed term.
- `HOLLightDeriv.wellTyped` and `HOLALADeriv.wellTyped`: every derivable sequent has well-typed
  boolean hypotheses and conclusion.
- `HOLLightDeriv.size_pos` and `HOLALADeriv.size_pos`: every derivation has at least 1 step.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Deterministic Type Inference Helper -/

/-- Compute the unique type of a well-typed HOL term in bound-variable context `B`. -/
def termType (B : List HolType) : HolTerm → Option HolType
  | .bvar k => B[k]?
  | .fvar _ A => some A
  | .const _ A => some A
  | .abs A M => (termType (A :: B) M).map (A.arr ·)
  | .app M _ =>
    match termType B M with
    | some (.tyOp "fun" [_, C]) => some C
    | _ => none

theorem termType_eq_some {sig : ConstSig} {B : List HolType} {M : HolTerm} {A : HolType}
    (h : HolTerm.HasType sig B M A) : termType B M = some A := by
  induction h with
  | bvar hk => exact hk
  | fvar => rfl
  | const => rfl
  | abs _ ih => simp [termType, ih]
  | app _ _ ihM _ => simp [termType, ihM]

/-! ### HOL Light and HOLALA Derivation Trees -/

/-- Explicit derivation trees of the HOL Light kernel: the 10 primitive inference rules of
Table 2 (`holrules1`, `main.tex:1260-1281`), the 8 axiomatic connective definitions of Table 1
(`tb:logicdefine`, `main.tex:1234-1254`), and optionally the axiom of extensionality `ETA_AX`
(`main.tex:1329`). -/
inductive HOLLightDeriv (withEta : Bool) (sig : ConstSig) :
    Finset HolTerm → HolTerm → Type where
  /-- `ASSUME`: `{A} ⊢ A`. -/
  | assume {A : HolTerm} (hA : HolTerm.WellTyped sig A .bool) :
      HOLLightDeriv withEta sig {A} A
  /-- `REFL`: `⊢ t = t`. -/
  | refl {A : HolType} {t : HolTerm} (ht : HolTerm.WellTyped sig t A) :
      HOLLightDeriv withEta sig ∅ (HolTerm.eqApp A t t)
  /-- `TRANS`: `Γ ⊢ s = t` and `Δ ⊢ t = u` yield `Γ ∪ Δ ⊢ s = u`. -/
  | trans {Γ Δ : Finset HolTerm} {A : HolType} {s t u : HolTerm}
      (d₁ : HOLLightDeriv withEta sig Γ (HolTerm.eqApp A s t))
      (d₂ : HOLLightDeriv withEta sig Δ (HolTerm.eqApp A t u)) :
      HOLLightDeriv withEta sig (Γ ∪ Δ) (HolTerm.eqApp A s u)
  /-- `MK_COMB`: `Γ ⊢ f = g` and `Δ ⊢ x = y` yield `Γ ∪ Δ ⊢ f x = g y`. -/
  | mkComb {Γ Δ : Finset HolTerm} {A B : HolType} {f g x y : HolTerm}
      (d₁ : HOLLightDeriv withEta sig Γ (HolTerm.eqApp (A.arr B) f g))
      (d₂ : HOLLightDeriv withEta sig Δ (HolTerm.eqApp A x y)) :
      HOLLightDeriv withEta sig (Γ ∪ Δ) (HolTerm.eqApp B (.app f x) (.app g y))
  /-- `ABS`: `Γ ⊢ s = t` with `(x, A) ∉ fv(Γ)` yields `Γ ⊢ (λ x : A. s) = (λ x : A. t)`. -/
  | abs {Γ : Finset HolTerm} {x : Nat} {A B : HolType} {s t : HolTerm}
      (hfresh : (x, A) ∉ HolTerm.fvCtx Γ)
      (d : HOLLightDeriv withEta sig Γ (HolTerm.eqApp B s t)) :
      HOLLightDeriv withEta sig Γ
        (HolTerm.eqApp (A.arr B) (.abs A (HolTerm.close0 x A s)) (.abs A (HolTerm.close0 x A t)))
  /-- `BETA`: `⊢ (λ x : A. body) x = body`. -/
  | beta {x : Nat} {A B : HolType} {body : HolTerm}
      (hbody : HolTerm.WellTyped sig body B) :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp B (.app (.abs A (HolTerm.close0 x A body)) (.fvar x A)) body)
  /-- `EQ_MP`: `Γ ⊢ p = q` and `Δ ⊢ p` yield `Γ ∪ Δ ⊢ q`. -/
  | eqMp {Γ Δ : Finset HolTerm} {p q : HolTerm}
      (d₁ : HOLLightDeriv withEta sig Γ (HolTerm.eqApp .bool p q))
      (d₂ : HOLLightDeriv withEta sig Δ p) :
      HOLLightDeriv withEta sig (Γ ∪ Δ) q
  /-- `DEDUCT_ANTISYM_RULE`: `Γ ⊢ p` and `Δ ⊢ q` yield `(Γ \ {q}) ∪ (Δ \ {p}) ⊢ p = q`. -/
  | deductAntisym {Γ Δ : Finset HolTerm} {p q : HolTerm}
      (d₁ : HOLLightDeriv withEta sig Γ p)
      (d₂ : HOLLightDeriv withEta sig Δ q) :
      HOLLightDeriv withEta sig (Γ.erase q ∪ Δ.erase p) (HolTerm.eqApp .bool p q)
  /-- `INST`: simultaneous term-variable instantiation. -/
  | inst {Γ : Finset HolTerm} {p : HolTerm} (σ : Nat → HolType → HolTerm)
      (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A)
      (d : HOLLightDeriv withEta sig Γ p) :
      HOLLightDeriv withEta sig (Γ.image (HolTerm.subst σ)) (HolTerm.subst σ p)
  /-- `INST_TYPE`: simultaneous type-variable instantiation. -/
  | instType {Γ : Finset HolTerm} {p : HolTerm} (θ : Nat → HolType)
      (d : HOLLightDeriv withEta sig Γ p) :
      HOLLightDeriv withEta sig (Γ.image (HolTerm.instTy θ)) (HolTerm.instTy θ p)
  /-- HOL Light definition of `⊤` (Table 1, `main.tex:1245`). -/
  | defTop : HOLLightDeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.topConst holLightTopDef)
  /-- HOL Light definition of `∧` (Table 1, `main.tex:1247`). -/
  | defAnd :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
          HolTerm.andConst holLightAndDef)
  /-- HOL Light definition of `→` (Table 1, `main.tex:1241`). -/
  | defImp :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
          HolTerm.impConst holLightImpDef)
  /-- HOL Light definition of `∀_A` (Table 1, `main.tex:1242`). -/
  | defForall (A : HolType) :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp ((A.arr .bool).arr .bool)
          (HolTerm.forallConst A) (holLightForallDef A))
  /-- Shared definition of `∃_A` (Table 1, `main.tex:1244`). -/
  | defExists (A : HolType) :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp ((A.arr .bool).arr .bool)
          (HolTerm.existsConst A) (holExistsDef A))
  /-- Shared definition of `∨` (Table 1, `main.tex:1248`). -/
  | defOr :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool)) HolTerm.orConst holOrDef)
  /-- Shared definition of `⊥` (Table 1, `main.tex:1246`). -/
  | defBot : HOLLightDeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.botConst holBotDef)
  /-- Shared definition of `¬` (Table 1, `main.tex:1249`). -/
  | defNot :
      HOLLightDeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr .bool) HolTerm.notConst holNotDef)
  /-- Axiom of extensionality `ETA_AX`: `⊢ (λ x : A. f x) = f` (`main.tex:1329`). -/
  | etaAx (hEta : withEta = true) {A B : HolType} {f : HolTerm}
      (hf : HolTerm.WellTyped sig f (A.arr B)) :
      HOLLightDeriv withEta sig ∅ (HolTerm.eqApp (A.arr B) (.abs A (.app f (.bvar 0))) f)

/-- Explicit derivation trees of the HOLALA extended kernel: the 10 HOL Light primitive rules,
the 4 added primitive rules `MP`, `DISCH`, `GEN`, `SPEC` (Section 3, `main.tex:1291-1300`), the
6 modified/shared axiomatic connective definitions of Table 1 (`tb:logicdefine`, with the sharp
repaired `∧` formula from `main.tex:1247`), and optionally `ETA_AX` (`main.tex:1329`). -/
inductive HOLALADeriv (withEta : Bool) (sig : ConstSig) :
    Finset HolTerm → HolTerm → Type where
  /-- `ASSUME`: `{A} ⊢ A`. -/
  | assume {A : HolTerm} (hA : HolTerm.WellTyped sig A .bool) :
      HOLALADeriv withEta sig {A} A
  /-- `REFL`: `⊢ t = t`. -/
  | refl {A : HolType} {t : HolTerm} (ht : HolTerm.WellTyped sig t A) :
      HOLALADeriv withEta sig ∅ (HolTerm.eqApp A t t)
  /-- `TRANS`: `Γ ⊢ s = t` and `Δ ⊢ t = u` yield `Γ ∪ Δ ⊢ s = u`. -/
  | trans {Γ Δ : Finset HolTerm} {A : HolType} {s t u : HolTerm}
      (d₁ : HOLALADeriv withEta sig Γ (HolTerm.eqApp A s t))
      (d₂ : HOLALADeriv withEta sig Δ (HolTerm.eqApp A t u)) :
      HOLALADeriv withEta sig (Γ ∪ Δ) (HolTerm.eqApp A s u)
  /-- `MK_COMB`: `Γ ⊢ f = g` and `Δ ⊢ x = y` yield `Γ ∪ Δ ⊢ f x = g y`. -/
  | mkComb {Γ Δ : Finset HolTerm} {A B : HolType} {f g x y : HolTerm}
      (d₁ : HOLALADeriv withEta sig Γ (HolTerm.eqApp (A.arr B) f g))
      (d₂ : HOLALADeriv withEta sig Δ (HolTerm.eqApp A x y)) :
      HOLALADeriv withEta sig (Γ ∪ Δ) (HolTerm.eqApp B (.app f x) (.app g y))
  /-- `ABS`: `Γ ⊢ s = t` with `(x, A) ∉ fv(Γ)` yields `Γ ⊢ (λ x : A. s) = (λ x : A. t)`. -/
  | abs {Γ : Finset HolTerm} {x : Nat} {A B : HolType} {s t : HolTerm}
      (hfresh : (x, A) ∉ HolTerm.fvCtx Γ)
      (d : HOLALADeriv withEta sig Γ (HolTerm.eqApp B s t)) :
      HOLALADeriv withEta sig Γ
        (HolTerm.eqApp (A.arr B) (.abs A (HolTerm.close0 x A s)) (.abs A (HolTerm.close0 x A t)))
  /-- `BETA`: `⊢ (λ x : A. body) x = body`. -/
  | beta {x : Nat} {A B : HolType} {body : HolTerm}
      (hbody : HolTerm.WellTyped sig body B) :
      HOLALADeriv withEta sig ∅
        (HolTerm.eqApp B (.app (.abs A (HolTerm.close0 x A body)) (.fvar x A)) body)
  /-- `EQ_MP`: `Γ ⊢ p = q` and `Δ ⊢ p` yield `Γ ∪ Δ ⊢ q`. -/
  | eqMp {Γ Δ : Finset HolTerm} {p q : HolTerm}
      (d₁ : HOLALADeriv withEta sig Γ (HolTerm.eqApp .bool p q))
      (d₂ : HOLALADeriv withEta sig Δ p) :
      HOLALADeriv withEta sig (Γ ∪ Δ) q
  /-- `DEDUCT_ANTISYM_RULE`: `Γ ⊢ p` and `Δ ⊢ q` yield `(Γ \ {q}) ∪ (Δ \ {p}) ⊢ p = q`. -/
  | deductAntisym {Γ Δ : Finset HolTerm} {p q : HolTerm}
      (d₁ : HOLALADeriv withEta sig Γ p)
      (d₂ : HOLALADeriv withEta sig Δ q) :
      HOLALADeriv withEta sig (Γ.erase q ∪ Δ.erase p) (HolTerm.eqApp .bool p q)
  /-- `INST`: simultaneous term-variable instantiation. -/
  | inst {Γ : Finset HolTerm} {p : HolTerm} (σ : Nat → HolType → HolTerm)
      (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A)
      (d : HOLALADeriv withEta sig Γ p) :
      HOLALADeriv withEta sig (Γ.image (HolTerm.subst σ)) (HolTerm.subst σ p)
  /-- `INST_TYPE`: simultaneous type-variable instantiation. -/
  | instType {Γ : Finset HolTerm} {p : HolTerm} (θ : Nat → HolType)
      (d : HOLALADeriv withEta sig Γ p) :
      HOLALADeriv withEta sig (Γ.image (HolTerm.instTy θ)) (HolTerm.instTy θ p)
  /-- HOLALA primitive `MP`: `Γ ⊢ p → q` and `Δ ⊢ p` yield `Γ ∪ Δ ⊢ q` (`main.tex:1296`). -/
  | mp {Γ Δ : Finset HolTerm} {p q : HolTerm}
      (d₁ : HOLALADeriv withEta sig Γ (HolTerm.impApp p q))
      (d₂ : HOLALADeriv withEta sig Δ p) :
      HOLALADeriv withEta sig (Γ ∪ Δ) q
  /-- HOLALA primitive `DISCH`: `Γ ⊢ q` yields `Γ \ {p} ⊢ p → q` (`main.tex:1298`). -/
  | disch {Γ : Finset HolTerm} {p q : HolTerm}
      (hp : HolTerm.WellTyped sig p .bool)
      (d : HOLALADeriv withEta sig Γ q) :
      HOLALADeriv withEta sig (Γ.erase p) (HolTerm.impApp p q)
  /-- HOLALA primitive `GEN`: `Γ ⊢ p` with `(x, A) ∉ fv(Γ)` yields `Γ ⊢ ∀ x : A. p`
  (`main.tex:1297`). -/
  | gen {Γ : Finset HolTerm} {x : Nat} {A : HolType} {p : HolTerm}
      (hfresh : (x, A) ∉ HolTerm.fvCtx Γ)
      (d : HOLALADeriv withEta sig Γ p) :
      HOLALADeriv withEta sig Γ (HolTerm.forallAbs A (HolTerm.close0 x A p))
  /-- HOLALA primitive `SPEC`: `Γ ⊢ ∀ x : A. body` yields `Γ ⊢ body[u/x]` (`main.tex:1299`). -/
  | spec {Γ : Finset HolTerm} {A : HolType} {body u : HolTerm}
      (hu : HolTerm.WellTyped sig u A)
      (d : HOLALADeriv withEta sig Γ (HolTerm.forallAbs A body)) :
      HOLALADeriv withEta sig Γ (HolTerm.open0 u body)
  /-- HOLALA definition of `⊤` (Table 1, `main.tex:1245`). -/
  | defTop : HOLALADeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.topConst holalaTopDef)
  /-- HOLALA definition of `∧` (Table 1, repaired `main.tex:1247`). -/
  | defAnd :
      HOLALADeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
          HolTerm.andConst holalaAndDef)
  /-- Shared definition of `∃_A` (Table 1, `main.tex:1244`). -/
  | defExists (A : HolType) :
      HOLALADeriv withEta sig ∅
        (HolTerm.eqApp ((A.arr .bool).arr .bool)
          (HolTerm.existsConst A) (holExistsDef A))
  /-- Shared definition of `∨` (Table 1, `main.tex:1248`). -/
  | defOr :
      HOLALADeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool)) HolTerm.orConst holOrDef)
  /-- Shared definition of `⊥` (Table 1, `main.tex:1246`). -/
  | defBot : HOLALADeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.botConst holBotDef)
  /-- Shared definition of `¬` (Table 1, `main.tex:1249`). -/
  | defNot :
      HOLALADeriv withEta sig ∅
        (HolTerm.eqApp (HolType.bool.arr .bool) HolTerm.notConst holNotDef)
  /-- Axiom of extensionality `ETA_AX`: `⊢ (λ x : A. f x) = f` (`main.tex:1329`). -/
  | etaAx (hEta : withEta = true) {A B : HolType} {f : HolTerm}
      (hf : HolTerm.WellTyped sig f (A.arr B)) :
      HOLALADeriv withEta sig ∅ (HolTerm.eqApp (A.arr B) (.abs A (.app f (.bvar 0))) f)

/-- `Cslib.Logic.InferenceSystem` tag for the HOL Light kernel. -/
inductive HOLLightKernel (withEta : Bool) (sig : ConstSig) : Type where

/-- `Cslib.Logic.InferenceSystem` tag for the HOLALA kernel. -/
inductive HOLALAKernel (withEta : Bool) (sig : ConstSig) : Type where

instance instInferenceSystemHOLLight (withEta : Bool) (sig : ConstSig) :
    Cslib.Logic.InferenceSystem (HOLLightKernel withEta sig) (Finset HolTerm × HolTerm) where
  derivation s := HOLLightDeriv withEta sig s.1 s.2

instance instInferenceSystemHOLALA (withEta : Bool) (sig : ConstSig) :
    Cslib.Logic.InferenceSystem (HOLALAKernel withEta sig) (Finset HolTerm × HolTerm) where
  derivation s := HOLALADeriv withEta sig s.1 s.2

/-- Total number of primitive inference steps in a HOL Light derivation tree. -/
def HOLLightDeriv.size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm} :
    HOLLightDeriv withEta sig Γ p → Nat
  | .assume _ => 1
  | .refl _ => 1
  | .trans d₁ d₂ => d₁.size + d₂.size + 1
  | .mkComb d₁ d₂ => d₁.size + d₂.size + 1
  | .abs _ d => d.size + 1
  | .beta _ => 1
  | .eqMp d₁ d₂ => d₁.size + d₂.size + 1
  | .deductAntisym d₁ d₂ => d₁.size + d₂.size + 1
  | .inst _ _ d => d.size + 1
  | .instType _ d => d.size + 1
  | .defTop => 1
  | .defAnd => 1
  | .defImp => 1
  | .defForall _ => 1
  | .defExists _ => 1
  | .defOr => 1
  | .defBot => 1
  | .defNot => 1
  | .etaAx _ _ => 1

/-- Total number of primitive inference steps in a HOLALA derivation tree. -/
def HOLALADeriv.size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm} :
    HOLALADeriv withEta sig Γ p → Nat
  | .assume _ => 1
  | .refl _ => 1
  | .trans d₁ d₂ => d₁.size + d₂.size + 1
  | .mkComb d₁ d₂ => d₁.size + d₂.size + 1
  | .abs _ d => d.size + 1
  | .beta _ => 1
  | .eqMp d₁ d₂ => d₁.size + d₂.size + 1
  | .deductAntisym d₁ d₂ => d₁.size + d₂.size + 1
  | .inst _ _ d => d.size + 1
  | .instType _ d => d.size + 1
  | .mp d₁ d₂ => d₁.size + d₂.size + 1
  | .disch _ d => d.size + 1
  | .gen _ d => d.size + 1
  | .spec _ d => d.size + 1
  | .defTop => 1
  | .defAnd => 1
  | .defExists _ => 1
  | .defOr => 1
  | .defBot => 1
  | .defNot => 1
  | .etaAx _ _ => 1

theorem HOLLightDeriv.size_pos {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) : 1 ≤ d.size := by
  cases d <;> simp [HOLLightDeriv.size]

@[simp] theorem HOLLightDeriv.size_assume {w sig A} (h : HolTerm.WellTyped sig A .bool) :
    (HOLLightDeriv.assume (withEta := w) h).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_refl {w sig A t} (h : HolTerm.WellTyped sig t A) :
    (HOLLightDeriv.refl (withEta := w) h).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_trans {w sig Γ Δ A s t u}
    (d₁ : HOLLightDeriv w sig Γ (HolTerm.eqApp A s t))
    (d₂ : HOLLightDeriv w sig Δ (HolTerm.eqApp A t u)) :
    (HOLLightDeriv.trans d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_mkComb {w sig Γ Δ A B f g x y}
    (d₁ : HOLLightDeriv w sig Γ (HolTerm.eqApp (A.arr B) f g))
    (d₂ : HOLLightDeriv w sig Δ (HolTerm.eqApp A x y)) :
    (HOLLightDeriv.mkComb d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_abs {w sig Γ x A B s t}
    (h : (x, A) ∉ HolTerm.fvCtx Γ) (d : HOLLightDeriv w sig Γ (HolTerm.eqApp B s t)) :
    (HOLLightDeriv.abs h d).size = d.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_beta {w sig x A B body} (h : HolTerm.WellTyped sig body B) :
    (HOLLightDeriv.beta (withEta := w) (x := x) (A := A) h).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_eqMp {w sig Γ Δ p q}
    (d₁ : HOLLightDeriv w sig Γ (HolTerm.eqApp .bool p q)) (d₂ : HOLLightDeriv w sig Δ p) :
    (HOLLightDeriv.eqMp d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_deductAntisym {w sig Γ Δ p q}
    (d₁ : HOLLightDeriv w sig Γ p) (d₂ : HOLLightDeriv w sig Δ q) :
    (HOLLightDeriv.deductAntisym d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_inst {w sig Γ p} (σ : Nat → HolType → HolTerm)
    (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A) (d : HOLLightDeriv w sig Γ p) :
    (HOLLightDeriv.inst σ hσ d).size = d.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_instType {w sig Γ p} (θ : Nat → HolType)
    (d : HOLLightDeriv w sig Γ p) :
    (HOLLightDeriv.instType θ d).size = d.size + 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defTop {w sig} :
    (HOLLightDeriv.defTop (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defAnd {w sig} :
    (HOLLightDeriv.defAnd (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defImp {w sig} :
    (HOLLightDeriv.defImp (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defForall {w sig} (A : HolType) :
    (HOLLightDeriv.defForall (withEta := w) (sig := sig) A).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defExists {w sig} (A : HolType) :
    (HOLLightDeriv.defExists (withEta := w) (sig := sig) A).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defOr {w sig} :
    (HOLLightDeriv.defOr (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defBot {w sig} :
    (HOLLightDeriv.defBot (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_defNot {w sig} :
    (HOLLightDeriv.defNot (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLLightDeriv.size_etaAx {w sig} {A B : HolType} {f : HolTerm} (hw : w = true)
    (hf : HolTerm.WellTyped sig f (A.arr B)) :
    (HOLLightDeriv.etaAx hw hf).size = 1 := by rfl

theorem HOLALADeriv.size_pos {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLALADeriv withEta sig Γ p) : 1 ≤ d.size := by
  cases d <;> simp [HOLALADeriv.size]

@[simp] theorem HOLALADeriv.size_assume {w sig A} (h : HolTerm.WellTyped sig A .bool) :
    (HOLALADeriv.assume (withEta := w) h).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_refl {w sig A t} (h : HolTerm.WellTyped sig t A) :
    (HOLALADeriv.refl (withEta := w) h).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_trans {w sig Γ Δ A s t u}
    (d₁ : HOLALADeriv w sig Γ (HolTerm.eqApp A s t))
    (d₂ : HOLALADeriv w sig Δ (HolTerm.eqApp A t u)) :
    (HOLALADeriv.trans d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_mkComb {w sig Γ Δ A B f g x y}
    (d₁ : HOLALADeriv w sig Γ (HolTerm.eqApp (A.arr B) f g))
    (d₂ : HOLALADeriv w sig Δ (HolTerm.eqApp A x y)) :
    (HOLALADeriv.mkComb d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_abs {w sig Γ x A B s t}
    (h : (x, A) ∉ HolTerm.fvCtx Γ) (d : HOLALADeriv w sig Γ (HolTerm.eqApp B s t)) :
    (HOLALADeriv.abs h d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_beta {w sig x A B body} (h : HolTerm.WellTyped sig body B) :
    (HOLALADeriv.beta (withEta := w) (x := x) (A := A) h).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_eqMp {w sig Γ Δ p q}
    (d₁ : HOLALADeriv w sig Γ (HolTerm.eqApp .bool p q)) (d₂ : HOLALADeriv w sig Δ p) :
    (HOLALADeriv.eqMp d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_deductAntisym {w sig Γ Δ p q}
    (d₁ : HOLALADeriv w sig Γ p) (d₂ : HOLALADeriv w sig Δ q) :
    (HOLALADeriv.deductAntisym d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_inst {w sig Γ p} (σ : Nat → HolType → HolTerm)
    (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A) (d : HOLALADeriv w sig Γ p) :
    (HOLALADeriv.inst σ hσ d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_instType {w sig Γ p} (θ : Nat → HolType)
    (d : HOLALADeriv w sig Γ p) :
    (HOLALADeriv.instType θ d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_mp {w sig Γ Δ p q}
    (d₁ : HOLALADeriv w sig Γ (HolTerm.impApp p q)) (d₂ : HOLALADeriv w sig Δ p) :
    (HOLALADeriv.mp d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_disch {w sig Γ p q}
    (hp : HolTerm.WellTyped sig p .bool) (d : HOLALADeriv w sig Γ q) :
    (HOLALADeriv.disch hp d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_gen {w sig Γ x A p}
    (h : (x, A) ∉ HolTerm.fvCtx Γ) (d : HOLALADeriv w sig Γ p) :
    (HOLALADeriv.gen h d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_spec {w sig Γ A body u}
    (hu : HolTerm.WellTyped sig u A) (d : HOLALADeriv w sig Γ (HolTerm.forallAbs A body)) :
    (HOLALADeriv.spec hu d).size = d.size + 1 := by rfl
@[simp] theorem HOLALADeriv.size_defTop {w sig} :
    (HOLALADeriv.defTop (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_defAnd {w sig} :
    (HOLALADeriv.defAnd (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_defExists {w sig} (A : HolType) :
    (HOLALADeriv.defExists (withEta := w) (sig := sig) A).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_defOr {w sig} :
    (HOLALADeriv.defOr (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_defBot {w sig} :
    (HOLALADeriv.defBot (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_defNot {w sig} :
    (HOLALADeriv.defNot (withEta := w) (sig := sig)).size = 1 := by rfl
@[simp] theorem HOLALADeriv.size_etaAx {w sig} {A B : HolType} {f : HolTerm} (hw : w = true)
    (hf : HolTerm.WellTyped sig f (A.arr B)) :
    (HOLALADeriv.etaAx hw hf).size = 1 := by rfl

/-! ### Well-Typedness Invariants -/

theorem wellTyped_eqApp_iff {sig : ConstSig} {A : HolType} {s t : HolTerm} :
    HolTerm.WellTyped sig (HolTerm.eqApp A s t) .bool ↔
      HolTerm.WellTyped sig s A ∧ HolTerm.WellTyped sig t A := by
  constructor
  · intro h
    cases h with
    | app h₁ ht =>
      cases h₁ with
      | app heq hs =>
        cases heq
        exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    exact .app (.app (.const (sig.isInstance_eq A)) hs) ht

theorem wellTyped_impApp_iff {sig : ConstSig} {p q : HolTerm} :
    HolTerm.WellTyped sig (HolTerm.impApp p q) .bool ↔
      HolTerm.WellTyped sig p .bool ∧ HolTerm.WellTyped sig q .bool := by
  constructor
  · intro h
    cases h with
    | app h₁ hq =>
      cases h₁ with
      | app himp hp =>
        cases himp
        exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    exact .app (.app (.const (sig.isInstance_imp)) hp) hq

theorem wellTyped_forallAbs_iff {sig : ConstSig} {A : HolType} {body : HolTerm} :
    HolTerm.WellTyped sig (HolTerm.forallAbs A body) .bool ↔
      HolTerm.HasType sig [A] body .bool := by
  constructor
  · intro h
    cases h with
    | app hfa habs =>
      cases hfa
      cases habs with
      | abs hbody => exact hbody
  · intro hbody
    exact .app (.const (sig.isInstance_forall A)) (.abs hbody)

/-- Every HOL Light derivation has well-typed boolean hypotheses and conclusion. -/
theorem HOLLightDeriv.wellTyped {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) :
    (∀ H ∈ Γ, HolTerm.WellTyped sig H .bool) ∧ HolTerm.WellTyped sig p .bool := by
  induction d with
  | assume hA =>
    exact ⟨fun H hH ↦ by simpa [Finset.mem_singleton.mp hH] using hA, hA⟩
  | refl ht =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), wellTyped_eqApp_iff.mpr ⟨ht, ht⟩⟩
  | trans _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨hs, _⟩
    rcases wellTyped_eqApp_iff.mp ih₂.2 with ⟨_, hu⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H),
      wellTyped_eqApp_iff.mpr ⟨hs, hu⟩⟩
  | mkComb _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp ih₂.2 with ⟨hx, hy⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H),
      wellTyped_eqApp_iff.mpr ⟨.app hf hx, .app hg hy⟩⟩
  | abs _ _ ih =>
    rcases wellTyped_eqApp_iff.mp ih.2 with ⟨hs, ht⟩
    exact ⟨ih.1, wellTyped_eqApp_iff.mpr ⟨hs.abs_close0, ht.abs_close0⟩⟩
  | beta hbody =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.app hbody.abs_close0 .fvar, hbody⟩⟩
  | eqMp _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨_, hq⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H), hq⟩
  | deductAntisym _ _ ih₁ ih₂ =>
    refine ⟨fun H hH ↦ ?_, wellTyped_eqApp_iff.mpr ⟨ih₁.2, ih₂.2⟩⟩
    rcases Finset.mem_union.mp hH with h1 | h2
    · exact ih₁.1 H (Finset.mem_of_mem_erase h1)
    · exact ih₂.1 H (Finset.mem_of_mem_erase h2)
  | inst σ hσ _ ih =>
    refine ⟨fun H hH ↦ ?_, ih.2.substTerm hσ⟩
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    exact (ih.1 H₀ hH₀).substTerm hσ
  | instType θ _ ih =>
    refine ⟨fun H hH ↦ ?_, by simpa using ih.2.instTy θ⟩
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    simpa using (ih.1 H₀ hH₀).instTy θ
  | defTop =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_top), holLightTopDef_wellTyped sig⟩⟩
  | defAnd =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_and), holLightAndDef_wellTyped sig⟩⟩
  | defImp =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_imp), holLightImpDef_wellTyped sig⟩⟩
  | defForall A =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_forall A), holLightForallDef_wellTyped sig A⟩⟩
  | defExists A =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_exists A), holExistsDef_wellTyped sig A⟩⟩
  | defOr =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_or), holOrDef_wellTyped sig⟩⟩
  | defBot =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_bot), holBotDef_wellTyped sig⟩⟩
  | defNot =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_not), holNotDef_wellTyped sig⟩⟩
  | etaAx _ hf =>
    refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), wellTyped_eqApp_iff.mpr ⟨?_, hf⟩⟩
    exact .abs (.app (by simpa using hf.weaken_append (B' := [_])) (.bvar rfl))

/-- Every HOLALA derivation has well-typed boolean hypotheses and conclusion. -/
theorem HOLALADeriv.wellTyped {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLALADeriv withEta sig Γ p) :
    (∀ H ∈ Γ, HolTerm.WellTyped sig H .bool) ∧ HolTerm.WellTyped sig p .bool := by
  induction d with
  | assume hA =>
    exact ⟨fun H hH ↦ by simpa [Finset.mem_singleton.mp hH] using hA, hA⟩
  | refl ht =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), wellTyped_eqApp_iff.mpr ⟨ht, ht⟩⟩
  | trans _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨hs, _⟩
    rcases wellTyped_eqApp_iff.mp ih₂.2 with ⟨_, hu⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H),
      wellTyped_eqApp_iff.mpr ⟨hs, hu⟩⟩
  | mkComb _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp ih₂.2 with ⟨hx, hy⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H),
      wellTyped_eqApp_iff.mpr ⟨.app hf hx, .app hg hy⟩⟩
  | abs _ _ ih =>
    rcases wellTyped_eqApp_iff.mp ih.2 with ⟨hs, ht⟩
    exact ⟨ih.1, wellTyped_eqApp_iff.mpr ⟨hs.abs_close0, ht.abs_close0⟩⟩
  | beta hbody =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.app hbody.abs_close0 .fvar, hbody⟩⟩
  | eqMp _ _ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp ih₁.2 with ⟨_, hq⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H), hq⟩
  | deductAntisym _ _ ih₁ ih₂ =>
    refine ⟨fun H hH ↦ ?_, wellTyped_eqApp_iff.mpr ⟨ih₁.2, ih₂.2⟩⟩
    rcases Finset.mem_union.mp hH with h1 | h2
    · exact ih₁.1 H (Finset.mem_of_mem_erase h1)
    · exact ih₂.1 H (Finset.mem_of_mem_erase h2)
  | inst σ hσ _ ih =>
    refine ⟨fun H hH ↦ ?_, ih.2.substTerm hσ⟩
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    exact (ih.1 H₀ hH₀).substTerm hσ
  | instType θ _ ih =>
    refine ⟨fun H hH ↦ ?_, by simpa using ih.2.instTy θ⟩
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    simpa using (ih.1 H₀ hH₀).instTy θ
  | mp _ _ ih₁ ih₂ =>
    rcases wellTyped_impApp_iff.mp ih₁.2 with ⟨_, hq⟩
    exact ⟨fun H hH ↦ (Finset.mem_union.mp hH).elim (ih₁.1 H) (ih₂.1 H), hq⟩
  | disch hp _ ih =>
    exact ⟨fun H hH ↦ ih.1 H (Finset.mem_of_mem_erase hH), wellTyped_impApp_iff.mpr ⟨hp, ih.2⟩⟩
  | gen _ _ ih =>
    exact ⟨ih.1, wellTyped_forallAbs_iff.mpr ih.2.close0⟩
  | spec hu _ ih =>
    exact ⟨ih.1, (wellTyped_forallAbs_iff.mp ih.2).open0 hu⟩
  | defTop =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_top), holalaTopDef_wellTyped sig⟩⟩
  | defAnd =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_and), holalaAndDef_wellTyped sig⟩⟩
  | defExists A =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_exists A), holExistsDef_wellTyped sig A⟩⟩
  | defOr =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_or), holOrDef_wellTyped sig⟩⟩
  | defBot =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_bot), holBotDef_wellTyped sig⟩⟩
  | defNot =>
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      wellTyped_eqApp_iff.mpr ⟨.const (sig.isInstance_not), holNotDef_wellTyped sig⟩⟩
  | etaAx _ hf =>
    refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), wellTyped_eqApp_iff.mpr ⟨?_, hf⟩⟩
    exact .abs (.app (by simpa using hf.weaken_append (B' := [_])) (.bvar rfl))

end Papers.arxiv_2412_20973
