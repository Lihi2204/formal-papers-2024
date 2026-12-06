module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.BelnapBilattice
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Prod

/-!
# Strong Kleene Propositional Language, Mixed-Consequence Logics, and Relational Operations

This module provides the foundational syntax, semantics, relational algebra, and consequence
definitions for the Strong Kleene family of three-valued logics ($\mathsf{K}_3$, $\mathsf{LP}$,
$\mathsf{ST}$, and $\mathsf{TS}$) over `KleeneThreeChain`.

## Main declarations

- **Truth-value sets and dual valuations**: `Papers.arxiv_2401_03436.strictSet`,
  `Papers.arxiv_2401_03436.tolerantSet`, `Papers.arxiv_2401_03436.dualValuation`.
- **Propositional syntax and evaluation**: `Papers.arxiv_2401_03436.SKAtom`,
  `Papers.arxiv_2401_03436.SKFormula`, `Papers.arxiv_2401_03436.SKMinusFormula`,
  `Papers.arxiv_2401_03436.SKFormula.IsLambdaFree`, `Papers.arxiv_2401_03436.SKFormula.eval`,
  `Papers.arxiv_2401_03436.SKFormula.evalAlg`, `Papers.arxiv_2401_03436.SKMinusFormula.eval`.
- **Atoms, variables, finite connectives, substitution, and operational duality**:
  `Papers.arxiv_2401_03436.SKFormula.atoms`, `Papers.arxiv_2401_03436.Finset.skAtoms`,
  `Papers.arxiv_2401_03436.SKFormula.vars`, `Papers.arxiv_2401_03436.Finset.skVars`,
  `Papers.arxiv_2401_03436.SKMinusFormula.vars`, `Papers.arxiv_2401_03436.Finset.skMinusVars`,
  `Papers.arxiv_2401_03436.SKFormula.finAnd`, `Papers.arxiv_2401_03436.SKFormula.finOr`,
  `Papers.arxiv_2401_03436.SKMinusFormula.finAnd`, `Papers.arxiv_2401_03436.SKFormula.bind`,
  `Papers.arxiv_2401_03436.SKFormula.dual`.
- **Inferences and relational operations**: `Papers.arxiv_2401_03436.Inference`,
  `Papers.arxiv_2401_03436.singletonInferences`, `Papers.arxiv_2401_03436.relComp`,
  `Papers.arxiv_2401_03436.relProd`, `Papers.arxiv_2401_03436.relSum`,
  `Papers.arxiv_2401_03436.relInv`, `Papers.arxiv_2401_03436.dualFinset`,
  `Papers.arxiv_2401_03436.negFinset`, `Papers.arxiv_2401_03436.dualInferenceSet`,
  `Papers.arxiv_2401_03436.negInferenceSet`.
- **General and concrete consequence relations**: `Papers.arxiv_2401_03436.satisfies`,
  `Papers.arxiv_2401_03436.valid`, `Papers.arxiv_2401_03436.antisatisfies`,
  `Papers.arxiv_2401_03436.antivalid`, `Papers.arxiv_2401_03436.validSet`,
  `Papers.arxiv_2401_03436.antivalidSet`, `Papers.arxiv_2401_03436.IsTheorem`,
  `Papers.arxiv_2401_03436.IsAntitheorem`,
  `Papers.arxiv_2401_03436.IsTrivialTheoremOrAntitheorem`, `Papers.arxiv_2401_03436.theoremSet`,
  `Papers.arxiv_2401_03436.antitheoremSet`, together with the concrete definitions for `K3`, `LP`,
  `ST`, `TS`, and the $\lambda$-free fragment (`k3MinusValidSet`, `lpMinusValidSet`,
  `stMinusValidSet`).

## Source correspondence

All anchors refer to `STTS.tex`:

- Section 2, Definition 2.1: `SKFormula`,
  `Inference`, `SKFormula.eval`, `strictSet`, `tolerantSet`, `lpSatisfies`, `lpValid`,
  `k3Satisfies`, `k3Valid`, `stSatisfies`, `stValid`, `tsSatisfies`, `tsValid`, `validSet`,
  `lpValidSet`, `k3ValidSet`, `stValidSet`, `tsValidSet`.
- Section 3, Definitions 3.2–3.3:
  `relComp`, `relProd`, `relSum`, `singletonInferences`.
- Section 4: `SKAtom`, `SKFormula.atoms`, `Finset.skAtoms`,
  `SKFormula.finAnd`, `SKFormula.finOr`.
- Section 6: `IsTheorem`, `IsAntitheorem`,
  `IsTrivialTheoremOrAntitheorem`, `theoremSet`, `antitheoremSet`, `k3TheoremSet`,
  `lpTheoremSet`, `stTheoremSet`, `k3AntitheoremSet`, `lpAntitheoremSet`, `stAntitheoremSet`,
  `SKMinusFormula`, `k3MinusValidSet`, `lpMinusValidSet`, `stMinusValidSet`.
- Section 7, Definitions 7.1 and 7.7:
  `negFinset`, `negInferenceSet`, `SKFormula.dual`, `dualFinset`, `dualInferenceSet`, `relInv`,
  `dualValuation`, `antisatisfies`, `antivalid`, `antivalidSet`, and concrete `K3`/`LP`/`ST`/`TS`
  antivalidity definitions.
- Section 8: `SKFormula.bind`, `SKFormula.evalAlg`,
  `SKFormula.evalAlg_bind`, `SKFormula.eval_bind`.
-/

public section

namespace Papers.arxiv_2401_03436

section TruthValues

/-- The strict set of designated truth values $S = \{1\}$ on `KleeneThreeChain`. -/
def strictSet : Set KleeneThreeChain := {.top}
lemma strictSet_def : strictSet = {.top} := by rfl
@[simp, grind =] lemma mem_strictSet_iff (x : KleeneThreeChain) :
    x ∈ strictSet ↔ x = .top := Iff.rfl

/-- The tolerant set of designated truth values $T = \{1/2, 1\}$ on `KleeneThreeChain`. -/
def tolerantSet : Set KleeneThreeChain := {x | x.IsDesignated}
lemma tolerantSet_def : tolerantSet = {x | x.IsDesignated} := by rfl
lemma mem_tolerantSet_iff_isDesignated (x : KleeneThreeChain) :
    x ∈ tolerantSet ↔ x.IsDesignated := Iff.rfl
@[simp, grind =] lemma mem_tolerantSet_iff (x : KleeneThreeChain) :
    x ∈ tolerantSet ↔ x ≠ .bot := x.isDesignated_iff_ne_bot

/-- Strict truth implies tolerant truth: `strictSet ⊆ tolerantSet`. -/
theorem strictSet_subset_tolerantSet : strictSet ⊆ tolerantSet := by
  intro x hx; simp only [mem_strictSet_iff] at hx; simp [hx]

@[simp, grind =] lemma kleeneThreeChain_inv_inv (x : KleeneThreeChain) :
    KleeneThreeChain.inv (KleeneThreeChain.inv x) = x := by cases x <;> rfl
@[simp, grind =] lemma kleeneThreeChain_inv_sup (x y : KleeneThreeChain) :
    KleeneThreeChain.inv (x ⊔ y) = KleeneThreeChain.inv x ⊓ KleeneThreeChain.inv y := by
  cases x <;> cases y <;> rfl
@[simp, grind =] lemma kleeneThreeChain_inv_inf (x y : KleeneThreeChain) :
    KleeneThreeChain.inv (x ⊓ y) = KleeneThreeChain.inv x ⊔ KleeneThreeChain.inv y := by
  cases x <;> cases y <;> rfl
@[simp, grind =] lemma kleeneThreeChain_inv_eq_top_iff {x : KleeneThreeChain} :
    KleeneThreeChain.inv x = .top ↔ x = .bot := by cases x <;> decide
@[simp, grind =] lemma kleeneThreeChain_inv_eq_bot_iff {x : KleeneThreeChain} :
    KleeneThreeChain.inv x = .bot ↔ x = .top := by cases x <;> decide
@[simp, grind =] lemma kleeneThreeChain_inv_eq_mid_iff {x : KleeneThreeChain} :
    KleeneThreeChain.inv x = .mid ↔ x = .mid := by cases x <;> decide
@[simp, grind =] lemma kleeneThreeChain_sup_eq_top_iff {x y : KleeneThreeChain} :
    x ⊔ y = .top ↔ x = .top ∨ y = .top := by cases x <;> cases y <;> decide
@[simp, grind =] lemma kleeneThreeChain_sup_eq_bot_iff {x y : KleeneThreeChain} :
    x ⊔ y = .bot ↔ x = .bot ∧ y = .bot := by cases x <;> cases y <;> decide
@[simp, grind =] lemma kleeneThreeChain_inf_eq_top_iff {x y : KleeneThreeChain} :
    x ⊓ y = .top ↔ x = .top ∧ y = .top := by cases x <;> cases y <;> decide
@[simp, grind =] lemma kleeneThreeChain_inf_eq_bot_iff {x y : KleeneThreeChain} :
    x ⊓ y = .bot ↔ x = .bot ∨ y = .bot := by cases x <;> cases y <;> decide
lemma kleeneThreeChain_sup_ne_bot_iff {x y : KleeneThreeChain} :
    x ⊔ y ≠ .bot ↔ x ≠ .bot ∨ y ≠ .bot := by cases x <;> cases y <;> decide
lemma kleeneThreeChain_inf_ne_bot_iff {x y : KleeneThreeChain} :
    x ⊓ y ≠ .bot ↔ x ≠ .bot ∧ y ≠ .bot := by cases x <;> cases y <;> decide

/-- The dual valuation $v^\star$ sending each propositional variable $p$ to `inv (v p)`. -/
def dualValuation {α : Type*} (v : α → KleeneThreeChain) (p : α) : KleeneThreeChain :=
  KleeneThreeChain.inv (v p)
lemma dualValuation_def {α : Type*} (v : α → KleeneThreeChain) :
    dualValuation v = fun p ↦ KleeneThreeChain.inv (v p) := by rfl
@[simp, grind =] lemma dualValuation_apply {α : Type*} (v : α → KleeneThreeChain) (p : α) :
    dualValuation v p = KleeneThreeChain.inv (v p) := by rfl
@[simp, grind =] lemma dualValuation_dualValuation {α : Type*} (v : α → KleeneThreeChain) :
    dualValuation (dualValuation v) = v := by funext p; simp
lemma dualValuation_involutive {α : Type*} : Function.Involutive (@dualValuation α) :=
  dualValuation_dualValuation
lemma dualValuation_bijective {α : Type*} : Function.Bijective (@dualValuation α) :=
  dualValuation_involutive.bijective

end TruthValues

section Syntax

/-- Atomic symbols of the Strong Kleene propositional language: variables and constants. -/
inductive SKAtom (α : Type*) : Type _
  | var (p : α) | top | bot | lambda
  deriving DecidableEq

/-- Default atom `.bot` of `SKAtom α`. -/
instance SKAtom.instInhabited {α : Type*} : Inhabited (SKAtom α) := ⟨.bot⟩
/-- `SKAtom α` is nontrivial since `.bot ≠ .top`. -/
instance SKAtom.instNontrivial {α : Type*} : Nontrivial (SKAtom α) := ⟨⟨.bot, .top, nofun⟩⟩

/-- Formulas of the full Strong Kleene propositional language $\mathcal{L}$ over `α`. -/
inductive SKFormula (α : Type*) : Type _
  | var (p : α) | top | bot | lambda
  | neg (φ : SKFormula α) | or (φ ψ : SKFormula α) | and (φ ψ : SKFormula α)
  deriving DecidableEq

/-- Default formula `.bot` of `SKFormula α`. -/
instance SKFormula.instInhabited {α : Type*} : Inhabited (SKFormula α) := ⟨.bot⟩
/-- `SKFormula α` is nontrivial since `.bot ≠ .top`. -/
instance SKFormula.instNontrivial {α : Type*} : Nontrivial (SKFormula α) := ⟨⟨.bot, .top, nofun⟩⟩

/-- Formulas of the $\lambda$-free Strong Kleene propositional fragment $\mathcal{L}^-$ over `α`. -/
inductive SKMinusFormula (α : Type*) : Type _
  | var (p : α) | top | bot
  | neg (φ : SKMinusFormula α) | or (φ ψ : SKMinusFormula α) | and (φ ψ : SKMinusFormula α)
  deriving DecidableEq

/-- Default formula `.bot` of `SKMinusFormula α`. -/
instance SKMinusFormula.instInhabited {α : Type*} : Inhabited (SKMinusFormula α) := ⟨.bot⟩
/-- `SKMinusFormula α` is nontrivial since `.bot ≠ .top`. -/
instance SKMinusFormula.instNontrivial {α : Type*} : Nontrivial (SKMinusFormula α) :=
  ⟨⟨.bot, .top, nofun⟩⟩

namespace SKAtom
variable {α : Type*}

/-- Canonical embedding of an atom `SKAtom α` into `SKFormula α`. -/
def toFormula : SKAtom α → SKFormula α
  | .var p => .var p | .top => .top | .bot => .bot | .lambda => .lambda
@[simp, grind =] lemma toFormula_var (p : α) : (var p).toFormula = .var p := by rfl
@[simp, grind =] lemma toFormula_top : (top : SKAtom α).toFormula = .top := by rfl
@[simp, grind =] lemma toFormula_bot : (bot : SKAtom α).toFormula = .bot := by rfl
@[simp, grind =] lemma toFormula_lambda : (lambda : SKAtom α).toFormula = .lambda := by rfl
lemma toFormula_injective : Function.Injective (@toFormula α) := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Strong Kleene truth evaluation of an atom `SKAtom α` under valuation `v`. -/
def eval (v : α → KleeneThreeChain) : SKAtom α → KleeneThreeChain
  | .var p => v p | .top => .top | .bot => .bot | .lambda => .mid
@[simp, grind =] lemma eval_var (v : α → KleeneThreeChain) (p : α) : eval v (.var p) = v p := by rfl
@[simp, grind =] lemma eval_top (v : α → KleeneThreeChain) : eval v .top = .top := by rfl
@[simp, grind =] lemma eval_bot (v : α → KleeneThreeChain) : eval v .bot = .bot := by rfl
@[simp, grind =] lemma eval_lambda (v : α → KleeneThreeChain) : eval v .lambda = .mid := by rfl
end SKAtom

namespace SKMinusFormula
variable {α : Type*}

/-- Canonical inclusion of a $\lambda$-free formula `SKMinusFormula α` into `SKFormula α`. -/
def toSKFormula : SKMinusFormula α → SKFormula α
  | .var p => .var p | .top => .top | .bot => .bot
  | .neg φ => .neg (toSKFormula φ) | .or φ ψ => .or (toSKFormula φ) (toSKFormula ψ)
  | .and φ ψ => .and (toSKFormula φ) (toSKFormula ψ)
@[simp, grind =] lemma toSKFormula_var (p : α) : (var p).toSKFormula = .var p := by rfl
@[simp, grind =] lemma toSKFormula_top : (top : SKMinusFormula α).toSKFormula = .top := by rfl
@[simp, grind =] lemma toSKFormula_bot : (bot : SKMinusFormula α).toSKFormula = .bot := by rfl
@[simp, grind =] lemma toSKFormula_neg (φ : SKMinusFormula α) :
    (neg φ).toSKFormula = .neg φ.toSKFormula := by rfl
@[simp, grind =] lemma toSKFormula_or (φ ψ : SKMinusFormula α) :
    (or φ ψ).toSKFormula = .or φ.toSKFormula ψ.toSKFormula := by rfl
@[simp, grind =] lemma toSKFormula_and (φ ψ : SKMinusFormula α) :
    (and φ ψ).toSKFormula = .and φ.toSKFormula ψ.toSKFormula := by rfl

/-- The inclusion `SKMinusFormula.toSKFormula` is injective. -/
theorem toSKFormula_injective : Function.Injective (@toSKFormula α) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp_all
  | top => cases ψ <;> simp_all
  | bot => cases ψ <;> simp_all
  | neg φ ih => cases ψ <;> first | exact congrArg neg (ih (SKFormula.neg.inj h)) | cases h
  | or φ₁ φ₂ ih₁ ih₂ => cases ψ <;> first
    | exact congrArg₂ or (ih₁ (SKFormula.or.inj h).1) (ih₂ (SKFormula.or.inj h).2) | cases h
  | and φ₁ φ₂ ih₁ ih₂ => cases ψ <;> first
    | exact congrArg₂ and (ih₁ (SKFormula.and.inj h).1) (ih₂ (SKFormula.and.inj h).2) | cases h
end SKMinusFormula

namespace SKFormula
variable {α : Type*}

/-- Predicate asserting that an `SKFormula α` contains no occurrence of `SKFormula.lambda`. -/
@[expose] def IsLambdaFree : SKFormula α → Prop
  | .var _ => True | .top => True | .bot => True | .lambda => False
  | .neg φ => IsLambdaFree φ
  | .or φ ψ => IsLambdaFree φ ∧ IsLambdaFree ψ
  | .and φ ψ => IsLambdaFree φ ∧ IsLambdaFree ψ

/-- Decidability of `SKFormula.IsLambdaFree`. -/
instance instDecidablePredIsLambdaFree : DecidablePred (@IsLambdaFree α)
  | .var _ => Decidable.isTrue trivial | .top => Decidable.isTrue trivial
  | .bot => Decidable.isTrue trivial | .lambda => Decidable.isFalse id
  | .neg φ => instDecidablePredIsLambdaFree φ
  | .or φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsLambdaFree φ) (instDecidablePredIsLambdaFree ψ)
  | .and φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsLambdaFree φ) (instDecidablePredIsLambdaFree ψ)

@[simp, grind =] lemma isLambdaFree_var (p : α) :
    IsLambdaFree (.var p) ↔ True := iff_true_intro trivial
@[simp, grind =] lemma isLambdaFree_top :
    IsLambdaFree (.top : SKFormula α) ↔ True := iff_true_intro trivial
@[simp, grind =] lemma isLambdaFree_bot :
    IsLambdaFree (.bot : SKFormula α) ↔ True := iff_true_intro trivial
@[simp, grind =] lemma isLambdaFree_lambda :
    IsLambdaFree (.lambda : SKFormula α) ↔ False := Iff.rfl
@[simp, grind =] lemma isLambdaFree_neg (φ : SKFormula α) :
    IsLambdaFree (.neg φ) ↔ IsLambdaFree φ := Iff.rfl
@[simp, grind =] lemma isLambdaFree_or (φ ψ : SKFormula α) :
    IsLambdaFree (.or φ ψ) ↔ IsLambdaFree φ ∧ IsLambdaFree ψ := Iff.rfl
@[simp, grind =] lemma isLambdaFree_and (φ ψ : SKFormula α) :
    IsLambdaFree (.and φ ψ) ↔ IsLambdaFree φ ∧ IsLambdaFree ψ := Iff.rfl
end SKFormula

/-- Every formula in the image of `SKMinusFormula.toSKFormula` is $\lambda$-free. -/
@[simp] theorem isLambdaFree_toSKFormula {α : Type*} (φ : SKMinusFormula α) :
    φ.toSKFormula.IsLambdaFree := by induction φ <;> simp [*]

/-- A formula lies in the range of `SKMinusFormula.toSKFormula` iff it is $\lambda$-free. -/
theorem mem_range_toSKFormula_iff_isLambdaFree {α : Type*} (φ : SKFormula α) :
    φ ∈ Set.range (@SKMinusFormula.toSKFormula α) ↔ φ.IsLambdaFree := by
  constructor
  · rintro ⟨ψ, rfl⟩; exact isLambdaFree_toSKFormula ψ
  · intro h
    induction φ with
    | var p => exact ⟨.var p, rfl⟩ | top => exact ⟨.top, rfl⟩ | bot => exact ⟨.bot, rfl⟩
    | lambda => simp at h
    | neg φ ih => obtain ⟨ψ, rfl⟩ := ih h; exact ⟨.neg ψ, rfl⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, rfl⟩ := ih₁ h.1; obtain ⟨ψ₂, rfl⟩ := ih₂ h.2; exact ⟨.or ψ₁ ψ₂, rfl⟩
    | and φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, rfl⟩ := ih₁ h.1; obtain ⟨ψ₂, rfl⟩ := ih₂ h.2; exact ⟨.and ψ₁ ψ₂, rfl⟩

end Syntax

section Semantics

namespace SKFormula
variable {α : Type*}

/-- Strong Kleene truth-value evaluation $v^*(\varphi)$ of a formula in `KleeneThreeChain`. -/
def eval (v : α → KleeneThreeChain) : SKFormula α → KleeneThreeChain
  | .var p => v p | .top => .top | .bot => .bot | .lambda => .mid
  | .neg φ => KleeneThreeChain.inv (eval v φ)
  | .or φ ψ => eval v φ ⊔ eval v ψ | .and φ ψ => eval v φ ⊓ eval v ψ

@[simp, grind =] lemma eval_var (v : α → KleeneThreeChain) (p : α) : eval v (.var p) = v p := by rfl
@[simp, grind =] lemma eval_top (v : α → KleeneThreeChain) : eval v .top = .top := by rfl
@[simp, grind =] lemma eval_bot (v : α → KleeneThreeChain) : eval v .bot = .bot := by rfl
@[simp, grind =] lemma eval_lambda (v : α → KleeneThreeChain) : eval v .lambda = .mid := by rfl
@[simp, grind =] lemma eval_neg (v : α → KleeneThreeChain) (φ : SKFormula α) :
    eval v (.neg φ) = KleeneThreeChain.inv (eval v φ) := by rfl
@[simp, grind =] lemma eval_or (v : α → KleeneThreeChain) (φ ψ : SKFormula α) :
    eval v (.or φ ψ) = eval v φ ⊔ eval v ψ := by rfl
@[simp, grind =] lemma eval_and (v : α → KleeneThreeChain) (φ ψ : SKFormula α) :
    eval v (.and φ ψ) = eval v φ ⊓ eval v ψ := by rfl

/-- Algebraic evaluation of a formula in an arbitrary `BoundedInvolutionLattice L`. -/
def evalAlg {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) : SKFormula α → L
  | .var p => v p | .top => ⊤ | .bot => ⊥ | .lambda => lamVal
  | .neg φ => InvolutionLattice.inv (evalAlg lamVal v φ)
  | .or φ ψ => evalAlg lamVal v φ ⊔ evalAlg lamVal v ψ
  | .and φ ψ => evalAlg lamVal v φ ⊓ evalAlg lamVal v ψ

@[simp, grind =] lemma evalAlg_var {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) (p : α) : evalAlg lamVal v (.var p) = v p := by rfl
@[simp, grind =] lemma evalAlg_top {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) : evalAlg lamVal v .top = ⊤ := by rfl
@[simp, grind =] lemma evalAlg_bot {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) : evalAlg lamVal v .bot = ⊥ := by rfl
@[simp, grind =] lemma evalAlg_lambda {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) : evalAlg lamVal v .lambda = lamVal := by rfl
@[simp, grind =] lemma evalAlg_neg {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) (φ : SKFormula α) :
    evalAlg lamVal v (.neg φ) = InvolutionLattice.inv (evalAlg lamVal v φ) := by rfl
@[simp, grind =] lemma evalAlg_or {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) (φ ψ : SKFormula α) :
    evalAlg lamVal v (.or φ ψ) = evalAlg lamVal v φ ⊔ evalAlg lamVal v ψ := by rfl
@[simp, grind =] lemma evalAlg_and {L : Type*} [BoundedInvolutionLattice L] (lamVal : L)
    (v : α → L) (φ ψ : SKFormula α) :
    evalAlg lamVal v (.and φ ψ) = evalAlg lamVal v φ ⊓ evalAlg lamVal v ψ := by rfl

/-- Algebraic evaluation in `KleeneThreeChain` with `lamVal = .mid` equals `SKFormula.eval`. -/
@[simp, grind =] theorem evalAlg_kleeneThreeChain (v : α → KleeneThreeChain)
    (φ : SKFormula α) : evalAlg .mid v φ = eval v φ := by
  induction φ with
  | var _ | top | bot | lambda => rfl
  | neg _ ih => rw [evalAlg_neg, eval_neg, ih]; rfl
  | or _ _ ih₁ ih₂ => rw [evalAlg_or, eval_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => rw [evalAlg_and, eval_and, ih₁, ih₂]
end SKFormula

@[simp, grind =] lemma SKAtom.eval_toFormula {α : Type*} (v : α → KleeneThreeChain)
    (a : SKAtom α) : a.toFormula.eval v = a.eval v := by cases a <;> rfl

namespace SKMinusFormula
variable {α : Type*}

/-- Strong Kleene truth-value evaluation of a $\lambda$-free formula in `KleeneThreeChain`. -/
def eval (v : α → KleeneThreeChain) : SKMinusFormula α → KleeneThreeChain
  | .var p => v p | .top => .top | .bot => .bot
  | .neg φ => KleeneThreeChain.inv (eval v φ)
  | .or φ ψ => eval v φ ⊔ eval v ψ | .and φ ψ => eval v φ ⊓ eval v ψ

@[simp, grind =] lemma eval_var (v : α → KleeneThreeChain) (p : α) : eval v (.var p) = v p := by rfl
@[simp, grind =] lemma eval_top (v : α → KleeneThreeChain) : eval v .top = .top := by rfl
@[simp, grind =] lemma eval_bot (v : α → KleeneThreeChain) : eval v .bot = .bot := by rfl
@[simp, grind =] lemma eval_neg (v : α → KleeneThreeChain) (φ : SKMinusFormula α) :
    eval v (.neg φ) = KleeneThreeChain.inv (eval v φ) := by rfl
@[simp, grind =] lemma eval_or (v : α → KleeneThreeChain) (φ ψ : SKMinusFormula α) :
    eval v (.or φ ψ) = eval v φ ⊔ eval v ψ := by rfl
@[simp, grind =] lemma eval_and (v : α → KleeneThreeChain) (φ ψ : SKMinusFormula α) :
    eval v (.and φ ψ) = eval v φ ⊓ eval v ψ := by rfl

/-- Evaluating `φ.toSKFormula` agrees with `SKMinusFormula.eval v φ`. -/
@[simp, grind =] theorem eval_toSKFormula (v : α → KleeneThreeChain)
    (φ : SKMinusFormula α) : φ.toSKFormula.eval v = φ.eval v := by induction φ <;> simp [*]
end SKMinusFormula

end Semantics

section AtomsAndVars

namespace SKFormula
variable {α : Type*} [DecidableEq α]

/-- The finite set `At(φ)` of atoms occurring in a formula `φ : SKFormula α`. -/
def atoms : SKFormula α → Finset (SKAtom α)
  | .var p => {.var p} | .top => {.top} | .bot => {.bot} | .lambda => {.lambda}
  | .neg φ => atoms φ | .or φ ψ => atoms φ ∪ atoms ψ | .and φ ψ => atoms φ ∪ atoms ψ

@[simp, grind =] lemma atoms_var (p : α) : atoms (.var p) = {.var p} := by rfl
@[simp, grind =] lemma atoms_top : atoms (.top : SKFormula α) = {.top} := by rfl
@[simp, grind =] lemma atoms_bot : atoms (.bot : SKFormula α) = {.bot} := by rfl
@[simp, grind =] lemma atoms_lambda : atoms (.lambda : SKFormula α) = {.lambda} := by rfl
@[simp, grind =] lemma atoms_neg (φ : SKFormula α) : atoms (.neg φ) = atoms φ := by rfl
@[simp, grind =] lemma atoms_or (φ ψ : SKFormula α) :
    atoms (.or φ ψ) = atoms φ ∪ atoms ψ := by rfl
@[simp, grind =] lemma atoms_and (φ ψ : SKFormula α) :
    atoms (.and φ ψ) = atoms φ ∪ atoms ψ := by rfl

lemma atoms_nonempty (φ : SKFormula α) : φ.atoms.Nonempty := by
  induction φ with
  | var p => exact ⟨.var p, by simp⟩ | top => exact ⟨.top, by simp⟩
  | bot => exact ⟨.bot, by simp⟩ | lambda => exact ⟨.lambda, by simp⟩
  | neg _ ih => exact ih
  | or _ _ ih _ => exact ih.mono Finset.subset_union_left
  | and _ _ ih _ => exact ih.mono Finset.subset_union_left

/-- The finite set of propositional variables occurring in a formula `φ : SKFormula α`. -/
def vars : SKFormula α → Finset α
  | .var p => {p} | .top => ∅ | .bot => ∅ | .lambda => ∅
  | .neg φ => vars φ | .or φ ψ => vars φ ∪ vars ψ | .and φ ψ => vars φ ∪ vars ψ

@[simp, grind =] lemma vars_var (p : α) : vars (.var p) = {p} := by rfl
@[simp, grind =] lemma vars_top : vars (.top : SKFormula α) = ∅ := by rfl
@[simp, grind =] lemma vars_bot : vars (.bot : SKFormula α) = ∅ := by rfl
@[simp, grind =] lemma vars_lambda : vars (.lambda : SKFormula α) = ∅ := by rfl
@[simp, grind =] lemma vars_neg (φ : SKFormula α) : vars (.neg φ) = vars φ := by rfl
@[simp, grind =] lemma vars_or (φ ψ : SKFormula α) : vars (.or φ ψ) = vars φ ∪ vars ψ := by rfl
@[simp, grind =] lemma vars_and (φ ψ : SKFormula α) : vars (.and φ ψ) = vars φ ∪ vars ψ := by rfl

lemma mem_vars_iff_var_mem_atoms (φ : SKFormula α) (p : α) :
    p ∈ φ.vars ↔ .var p ∈ φ.atoms := by induction φ <;> simp [*]

/-- Algebraic evaluation depends only on the values assigned to `φ.vars`. -/
theorem evalAlg_eq_of_eqOn_vars {L : Type*} [BoundedInvolutionLattice L]
    (lamVal : L) {v₁ v₂ : α → L} {φ : SKFormula α} (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) :
    φ.evalAlg lamVal v₁ = φ.evalAlg lamVal v₂ := by
  induction φ with
  | var p => exact h p (by simp) | top | bot | lambda => rfl
  | neg _ ih => simp [ih h]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]

/-- Strong Kleene evaluation depends only on the values assigned to `φ.vars`. -/
theorem eval_eq_of_eqOn_vars {v₁ v₂ : α → KleeneThreeChain} {φ : SKFormula α}
    (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) : φ.eval v₁ = φ.eval v₂ := by
  rw [← evalAlg_kleeneThreeChain v₁, ← evalAlg_kleeneThreeChain v₂]
  exact evalAlg_eq_of_eqOn_vars .mid h

/-- Strong Kleene evaluation depends only on the values assigned to `φ.atoms`. -/
theorem eval_eq_of_eqOn_atoms {v₁ v₂ : α → KleeneThreeChain} {φ : SKFormula α}
    (h : ∀ a ∈ φ.atoms, a.eval v₁ = a.eval v₂) : φ.eval v₁ = φ.eval v₂ :=
  eval_eq_of_eqOn_vars fun p hp ↦ by simpa using h (.var p) ((mem_vars_iff_var_mem_atoms φ p).mp hp)
end SKFormula

namespace SKMinusFormula
variable {α : Type*} [DecidableEq α]

/-- The finite set of propositional variables occurring in a $\lambda$-free formula. -/
def vars : SKMinusFormula α → Finset α
  | .var p => {p} | .top => ∅ | .bot => ∅
  | .neg φ => vars φ | .or φ ψ => vars φ ∪ vars ψ | .and φ ψ => vars φ ∪ vars ψ

@[simp, grind =] lemma vars_var (p : α) : vars (.var p) = {p} := by rfl
@[simp, grind =] lemma vars_top : vars (.top : SKMinusFormula α) = ∅ := by rfl
@[simp, grind =] lemma vars_bot : vars (.bot : SKMinusFormula α) = ∅ := by rfl
@[simp, grind =] lemma vars_neg (φ : SKMinusFormula α) : vars (.neg φ) = vars φ := by rfl
@[simp, grind =] lemma vars_or (φ ψ : SKMinusFormula α) :
    vars (.or φ ψ) = vars φ ∪ vars ψ := by rfl
@[simp, grind =] lemma vars_and (φ ψ : SKMinusFormula α) :
    vars (.and φ ψ) = vars φ ∪ vars ψ := by rfl
@[simp, grind =] lemma vars_toSKFormula (φ : SKMinusFormula α) :
    φ.toSKFormula.vars = φ.vars := by induction φ <;> simp [*]

/-- Evaluation of a $\lambda$-free formula depends only on `φ.vars`. -/
theorem eval_eq_of_eqOn_vars {v₁ v₂ : α → KleeneThreeChain} {φ : SKMinusFormula α}
    (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) : φ.eval v₁ = φ.eval v₂ := by
  rw [← eval_toSKFormula v₁, ← eval_toSKFormula v₂]
  exact SKFormula.eval_eq_of_eqOn_vars fun p hp ↦ h p (by simpa using hp)
end SKMinusFormula

section FinsetAtomsAndVars
variable {α : Type*} [DecidableEq α]

/-- The finite set `At(Γ)` of all atoms occurring in a finite set of formulas `Γ`. -/
def Finset.skAtoms (Γ : Finset (SKFormula α)) : Finset (SKAtom α) :=
  Γ.biUnion SKFormula.atoms
lemma Finset.skAtoms_def (Γ : Finset (SKFormula α)) :
    Finset.skAtoms Γ = Γ.biUnion SKFormula.atoms := by rfl
@[simp, grind =] lemma Finset.mem_skAtoms_iff (Γ : Finset (SKFormula α)) (a : SKAtom α) :
    a ∈ Finset.skAtoms Γ ↔ ∃ φ ∈ Γ, a ∈ φ.atoms := Finset.mem_biUnion
@[simp] lemma Finset.skAtoms_empty :
    Finset.skAtoms (∅ : Finset (SKFormula α)) = ∅ := Finset.biUnion_empty
@[simp] lemma Finset.skAtoms_singleton (φ : SKFormula α) :
    Finset.skAtoms ({φ} : Finset (SKFormula α)) = φ.atoms := Finset.singleton_biUnion
@[simp] lemma Finset.skAtoms_insert (φ : SKFormula α) (Γ : Finset (SKFormula α)) :
    Finset.skAtoms (insert φ Γ) = φ.atoms ∪ Finset.skAtoms Γ := Finset.biUnion_insert
@[simp] lemma Finset.skAtoms_union (Γ Δ : Finset (SKFormula α)) :
    Finset.skAtoms (Γ ∪ Δ) = Finset.skAtoms Γ ∪ Finset.skAtoms Δ := Finset.union_biUnion
lemma Finset.skAtoms_mono {Γ Δ : Finset (SKFormula α)} (h : Γ ⊆ Δ) :
    Finset.skAtoms Γ ⊆ Finset.skAtoms Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left SKFormula.atoms h
lemma Finset.atoms_subset_skAtoms {φ : SKFormula α} {Γ : Finset (SKFormula α)}
    (h : φ ∈ Γ) : φ.atoms ⊆ Finset.skAtoms Γ := Finset.subset_biUnion_of_mem SKFormula.atoms h
lemma Finset.skAtoms_nonempty_of_nonempty {Γ : Finset (SKFormula α)} (h : Γ.Nonempty) :
    (Finset.skAtoms Γ).Nonempty :=
  let ⟨_, hφ⟩ := h; (SKFormula.atoms_nonempty _).mono (Finset.atoms_subset_skAtoms hφ)

/-- The finite set of all propositional variables occurring in a finite set of formulas `Γ`. -/
def Finset.skVars (Γ : Finset (SKFormula α)) : Finset α := Γ.biUnion SKFormula.vars
lemma Finset.skVars_def (Γ : Finset (SKFormula α)) :
    Finset.skVars Γ = Γ.biUnion SKFormula.vars := by rfl
@[simp, grind =] lemma Finset.mem_skVars_iff (Γ : Finset (SKFormula α)) (p : α) :
    p ∈ Finset.skVars Γ ↔ ∃ φ ∈ Γ, p ∈ φ.vars := Finset.mem_biUnion
@[simp] lemma Finset.skVars_empty :
    Finset.skVars (∅ : Finset (SKFormula α)) = ∅ := Finset.biUnion_empty
@[simp] lemma Finset.skVars_singleton (φ : SKFormula α) :
    Finset.skVars ({φ} : Finset (SKFormula α)) = φ.vars := Finset.singleton_biUnion
@[simp] lemma Finset.skVars_insert (φ : SKFormula α) (Γ : Finset (SKFormula α)) :
    Finset.skVars (insert φ Γ) = φ.vars ∪ Finset.skVars Γ := Finset.biUnion_insert
@[simp] lemma Finset.skVars_union (Γ Δ : Finset (SKFormula α)) :
    Finset.skVars (Γ ∪ Δ) = Finset.skVars Γ ∪ Finset.skVars Δ := Finset.union_biUnion
lemma Finset.skVars_mono {Γ Δ : Finset (SKFormula α)} (h : Γ ⊆ Δ) :
    Finset.skVars Γ ⊆ Finset.skVars Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left SKFormula.vars h
lemma Finset.vars_subset_skVars {φ : SKFormula α} {Γ : Finset (SKFormula α)}
    (h : φ ∈ Γ) : φ.vars ⊆ Finset.skVars Γ := Finset.subset_biUnion_of_mem SKFormula.vars h

/-- The finite set of all propositional variables in a finite set of $\lambda$-free formulas. -/
def Finset.skMinusVars (Γ : Finset (SKMinusFormula α)) : Finset α :=
  Γ.biUnion SKMinusFormula.vars
lemma Finset.skMinusVars_def (Γ : Finset (SKMinusFormula α)) :
    Finset.skMinusVars Γ = Γ.biUnion SKMinusFormula.vars := by rfl
@[simp, grind =] lemma Finset.mem_skMinusVars_iff (Γ : Finset (SKMinusFormula α))
    (p : α) : p ∈ Finset.skMinusVars Γ ↔ ∃ φ ∈ Γ, p ∈ φ.vars := Finset.mem_biUnion
@[simp] lemma Finset.skMinusVars_empty :
    Finset.skMinusVars (∅ : Finset (SKMinusFormula α)) = ∅ := Finset.biUnion_empty
@[simp] lemma Finset.skMinusVars_singleton (φ : SKMinusFormula α) :
    Finset.skMinusVars ({φ} : Finset (SKMinusFormula α)) = φ.vars := Finset.singleton_biUnion
@[simp] lemma Finset.skMinusVars_insert (φ : SKMinusFormula α)
    (Γ : Finset (SKMinusFormula α)) :
    Finset.skMinusVars (insert φ Γ) = φ.vars ∪ Finset.skMinusVars Γ := Finset.biUnion_insert
@[simp] lemma Finset.skMinusVars_union (Γ Δ : Finset (SKMinusFormula α)) :
    Finset.skMinusVars (Γ ∪ Δ) = Finset.skMinusVars Γ ∪ Finset.skMinusVars Δ := Finset.union_biUnion
lemma Finset.skMinusVars_mono {Γ Δ : Finset (SKMinusFormula α)} (h : Γ ⊆ Δ) :
    Finset.skMinusVars Γ ⊆ Finset.skMinusVars Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left SKMinusFormula.vars h
lemma Finset.vars_subset_skMinusVars {φ : SKMinusFormula α}
    {Γ : Finset (SKMinusFormula α)} (h : φ ∈ Γ) :
    φ.vars ⊆ Finset.skMinusVars Γ := Finset.subset_biUnion_of_mem SKMinusFormula.vars h

export Finset (mem_skAtoms_iff mem_skVars_iff mem_skMinusVars_iff)

/-- When `α` is infinite, there exists a variable not occurring in `Finset.skVars Γ`. -/
theorem exists_var_notMem_skVars [Infinite α] (Γ : Finset (SKFormula α)) :
    ∃ p : α, p ∉ Finset.skVars Γ := Infinite.exists_notMem_finset (Finset.skVars Γ)

/-- When `α` is infinite, there exists a variable not occurring in `Finset.skMinusVars Γ`. -/
theorem exists_var_notMem_skMinusVars [Infinite α] (Γ : Finset (SKMinusFormula α)) :
    ∃ p : α, p ∉ Finset.skMinusVars Γ := Infinite.exists_notMem_finset (Finset.skMinusVars Γ)
end FinsetAtomsAndVars

end AtomsAndVars

section FiniteConnectives

/-- Fold a nonempty list with `op` (returning `d` on `[]`) without inserting `d` on nonempty
lists. -/
def foldList {F : Type*} (d : F) (op : F → F → F) : List F → F
  | [] => d
  | [x] => x
  | x :: y :: rest => op x (foldList d op (y :: rest))

private lemma foldList_eval_cons {F : Type*} (d : F) (op : F → F → F)
    (ev : F → KleeneThreeChain) (mop : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (hd : ∀ a, mop a (ev d) = a) (hop : ∀ a b, ev (op a b) = mop (ev a) (ev b))
    (x : F) (l : List F) :
    ev (foldList d op (x :: l)) = mop (ev x) (ev (foldList d op l)) := by
  cases l with
  | nil => exact (hd (ev x)).symm
  | cons y rest => exact hop x (foldList d op (y :: rest))

private lemma foldList_mem_set {F β : Type*} [DecidableEq β] (d : F) (op : F → F → F)
    (S : F → Finset β) (hop : ∀ a b, S (op a b) = S a ∪ S b) {l : List F} (hl : l ≠ [])
    {y : β} : y ∈ S (foldList d op l) ↔ ∃ x ∈ l, y ∈ S x := by
  match l with
  | [] => exact absurd rfl hl
  | [x] => simp [foldList]
  | x :: z :: rest =>
    rw [foldList, hop, Finset.mem_union,
      foldList_mem_set d op S hop (List.cons_ne_nil z rest)]
    simp

private lemma foldList_mem_set_subset {F β : Type*} [DecidableEq β] (d : F) (op : F → F → F)
    (S : F → Finset β) (hd : S d = ∅) (hop : ∀ a b, S (op a b) = S a ∪ S b)
    (l : List F) {y : β} (hy : y ∈ S (foldList d op l)) : ∃ x ∈ l, y ∈ S x := by
  cases l with
  | nil => simp [foldList, hd] at hy
  | cons x rest => exact (foldList_mem_set d op S hop (List.cons_ne_nil x rest)).mp hy

private lemma foldList_pred {F : Type*} (d : F) (op : F → F → F) (P : F → Prop)
    (hd : P d) (hop : ∀ a b, P (op a b) ↔ P a ∧ P b) (l : List F) (hl : ∀ x ∈ l, P x) :
    P (foldList d op l) := by
  match l with
  | [] => exact hd
  | [x] => exact hl x List.mem_cons_self
  | x :: y :: rest =>
    exact (hop x _).mpr ⟨hl x List.mem_cons_self,
      foldList_pred d op P hd hop (y :: rest) fun z hz ↦ hl z (List.mem_cons_of_mem x hz)⟩

namespace SKFormula
variable {α : Type*}

/-- Conjunction of a list of formulas, returning `.top` on `[]` without introducing `.top` on
nonempty lists. -/
def finAndList (l : List (SKFormula α)) : SKFormula α := foldList .top .and l

@[simp, grind =] lemma finAndList_nil : finAndList ([] : List (SKFormula α)) = .top := by rfl
@[simp, grind =] lemma finAndList_singleton (φ : SKFormula α) : finAndList [φ] = φ := by rfl
@[simp, grind =] lemma finAndList_cons_cons (φ ψ : SKFormula α) (rest : List (SKFormula α)) :
    finAndList (φ :: ψ :: rest) = .and φ (finAndList (ψ :: rest)) := by rfl

lemma eval_finAndList_cons (v : α → KleeneThreeChain) (φ : SKFormula α)
    (l : List (SKFormula α)) :
    (finAndList (φ :: l)).eval v = φ.eval v ⊓ (finAndList l).eval v := by
  dsimp only [finAndList]
  exact foldList_eval_cons .top .and (eval v) (· ⊓ ·)
    (fun a ↦ by cases a <;> rfl) (fun _ _ ↦ rfl) φ l

lemma eval_finAndList_eq_top_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finAndList l).eval v = .top ↔ ∀ φ ∈ l, φ.eval v = .top := by
  induction l <;> simp [eval_finAndList_cons, *]

lemma eval_finAndList_ne_bot_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finAndList l).eval v ≠ .bot ↔ ∀ φ ∈ l, φ.eval v ≠ .bot := by
  induction l with
  | nil => simp
  | cons φ rest ih => rw [eval_finAndList_cons, kleeneThreeChain_inf_ne_bot_iff, ih]; simp

lemma eval_finAndList_eq_bot_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finAndList l).eval v = .bot ↔ ∃ φ ∈ l, φ.eval v = .bot := by
  induction l <;> simp [eval_finAndList_cons, *]

lemma mem_atoms_finAndList_iff_of_ne_nil [DecidableEq α] {l : List (SKFormula α)}
    (hl : l ≠ []) {a : SKAtom α} : a ∈ (finAndList l).atoms ↔ ∃ φ ∈ l, a ∈ φ.atoms := by
  dsimp only [finAndList]
  exact foldList_mem_set .top .and atoms atoms_and hl

lemma vars_finAndList_subset [DecidableEq α] (l : List (SKFormula α)) {p : α}
    (hp : p ∈ (finAndList l).vars) : ∃ φ ∈ l, p ∈ φ.vars := by
  dsimp only [finAndList] at hp
  exact foldList_mem_set_subset .top .and vars vars_top vars_and l hp

lemma isLambdaFree_finAndList (l : List (SKFormula α))
    (hl : ∀ φ ∈ l, φ.IsLambdaFree) : (finAndList l).IsLambdaFree := by
  dsimp only [finAndList]
  exact foldList_pred .top .and IsLambdaFree (by simp) isLambdaFree_and l hl

/-- Finite conjunction $\bigwedge \Gamma$ of a finite set of formulas. -/
noncomputable def finAnd (Γ : Finset (SKFormula α)) : SKFormula α := finAndList Γ.toList
lemma finAnd_def (Γ : Finset (SKFormula α)) : finAnd Γ = finAndList Γ.toList := by rfl

/-- `finAnd Γ` evaluates to `.top` iff every formula in `Γ` evaluates to `.top`. -/
theorem eval_finAnd_eq_top_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finAnd Γ).eval v = .top ↔ ∀ φ ∈ Γ, φ.eval v = .top := by
  rw [finAnd_def, eval_finAndList_eq_top_iff]; simp only [Finset.mem_toList]

/-- `finAnd Γ` does not evaluate to `.bot` iff no formula in `Γ` evaluates to `.bot`. -/
theorem eval_finAnd_ne_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finAnd Γ).eval v ≠ .bot ↔ ∀ φ ∈ Γ, φ.eval v ≠ .bot := by
  rw [finAnd_def, eval_finAndList_ne_bot_iff]; simp only [Finset.mem_toList]

/-- `finAnd Γ` evaluates to `.bot` iff some formula in `Γ` evaluates to `.bot`. -/
theorem eval_finAnd_eq_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finAnd Γ).eval v = .bot ↔ ∃ φ ∈ Γ, φ.eval v = .bot := by
  rw [finAnd_def, eval_finAndList_eq_bot_iff]; simp only [Finset.mem_toList]

/-- For nonempty `Γ`, the atoms of `finAnd Γ` equal `Finset.skAtoms Γ`. -/
theorem atoms_finAnd_of_nonempty [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) : (finAnd Γ).atoms = Finset.skAtoms Γ := by
  have hne : Γ.toList ≠ [] := let ⟨_, hφ⟩ := hΓ; List.ne_nil_of_mem (Finset.mem_toList.mpr hφ)
  ext a; rw [finAnd_def, mem_atoms_finAndList_iff_of_ne_nil hne, Finset.mem_skAtoms_iff]
  simp only [Finset.mem_toList]

/-- For nonempty `Γ`, the atoms of `finAnd Γ` are contained in `Finset.skAtoms Γ`. -/
theorem atoms_finAnd_subset_of_nonempty [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) : (finAnd Γ).atoms ⊆ Finset.skAtoms Γ :=
  (atoms_finAnd_of_nonempty hΓ).subset

/-- The propositional variables of `finAnd Γ` are contained in `Finset.skVars Γ`. -/
theorem vars_finAnd_subset [DecidableEq α] (Γ : Finset (SKFormula α)) :
    (finAnd Γ).vars ⊆ Finset.skVars Γ := by
  intro p hp; rw [finAnd_def] at hp
  obtain ⟨φ, hφm, hφp⟩ := vars_finAndList_subset Γ.toList hp
  exact (Finset.mem_skVars_iff Γ p).mpr ⟨φ, Finset.mem_toList.mp hφm, hφp⟩

/-- If every formula in `Γ` is $\lambda$-free, then `finAnd Γ` is $\lambda$-free. -/
theorem isLambdaFree_finAnd (Γ : Finset (SKFormula α))
    (hΓ : ∀ φ ∈ Γ, φ.IsLambdaFree) : (finAnd Γ).IsLambdaFree :=
  isLambdaFree_finAndList Γ.toList fun φ hφ ↦ hΓ φ (Finset.mem_toList.mp hφ)

/-- Disjunction of a list of formulas, returning `.bot` on `[]` without introducing `.bot` on
nonempty lists. -/
def finOrList (l : List (SKFormula α)) : SKFormula α := foldList .bot .or l

@[simp, grind =] lemma finOrList_nil : finOrList ([] : List (SKFormula α)) = .bot := by rfl
@[simp, grind =] lemma finOrList_singleton (φ : SKFormula α) : finOrList [φ] = φ := by rfl
@[simp, grind =] lemma finOrList_cons_cons (φ ψ : SKFormula α) (rest : List (SKFormula α)) :
    finOrList (φ :: ψ :: rest) = .or φ (finOrList (ψ :: rest)) := by rfl

lemma eval_finOrList_cons (v : α → KleeneThreeChain) (φ : SKFormula α)
    (l : List (SKFormula α)) :
    (finOrList (φ :: l)).eval v = φ.eval v ⊔ (finOrList l).eval v := by
  dsimp only [finOrList]
  exact foldList_eval_cons .bot .or (eval v) (· ⊔ ·)
    (fun a ↦ by cases a <;> rfl) (fun _ _ ↦ rfl) φ l

lemma eval_finOrList_eq_top_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finOrList l).eval v = .top ↔ ∃ φ ∈ l, φ.eval v = .top := by
  induction l <;> simp [eval_finOrList_cons, *]

lemma eval_finOrList_ne_bot_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finOrList l).eval v ≠ .bot ↔ ∃ φ ∈ l, φ.eval v ≠ .bot := by
  induction l with
  | nil => simp
  | cons φ rest ih => rw [eval_finOrList_cons, kleeneThreeChain_sup_ne_bot_iff, ih]; simp

lemma eval_finOrList_eq_bot_iff (v : α → KleeneThreeChain) (l : List (SKFormula α)) :
    (finOrList l).eval v = .bot ↔ ∀ φ ∈ l, φ.eval v = .bot := by
  induction l <;> simp [eval_finOrList_cons, *]

lemma mem_atoms_finOrList_iff_of_ne_nil [DecidableEq α] {l : List (SKFormula α)}
    (hl : l ≠ []) {a : SKAtom α} : a ∈ (finOrList l).atoms ↔ ∃ φ ∈ l, a ∈ φ.atoms := by
  dsimp only [finOrList]
  exact foldList_mem_set .bot .or atoms atoms_or hl

lemma vars_finOrList_subset [DecidableEq α] (l : List (SKFormula α)) {p : α}
    (hp : p ∈ (finOrList l).vars) : ∃ φ ∈ l, p ∈ φ.vars := by
  dsimp only [finOrList] at hp
  exact foldList_mem_set_subset .bot .or vars vars_bot vars_or l hp

lemma isLambdaFree_finOrList (l : List (SKFormula α))
    (hl : ∀ φ ∈ l, φ.IsLambdaFree) : (finOrList l).IsLambdaFree := by
  dsimp only [finOrList]
  exact foldList_pred .bot .or IsLambdaFree (by simp) isLambdaFree_or l hl

/-- Finite disjunction $\bigvee \Gamma$ of a finite set of formulas. -/
noncomputable def finOr (Γ : Finset (SKFormula α)) : SKFormula α := finOrList Γ.toList
lemma finOr_def (Γ : Finset (SKFormula α)) : finOr Γ = finOrList Γ.toList := by rfl

/-- `finOr Γ` evaluates to `.top` iff some formula in `Γ` evaluates to `.top`. -/
theorem eval_finOr_eq_top_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finOr Γ).eval v = .top ↔ ∃ φ ∈ Γ, φ.eval v = .top := by
  rw [finOr_def, eval_finOrList_eq_top_iff]; simp only [Finset.mem_toList]

/-- `finOr Γ` does not evaluate to `.bot` iff some formula in `Γ` does not evaluate to `.bot`. -/
theorem eval_finOr_ne_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finOr Γ).eval v ≠ .bot ↔ ∃ φ ∈ Γ, φ.eval v ≠ .bot := by
  rw [finOr_def, eval_finOrList_ne_bot_iff]; simp only [Finset.mem_toList]

/-- `finOr Γ` evaluates to `.bot` iff every formula in `Γ` evaluates to `.bot`. -/
theorem eval_finOr_eq_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKFormula α)) :
    (finOr Γ).eval v = .bot ↔ ∀ φ ∈ Γ, φ.eval v = .bot := by
  rw [finOr_def, eval_finOrList_eq_bot_iff]; simp only [Finset.mem_toList]

/-- For nonempty `Γ`, the atoms of `finOr Γ` equal `Finset.skAtoms Γ`. -/
theorem atoms_finOr_of_nonempty [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) : (finOr Γ).atoms = Finset.skAtoms Γ := by
  have hne : Γ.toList ≠ [] := let ⟨_, hφ⟩ := hΓ; List.ne_nil_of_mem (Finset.mem_toList.mpr hφ)
  ext a; rw [finOr_def, mem_atoms_finOrList_iff_of_ne_nil hne, Finset.mem_skAtoms_iff]
  simp only [Finset.mem_toList]

/-- For nonempty `Γ`, the atoms of `finOr Γ` are contained in `Finset.skAtoms Γ`. -/
theorem atoms_finOr_subset_of_nonempty [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) : (finOr Γ).atoms ⊆ Finset.skAtoms Γ :=
  (atoms_finOr_of_nonempty hΓ).subset

/-- The propositional variables of `finOr Γ` are contained in `Finset.skVars Γ`. -/
theorem vars_finOr_subset [DecidableEq α] (Γ : Finset (SKFormula α)) :
    (finOr Γ).vars ⊆ Finset.skVars Γ := by
  intro p hp; rw [finOr_def] at hp
  obtain ⟨φ, hφm, hφp⟩ := vars_finOrList_subset Γ.toList hp
  exact (Finset.mem_skVars_iff Γ p).mpr ⟨φ, Finset.mem_toList.mp hφm, hφp⟩

/-- If every formula in `Γ` is $\lambda$-free, then `finOr Γ` is $\lambda$-free. -/
theorem isLambdaFree_finOr (Γ : Finset (SKFormula α))
    (hΓ : ∀ φ ∈ Γ, φ.IsLambdaFree) : (finOr Γ).IsLambdaFree :=
  isLambdaFree_finOrList Γ.toList fun φ hφ ↦ hΓ φ (Finset.mem_toList.mp hφ)
end SKFormula

namespace SKMinusFormula
variable {α : Type*}

/-- Conjunction of a list of $\lambda$-free formulas, returning `.top` on `[]`. -/
def finAndList (l : List (SKMinusFormula α)) : SKMinusFormula α := foldList .top .and l

@[simp, grind =] lemma finAndList_nil : finAndList ([] : List (SKMinusFormula α)) = .top := by rfl
@[simp, grind =] lemma finAndList_singleton (φ : SKMinusFormula α) : finAndList [φ] = φ := by rfl
@[simp, grind =] lemma finAndList_cons_cons (φ ψ : SKMinusFormula α)
    (rest : List (SKMinusFormula α)) :
    finAndList (φ :: ψ :: rest) = .and φ (finAndList (ψ :: rest)) := by rfl

lemma eval_finAndList_cons (v : α → KleeneThreeChain) (φ : SKMinusFormula α)
    (l : List (SKMinusFormula α)) :
    (finAndList (φ :: l)).eval v = φ.eval v ⊓ (finAndList l).eval v := by
  dsimp only [finAndList]
  exact foldList_eval_cons .top .and (eval v) (· ⊓ ·)
    (fun a ↦ by cases a <;> rfl) (fun _ _ ↦ rfl) φ l

lemma eval_finAndList_eq_top_iff (v : α → KleeneThreeChain) (l : List (SKMinusFormula α)) :
    (finAndList l).eval v = .top ↔ ∀ φ ∈ l, φ.eval v = .top := by
  induction l <;> simp [eval_finAndList_cons, *]

lemma eval_finAndList_ne_bot_iff (v : α → KleeneThreeChain) (l : List (SKMinusFormula α)) :
    (finAndList l).eval v ≠ .bot ↔ ∀ φ ∈ l, φ.eval v ≠ .bot := by
  induction l with
  | nil => simp
  | cons φ rest ih => rw [eval_finAndList_cons, kleeneThreeChain_inf_ne_bot_iff, ih]; simp

lemma eval_finAndList_eq_bot_iff (v : α → KleeneThreeChain) (l : List (SKMinusFormula α)) :
    (finAndList l).eval v = .bot ↔ ∃ φ ∈ l, φ.eval v = .bot := by
  induction l <;> simp [eval_finAndList_cons, *]

lemma vars_finAndList_subset [DecidableEq α] (l : List (SKMinusFormula α)) {p : α}
    (hp : p ∈ (finAndList l).vars) : ∃ φ ∈ l, p ∈ φ.vars := by
  dsimp only [finAndList] at hp
  exact foldList_mem_set_subset .top .and vars vars_top vars_and l hp

/-- Finite conjunction of a finite set of $\lambda$-free formulas. -/
noncomputable def finAnd (Γ : Finset (SKMinusFormula α)) : SKMinusFormula α :=
  finAndList Γ.toList
lemma finAnd_def (Γ : Finset (SKMinusFormula α)) : finAnd Γ = finAndList Γ.toList := by rfl

/-- `finAnd Γ` evaluates to `.top` iff every formula in `Γ` evaluates to `.top`. -/
theorem eval_finAnd_eq_top_iff (v : α → KleeneThreeChain) (Γ : Finset (SKMinusFormula α)) :
    (finAnd Γ).eval v = .top ↔ ∀ φ ∈ Γ, φ.eval v = .top := by
  rw [finAnd_def, eval_finAndList_eq_top_iff]; simp only [Finset.mem_toList]

/-- `finAnd Γ` does not evaluate to `.bot` iff no formula in `Γ` evaluates to `.bot`. -/
theorem eval_finAnd_ne_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKMinusFormula α)) :
    (finAnd Γ).eval v ≠ .bot ↔ ∀ φ ∈ Γ, φ.eval v ≠ .bot := by
  rw [finAnd_def, eval_finAndList_ne_bot_iff]; simp only [Finset.mem_toList]

/-- `finAnd Γ` evaluates to `.bot` iff some formula in `Γ` evaluates to `.bot`. -/
theorem eval_finAnd_eq_bot_iff (v : α → KleeneThreeChain) (Γ : Finset (SKMinusFormula α)) :
    (finAnd Γ).eval v = .bot ↔ ∃ φ ∈ Γ, φ.eval v = .bot := by
  rw [finAnd_def, eval_finAndList_eq_bot_iff]; simp only [Finset.mem_toList]

/-- The propositional variables of `finAnd Γ` are contained in `Finset.skMinusVars Γ`. -/
theorem vars_finAnd_subset [DecidableEq α] (Γ : Finset (SKMinusFormula α)) :
    (finAnd Γ).vars ⊆ Finset.skMinusVars Γ := by
  intro p hp; rw [finAnd_def] at hp
  obtain ⟨φ, hφm, hφp⟩ := vars_finAndList_subset Γ.toList hp
  exact (Finset.mem_skMinusVars_iff Γ p).mpr ⟨φ, Finset.mem_toList.mp hφm, hφp⟩
end SKMinusFormula

end FiniteConnectives

section SubstitutionAndDuality

namespace SKFormula
variable {α β : Type*}

/-- Simultaneous uniform substitution `φ.bind σ`, replacing each variable `p` with `σ p`. -/
def bind (σ : α → SKFormula β) : SKFormula α → SKFormula β
  | .var p => σ p | .top => .top | .bot => .bot | .lambda => .lambda
  | .neg φ => .neg (bind σ φ)
  | .or φ ψ => .or (bind σ φ) (bind σ ψ)
  | .and φ ψ => .and (bind σ φ) (bind σ ψ)

@[simp, grind =] lemma bind_var (σ : α → SKFormula β) (p : α) : bind σ (.var p) = σ p := by rfl
@[simp, grind =] lemma bind_top (σ : α → SKFormula β) : bind σ .top = .top := by rfl
@[simp, grind =] lemma bind_bot (σ : α → SKFormula β) : bind σ .bot = .bot := by rfl
@[simp, grind =] lemma bind_lambda (σ : α → SKFormula β) : bind σ .lambda = .lambda := by rfl
@[simp, grind =] lemma bind_neg (σ : α → SKFormula β) (φ : SKFormula α) :
    bind σ (.neg φ) = .neg (bind σ φ) := by rfl
@[simp, grind =] lemma bind_or (σ : α → SKFormula β) (φ ψ : SKFormula α) :
    bind σ (.or φ ψ) = .or (bind σ φ) (bind σ ψ) := by rfl
@[simp, grind =] lemma bind_and (σ : α → SKFormula β) (φ ψ : SKFormula α) :
    bind σ (.and φ ψ) = .and (bind σ φ) (bind σ ψ) := by rfl
@[simp, grind =] lemma bind_var_self (φ : SKFormula α) : φ.bind .var = φ := by
  induction φ <;> simp [*]

/-- Algebraic evaluation of `φ.bind σ` equals evaluating `φ` at `fun p ↦ (σ p).evalAlg`. -/
@[simp, grind =] theorem evalAlg_bind {L : Type*} [BoundedInvolutionLattice L]
    (lamVal : L) (v : β → L) (σ : α → SKFormula β) (φ : SKFormula α) :
    (φ.bind σ).evalAlg lamVal v = φ.evalAlg lamVal (fun p ↦ (σ p).evalAlg lamVal v) := by
  induction φ with
  | var _ | top | bot | lambda => rfl
  | neg _ ih => rw [bind_neg, evalAlg_neg, evalAlg_neg, ih]
  | or _ _ ih₁ ih₂ => rw [bind_or, evalAlg_or, evalAlg_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => rw [bind_and, evalAlg_and, evalAlg_and, ih₁, ih₂]

/-- Strong Kleene evaluation of `φ.bind σ` equals evaluating `φ` at `fun p ↦ (σ p).eval v`. -/
@[simp, grind =] theorem eval_bind (v : β → KleeneThreeChain) (σ : α → SKFormula β)
    (φ : SKFormula α) : (φ.bind σ).eval v = φ.eval (fun p ↦ (σ p).eval v) := by
  rw [← evalAlg_kleeneThreeChain, evalAlg_bind]; simp only [evalAlg_kleeneThreeChain]

/-- Operational duality map $\sim$ on formulas, swapping $\top$ with $\bot$ and $\lor$ with
$\land$ while fixing variables, $\lambda$, and $\neg$. -/
def dual : SKFormula α → SKFormula α
  | .var p => .var p | .top => .bot | .bot => .top | .lambda => .lambda
  | .neg φ => .neg (dual φ) | .or φ ψ => .and (dual φ) (dual ψ)
  | .and φ ψ => .or (dual φ) (dual ψ)

@[simp, grind =] lemma dual_var (p : α) : dual (.var p) = .var p := by rfl
@[simp, grind =] lemma dual_top : dual (.top : SKFormula α) = .bot := by rfl
@[simp, grind =] lemma dual_bot : dual (.bot : SKFormula α) = .top := by rfl
@[simp, grind =] lemma dual_lambda : dual (.lambda : SKFormula α) = .lambda := by rfl
@[simp, grind =] lemma dual_neg (φ : SKFormula α) : dual (.neg φ) = .neg (dual φ) := by rfl
@[simp, grind =] lemma dual_or (φ ψ : SKFormula α) :
    dual (.or φ ψ) = .and (dual φ) (dual ψ) := by rfl
@[simp, grind =] lemma dual_and (φ ψ : SKFormula α) :
    dual (.and φ ψ) = .or (dual φ) (dual ψ) := by rfl

/-- Operational duality `SKFormula.dual` is involutive: `φ.dual.dual = φ`. -/
@[simp, grind =] theorem dual_dual (φ : SKFormula α) : φ.dual.dual = φ := by
  induction φ <;> simp [*]

lemma dual_involutive : Function.Involutive (@dual α) := dual_dual
lemma dual_injective : Function.Injective (@dual α) := dual_involutive.injective
lemma neg_injective : Function.Injective (@neg α) := fun _ _ h ↦ SKFormula.neg.inj h
end SKFormula

end SubstitutionAndDuality

section InferencesAndRelations

/-- A finitary inference $\Gamma \Rightarrow \Delta$ over formulas of type `F`. -/
abbrev Inference (F : Type*) := Finset F × Finset F

/-- The set $V = \{\{\varphi\} : \varphi \in F\}$ of singleton formula sets in `Finset F`. -/
def singletonInferences (F : Type*) : Set (Finset F) :=
  Set.range (fun φ : F ↦ ({φ} : Finset F))
lemma singletonInferences_def (F : Type*) :
    singletonInferences F = Set.range (fun φ : F ↦ ({φ} : Finset F)) := by rfl
@[simp, grind =] lemma mem_singletonInferences_iff {F : Type*} {Γ : Finset F} :
    Γ ∈ singletonInferences F ↔ ∃ φ : F, Γ = {φ} := by
  simp only [singletonInferences, Set.mem_range, eq_comm]
lemma singleton_mem_singletonInferences {F : Type*} (φ : F) :
    ({φ} : Finset F) ∈ singletonInferences F := ⟨φ, rfl⟩

/-- Relational composition $R \circ S$ on `Set (U × U)`. -/
def relComp {U : Type*} (R S : Set (U × U)) : Set (U × U) :=
  {p | ∃ y : U, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}
lemma relComp_def {U : Type*} (R S : Set (U × U)) :
    relComp R S = {p | ∃ y : U, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} := by rfl
@[simp, grind =] lemma mem_relComp_iff {U : Type*} {R S : Set (U × U)} {x z : U} :
    (x, z) ∈ relComp R S ↔ ∃ y : U, (x, y) ∈ R ∧ (y, z) ∈ S := Iff.rfl

/-- Relative product $R \mid_V S$ restricted to intermediate witnesses in `V : Set U`. -/
def relProd {U : Type*} (V : Set U) (R S : Set (U × U)) : Set (U × U) :=
  {p | ∃ y ∈ V, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}
lemma relProd_def {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relProd V R S = {p | ∃ y ∈ V, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} := by rfl
@[simp, grind =] lemma mem_relProd_iff {U : Type*} {V : Set U} {R S : Set (U × U)} {x z : U} :
    (x, z) ∈ relProd V R S ↔ ∃ y ∈ V, (x, y) ∈ R ∧ (y, z) ∈ S := Iff.rfl

/-- Relative sum $R \dag_V S$ quantified universally over intermediate elements in `V : Set U`. -/
def relSum {U : Type*} (V : Set U) (R S : Set (U × U)) : Set (U × U) :=
  {p | ∀ y ∈ V, (p.1, y) ∈ R ∨ (y, p.2) ∈ S}
lemma relSum_def {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relSum V R S = {p | ∀ y ∈ V, (p.1, y) ∈ R ∨ (y, p.2) ∈ S} := by rfl
@[simp, grind =] lemma mem_relSum_iff {U : Type*} {V : Set U} {R S : Set (U × U)} {x z : U} :
    (x, z) ∈ relSum V R S ↔ ∀ y ∈ V, (x, y) ∈ R ∨ (y, z) ∈ S := Iff.rfl

/-- Relational inverse $R^{-1} = \{\langle z, x \rangle : \langle x, z \rangle \in R\}$. -/
def relInv {U : Type*} (R : Set (U × U)) : Set (U × U) := {p | (p.2, p.1) ∈ R}
lemma relInv_def {U : Type*} (R : Set (U × U)) : relInv R = {p | (p.2, p.1) ∈ R} := by rfl
@[simp, grind =] lemma mem_relInv_iff {U : Type*} {R : Set (U × U)} {x z : U} :
    (x, z) ∈ relInv R ↔ (z, x) ∈ R := Iff.rfl
@[simp, grind =] lemma relInv_relInv {U : Type*} (R : Set (U × U)) :
    relInv (relInv R) = R := by ext ⟨x, z⟩; simp

section DualAndNegFinsets
variable {α : Type*} [DecidableEq α]

/-- Image of a finite set of formulas under operational duality `SKFormula.dual`. -/
def dualFinset (Γ : Finset (SKFormula α)) : Finset (SKFormula α) := Γ.image SKFormula.dual
lemma dualFinset_def (Γ : Finset (SKFormula α)) :
    dualFinset Γ = Γ.image SKFormula.dual := by rfl
@[simp, grind =] lemma mem_dualFinset_iff {Γ : Finset (SKFormula α)} {φ : SKFormula α} :
    φ ∈ dualFinset Γ ↔ φ.dual ∈ Γ := by
  constructor
  · intro h; obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h; simpa using hψ
  · intro h; exact Finset.mem_image.mpr ⟨φ.dual, h, SKFormula.dual_dual φ⟩
@[simp, grind =] lemma dualFinset_dualFinset (Γ : Finset (SKFormula α)) :
    dualFinset (dualFinset Γ) = Γ := by ext φ; simp
@[simp] lemma dualFinset_empty : dualFinset (∅ : Finset (SKFormula α)) = ∅ := Finset.image_empty _
@[simp] lemma dualFinset_singleton (φ : SKFormula α) :
    dualFinset ({φ} : Finset (SKFormula α)) = {φ.dual} := Finset.image_singleton _ _
@[simp] lemma dualFinset_eq_empty_iff {Γ : Finset (SKFormula α)} :
    dualFinset Γ = ∅ ↔ Γ = ∅ := Finset.image_eq_empty
lemma dualFinset_involutive : Function.Involutive (@dualFinset α _) := dualFinset_dualFinset
lemma dualFinset_injective : Function.Injective (@dualFinset α _) :=
  dualFinset_involutive.injective

/-- Image of a finite set of formulas under syntactic negation `SKFormula.neg`. -/
def negFinset (Γ : Finset (SKFormula α)) : Finset (SKFormula α) := Γ.image SKFormula.neg
lemma negFinset_def (Γ : Finset (SKFormula α)) :
    negFinset Γ = Γ.image SKFormula.neg := by rfl
@[simp, grind =] lemma mem_negFinset_iff {Γ : Finset (SKFormula α)} {φ : SKFormula α} :
    φ ∈ negFinset Γ ↔ ∃ γ ∈ Γ, .neg γ = φ := Finset.mem_image
lemma neg_mem_negFinset_iff {Γ : Finset (SKFormula α)} {γ : SKFormula α} :
    SKFormula.neg γ ∈ negFinset Γ ↔ γ ∈ Γ := by simp
@[simp] lemma negFinset_empty : negFinset (∅ : Finset (SKFormula α)) = ∅ := Finset.image_empty _
@[simp] lemma negFinset_singleton (φ : SKFormula α) :
    negFinset ({φ} : Finset (SKFormula α)) = {.neg φ} := Finset.image_singleton _ _
@[simp] lemma negFinset_eq_empty_iff {Γ : Finset (SKFormula α)} :
    negFinset Γ = ∅ ↔ Γ = ∅ := Finset.image_eq_empty
lemma negFinset_injective : Function.Injective (@negFinset α _) :=
  Finset.image_injective SKFormula.neg_injective
@[simp] lemma negFinset_inj {Γ Δ : Finset (SKFormula α)} :
    negFinset Γ = negFinset Δ ↔ Γ = Δ := negFinset_injective.eq_iff

/-- Operational dual image $\sim(\mathbb{X})$ of a set of inferences. -/
def dualInferenceSet (X : Set (Inference (SKFormula α))) : Set (Inference (SKFormula α)) :=
  (fun p ↦ (dualFinset p.1, dualFinset p.2)) '' X
lemma dualInferenceSet_def (X : Set (Inference (SKFormula α))) :
    dualInferenceSet X = (fun p ↦ (dualFinset p.1, dualFinset p.2)) '' X := by rfl
lemma mem_dualInferenceSet_iff_exists {X : Set (Inference (SKFormula α))}
    {Γ Δ : Finset (SKFormula α)} : (Γ, Δ) ∈ dualInferenceSet X ↔
      ∃ Γ' Δ', (Γ', Δ') ∈ X ∧ dualFinset Γ' = Γ ∧ dualFinset Δ' = Δ := by
  constructor
  · rintro ⟨⟨Γ', Δ'⟩, hmem, h⟩; exact ⟨Γ', Δ', hmem, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨Γ', Δ', hmem, h₁, h₂⟩; exact ⟨(Γ', Δ'), hmem, Prod.ext h₁ h₂⟩
@[simp, grind =] lemma mem_dualInferenceSet_iff {X : Set (Inference (SKFormula α))}
    {Γ Δ : Finset (SKFormula α)} :
    (Γ, Δ) ∈ dualInferenceSet X ↔ (dualFinset Γ, dualFinset Δ) ∈ X := by
  rw [mem_dualInferenceSet_iff_exists]
  constructor
  · rintro ⟨Γ', Δ', hmem, rfl, rfl⟩; simpa using hmem
  · intro h; exact ⟨dualFinset Γ, dualFinset Δ, h, dualFinset_dualFinset Γ, dualFinset_dualFinset Δ⟩
@[simp, grind =] lemma dualInferenceSet_dualInferenceSet (X : Set (Inference (SKFormula α))) :
    dualInferenceSet (dualInferenceSet X) = X := by ext ⟨Γ, Δ⟩; simp

/-- Negation-dual image $n(\mathbb{X}) = \{\neg(\Delta) \Rightarrow \neg(\Gamma) :
\Gamma \Rightarrow \Delta \in \mathbb{X}\}$ of a set of inferences. -/
def negInferenceSet (X : Set (Inference (SKFormula α))) : Set (Inference (SKFormula α)) :=
  (fun p ↦ (negFinset p.2, negFinset p.1)) '' X
lemma negInferenceSet_def (X : Set (Inference (SKFormula α))) :
    negInferenceSet X = (fun p ↦ (negFinset p.2, negFinset p.1)) '' X := by rfl
@[simp, grind =] lemma mem_negInferenceSet_iff {X : Set (Inference (SKFormula α))}
    {Γ Δ : Finset (SKFormula α)} : (Γ, Δ) ∈ negInferenceSet X ↔
      ∃ Γ' Δ', (Γ', Δ') ∈ X ∧ negFinset Δ' = Γ ∧ negFinset Γ' = Δ := by
  constructor
  · rintro ⟨⟨Γ', Δ'⟩, hmem, h⟩; exact ⟨Γ', Δ', hmem, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨Γ', Δ', hmem, h₁, h₂⟩; exact ⟨(Γ', Δ'), hmem, Prod.ext h₁ h₂⟩
lemma negFinset_mem_negInferenceSet_iff {X : Set (Inference (SKFormula α))}
    {Γ Δ : Finset (SKFormula α)} :
    (negFinset Δ, negFinset Γ) ∈ negInferenceSet X ↔ (Γ, Δ) ∈ X := by simp
end DualAndNegFinsets

end InferencesAndRelations

section ConsequenceRelations

section General
variable {F Val α : Type*}

/-- A valuation `v` satisfies `Γ ⇒ Δ` wrt designated sets `(D₁, D₂)`. -/
def satisfies (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (v : α → Val)
    (Γ Δ : Finset F) : Prop := (∀ γ ∈ Γ, eval v γ ∈ D₁) → ∃ δ ∈ Δ, eval v δ ∈ D₂
lemma satisfies_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (v : α → Val)
    (Γ Δ : Finset F) : satisfies eval D₁ D₂ v Γ Δ =
      ((∀ γ ∈ Γ, eval v γ ∈ D₁) → ∃ δ ∈ Δ, eval v δ ∈ D₂) := by rfl
@[simp, grind =] lemma satisfies_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (v : α → Val) (Γ Δ : Finset F) : satisfies eval D₁ D₂ v Γ Δ ↔
      ((∀ γ ∈ Γ, eval v γ ∈ D₁) → ∃ δ ∈ Δ, eval v δ ∈ D₂) := Iff.rfl

/-- An inference `Γ ⇒ Δ` is valid wrt `(D₁, D₂)` if every valuation satisfies it. -/
def valid (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ Δ : Finset F) : Prop :=
  ∀ v : α → Val, satisfies eval D₁ D₂ v Γ Δ
lemma valid_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ Δ : Finset F) :
    valid eval D₁ D₂ Γ Δ = ∀ v : α → Val, satisfies eval D₁ D₂ v Γ Δ := by rfl
@[simp, grind =] lemma valid_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) :
    valid eval D₁ D₂ Γ Δ ↔ ∀ v : α → Val, satisfies eval D₁ D₂ v Γ Δ := Iff.rfl

/-- A valuation `v` antisatisfies `Γ ⇒ Δ` wrt designated sets `(D₁, D₂)`. -/
def antisatisfies (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (v : α → Val)
    (Γ Δ : Finset F) : Prop := (∀ γ ∈ Γ, eval v γ ∉ D₁) → ∃ δ ∈ Δ, eval v δ ∉ D₂
lemma antisatisfies_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (v : α → Val)
    (Γ Δ : Finset F) : antisatisfies eval D₁ D₂ v Γ Δ =
      ((∀ γ ∈ Γ, eval v γ ∉ D₁) → ∃ δ ∈ Δ, eval v δ ∉ D₂) := by rfl
@[simp, grind =] lemma antisatisfies_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (v : α → Val) (Γ Δ : Finset F) : antisatisfies eval D₁ D₂ v Γ Δ ↔
      ((∀ γ ∈ Γ, eval v γ ∉ D₁) → ∃ δ ∈ Δ, eval v δ ∉ D₂) := Iff.rfl

/-- An inference `Γ ⇒ Δ` is antivalid wrt `(D₁, D₂)` if every valuation antisatisfies it. -/
def antivalid (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ Δ : Finset F) : Prop :=
  ∀ v : α → Val, antisatisfies eval D₁ D₂ v Γ Δ
lemma antivalid_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ Δ : Finset F) :
    antivalid eval D₁ D₂ Γ Δ = ∀ v : α → Val, antisatisfies eval D₁ D₂ v Γ Δ := by rfl
@[simp, grind =] lemma antivalid_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) :
    antivalid eval D₁ D₂ Γ Δ ↔ ∀ v : α → Val, antisatisfies eval D₁ D₂ v Γ Δ := Iff.rfl

/-- The set $\mathbb{L}^+$ of inferences valid wrt `(D₁, D₂)`. -/
def validSet (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) : Set (Inference F) :=
  {p | valid eval D₁ D₂ p.1 p.2}
lemma validSet_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) :
    validSet eval D₁ D₂ = {p | valid eval D₁ D₂ p.1 p.2} := by rfl
@[simp, grind =] lemma mem_validSet_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ validSet eval D₁ D₂ ↔ valid eval D₁ D₂ Γ Δ := Iff.rfl

/-- The set $\mathbb{L}^-$ of inferences antivalid wrt `(D₁, D₂)`. -/
def antivalidSet (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) : Set (Inference F) :=
  {p | antivalid eval D₁ D₂ p.1 p.2}
lemma antivalidSet_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) :
    antivalidSet eval D₁ D₂ = {p | antivalid eval D₁ D₂ p.1 p.2} := by rfl
@[simp, grind =] lemma mem_antivalidSet_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ antivalidSet eval D₁ D₂ ↔ antivalid eval D₁ D₂ Γ Δ := Iff.rfl

/-- A finite set `Γ` is a theorem of `(D₁, D₂)` when `∅ ⇒ Γ` is valid. -/
abbrev IsTheorem (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ : Finset F) :=
  valid eval D₁ D₂ ∅ Γ
lemma isTheorem_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ : Finset F) :
    IsTheorem eval D₁ D₂ Γ = valid eval D₁ D₂ ∅ Γ := by rfl
@[grind =] lemma isTheorem_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ : Finset F) : IsTheorem eval D₁ D₂ Γ ↔ valid eval D₁ D₂ ∅ Γ := Iff.rfl

/-- A finite set `Γ` is an antitheorem of `(D₁, D₂)` when `Γ ⇒ ∅` is valid. -/
def IsAntitheorem (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ : Finset F) : Prop :=
  valid eval D₁ D₂ Γ ∅
lemma isAntitheorem_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) (Γ : Finset F) :
    IsAntitheorem eval D₁ D₂ Γ = valid eval D₁ D₂ Γ ∅ := by rfl
@[simp, grind =] lemma isAntitheorem_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ : Finset F) : IsAntitheorem eval D₁ D₂ Γ ↔ valid eval D₁ D₂ Γ ∅ := Iff.rfl

/-- A theorem or antitheorem `Γ` is trivial if some member is constant across all valuations. -/
def IsTrivialTheoremOrAntitheorem (eval : (α → Val) → F → Val) (Γ : Finset F) : Prop :=
  ∃ γ ∈ Γ, ∀ v₁ v₂ : α → Val, eval v₁ γ = eval v₂ γ
lemma isTrivialTheoremOrAntitheorem_def (eval : (α → Val) → F → Val) (Γ : Finset F) :
    IsTrivialTheoremOrAntitheorem eval Γ =
      (∃ γ ∈ Γ, ∀ v₁ v₂ : α → Val, eval v₁ γ = eval v₂ γ) := by rfl
@[simp, grind =] lemma isTrivialTheoremOrAntitheorem_iff (eval : (α → Val) → F → Val)
    (Γ : Finset F) : IsTrivialTheoremOrAntitheorem eval Γ ↔
      ∃ γ ∈ Γ, ∀ v₁ v₂ : α → Val, eval v₁ γ = eval v₂ γ := Iff.rfl

/-- The set $\mathbb{L}^t$ of inferences `Γ ⇒ Δ` whose consequent `Δ` is a theorem. -/
def theoremSet (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) : Set (Inference F) :=
  {p | valid eval D₁ D₂ ∅ p.2}
lemma theoremSet_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) :
    theoremSet eval D₁ D₂ = {p | valid eval D₁ D₂ ∅ p.2} := by rfl
@[simp, grind =] lemma mem_theoremSet_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ theoremSet eval D₁ D₂ ↔ valid eval D₁ D₂ ∅ Δ := Iff.rfl
lemma mem_theoremSet_iff_isTheorem (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ theoremSet eval D₁ D₂ ↔ IsTheorem eval D₁ D₂ Δ := Iff.rfl

/-- The set $\mathbb{L}^a$ of inferences `Γ ⇒ Δ` whose antecedent `Γ` is an antitheorem. -/
def antitheoremSet (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) : Set (Inference F) :=
  {p | valid eval D₁ D₂ p.1 ∅}
lemma antitheoremSet_def (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val) :
    antitheoremSet eval D₁ D₂ = {p | valid eval D₁ D₂ p.1 ∅} := by rfl
@[simp, grind =] lemma mem_antitheoremSet_iff (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ antitheoremSet eval D₁ D₂ ↔ valid eval D₁ D₂ Γ ∅ := Iff.rfl
lemma mem_antitheoremSet_iff_isAntitheorem (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)
    (Γ Δ : Finset F) : (Γ, Δ) ∈ antitheoremSet eval D₁ D₂ ↔ IsAntitheorem eval D₁ D₂ Γ := Iff.rfl
end General

section ConcreteLogics
variable {α : Type*}

/-- Satisfaction of an inference in $\mathsf{K}_3$ (strict truth to strict truth). -/
def k3Satisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  satisfies SKFormula.eval strictSet strictSet v Γ Δ
lemma k3Satisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    k3Satisfies v Γ Δ = satisfies SKFormula.eval strictSet strictSet v Γ Δ := by rfl
@[simp, grind =] lemma k3Satisfies_iff (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    k3Satisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v = .top) → ∃ δ ∈ Δ, δ.eval v = .top) := by
  simp [k3Satisfies]

/-- Satisfaction of an inference in $\mathsf{LP}$ (tolerant truth to tolerant truth). -/
def lpSatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  satisfies SKFormula.eval tolerantSet tolerantSet v Γ Δ
lemma lpSatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    lpSatisfies v Γ Δ = satisfies SKFormula.eval tolerantSet tolerantSet v Γ Δ := by rfl
@[simp, grind =] lemma lpSatisfies_iff (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    lpSatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v ≠ .bot) → ∃ δ ∈ Δ, δ.eval v ≠ .bot) := by
  simp [lpSatisfies]

/-- Satisfaction of an inference in $\mathsf{ST}$ (strict truth to tolerant truth). -/
def stSatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  satisfies SKFormula.eval strictSet tolerantSet v Γ Δ
lemma stSatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    stSatisfies v Γ Δ = satisfies SKFormula.eval strictSet tolerantSet v Γ Δ := by rfl
@[simp, grind =] lemma stSatisfies_iff (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    stSatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v = .top) → ∃ δ ∈ Δ, δ.eval v ≠ .bot) := by
  simp [stSatisfies]

/-- Satisfaction of an inference in $\mathsf{TS}$ (tolerant truth to strict truth). -/
def tsSatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  satisfies SKFormula.eval tolerantSet strictSet v Γ Δ
lemma tsSatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    tsSatisfies v Γ Δ = satisfies SKFormula.eval tolerantSet strictSet v Γ Δ := by rfl
@[simp, grind =] lemma tsSatisfies_iff (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    tsSatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v ≠ .bot) → ∃ δ ∈ Δ, δ.eval v = .top) := by
  simp [tsSatisfies]

/-- Validity of an inference in $\mathsf{K}_3$. -/
def k3Valid (Γ Δ : Finset (SKFormula α)) : Prop := valid SKFormula.eval strictSet strictSet Γ Δ
lemma k3Valid_def (Γ Δ : Finset (SKFormula α)) :
    k3Valid Γ Δ = valid SKFormula.eval strictSet strictSet Γ Δ := by rfl
@[simp, grind =] lemma k3Valid_iff (Γ Δ : Finset (SKFormula α)) :
    k3Valid Γ Δ ↔ ∀ v : α → KleeneThreeChain, k3Satisfies v Γ Δ := Iff.rfl

/-- Validity of an inference in $\mathsf{LP}$. -/
def lpValid (Γ Δ : Finset (SKFormula α)) : Prop :=
  valid SKFormula.eval tolerantSet tolerantSet Γ Δ
lemma lpValid_def (Γ Δ : Finset (SKFormula α)) :
    lpValid Γ Δ = valid SKFormula.eval tolerantSet tolerantSet Γ Δ := by rfl
@[simp, grind =] lemma lpValid_iff (Γ Δ : Finset (SKFormula α)) :
    lpValid Γ Δ ↔ ∀ v : α → KleeneThreeChain, lpSatisfies v Γ Δ := Iff.rfl

/-- Validity of an inference in $\mathsf{ST}$. -/
def stValid (Γ Δ : Finset (SKFormula α)) : Prop :=
  valid SKFormula.eval strictSet tolerantSet Γ Δ
lemma stValid_def (Γ Δ : Finset (SKFormula α)) :
    stValid Γ Δ = valid SKFormula.eval strictSet tolerantSet Γ Δ := by rfl
@[simp, grind =] lemma stValid_iff (Γ Δ : Finset (SKFormula α)) :
    stValid Γ Δ ↔ ∀ v : α → KleeneThreeChain, stSatisfies v Γ Δ := Iff.rfl

/-- Validity of an inference in $\mathsf{TS}$. -/
def tsValid (Γ Δ : Finset (SKFormula α)) : Prop :=
  valid SKFormula.eval tolerantSet strictSet Γ Δ
lemma tsValid_def (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ = valid SKFormula.eval tolerantSet strictSet Γ Δ := by rfl
@[simp, grind =] lemma tsValid_iff (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔ ∀ v : α → KleeneThreeChain, tsSatisfies v Γ Δ := Iff.rfl

/-- Antisatisfaction of an inference in $\mathsf{K}_3$. -/
def k3Antisatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  antisatisfies SKFormula.eval strictSet strictSet v Γ Δ
lemma k3Antisatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    k3Antisatisfies v Γ Δ = antisatisfies SKFormula.eval strictSet strictSet v Γ Δ := by rfl
@[simp, grind =] lemma k3Antisatisfies_iff (v : α → KleeneThreeChain)
    (Γ Δ : Finset (SKFormula α)) :
    k3Antisatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v ≠ .top) → ∃ δ ∈ Δ, δ.eval v ≠ .top) := by
  simp [k3Antisatisfies]

/-- Antisatisfaction of an inference in $\mathsf{LP}$. -/
def lpAntisatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  antisatisfies SKFormula.eval tolerantSet tolerantSet v Γ Δ
lemma lpAntisatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    lpAntisatisfies v Γ Δ = antisatisfies SKFormula.eval tolerantSet tolerantSet v Γ Δ := by rfl
@[simp, grind =] lemma lpAntisatisfies_iff (v : α → KleeneThreeChain)
    (Γ Δ : Finset (SKFormula α)) :
    lpAntisatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v = .bot) → ∃ δ ∈ Δ, δ.eval v = .bot) := by
  simp [lpAntisatisfies]

/-- Antisatisfaction of an inference in $\mathsf{ST}$. -/
def stAntisatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  antisatisfies SKFormula.eval strictSet tolerantSet v Γ Δ
lemma stAntisatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    stAntisatisfies v Γ Δ = antisatisfies SKFormula.eval strictSet tolerantSet v Γ Δ := by rfl
@[simp, grind =] lemma stAntisatisfies_iff (v : α → KleeneThreeChain)
    (Γ Δ : Finset (SKFormula α)) :
    stAntisatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v ≠ .top) → ∃ δ ∈ Δ, δ.eval v = .bot) := by
  simp [stAntisatisfies]

/-- Antisatisfaction of an inference in $\mathsf{TS}$. -/
def tsAntisatisfies (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) : Prop :=
  antisatisfies SKFormula.eval tolerantSet strictSet v Γ Δ
lemma tsAntisatisfies_def (v : α → KleeneThreeChain) (Γ Δ : Finset (SKFormula α)) :
    tsAntisatisfies v Γ Δ = antisatisfies SKFormula.eval tolerantSet strictSet v Γ Δ := by rfl
@[simp, grind =] lemma tsAntisatisfies_iff (v : α → KleeneThreeChain)
    (Γ Δ : Finset (SKFormula α)) :
    tsAntisatisfies v Γ Δ ↔ ((∀ γ ∈ Γ, γ.eval v = .bot) → ∃ δ ∈ Δ, δ.eval v ≠ .top) := by
  simp [tsAntisatisfies]

/-- Antivalidity of an inference in $\mathsf{K}_3$. -/
def k3Antivalid (Γ Δ : Finset (SKFormula α)) : Prop :=
  antivalid SKFormula.eval strictSet strictSet Γ Δ
lemma k3Antivalid_def (Γ Δ : Finset (SKFormula α)) :
    k3Antivalid Γ Δ = antivalid SKFormula.eval strictSet strictSet Γ Δ := by rfl
@[simp, grind =] lemma k3Antivalid_iff (Γ Δ : Finset (SKFormula α)) :
    k3Antivalid Γ Δ ↔ ∀ v : α → KleeneThreeChain, k3Antisatisfies v Γ Δ := Iff.rfl

/-- Antivalidity of an inference in $\mathsf{LP}$. -/
def lpAntivalid (Γ Δ : Finset (SKFormula α)) : Prop :=
  antivalid SKFormula.eval tolerantSet tolerantSet Γ Δ
lemma lpAntivalid_def (Γ Δ : Finset (SKFormula α)) :
    lpAntivalid Γ Δ = antivalid SKFormula.eval tolerantSet tolerantSet Γ Δ := by rfl
@[simp, grind =] lemma lpAntivalid_iff (Γ Δ : Finset (SKFormula α)) :
    lpAntivalid Γ Δ ↔ ∀ v : α → KleeneThreeChain, lpAntisatisfies v Γ Δ := Iff.rfl

/-- Antivalidity of an inference in $\mathsf{ST}$. -/
def stAntivalid (Γ Δ : Finset (SKFormula α)) : Prop :=
  antivalid SKFormula.eval strictSet tolerantSet Γ Δ
lemma stAntivalid_def (Γ Δ : Finset (SKFormula α)) :
    stAntivalid Γ Δ = antivalid SKFormula.eval strictSet tolerantSet Γ Δ := by rfl
@[simp, grind =] lemma stAntivalid_iff (Γ Δ : Finset (SKFormula α)) :
    stAntivalid Γ Δ ↔ ∀ v : α → KleeneThreeChain, stAntisatisfies v Γ Δ := Iff.rfl

/-- Antivalidity of an inference in $\mathsf{TS}$. -/
def tsAntivalid (Γ Δ : Finset (SKFormula α)) : Prop :=
  antivalid SKFormula.eval tolerantSet strictSet Γ Δ
lemma tsAntivalid_def (Γ Δ : Finset (SKFormula α)) :
    tsAntivalid Γ Δ = antivalid SKFormula.eval tolerantSet strictSet Γ Δ := by rfl
@[simp, grind =] lemma tsAntivalid_iff (Γ Δ : Finset (SKFormula α)) :
    tsAntivalid Γ Δ ↔ ∀ v : α → KleeneThreeChain, tsAntisatisfies v Γ Δ := Iff.rfl

/-- The set $\mathbb{K}_3^+$ of $\mathsf{K}_3$-valid inferences. -/
def k3ValidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  validSet SKFormula.eval strictSet strictSet
lemma k3ValidSet_def (α : Type*) : k3ValidSet α = validSet SKFormula.eval strictSet strictSet :=
  by rfl
@[simp, grind =] lemma mem_k3ValidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ k3ValidSet α ↔ k3Valid Γ Δ := Iff.rfl

/-- The set $\mathbb{LP}^+$ of $\mathsf{LP}$-valid inferences. -/
def lpValidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  validSet SKFormula.eval tolerantSet tolerantSet
lemma lpValidSet_def (α : Type*) :
    lpValidSet α = validSet SKFormula.eval tolerantSet tolerantSet := by rfl
@[simp, grind =] lemma mem_lpValidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ lpValidSet α ↔ lpValid Γ Δ := Iff.rfl

/-- The set $\mathbb{ST}^+$ of $\mathsf{ST}$-valid inferences. -/
def stValidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  validSet SKFormula.eval strictSet tolerantSet
lemma stValidSet_def (α : Type*) :
    stValidSet α = validSet SKFormula.eval strictSet tolerantSet := by rfl
@[simp, grind =] lemma mem_stValidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ stValidSet α ↔ stValid Γ Δ := Iff.rfl

/-- The set $\mathbb{TS}^+$ of $\mathsf{TS}$-valid inferences. -/
def tsValidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  validSet SKFormula.eval tolerantSet strictSet
lemma tsValidSet_def (α : Type*) :
    tsValidSet α = validSet SKFormula.eval tolerantSet strictSet := by rfl
@[simp, grind =] lemma mem_tsValidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ tsValidSet α ↔ tsValid Γ Δ := Iff.rfl

/-- The set $\mathbb{K}_3^-$ of $\mathsf{K}_3$-antivalid inferences. -/
def k3AntivalidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antivalidSet SKFormula.eval strictSet strictSet
lemma k3AntivalidSet_def (α : Type*) :
    k3AntivalidSet α = antivalidSet SKFormula.eval strictSet strictSet := by rfl
@[simp, grind =] lemma mem_k3AntivalidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ k3AntivalidSet α ↔ k3Antivalid Γ Δ := Iff.rfl

/-- The set $\mathbb{LP}^-$ of $\mathsf{LP}$-antivalid inferences. -/
def lpAntivalidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antivalidSet SKFormula.eval tolerantSet tolerantSet
lemma lpAntivalidSet_def (α : Type*) :
    lpAntivalidSet α = antivalidSet SKFormula.eval tolerantSet tolerantSet := by rfl
@[simp, grind =] lemma mem_lpAntivalidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ lpAntivalidSet α ↔ lpAntivalid Γ Δ := Iff.rfl

/-- The set $\mathbb{ST}^-$ of $\mathsf{ST}$-antivalid inferences. -/
def stAntivalidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antivalidSet SKFormula.eval strictSet tolerantSet
lemma stAntivalidSet_def (α : Type*) :
    stAntivalidSet α = antivalidSet SKFormula.eval strictSet tolerantSet := by rfl
@[simp, grind =] lemma mem_stAntivalidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ stAntivalidSet α ↔ stAntivalid Γ Δ := Iff.rfl

/-- The set $\mathbb{TS}^-$ of $\mathsf{TS}$-antivalid inferences. -/
def tsAntivalidSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antivalidSet SKFormula.eval tolerantSet strictSet
lemma tsAntivalidSet_def (α : Type*) :
    tsAntivalidSet α = antivalidSet SKFormula.eval tolerantSet strictSet := by rfl
@[simp, grind =] lemma mem_tsAntivalidSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ tsAntivalidSet α ↔ tsAntivalid Γ Δ := Iff.rfl

/-- The theorem inference set $\mathbb{K}_3^t$. -/
def k3TheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  theoremSet SKFormula.eval strictSet strictSet
lemma k3TheoremSet_def (α : Type*) :
    k3TheoremSet α = theoremSet SKFormula.eval strictSet strictSet := by rfl
@[simp, grind =] lemma mem_k3TheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ k3TheoremSet α ↔ k3Valid ∅ Δ := Iff.rfl

/-- The theorem inference set $\mathbb{LP}^t$. -/
def lpTheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  theoremSet SKFormula.eval tolerantSet tolerantSet
lemma lpTheoremSet_def (α : Type*) :
    lpTheoremSet α = theoremSet SKFormula.eval tolerantSet tolerantSet := by rfl
@[simp, grind =] lemma mem_lpTheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ lpTheoremSet α ↔ lpValid ∅ Δ := Iff.rfl

/-- The theorem inference set $\mathbb{ST}^t$. -/
def stTheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  theoremSet SKFormula.eval strictSet tolerantSet
lemma stTheoremSet_def (α : Type*) :
    stTheoremSet α = theoremSet SKFormula.eval strictSet tolerantSet := by rfl
@[simp, grind =] lemma mem_stTheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ stTheoremSet α ↔ stValid ∅ Δ := Iff.rfl

/-- The antitheorem inference set $\mathbb{K}_3^a$. -/
def k3AntitheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antitheoremSet SKFormula.eval strictSet strictSet
lemma k3AntitheoremSet_def (α : Type*) :
    k3AntitheoremSet α = antitheoremSet SKFormula.eval strictSet strictSet := by rfl
@[simp, grind =] lemma mem_k3AntitheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ k3AntitheoremSet α ↔ k3Valid Γ ∅ := Iff.rfl

/-- The antitheorem inference set $\mathbb{LP}^a$. -/
def lpAntitheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antitheoremSet SKFormula.eval tolerantSet tolerantSet
lemma lpAntitheoremSet_def (α : Type*) :
    lpAntitheoremSet α = antitheoremSet SKFormula.eval tolerantSet tolerantSet := by rfl
@[simp, grind =] lemma mem_lpAntitheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ lpAntitheoremSet α ↔ lpValid Γ ∅ := Iff.rfl

/-- The antitheorem inference set $\mathbb{ST}^a$. -/
def stAntitheoremSet (α : Type*) : Set (Inference (SKFormula α)) :=
  antitheoremSet SKFormula.eval strictSet tolerantSet
lemma stAntitheoremSet_def (α : Type*) :
    stAntitheoremSet α = antitheoremSet SKFormula.eval strictSet tolerantSet := by rfl
@[simp, grind =] lemma mem_stAntitheoremSet_iff (Γ Δ : Finset (SKFormula α)) :
    (Γ, Δ) ∈ stAntitheoremSet α ↔ stValid Γ ∅ := Iff.rfl

/-- The set of $\mathsf{K}_3$-valid inferences over the $\lambda$-free fragment $\mathcal{L}^-$. -/
def k3MinusValidSet (α : Type*) : Set (Inference (SKMinusFormula α)) :=
  validSet SKMinusFormula.eval strictSet strictSet
lemma k3MinusValidSet_def (α : Type*) :
    k3MinusValidSet α = validSet SKMinusFormula.eval strictSet strictSet := by rfl
lemma mem_k3MinusValidSet_iff_valid (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ k3MinusValidSet α ↔ valid SKMinusFormula.eval strictSet strictSet Γ Δ := Iff.rfl
@[simp, grind =] lemma mem_k3MinusValidSet_iff (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ k3MinusValidSet α ↔
      ∀ v : α → KleeneThreeChain, (∀ γ ∈ Γ, γ.eval v = .top) → ∃ δ ∈ Δ, δ.eval v = .top := by
  simp [k3MinusValidSet]

/-- The set of $\mathsf{LP}$-valid inferences over the $\lambda$-free fragment $\mathcal{L}^-$. -/
def lpMinusValidSet (α : Type*) : Set (Inference (SKMinusFormula α)) :=
  validSet SKMinusFormula.eval tolerantSet tolerantSet
lemma lpMinusValidSet_def (α : Type*) :
    lpMinusValidSet α = validSet SKMinusFormula.eval tolerantSet tolerantSet := by rfl
lemma mem_lpMinusValidSet_iff_valid (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ lpMinusValidSet α ↔
      valid SKMinusFormula.eval tolerantSet tolerantSet Γ Δ := Iff.rfl
@[simp, grind =] lemma mem_lpMinusValidSet_iff (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ lpMinusValidSet α ↔
      ∀ v : α → KleeneThreeChain, (∀ γ ∈ Γ, γ.eval v ≠ .bot) → ∃ δ ∈ Δ, δ.eval v ≠ .bot := by
  simp [lpMinusValidSet]

/-- The set of $\mathsf{ST}$-valid inferences over the $\lambda$-free fragment $\mathcal{L}^-$. -/
def stMinusValidSet (α : Type*) : Set (Inference (SKMinusFormula α)) :=
  validSet SKMinusFormula.eval strictSet tolerantSet
lemma stMinusValidSet_def (α : Type*) :
    stMinusValidSet α = validSet SKMinusFormula.eval strictSet tolerantSet := by rfl
lemma mem_stMinusValidSet_iff_valid (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ stMinusValidSet α ↔
      valid SKMinusFormula.eval strictSet tolerantSet Γ Δ := Iff.rfl
@[simp, grind =] lemma mem_stMinusValidSet_iff (Γ Δ : Finset (SKMinusFormula α)) :
    (Γ, Δ) ∈ stMinusValidSet α ↔
      ∀ v : α → KleeneThreeChain, (∀ γ ∈ Γ, γ.eval v = .top) → ∃ δ ∈ Δ, δ.eval v ≠ .bot := by
  simp [stMinusValidSet]

end ConcreteLogics

end ConsequenceRelations

end Papers.arxiv_2401_03436
