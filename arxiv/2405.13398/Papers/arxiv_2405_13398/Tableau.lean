module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2405_13398.Defs

/-!
# Tableau Calculus $\mathbf{T}_{\mathrm{AK}}$ and Section 5 Definitions

This module formalizes the tableau calculus $\mathbf{T}_{\mathrm{AK}}$ from Section 5 of
Yuki Nishimura, *Agent-Knowledge Logic for Alternative Epistemic Logic* (arXiv:2405.13398,
EPTCS 415, 2024, pp. 77–92), together with the definitions of Section 5.2:

- **NNF formulas** (`AKTabFormula`, `toNNF`, `toNNFNeg`, `IsNNF`) and semantic equivalence
  (`main.tex:510-514`).
- **Tableau rules, trees, and branches** (Definitions 5.1–5.4, Figure 3, `main.tex:520-625`): all
  13 rules with side conditions `*1`–`*6`, branch closure conditions (i)–(iv), and `Provable`.
- **Section 5.2 definitions**: generation relation $\prec_\Theta$ (Definition 5.5), maximum size
  $m_\Theta$ (Definition 5.7), nominal relations $\sim^A_\Theta, \sim^K_\Theta$ (Definition 5.10),
  urfathers $u_\Theta$ (Definition 5.11), and branch model $\mathcal{M}_{\mathrm{AK}}^\Theta$
  (Definition 5.12).

Soundness of $\mathbf{T}_{\mathrm{AK}}$ is proved in `TableauSoundness.lean`, and formal disproofs
of the false Section 5.2 claims are proved in `RefutationsTermination.lean` and
`RefutationsCompleteness.lean`.
-/

namespace Papers.arxiv_2405_13398

public section

universe u v uA uK wA wK

/-! ### Tableau / NNF Language and Conversion (`main.tex:510-514`) -/

/-- Extended agent-knowledge formulas used in the tableau calculus $\mathbf{T}_{\mathrm{AK}}$,
including primitive $\lor$, $\Diamond_A$, and $\Diamond_K$ alongside negation so that both NNF
formulas and the $[\neg\neg]$ rule of Figure 3 are represented faithfully. -/
inductive AKTabFormula (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) :
    Type (max u v uA uK)
  | varA (p : PropA) : AKTabFormula PropA PropK NomA NomK
  | varK (p : PropK) : AKTabFormula PropA PropK NomA NomK
  | nomA (a : NomA) : AKTabFormula PropA PropK NomA NomK
  | nomK (k : NomK) : AKTabFormula PropA PropK NomA NomK
  | neg (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | and (φ ψ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | or (φ ψ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | boxA (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | boxK (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | diaA (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | diaK (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | atA (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  | atK (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) : AKTabFormula PropA PropK NomA NomK
  deriving DecidableEq

namespace AKTabFormula

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}

/-- Satisfaction of an `AKTabFormula` in an AK model. -/
def Satisfies (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) :
    M.WorldA × M.WorldK → AKTabFormula PropA PropK NomA NomK → Prop
  | (x, _), .varA p => x ∈ M.valA p
  | (_, y), .varK p => y ∈ M.valK p
  | (x, _), .nomA a => x = M.nomValA a
  | (_, y), .nomK k => y = M.nomValK k
  | p, .neg φ => ¬ Satisfies M p φ
  | p, .and φ ψ => Satisfies M p φ ∧ Satisfies M p ψ
  | p, .or φ ψ => Satisfies M p φ ∨ Satisfies M p ψ
  | (x, y), .boxA φ => ∀ x' : M.WorldA, (x, x') ∈ M.relA y → Satisfies M (x', y) φ
  | (x, y), .boxK φ => ∀ y' : M.WorldK, (y, y') ∈ M.relK x → Satisfies M (x, y') φ
  | (x, y), .diaA φ => ∃ x' : M.WorldA, (x, x') ∈ M.relA y ∧ Satisfies M (x', y) φ
  | (x, y), .diaK φ => ∃ y' : M.WorldK, (y, y') ∈ M.relK x ∧ Satisfies M (x, y') φ
  | (_, y), .atA a φ => Satisfies M (M.nomValA a, y) φ
  | (x, _), .atK k φ => Satisfies M (x, M.nomValK k) φ

@[simp] theorem satisfies_varA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (p : PropA) :
    Satisfies M (x, y) (.varA p) ↔ x ∈ M.valA p := by rfl
@[simp] theorem satisfies_varK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (p : PropK) :
    Satisfies M (x, y) (.varK p) ↔ y ∈ M.valK p := by rfl
@[simp] theorem satisfies_nomA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (a : NomA) :
    Satisfies M (x, y) (.nomA a) ↔ x = M.nomValA a := by rfl
@[simp] theorem satisfies_nomK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (k : NomK) :
    Satisfies M (x, y) (.nomK k) ↔ y = M.nomValK k := by rfl
@[simp] theorem satisfies_neg (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M p (.neg φ) ↔ ¬ Satisfies M p φ := by rfl
@[simp] theorem satisfies_and (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M p (.and φ ψ) ↔ Satisfies M p φ ∧ Satisfies M p ψ := by rfl
@[simp] theorem satisfies_or (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M p (.or φ ψ) ↔ Satisfies M p φ ∨ Satisfies M p ψ := by rfl
@[simp] theorem satisfies_boxA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.boxA φ) ↔
      ∀ x' : M.WorldA, (x, x') ∈ M.relA y → Satisfies M (x', y) φ := by rfl
@[simp] theorem satisfies_boxK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.boxK φ) ↔
      ∀ y' : M.WorldK, (y, y') ∈ M.relK x → Satisfies M (x, y') φ := by rfl
@[simp] theorem satisfies_diaA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.diaA φ) ↔
      ∃ x' : M.WorldA, (x, x') ∈ M.relA y ∧ Satisfies M (x', y) φ := by rfl
@[simp] theorem satisfies_diaK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.diaK φ) ↔
      ∃ y' : M.WorldK, (y, y') ∈ M.relK x ∧ Satisfies M (x, y') φ := by rfl
@[simp] theorem satisfies_atA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.atA a φ) ↔ Satisfies M (M.nomValA a, y) φ := by rfl
@[simp] theorem satisfies_atK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    Satisfies M (x, y) (.atK k φ) ↔ Satisfies M (x, M.nomValK k) φ := by rfl

/-- Predicate that a tableau formula is in negation normal form (NNF): negation occurs only
immediately in front of atomic formulas. -/
def IsNNF : AKTabFormula PropA PropK NomA NomK → Prop
  | .varA _ | .varK _ | .nomA _ | .nomK _ => True
  | .neg (.varA _) | .neg (.varK _) | .neg (.nomA _) | .neg (.nomK _) => True
  | .neg _ => False
  | .and φ ψ | .or φ ψ => IsNNF φ ∧ IsNNF ψ
  | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atA _ φ | .atK _ φ => IsNNF φ

/-- Formula size $|\varphi|$ (number of syntax-tree nodes). -/
def size : AKTabFormula PropA PropK NomA NomK → ℕ
  | .varA _ | .varK _ | .nomA _ | .nomK _ => 1
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atA _ φ | .atK _ φ => 1 + size φ
  | .and φ ψ | .or φ ψ => 1 + size φ + size ψ

@[simp] theorem size_varA (p : PropA) :
    (varA p : AKTabFormula PropA PropK NomA NomK).size = 1 := by rfl
@[simp] theorem size_varK (p : PropK) :
    (varK p : AKTabFormula PropA PropK NomA NomK).size = 1 := by rfl
@[simp] theorem size_nomA (a : NomA) :
    (nomA a : AKTabFormula PropA PropK NomA NomK).size = 1 := by rfl
@[simp] theorem size_nomK (k : NomK) :
    (nomK k : AKTabFormula PropA PropK NomA NomK).size = 1 := by rfl
@[simp] theorem size_neg (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.neg.size = 1 + φ.size := by rfl
@[simp] theorem size_and (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.and ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem size_or (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.or ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem size_boxA (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxA.size = 1 + φ.size := by rfl
@[simp] theorem size_boxK (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxK.size = 1 + φ.size := by rfl
@[simp] theorem size_diaA (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaA.size = 1 + φ.size := by rfl
@[simp] theorem size_diaK (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaK.size = 1 + φ.size := by rfl
@[simp] theorem size_atA (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atA a φ).size = 1 + φ.size := by rfl
@[simp] theorem size_atK (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atK k φ).size = 1 + φ.size := by rfl

/-- Modal depth of an `AKTabFormula`. -/
def modalDepth : AKTabFormula PropA PropK NomA NomK → ℕ
  | .varA _ | .varK _ | .nomA _ | .nomK _ => 0
  | .neg φ | .atA _ φ | .atK _ φ => modalDepth φ
  | .and φ ψ | .or φ ψ => max (modalDepth φ) (modalDepth ψ)
  | .boxA φ | .boxK φ | .diaA φ | .diaK φ => 1 + modalDepth φ

@[simp] theorem modalDepth_varA (p : PropA) :
    (varA p : AKTabFormula PropA PropK NomA NomK).modalDepth = 0 := by rfl
@[simp] theorem modalDepth_nomA (a : NomA) :
    (nomA a : AKTabFormula PropA PropK NomA NomK).modalDepth = 0 := by rfl
@[simp] theorem modalDepth_nomK (k : NomK) :
    (nomK k : AKTabFormula PropA PropK NomA NomK).modalDepth = 0 := by rfl
@[simp] theorem modalDepth_and (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl
@[simp] theorem modalDepth_boxA (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxA.modalDepth = 1 + φ.modalDepth := by rfl
@[simp] theorem modalDepth_diaA (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaA.modalDepth = 1 + φ.modalDepth := by rfl

/-- Usual subformula relation `ψ.IsSubformula φ` ("`ψ` is a subformula of `φ`"). -/
def IsSubformula (ψ : AKTabFormula PropA PropK NomA NomK) :
    AKTabFormula PropA PropK NomA NomK → Prop
  | .varA p => ψ = .varA p
  | .varK p => ψ = .varK p
  | .nomA a => ψ = .nomA a
  | .nomK k => ψ = .nomK k
  | .neg φ => ψ = .neg φ ∨ IsSubformula ψ φ
  | .and φ₁ φ₂ => ψ = .and φ₁ φ₂ ∨ IsSubformula ψ φ₁ ∨ IsSubformula ψ φ₂
  | .or φ₁ φ₂ => ψ = .or φ₁ φ₂ ∨ IsSubformula ψ φ₁ ∨ IsSubformula ψ φ₂
  | .boxA φ => ψ = .boxA φ ∨ IsSubformula ψ φ
  | .boxK φ => ψ = .boxK φ ∨ IsSubformula ψ φ
  | .diaA φ => ψ = .diaA φ ∨ IsSubformula ψ φ
  | .diaK φ => ψ = .diaK φ ∨ IsSubformula ψ φ
  | .atA a φ => ψ = .atA a φ ∨ IsSubformula ψ φ
  | .atK k φ => ψ = .atK k φ ∨ IsSubformula ψ φ

/-- Every formula is a subformula of itself. -/
theorem isSubformula_refl (φ : AKTabFormula PropA PropK NomA NomK) : φ.IsSubformula φ := by
  cases φ <;> simp [IsSubformula]

@[simp] theorem isSubformula_and {ψ φ₁ φ₂ : AKTabFormula PropA PropK NomA NomK} :
    ψ.IsSubformula (.and φ₁ φ₂) ↔ ψ = .and φ₁ φ₂ ∨ ψ.IsSubformula φ₁ ∨ ψ.IsSubformula φ₂ := by rfl

@[simp] theorem isSubformula_atA {ψ φ : AKTabFormula PropA PropK NomA NomK} {a : NomA} :
    ψ.IsSubformula (.atA a φ) ↔ ψ = .atA a φ ∨ ψ.IsSubformula φ := by rfl

@[simp] theorem isSubformula_atK {ψ φ : AKTabFormula PropA PropK NomA NomK} {k : NomK} :
    ψ.IsSubformula (.atK k φ) ↔ ψ = .atK k φ ∨ ψ.IsSubformula φ := by rfl

/-- Whether agent nominal `a` occurs in an `AKTabFormula`. -/
def nomAOccurs (a : NomA) : AKTabFormula PropA PropK NomA NomK → Prop
  | .varA _ | .varK _ | .nomK _ => False
  | .nomA b => a = b
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atK _ φ => nomAOccurs a φ
  | .and φ ψ | .or φ ψ => nomAOccurs a φ ∨ nomAOccurs a ψ
  | .atA b φ => a = b ∨ nomAOccurs a φ

@[simp] theorem nomAOccurs_varA (a : NomA) (p : PropA) :
    (varA p : AKTabFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_varK (a : NomA) (p : PropK) :
    (varK p : AKTabFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_nomA (a b : NomA) :
    (nomA b : AKTabFormula PropA PropK NomA NomK).nomAOccurs a ↔ a = b := by rfl
@[simp] theorem nomAOccurs_nomK (a : NomA) (k : NomK) :
    (nomK k : AKTabFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_neg (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.neg.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_and (a : NomA) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.and ψ).nomAOccurs a ↔ φ.nomAOccurs a ∨ ψ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_or (a : NomA) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.or ψ).nomAOccurs a ↔ φ.nomAOccurs a ∨ ψ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_boxA (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxA.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_boxK (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxK.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_diaA (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaA.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_diaK (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaK.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_atA (a b : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atA b φ).nomAOccurs a ↔ a = b ∨ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_atK (a : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atK k φ).nomAOccurs a ↔ φ.nomAOccurs a := by rfl

/-- Whether epistemic nominal `k` occurs in an `AKTabFormula`. -/
def nomKOccurs (k : NomK) : AKTabFormula PropA PropK NomA NomK → Prop
  | .varA _ | .varK _ | .nomA _ => False
  | .nomK l => k = l
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atA _ φ => nomKOccurs k φ
  | .and φ ψ | .or φ ψ => nomKOccurs k φ ∨ nomKOccurs k ψ
  | .atK l φ => k = l ∨ nomKOccurs k φ

@[simp] theorem nomKOccurs_varA (k : NomK) (p : PropA) :
    (varA p : AKTabFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_varK (k : NomK) (p : PropK) :
    (varK p : AKTabFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_nomA (k : NomK) (a : NomA) :
    (nomA a : AKTabFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_nomK (k l : NomK) :
    (nomK l : AKTabFormula PropA PropK NomA NomK).nomKOccurs k ↔ k = l := by rfl
@[simp] theorem nomKOccurs_neg (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.neg.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_and (k : NomK) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.and ψ).nomKOccurs k ↔ φ.nomKOccurs k ∨ ψ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_or (k : NomK) (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (φ.or ψ).nomKOccurs k ↔ φ.nomKOccurs k ∨ ψ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_boxA (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxA.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_boxK (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.boxK.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_diaA (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaA.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_diaK (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    φ.diaK.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_atA (k : NomK) (a : NomA) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atA a φ).nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_atK (k l : NomK) (φ : AKTabFormula PropA PropK NomA NomK) :
    (atK l φ).nomKOccurs k ↔ k = l ∨ φ.nomKOccurs k := by rfl

end AKTabFormula

/-! #### Mutual Conversion to Negation Normal Form (`main.tex:510-514`) -/

mutual
/-- NNF translation of `φ`. -/
def toNNF {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK} :
    AKFormula PropA PropK NomA NomK → AKTabFormula PropA PropK NomA NomK
  | .varA p => .varA p
  | .varK p => .varK p
  | .nomA a => .nomA a
  | .nomK k => .nomK k
  | .neg φ => toNNFNeg φ
  | .and φ ψ => .and (toNNF φ) (toNNF ψ)
  | .boxA φ => .boxA (toNNF φ)
  | .boxK φ => .boxK (toNNF φ)
  | .atA a φ => .atA a (toNNF φ)
  | .atK k φ => .atK k (toNNF φ)

/-- NNF translation of `¬ φ`. -/
def toNNFNeg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK} :
    AKFormula PropA PropK NomA NomK → AKTabFormula PropA PropK NomA NomK
  | .varA p => .neg (.varA p)
  | .varK p => .neg (.varK p)
  | .nomA a => .neg (.nomA a)
  | .nomK k => .neg (.nomK k)
  | .neg φ => toNNF φ
  | .and φ ψ => .or (toNNFNeg φ) (toNNFNeg ψ)
  | .boxA φ => .diaA (toNNFNeg φ)
  | .boxK φ => .diaK (toNNFNeg φ)
  | .atA a φ => .atA a (toNNFNeg φ)
  | .atK k φ => .atK k (toNNFNeg φ)
end

@[simp] theorem toNNF_varA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (p : PropA) : toNNF (.varA p : AKFormula PropA PropK NomA NomK) = .varA p := by rfl
@[simp] theorem toNNF_varK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (p : PropK) : toNNF (.varK p : AKFormula PropA PropK NomA NomK) = .varK p := by rfl
@[simp] theorem toNNF_nomA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) : toNNF (.nomA a : AKFormula PropA PropK NomA NomK) = .nomA a := by rfl
@[simp] theorem toNNF_nomK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (k : NomK) : toNNF (.nomK k : AKFormula PropA PropK NomA NomK) = .nomK k := by rfl
@[simp] theorem toNNF_neg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNF (.neg φ) = toNNFNeg φ := by rfl
@[simp] theorem toNNF_and {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ ψ : AKFormula PropA PropK NomA NomK) :
    toNNF (.and φ ψ) = .and (toNNF φ) (toNNF ψ) := by rfl
@[simp] theorem toNNF_boxA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNF (.boxA φ) = .boxA (toNNF φ) := by rfl
@[simp] theorem toNNF_boxK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNF (.boxK φ) = .boxK (toNNF φ) := by rfl
@[simp] theorem toNNF_atA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    toNNF (.atA a φ) = .atA a (toNNF φ) := by rfl
@[simp] theorem toNNF_atK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    toNNF (.atK k φ) = .atK k (toNNF φ) := by rfl

@[simp] theorem toNNFNeg_varA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (p : PropA) : toNNFNeg (.varA p : AKFormula PropA PropK NomA NomK) = .neg (.varA p) := by rfl
@[simp] theorem toNNFNeg_varK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (p : PropK) : toNNFNeg (.varK p : AKFormula PropA PropK NomA NomK) = .neg (.varK p) := by rfl
@[simp] theorem toNNFNeg_nomA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) : toNNFNeg (.nomA a : AKFormula PropA PropK NomA NomK) = .neg (.nomA a) := by rfl
@[simp] theorem toNNFNeg_nomK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (k : NomK) : toNNFNeg (.nomK k : AKFormula PropA PropK NomA NomK) = .neg (.nomK k) := by rfl
@[simp] theorem toNNFNeg_neg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNFNeg (.neg φ) = toNNF φ := by rfl
@[simp] theorem toNNFNeg_and {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ ψ : AKFormula PropA PropK NomA NomK) :
    toNNFNeg (.and φ ψ) = .or (toNNFNeg φ) (toNNFNeg ψ) := by rfl
@[simp] theorem toNNFNeg_boxA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNFNeg (.boxA φ) = .diaA (toNNFNeg φ) := by rfl
@[simp] theorem toNNFNeg_boxK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : toNNFNeg (.boxK φ) = .diaK (toNNFNeg φ) := by rfl
@[simp] theorem toNNFNeg_atA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    toNNFNeg (.atA a φ) = .atA a (toNNFNeg φ) := by rfl
@[simp] theorem toNNFNeg_atK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    toNNFNeg (.atK k φ) = .atK k (toNNFNeg φ) := by rfl

/-- Both `toNNF φ` and `toNNFNeg φ` are in negation normal form. -/
theorem isNNF_toNNF_and_neg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) :
    (toNNF φ).IsNNF ∧ (toNNFNeg φ).IsNNF := by
  induction φ with
  | varA _ | varK _ | nomA _ | nomK _ => exact ⟨trivial, trivial⟩
  | neg ψ ih => exact ⟨ih.2, ih.1⟩
  | and ψ χ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | boxA ψ ih | boxK ψ ih | atA _ ψ ih | atK _ ψ ih => exact ih

/-- Semantic equivalence of `toNNF` and `toNNFNeg` (`main.tex:510-514`). -/
theorem satisfies_toNNF_and_neg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (φ : AKFormula PropA PropK NomA NomK) :
    (∀ p : M.WorldA × M.WorldK, AKTabFormula.Satisfies M p (toNNF φ) ↔ M.Satisfies p φ) ∧
    (∀ p : M.WorldA × M.WorldK, AKTabFormula.Satisfies M p (toNNFNeg φ) ↔ ¬ M.Satisfies p φ) := by
  induction φ with
  | varA p =>
    constructor <;> rintro ⟨x, y⟩ <;> simp
  | varK p =>
    constructor <;> rintro ⟨x, y⟩ <;> simp
  | nomA a =>
    constructor <;> rintro ⟨x, y⟩ <;> simp
  | nomK k =>
    constructor <;> rintro ⟨x, y⟩ <;> simp
  | neg ψ ih =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [toNNF_neg, AKModel.satisfies_neg, ih.2 p]
    · simp only [toNNFNeg_neg, AKModel.satisfies_neg, not_not, ih.1 p]
  | and ψ χ ih₁ ih₂ =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [toNNF_and, AKTabFormula.satisfies_and, AKModel.satisfies_and, ih₁.1 p, ih₂.1 p]
    · simp only [toNNFNeg_and, AKTabFormula.satisfies_or, AKModel.satisfies_and, ih₁.2 p, ih₂.2 p,
        not_and_or]
  | boxA ψ ih =>
    refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
    · simp only [toNNF_boxA, AKTabFormula.satisfies_boxA, AKModel.satisfies_boxA]
      exact forall₂_congr fun x' _ => ih.1 (x', y)
    · simp only [toNNFNeg_boxA, AKTabFormula.satisfies_diaA, AKModel.satisfies_boxA, not_forall,
        exists_prop]
      exact exists_congr fun x' => by simp only [ih.2 (x', y)]
  | boxK ψ ih =>
    refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
    · simp only [toNNF_boxK, AKTabFormula.satisfies_boxK, AKModel.satisfies_boxK]
      exact forall₂_congr fun y' _ => ih.1 (x, y')
    · simp only [toNNFNeg_boxK, AKTabFormula.satisfies_diaK, AKModel.satisfies_boxK, not_forall,
        exists_prop]
      exact exists_congr fun y' => by simp only [ih.2 (x, y')]
  | atA a ψ ih =>
    refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
    · simp only [toNNF_atA, AKTabFormula.satisfies_atA, AKModel.satisfies_atA,
        ih.1 (M.nomValA a, y)]
    · simp only [toNNFNeg_atA, AKTabFormula.satisfies_atA, AKModel.satisfies_atA,
        ih.2 (M.nomValA a, y)]
  | atK k ψ ih =>
    refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
    · simp only [toNNF_atK, AKTabFormula.satisfies_atK, AKModel.satisfies_atK,
        ih.1 (x, M.nomValK k)]
    · simp only [toNNFNeg_atK, AKTabFormula.satisfies_atK, AKModel.satisfies_atK,
        ih.2 (x, M.nomValK k)]

/-- Nominal occurrences are preserved by `toNNF` and `toNNFNeg`. -/
theorem nomOccurs_toNNF_and_neg {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) :
    ((∀ a, (toNNF φ).nomAOccurs a ↔ φ.nomAOccurs a) ∧
     (∀ a, (toNNFNeg φ).nomAOccurs a ↔ φ.nomAOccurs a)) ∧
    ((∀ k, (toNNF φ).nomKOccurs k ↔ φ.nomKOccurs k) ∧
     (∀ k, (toNNFNeg φ).nomKOccurs k ↔ φ.nomKOccurs k)) := by
  induction φ with
  | varA _ | varK _ | nomA _ | nomK _ =>
    exact ⟨⟨fun _ => by simp, fun _ => by simp⟩, ⟨fun _ => by simp, fun _ => by simp⟩⟩
  | neg ψ ih =>
    exact ⟨⟨fun a => by simp [ih.1.2 a], fun a => by simp [ih.1.1 a]⟩,
      ⟨fun k => by simp [ih.2.2 k], fun k => by simp [ih.2.1 k]⟩⟩
  | and ψ χ ih₁ ih₂ =>
    refine ⟨⟨fun a => ?_, fun a => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩ <;>
      simp [ih₁.1.1, ih₁.1.2, ih₂.1.1, ih₂.1.2, ih₁.2.1, ih₁.2.2, ih₂.2.1, ih₂.2.2]
  | boxA ψ ih | boxK ψ ih =>
    exact ⟨⟨fun a => by simp [ih.1.1 a], fun a => by simp [ih.1.2 a]⟩,
      ⟨fun k => by simp [ih.2.1 k], fun k => by simp [ih.2.2 k]⟩⟩
  | atA b ψ ih =>
    refine ⟨⟨fun a => ?_, fun a => ?_⟩,
      ⟨fun k => by simp [ih.2.1 k], fun k => by simp [ih.2.2 k]⟩⟩ <;>
      simp [ih.1.1, ih.1.2]
  | atK l ψ ih =>
    refine ⟨⟨fun a => by simp [ih.1.1 a], fun a => by simp [ih.1.2 a]⟩,
      ⟨fun k => ?_, fun k => ?_⟩⟩ <;>
      simp [ih.2.1, ih.2.2]

/-! ### Prefixed Formulas, Closure, and Tableau Rules (Definitions 5.1–5.3, Figure 3) -/

/-- A prefixed formula $@_a @_k \varphi$ occurring as a node in a $\mathbf{T}_{\mathrm{AK}}$
tableau. -/
structure PrefixedFormula (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) where
  /-- Outer agent nominal $a \in \mathbf{Nom}_A$. -/
  nomA : NomA
  /-- Inner epistemic nominal $k \in \mathbf{Nom}_K$. -/
  nomK : NomK
  /-- Body formula $\varphi$. -/
  body : AKTabFormula PropA PropK NomA NomK
  deriving DecidableEq

namespace PrefixedFormula

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}

/-- Satisfaction $\mathcal{M}_{\mathrm{AK}} \models @_a @_k \varphi$ (independent of evaluation
point since both coordinates are named by nominals). -/
def Satisfies (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (pf : PrefixedFormula PropA PropK NomA NomK) : Prop :=
  AKTabFormula.Satisfies M (M.nomValA pf.nomA, M.nomValK pf.nomK) pf.body

@[simp] theorem satisfies_iff (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (pf : PrefixedFormula PropA PropK NomA NomK) :
    pf.Satisfies M ↔
      AKTabFormula.Satisfies M (M.nomValA pf.nomA, M.nomValK pf.nomK) pf.body := by rfl

/-- Expanded subformula relation (`main.tex:676`): $@_a @_k \varphi$ is a subformula of
$@_b @_l \psi$ iff $\varphi$ is a subformula of $\psi$. -/
def IsSubformula (pf root : PrefixedFormula PropA PropK NomA NomK) : Prop :=
  pf.body.IsSubformula root.body

@[simp] theorem isSubformula_iff (pf root : PrefixedFormula PropA PropK NomA NomK) :
    pf.IsSubformula root ↔ pf.body.IsSubformula root.body := by rfl

/-- Whether agent nominal `a` occurs in $@_{pf.nomA} @_{pf.nomK} pf.body$. -/
def nomAOccurs (a : NomA) (pf : PrefixedFormula PropA PropK NomA NomK) : Prop :=
  a = pf.nomA ∨ pf.body.nomAOccurs a

@[simp] theorem nomAOccurs_iff (a : NomA) (pf : PrefixedFormula PropA PropK NomA NomK) :
    pf.nomAOccurs a ↔ a = pf.nomA ∨ pf.body.nomAOccurs a := by rfl

/-- Whether epistemic nominal `k` occurs in $@_{pf.nomA} @_{pf.nomK} pf.body$. -/
def nomKOccurs (k : NomK) (pf : PrefixedFormula PropA PropK NomA NomK) : Prop :=
  k = pf.nomK ∨ pf.body.nomKOccurs k

@[simp] theorem nomKOccurs_iff (k : NomK) (pf : PrefixedFormula PropA PropK NomA NomK) :
    pf.nomKOccurs k ↔ k = pf.nomK ∨ pf.body.nomKOccurs k := by rfl

end PrefixedFormula

/-- A tableau entry pairs a prefixed formula with a Boolean flag `isAcc` marking whether it was
generated as an *accessibility formula* ($@_a @_k \Diamond_A b$ by $[\Diamond_A]$ or
$@_a @_k \Diamond_K l$ by $[\Diamond_K]$, footnote `*3` of Figure 3, `main.tex:607`). -/
structure TableauEntry (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) where
  /-- The prefixed formula $@_a @_k \varphi$. -/
  formula : PrefixedFormula PropA PropK NomA NomK
  /-- `true` iff this entry is an accessibility formula generated by $[\Diamond_A]$ or
  $[\Diamond_K]$. -/
  isAcc : Bool
  deriving DecidableEq

/-- Whether agent nominal `a` occurs in a list of tableau entries. -/
def nomAOccursInEntries {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) (entries : List (TableauEntry PropA PropK NomA NomK)) : Prop :=
  ∃ e ∈ entries, e.formula.nomAOccurs a

@[simp] theorem nomAOccursInEntries_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} (a : NomA) (entries : List (TableauEntry PropA PropK NomA NomK)) :
    nomAOccursInEntries a entries ↔ ∃ e ∈ entries, e.formula.nomAOccurs a := by rfl

/-- Whether epistemic nominal `k` occurs in a list of tableau entries. -/
def nomKOccursInEntries {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (k : NomK) (entries : List (TableauEntry PropA PropK NomA NomK)) : Prop :=
  ∃ e ∈ entries, e.formula.nomKOccurs k

@[simp] theorem nomKOccursInEntries_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} (k : NomK) (entries : List (TableauEntry PropA PropK NomA NomK)) :
    nomKOccursInEntries k entries ↔ ∃ e ∈ entries, e.formula.nomKOccurs k := by rfl

/-- Set of prefixed formulas present in a list of tableau entries. -/
def entriesFormulaSet {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (entries : List (TableauEntry PropA PropK NomA NomK)) :
    Set (PrefixedFormula PropA PropK NomA NomK) :=
  {pf | ∃ e ∈ entries, e.formula = pf}

@[simp] theorem mem_entriesFormulaSet_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} {entries : List (TableauEntry PropA PropK NomA NomK)}
    {pf : PrefixedFormula PropA PropK NomA NomK} :
    pf ∈ entriesFormulaSet entries ↔ ∃ e ∈ entries, e.formula = pf := by rfl

/-- **Definition 5.2** (`defclose`, `main.tex:534-544`): closure of a branch formula set $\Theta$
via the four contradiction conditions (i)–(iv). -/
def SetClosed {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (S : Set (PrefixedFormula PropA PropK NomA NomK)) : Prop :=
  (∃ (a : NomA) (k l : NomK) (p : PropA),
    ⟨a, k, .varA p⟩ ∈ S ∧ ⟨a, l, .neg (.varA p)⟩ ∈ S) ∨
  (∃ (a b : NomA) (k : NomK) (p : PropK),
    ⟨a, k, .varK p⟩ ∈ S ∧ ⟨b, k, .neg (.varK p)⟩ ∈ S) ∨
  (∃ (a b : NomA) (k l : NomK),
    ⟨a, k, .nomA b⟩ ∈ S ∧ ⟨a, l, .neg (.nomA b)⟩ ∈ S) ∨
  (∃ (a b : NomA) (k l : NomK),
    ⟨a, k, .nomK l⟩ ∈ S ∧ ⟨b, k, .neg (.nomK l)⟩ ∈ S)

/-- Unfolding lemma for `SetClosed`. -/
lemma setClosed_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (S : Set (PrefixedFormula PropA PropK NomA NomK)) :
    SetClosed S ↔
      (∃ (a : NomA) (k l : NomK) (p : PropA),
        ⟨a, k, .varA p⟩ ∈ S ∧ ⟨a, l, .neg (.varA p)⟩ ∈ S) ∨
      (∃ (a b : NomA) (k : NomK) (p : PropK),
        ⟨a, k, .varK p⟩ ∈ S ∧ ⟨b, k, .neg (.varK p)⟩ ∈ S) ∨
      (∃ (a b : NomA) (k l : NomK),
        ⟨a, k, .nomA b⟩ ∈ S ∧ ⟨a, l, .neg (.nomA b)⟩ ∈ S) ∨
      (∃ (a b : NomA) (k l : NomK),
        ⟨a, k, .nomK l⟩ ∈ S ∧ ⟨b, k, .neg (.nomK l)⟩ ∈ S) := by rfl

/-- Monotonicity of `SetClosed` under set inclusion. -/
theorem setClosed_mono {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {S₁ S₂ : Set (PrefixedFormula PropA PropK NomA NomK)} (hsub : S₁ ⊆ S₂)
    (h : SetClosed S₁) : SetClosed S₂ := by
  rw [setClosed_iff] at h ⊢
  rcases h with ⟨a, k, l, p, h1, h2⟩ | ⟨a, b, k, p, h1, h2⟩ |
    ⟨a, b, k, l, h1, h2⟩ | ⟨a, b, k, l, h1, h2⟩
  · exact Or.inl ⟨a, k, l, p, hsub h1, hsub h2⟩
  · exact Or.inr (Or.inl ⟨a, b, k, p, hsub h1, hsub h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, k, l, hsub h1, hsub h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, k, l, hsub h1, hsub h2⟩))

/-- **Definition 5.3 / Figure 3** (`defrules`, `main.tex:546-621`): all 13 inference rules of
$\mathbf{T}_{\mathrm{AK}}$. -/
inductive RuleKind (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) where
  | refA (a : NomA) (k : NomK)
  | refK (a : NomA) (k : NomK)
  | negNeg (a : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | and (a : NomA) (k : NomK) (φ ψ : AKTabFormula PropA PropK NomA NomK)
  | or (a : NomA) (k : NomK) (φ ψ : AKTabFormula PropA PropK NomA NomK)
  | diaA (a : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) (b : NomA)
  | diaK (a : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK) (l : NomK)
  | boxA (a b : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | boxK (a : NomA) (k l : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | atA (a b : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | atK (a : NomA) (k l : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | idA (a b : NomA) (k : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  | idK (a : NomA) (k l : NomK) (φ : AKTabFormula PropA PropK NomA NomK)
  deriving DecidableEq

namespace RuleKind

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}

/-- Entries added on the left/unique child (`b = false`) or right child (`b = true`, only for
`[∨]`) by a rule application (Figure 3, `main.tex:548-619`). -/
@[expose] def childEntries : RuleKind PropA PropK NomA NomK → Bool →
    Option (List (TableauEntry PropA PropK NomA NomK))
  | .refA a k, false => some [⟨⟨a, k, .nomA a⟩, false⟩]
  | .refK a k, false => some [⟨⟨a, k, .nomK k⟩, false⟩]
  | .negNeg a k φ, false => some [⟨⟨a, k, φ⟩, false⟩]
  | .and a k φ ψ, false => some [⟨⟨a, k, φ⟩, false⟩, ⟨⟨a, k, ψ⟩, false⟩]
  | .or a k φ _, false => some [⟨⟨a, k, φ⟩, false⟩]
  | .or a k _ ψ, true => some [⟨⟨a, k, ψ⟩, false⟩]
  | .diaA a k φ b, false => some [⟨⟨a, k, .diaA (.nomA b)⟩, true⟩, ⟨⟨b, k, φ⟩, false⟩]
  | .diaK a k φ l, false => some [⟨⟨a, k, .diaK (.nomK l)⟩, true⟩, ⟨⟨a, l, φ⟩, false⟩]
  | .boxA _ b k φ, false => some [⟨⟨b, k, φ⟩, false⟩]
  | .boxK a _ l φ, false => some [⟨⟨a, l, φ⟩, false⟩]
  | .atA _ b k φ, false => some [⟨⟨b, k, φ⟩, false⟩]
  | .atK a _ l φ, false => some [⟨⟨a, l, φ⟩, false⟩]
  | .idA _ b k φ, false => some [⟨⟨b, k, φ⟩, false⟩]
  | .idK a _ l φ, false => some [⟨⟨a, l, φ⟩, false⟩]
  | _, true => none

@[simp] theorem childEntries_refA_false (a : NomA) (k : NomK) :
    (RuleKind.refA a k : RuleKind PropA PropK NomA NomK).childEntries false =
      some [⟨⟨a, k, .nomA a⟩, false⟩] := by rfl
@[simp] theorem childEntries_refA_true (a : NomA) (k : NomK) :
    (RuleKind.refA a k : RuleKind PropA PropK NomA NomK).childEntries true = none := by rfl
@[simp] theorem childEntries_refK_false (a : NomA) (k : NomK) :
    (RuleKind.refK a k : RuleKind PropA PropK NomA NomK).childEntries false =
      some [⟨⟨a, k, .nomK k⟩, false⟩] := by rfl
@[simp] theorem childEntries_refK_true (a : NomA) (k : NomK) :
    (RuleKind.refK a k : RuleKind PropA PropK NomA NomK).childEntries true = none := by rfl
@[simp] theorem childEntries_negNeg_false (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.negNeg a k φ).childEntries false = some [⟨⟨a, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_negNeg_true (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.negNeg a k φ).childEntries true = none := by rfl
@[simp] theorem childEntries_and_false (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.and a k φ ψ).childEntries false =
      some [⟨⟨a, k, φ⟩, false⟩, ⟨⟨a, k, ψ⟩, false⟩] := by rfl
@[simp] theorem childEntries_and_true (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.and a k φ ψ).childEntries true = none := by rfl
@[simp] theorem childEntries_or_false (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.or a k φ ψ).childEntries false = some [⟨⟨a, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_or_true (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.or a k φ ψ).childEntries true = some [⟨⟨a, k, ψ⟩, false⟩] := by rfl
@[simp] theorem childEntries_diaA_false (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (b : NomA) :
    (RuleKind.diaA a k φ b).childEntries false =
      some [⟨⟨a, k, .diaA (.nomA b)⟩, true⟩, ⟨⟨b, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_diaA_true (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (b : NomA) :
    (RuleKind.diaA a k φ b).childEntries true = none := by rfl
@[simp] theorem childEntries_diaK_false (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (l : NomK) :
    (RuleKind.diaK a k φ l).childEntries false =
      some [⟨⟨a, k, .diaK (.nomK l)⟩, true⟩, ⟨⟨a, l, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_diaK_true (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (l : NomK) :
    (RuleKind.diaK a k φ l).childEntries true = none := by rfl
@[simp] theorem childEntries_boxA_false (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxA a b k φ).childEntries false = some [⟨⟨b, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_boxA_true (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxA a b k φ).childEntries true = none := by rfl
@[simp] theorem childEntries_boxK_false (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxK a k l φ).childEntries false = some [⟨⟨a, l, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_boxK_true (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxK a k l φ).childEntries true = none := by rfl
@[simp] theorem childEntries_atA_false (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atA a b k φ).childEntries false = some [⟨⟨b, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_atA_true (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atA a b k φ).childEntries true = none := by rfl
@[simp] theorem childEntries_atK_false (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atK a k l φ).childEntries false = some [⟨⟨a, l, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_atK_true (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atK a k l φ).childEntries true = none := by rfl
@[simp] theorem childEntries_idA_false (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idA a b k φ).childEntries false = some [⟨⟨b, k, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_idA_true (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idA a b k φ).childEntries true = none := by rfl
@[simp] theorem childEntries_idK_false (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idK a k l φ).childEntries false = some [⟨⟨a, l, φ⟩, false⟩] := by rfl
@[simp] theorem childEntries_idK_true (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idK a k l φ).childEntries true = none := by rfl

/-- Premise and side-condition validity (`*1`–`*6`, Figure 3, `main.tex:603-613`) for applying
rule `r` given branch entry history `hist` and prior rule applications `past`. -/
@[expose] def PremisesValid (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) :
    RuleKind PropA PropK NomA NomK → Prop
  | .refA a k => nomAOccursInEntries a hist ∧ nomKOccursInEntries k hist
  | .refK a k => nomAOccursInEntries a hist ∧ nomKOccursInEntries k hist
  | .negNeg a k φ => ⟨⟨a, k, .neg (.neg φ)⟩, false⟩ ∈ hist
  | .and a k φ ψ => ⟨⟨a, k, .and φ ψ⟩, false⟩ ∈ hist
  | .or a k φ ψ => ⟨⟨a, k, .or φ ψ⟩, false⟩ ∈ hist
  | .diaA a k φ b =>
      ⟨⟨a, k, .diaA φ⟩, false⟩ ∈ hist ∧
      (∀ b' : NomA, RuleKind.diaA a k φ b' ∉ past) ∧
      ¬ nomAOccursInEntries b hist
  | .diaK a k φ l =>
      ⟨⟨a, k, .diaK φ⟩, false⟩ ∈ hist ∧
      (∀ l' : NomK, RuleKind.diaK a k φ l' ∉ past) ∧
      ¬ nomKOccursInEntries l hist
  | .boxA a b k φ =>
      ⟨⟨a, k, .boxA φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .diaA (.nomA b)⟩, true⟩ ∈ hist
  | .boxK a k l φ =>
      ⟨⟨a, k, .boxK φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .diaK (.nomK l)⟩, true⟩ ∈ hist
  | .atA a b k φ => ⟨⟨a, k, .atA b φ⟩, false⟩ ∈ hist
  | .atK a k l φ => ⟨⟨a, k, .atK l φ⟩, false⟩ ∈ hist
  | .idA a b k φ =>
      ⟨⟨a, k, φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .nomA b⟩, false⟩ ∈ hist
  | .idK a k l φ =>
      ⟨⟨a, k, φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .nomK l⟩, false⟩ ∈ hist

@[simp] theorem premisesValid_refA (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK) :
    (RuleKind.refA a k).PremisesValid hist past ↔
      nomAOccursInEntries a hist ∧ nomKOccursInEntries k hist := by rfl
@[simp] theorem premisesValid_refK (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK) :
    (RuleKind.refK a k).PremisesValid hist past ↔
      nomAOccursInEntries a hist ∧ nomKOccursInEntries k hist := by rfl
@[simp] theorem premisesValid_negNeg (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.negNeg a k φ).PremisesValid hist past ↔
      ⟨⟨a, k, .neg (.neg φ)⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_and (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.and a k φ ψ).PremisesValid hist past ↔
      ⟨⟨a, k, .and φ ψ⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_or (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK)
    (φ ψ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.or a k φ ψ).PremisesValid hist past ↔
      ⟨⟨a, k, .or φ ψ⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_diaA (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (b : NomA) :
    (RuleKind.diaA a k φ b).PremisesValid hist past ↔
      ⟨⟨a, k, .diaA φ⟩, false⟩ ∈ hist ∧
      (∀ b' : NomA, RuleKind.diaA a k φ b' ∉ past) ∧
      ¬ nomAOccursInEntries b hist := by rfl
@[simp] theorem premisesValid_diaK (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) (l : NomK) :
    (RuleKind.diaK a k φ l).PremisesValid hist past ↔
      ⟨⟨a, k, .diaK φ⟩, false⟩ ∈ hist ∧
      (∀ l' : NomK, RuleKind.diaK a k φ l' ∉ past) ∧
      ¬ nomKOccursInEntries l hist := by rfl
@[simp] theorem premisesValid_boxA (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxA a b k φ).PremisesValid hist past ↔
      ⟨⟨a, k, .boxA φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .diaA (.nomA b)⟩, true⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_boxK (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.boxK a k l φ).PremisesValid hist past ↔
      ⟨⟨a, k, .boxK φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .diaK (.nomK l)⟩, true⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_atA (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atA a b k φ).PremisesValid hist past ↔
      ⟨⟨a, k, .atA b φ⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_atK (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.atK a k l φ).PremisesValid hist past ↔
      ⟨⟨a, k, .atK l φ⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_idA (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a b : NomA) (k : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idA a b k φ).PremisesValid hist past ↔
      ⟨⟨a, k, φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .nomA b⟩, false⟩ ∈ hist := by rfl
@[simp] theorem premisesValid_idK (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK)) (a : NomA) (k l : NomK)
    (φ : AKTabFormula PropA PropK NomA NomK) :
    (RuleKind.idK a k l φ).PremisesValid hist past ↔
      ⟨⟨a, k, φ⟩, false⟩ ∈ hist ∧
      ⟨⟨a, k, .nomK l⟩, false⟩ ∈ hist := by rfl

/-- Non-redundancy condition (Definition 5.1(i), `main.tex:526`): every branch produced by
applying `r` introduces at least one formula not already present in `hist`. -/
def AddsNew (hist : List (TableauEntry PropA PropK NomA NomK))
    (r : RuleKind PropA PropK NomA NomK) : Prop :=
  ∀ b : Bool, ∀ c, r.childEntries b = some c → ∃ e ∈ c, e.formula ∉ entriesFormulaSet hist

@[simp] theorem addsNew_iff (hist : List (TableauEntry PropA PropK NomA NomK))
    (r : RuleKind PropA PropK NomA NomK) :
    r.AddsNew hist ↔
      ∀ b : Bool, ∀ c, r.childEntries b = some c → ∃ e ∈ c, e.formula ∉ entriesFormulaSet hist := by
  rfl

/-- Full applicability of rule `r` at an open branch state `(hist, past)` (Definition 5.1). -/
def Applicable (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK))
    (r : RuleKind PropA PropK NomA NomK) : Prop :=
  ¬ SetClosed (entriesFormulaSet hist) ∧ r.PremisesValid hist past ∧ r.AddsNew hist

@[simp] theorem applicable_iff (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK))
    (r : RuleKind PropA PropK NomA NomK) :
    r.Applicable hist past ↔
      ¬ SetClosed (entriesFormulaSet hist) ∧ r.PremisesValid hist past ∧ r.AddsNew hist := by rfl

end RuleKind

/-! ### Tableau Trees, Branches, and Provability (Definitions 5.1 and 5.4) -/

/-- State `(entries, pastSteps)` reached along a finite tree path `p : List Bool` (stored
newest-step-first) from `root` under rule assignment `ruleAt`. -/
@[expose] def pathState {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (root : PrefixedFormula PropA PropK NomA NomK)
    (ruleAt : List Bool → Option (RuleKind PropA PropK NomA NomK)) :
    List Bool → Option (List (TableauEntry PropA PropK NomA NomK) ×
      List (RuleKind PropA PropK NomA NomK))
  | [] => some ([⟨root, false⟩], [])
  | b :: rest =>
      match pathState root ruleAt rest with
      | none => none
      | some (hist, past) =>
          match ruleAt rest with
          | none => none
          | some r =>
              match r.childEntries b with
              | none => none
              | some added => some (hist ++ added, past ++ [r])

@[simp] theorem pathState_nil {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (root : PrefixedFormula PropA PropK NomA NomK)
    (ruleAt : List Bool → Option (RuleKind PropA PropK NomA NomK)) :
    pathState root ruleAt [] = some ([⟨root, false⟩], []) := by rfl

theorem pathState_cons {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (root : PrefixedFormula PropA PropK NomA NomK)
    (ruleAt : List Bool → Option (RuleKind PropA PropK NomA NomK))
    (b : Bool) (rest : List Bool) :
    pathState root ruleAt (b :: rest) =
      match pathState root ruleAt rest with
      | none => none
      | some (hist, past) =>
          match ruleAt rest with
          | none => none
          | some r =>
              match r.childEntries b with
              | none => none
              | some added => some (hist ++ added, past ++ [r]) := by rfl

/-- **Definition 5.1** (`deftableau`, `main.tex:520-532`): a $\mathbf{T}_{\mathrm{AK}}$-tableau
with root formula `root = @_a @_k φ`, where `a` and `k` do not occur in `φ`, every internal node
applies an applicable rule, and every leaf is either closed or saturated. -/
structure Tableau {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (root : PrefixedFormula PropA PropK NomA NomK) where
  /-- Rule applied at each reachable path `p` (stored newest-step-first); `none` marks a leaf. -/
  ruleAt : List Bool → Option (RuleKind PropA PropK NomA NomK)
  /-- Root freshness condition: $a$ does not occur in $\varphi$. -/
  root_freshA : ¬ root.body.nomAOccurs root.nomA
  /-- Root freshness condition: $k$ does not occur in $\varphi$. -/
  root_freshK : ¬ root.body.nomKOccurs root.nomK
  /-- Every rule application at a reachable node is applicable. -/
  step_valid : ∀ p hist past r,
    pathState root ruleAt p = some (hist, past) → ruleAt p = some r → r.Applicable hist past
  /-- Every reachable leaf is either closed or saturated (no rule is applicable). -/
  leaf_stopped : ∀ p hist past,
    pathState root ruleAt p = some (hist, past) → ruleAt p = none →
      SetClosed (entriesFormulaSet hist) ∨
        ∀ r : RuleKind PropA PropK NomA NomK, ¬ r.Applicable hist past

namespace Tableau

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
variable {root : PrefixedFormula PropA PropK NomA NomK}

/-- A finite path `p` is a leaf of `T` if it is reachable and has no rule applied at `p`. -/
def IsLeaf (T : Tableau root) (p : List Bool) : Prop :=
  (pathState root T.ruleAt p).isSome ∧ T.ruleAt p = none

@[simp] theorem isLeaf_iff (T : Tableau root) (p : List Bool) :
    T.IsLeaf p ↔ (pathState root T.ruleAt p).isSome ∧ T.ruleAt p = none := by rfl

/-- Prefix of length `n` of an infinite direction stream `β : ℕ → Bool`, stored newest-first. -/
@[expose] def revPrefix (β : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => β n :: revPrefix β n

@[simp] theorem revPrefix_zero (β : ℕ → Bool) : revPrefix β 0 = [] := by rfl

@[simp] theorem revPrefix_succ (β : ℕ → Bool) (n : ℕ) :
    revPrefix β (n + 1) = β n :: revPrefix β n := by rfl

/-- A maximal path (branch) $\Theta$ of a tableau `T` (Definition 5.1, `main.tex:530`): either a
finite path terminating at a leaf, or an infinite path through reachable nodes. -/
inductive Branch (T : Tableau root) where
  /-- Finite branch ending at leaf `p`. -/
  | finite (p : List Bool) (hLeaf : T.IsLeaf p) : Branch T
  /-- Infinite branch following directions `β`. -/
  | infinite (β : ℕ → Bool) (hInf : ∀ n : ℕ, (pathState root T.ruleAt (revPrefix β n)).isSome) :
      Branch T

/-- Whether a branch has finite length. -/
def Branch.IsFinite {T : Tableau root} : Branch T → Prop
  | .finite _ _ => True
  | .infinite _ _ => False

@[simp] theorem Branch.isFinite_finite {T : Tableau root} (p : List Bool) (hLeaf : T.IsLeaf p) :
    (Branch.finite p hLeaf).IsFinite ↔ True := by rfl

@[simp] theorem Branch.isFinite_infinite {T : Tableau root} (β : ℕ → Bool)
    (hInf : ∀ n, (pathState root T.ruleAt (revPrefix β n)).isSome) :
    (Branch.infinite β hInf).IsFinite ↔ False := by rfl

/-- Whether a branch has infinite length. -/
def Branch.IsInfinite {T : Tableau root} : Branch T → Prop
  | .finite _ _ => False
  | .infinite _ _ => True

@[simp] theorem Branch.isInfinite_finite {T : Tableau root} (p : List Bool) (hLeaf : T.IsLeaf p) :
    (Branch.finite p hLeaf).IsInfinite ↔ False := by rfl

@[simp] theorem Branch.isInfinite_infinite {T : Tableau root} (β : ℕ → Bool)
    (hInf : ∀ n, (pathState root T.ruleAt (revPrefix β n)).isSome) :
    (Branch.infinite β hInf).IsInfinite ↔ True := by rfl

/-- The set of all `TableauEntry`s occurring on a branch `Θ`. -/
def Branch.entries {T : Tableau root} : Branch T → Set (TableauEntry PropA PropK NomA NomK)
  | .finite p _ =>
      {e | ∃ hist past, pathState root T.ruleAt p = some (hist, past) ∧ e ∈ hist}
  | .infinite β _ =>
      {e | ∃ n hist past, pathState root T.ruleAt (revPrefix β n) = some (hist, past) ∧ e ∈ hist}

@[simp] theorem Branch.mem_entries_finite {T : Tableau root} (p : List Bool) (hLeaf : T.IsLeaf p)
    (e : TableauEntry PropA PropK NomA NomK) :
    e ∈ (Branch.finite p hLeaf).entries ↔
      ∃ hist past, pathState root T.ruleAt p = some (hist, past) ∧ e ∈ hist := by rfl

@[simp] theorem Branch.mem_entries_infinite {T : Tableau root} (β : ℕ → Bool)
    (hInf : ∀ n, (pathState root T.ruleAt (revPrefix β n)).isSome)
    (e : TableauEntry PropA PropK NomA NomK) :
    e ∈ (Branch.infinite β hInf).entries ↔
      ∃ n hist past,
        pathState root T.ruleAt (revPrefix β n) = some (hist, past) ∧ e ∈ hist := by rfl

/-- The set of all prefixed formulas occurring on a branch `Θ` ($\varphi \in \Theta$). -/
def Branch.formulas {T : Tableau root} (Θ : Branch T) :
    Set (PrefixedFormula PropA PropK NomA NomK) :=
  {pf | ∃ e ∈ Θ.entries, e.formula = pf}

@[simp] theorem Branch.mem_formulas_iff {T : Tableau root} (Θ : Branch T)
    (pf : PrefixedFormula PropA PropK NomA NomK) :
    pf ∈ Θ.formulas ↔ ∃ e ∈ Θ.entries, e.formula = pf := by rfl

/-- The set of all rule applications executed along a branch `Θ`. -/
def Branch.steps {T : Tableau root} : Branch T → Set (RuleKind PropA PropK NomA NomK)
  | .finite p _ =>
      {r | ∃ hist past, pathState root T.ruleAt p = some (hist, past) ∧ r ∈ past}
  | .infinite β _ =>
      {r | ∃ n hist past, pathState root T.ruleAt (revPrefix β n) = some (hist, past) ∧ r ∈ past}

@[simp] theorem Branch.mem_steps_finite {T : Tableau root} (p : List Bool) (hLeaf : T.IsLeaf p)
    (r : RuleKind PropA PropK NomA NomK) :
    r ∈ (Branch.finite p hLeaf).steps ↔
      ∃ hist past, pathState root T.ruleAt p = some (hist, past) ∧ r ∈ past := by rfl

@[simp] theorem Branch.mem_steps_infinite {T : Tableau root} (β : ℕ → Bool)
    (hInf : ∀ n, (pathState root T.ruleAt (revPrefix β n)).isSome)
    (r : RuleKind PropA PropK NomA NomK) :
    r ∈ (Branch.infinite β hInf).steps ↔
      ∃ n hist past, pathState root T.ruleAt (revPrefix β n) = some (hist, past) ∧ r ∈ past := by
  rfl

/-- A branch is closed iff its formula set satisfies Definition 5.2. -/
def Branch.IsClosed {T : Tableau root} (Θ : Branch T) : Prop :=
  SetClosed Θ.formulas

@[simp] theorem Branch.isClosed_iff {T : Tableau root} (Θ : Branch T) :
    Θ.IsClosed ↔ SetClosed Θ.formulas := by rfl

/-- A branch is open iff it is not closed (Definition 5.2, `main.tex:542`). -/
def Branch.IsOpen {T : Tableau root} (Θ : Branch T) : Prop :=
  ¬ Θ.IsClosed

@[simp] theorem Branch.isOpen_iff {T : Tableau root} (Θ : Branch T) :
    Θ.IsOpen ↔ ¬ Θ.IsClosed := by rfl

/-- Saturation of a branch (`main.tex:676`): for finite branches, no rule is applicable at the leaf
(all generated formulas already exist); for infinite branches, every rule whose premises occur at
some finite stage already has its conclusion formulas on the branch. -/
def Branch.IsSaturated {T : Tableau root} : Branch T → Prop
  | .finite p _ =>
      ∀ hist past, pathState root T.ruleAt p = some (hist, past) →
        ∀ r : RuleKind PropA PropK NomA NomK, r.PremisesValid hist past → ¬ r.AddsNew hist
  | .infinite β hInf =>
      ∀ n hist past, pathState root T.ruleAt (revPrefix β n) = some (hist, past) →
        ∀ r : RuleKind PropA PropK NomA NomK, r.PremisesValid hist past →
          match r with
          | .diaA a k φ _ =>
              ∃ b' c, RuleKind.diaA a k φ b' ∈ (Branch.infinite β hInf).steps ∧
                (RuleKind.diaA a k φ b').childEntries false = some c ∧
                ∀ e ∈ c, e.formula ∈ (Branch.infinite β hInf).formulas
          | .diaK a k φ _ =>
              ∃ l' c, RuleKind.diaK a k φ l' ∈ (Branch.infinite β hInf).steps ∧
                (RuleKind.diaK a k φ l').childEntries false = some c ∧
                ∀ e ∈ c, e.formula ∈ (Branch.infinite β hInf).formulas
          | _ =>
              ∃ b c, r.childEntries b = some c ∧
                ∀ e ∈ c, e.formula ∈ (Branch.infinite β hInf).formulas

/-- Every finite open branch of a valid tableau is saturated (by `leaf_stopped`). -/
theorem Branch.isSaturated_of_finite_open {T : Tableau root} (p : List Bool) (hLeaf : T.IsLeaf p)
    (hOpen : (Branch.finite p hLeaf).IsOpen) :
    (Branch.finite p hLeaf).IsSaturated := by
  intro hist past hst r hprem hnew
  have hsub : entriesFormulaSet hist ⊆ (Branch.finite p hLeaf).formulas := by
    rintro pf ⟨e, he, rfl⟩
    exact ⟨e, ⟨hist, past, hst, he⟩, rfl⟩
  rcases T.leaf_stopped p hist past hst hLeaf.2 with hcl | hno
  · exact hOpen (setClosed_mono hsub hcl)
  · exact hno r ⟨fun hcl => hOpen (setClosed_mono hsub hcl), hprem, hnew⟩

/-- A tableau is closed iff all of its branches are closed (Definition 5.2, `main.tex:542`). -/
def IsClosed (T : Tableau root) : Prop :=
  ∀ Θ : Branch T, Θ.IsClosed

@[simp] theorem isClosed_iff (T : Tableau root) :
    T.IsClosed ↔ ∀ Θ : Branch T, Θ.IsClosed := by rfl

end Tableau

/-- **Definition 5.4** (`main.tex:623-625`): $\varphi \in \mathcal{L}_{\mathrm{AK}}$ is
*provable* in $\mathbf{T}_{\mathrm{AK}}$ iff there exist fresh $a \in \mathbf{Nom}_A$ and
$k \in \mathbf{Nom}_K$ not occurring in $\varphi$ and a closed tableau with root
$@_a @_k \varphi'$, where $\varphi'$ is the NNF of $\neg \varphi$. -/
def Provable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : Prop :=
  ∃ (a : NomA) (k : NomK),
    ¬ φ.nomAOccurs a ∧ ¬ φ.nomKOccurs k ∧
    ∃ T : Tableau (⟨a, k, toNNFNeg φ⟩ : PrefixedFormula PropA PropK NomA NomK), T.IsClosed

/-- Unfolding lemma for `Provable`. -/
lemma provable_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) :
    Provable φ ↔
      ∃ (a : NomA) (k : NomK),
        ¬ φ.nomAOccurs a ∧ ¬ φ.nomKOccurs k ∧
        ∃ T : Tableau (⟨a, k, toNNFNeg φ⟩ : PrefixedFormula PropA PropK NomA NomK),
          T.IsClosed := by
  rfl

/-- The termination property for $\mathbf{T}_{\mathrm{AK}}$ (`main.tex:629`): every branch of
every tableau has finite length. -/
def HasTerminationProperty (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) :
    Prop :=
  ∀ (root : PrefixedFormula PropA PropK NomA NomK) (T : Tableau root) (Θ : T.Branch),
    Θ.IsFinite

/-- Unfolding lemma for `HasTerminationProperty`. -/
lemma hasTerminationProperty_iff (PropA : Type u) (PropK : Type v) (NomA : Type uA)
    (NomK : Type uK) :
    HasTerminationProperty PropA PropK NomA NomK ↔
      ∀ (root : PrefixedFormula PropA PropK NomA NomK) (T : Tableau root) (Θ : T.Branch),
        Θ.IsFinite := by rfl

/-! ### Section 5.2 Definitions (Definitions 5.5, 5.7, 5.10, 5.11, 5.12) -/

/-- **Definition 5.5** (`main.tex:631-637`): generation relation $(a, k) \prec_\Theta (b, l)$ on
nominal pairs in a branch $\Theta$. -/
def GeneratedBy {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p₁ p₂ : NomA × NomK) : Prop :=
  (p₁.2 = p₂.2 ∧ ∃ φ, RuleKind.diaA p₁.1 p₁.2 φ p₂.1 ∈ Θ.steps) ∨
  (p₁.1 = p₂.1 ∧ ∃ φ, RuleKind.diaK p₁.1 p₁.2 φ p₂.2 ∈ Θ.steps)

@[simp] theorem generatedBy_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p₁ p₂ : NomA × NomK) :
    GeneratedBy Θ p₁ p₂ ↔
      (p₁.2 = p₂.2 ∧ ∃ φ, RuleKind.diaA p₁.1 p₁.2 φ p₂.1 ∈ Θ.steps) ∨
      (p₁.1 = p₂.1 ∧ ∃ φ, RuleKind.diaK p₁.1 p₁.2 φ p₂.2 ∈ Θ.steps) := by rfl

/-- **Definition 5.7** (`main.tex:647-652`): $m_\Theta((a, k)) = \max\{|\varphi| \mid
@_a @_k \varphi \in \Theta\}$ (via `sSup` on `ℕ`). -/
noncomputable def maxSizeAt {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p : NomA × NomK) : ℕ :=
  sSup {n : ℕ | ∃ φ, (⟨p.1, p.2, φ⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
    φ.size = n}

/-- Unfolding lemma for `maxSizeAt`. -/
lemma maxSizeAt_def {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p : NomA × NomK) :
    maxSizeAt Θ p =
      sSup {n : ℕ | ∃ φ, (⟨p.1, p.2, φ⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
        φ.size = n} := by rfl

/-- Modal-depth counterpart of $m_\Theta$. -/
noncomputable def maxModalDepthAt {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root}
    (Θ : T.Branch) (p : NomA × NomK) : ℕ :=
  sSup {n : ℕ | ∃ φ, (⟨p.1, p.2, φ⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
    φ.modalDepth = n}

/-- Unfolding lemma for `maxModalDepthAt`. -/
lemma maxModalDepthAt_def {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p : NomA × NomK) :
    maxModalDepthAt Θ p =
      sSup {n : ℕ | ∃ φ, (⟨p.1, p.2, φ⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
        φ.modalDepth = n} := by rfl

/-- **Definition 5.10** (`main.tex:678-684`): relation $a \sim^A_\Theta b$ iff there exists
$k \in \mathbf{Nom}_K$ with $@_a @_k b \in \Theta$. -/
def NomAEquiv {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (a b : NomA) : Prop :=
  ∃ k : NomK, (⟨a, k, .nomA b⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas

@[simp] theorem nomAEquiv_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (a b : NomA) :
    NomAEquiv Θ a b ↔
      ∃ k : NomK, (⟨a, k, .nomA b⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas := by rfl

/-- **Definition 5.10** (`main.tex:678-684`): relation $k \sim^K_\Theta l$ iff there exists
$a \in \mathbf{Nom}_A$ with $@_a @_k l \in \Theta$. -/
def NomKEquiv {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (k l : NomK) : Prop :=
  ∃ a : NomA, (⟨a, k, .nomK l⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas

@[simp] theorem nomKEquiv_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (k l : NomK) :
    NomKEquiv Θ k l ↔
      ∃ a : NomA, (⟨a, k, .nomK l⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas := by rfl

/-- Agent nominal occurs on branch `Θ`. -/
def NomAOccursOn {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (a : NomA) : Prop :=
  ∃ pf ∈ Θ.formulas, pf.nomAOccurs a

@[simp] theorem nomAOccursOn_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root}
    (Θ : T.Branch) (a : NomA) :
    NomAOccursOn Θ a ↔ ∃ pf ∈ Θ.formulas, pf.nomAOccurs a := by rfl

/-- Epistemic nominal occurs on branch `Θ`. -/
def NomKOccursOn {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (k : NomK) : Prop :=
  ∃ pf ∈ Θ.formulas, pf.nomKOccurs k

@[simp] theorem nomKOccursOn_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA}
    {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root}
    (Θ : T.Branch) (k : NomK) :
    NomKOccursOn Θ k ↔ ∃ pf ∈ Θ.formulas, pf.nomKOccurs k := by rfl

/-- Entries present along branch `Θ` at stage `n` of its construction. -/
def Tableau.Branch.stageEntries {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} :
    T.Branch → ℕ → List (TableauEntry PropA PropK NomA NomK)
  | .finite p _, n =>
      match pathState root T.ruleAt (p.drop (p.length - n)) with
      | some (hist, _) => hist
      | none => []
  | .infinite β _, n =>
      match pathState root T.ruleAt (Tableau.revPrefix β n) with
      | some (hist, _) => hist
      | none => []

/-- Every entry on branch `Θ` appears at some finite construction stage. -/
theorem Tableau.Branch.exists_stageEntries_of_mem_entries {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) {e : TableauEntry PropA PropK NomA NomK}
    (he : e ∈ Θ.entries) : ∃ n : ℕ, e ∈ Θ.stageEntries n := by
  cases Θ with
  | finite p _ =>
    rcases he with ⟨hist, past, hst, hin⟩
    refine ⟨p.length, ?_⟩
    simp [Tableau.Branch.stageEntries, hst, hin]
  | infinite β _ =>
    rcases he with ⟨n, hist, past, hst, hin⟩
    refine ⟨n, ?_⟩
    simp [Tableau.Branch.stageEntries, hst, hin]

/-- Earliest stage along branch `Θ` at which agent nominal `b` occurs. -/
noncomputable def Tableau.Branch.introStageA {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (b : NomA) : ℕ :=
  sInf {n : ℕ | nomAOccursInEntries b (Θ.stageEntries n)}

/-- Earliest stage along branch `Θ` at which epistemic nominal `l` occurs. -/
noncomputable def Tableau.Branch.introStageK {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (l : NomK) : ℕ :=
  sInf {n : ℕ | nomKOccursInEntries l (Θ.stageEntries n)}

/-- When `b` occurs on `Θ`, `Θ.introStageA b` is the minimum stage at which `b` occurs. -/
theorem Tableau.Branch.introStageA_spec {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) {b : NomA} (hb : NomAOccursOn Θ b) :
    nomAOccursInEntries b (Θ.stageEntries (Θ.introStageA b)) ∧
      ∀ m < Θ.introStageA b, ¬ nomAOccursInEntries b (Θ.stageEntries m) := by
  rcases hb with ⟨pf, ⟨e, he, rfl⟩, hOcc⟩
  rcases Θ.exists_stageEntries_of_mem_entries he with ⟨n₀, hn₀⟩
  have hne : {n : ℕ | nomAOccursInEntries b (Θ.stageEntries n)}.Nonempty :=
    ⟨n₀, e, hn₀, hOcc⟩
  refine ⟨Nat.sInf_mem hne, fun m hm => ?_⟩
  exact Nat.notMem_of_lt_sInf hm

/-- When `l` occurs on `Θ`, `Θ.introStageK l` is the minimum stage at which `l` occurs. -/
theorem Tableau.Branch.introStageK_spec {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) {l : NomK} (hl : NomKOccursOn Θ l) :
    nomKOccursInEntries l (Θ.stageEntries (Θ.introStageK l)) ∧
      ∀ m < Θ.introStageK l, ¬ nomKOccursInEntries l (Θ.stageEntries m) := by
  rcases hl with ⟨pf, ⟨e, he, rfl⟩, hOcc⟩
  rcases Θ.exists_stageEntries_of_mem_entries he with ⟨n₀, hn₀⟩
  have hne : {n : ℕ | nomKOccursInEntries l (Θ.stageEntries n)}.Nonempty :=
    ⟨n₀, e, hn₀, hOcc⟩
  refine ⟨Nat.sInf_mem hne, fun m hm => ?_⟩
  exact Nat.notMem_of_lt_sInf hm

private noncomputable def chooseEarliestNomA {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (S : NomA → Prop) (h : ∃ b : NomA, S b) : NomA :=
  let stages : Set ℕ := {n : ℕ | ∃ b : NomA, S b ∧ Θ.introStageA b = n}
  have hne : stages.Nonempty := let ⟨b, hb⟩ := h; ⟨Θ.introStageA b, b, hb, rfl⟩
  have hmin : ∃ b : NomA, S b ∧ Θ.introStageA b = sInf stages := Nat.sInf_mem hne
  Classical.choose hmin

private lemma chooseEarliestNomA_spec {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (S : NomA → Prop) (h : ∃ b : NomA, S b) :
    S (chooseEarliestNomA Θ S h) ∧
      Θ.introStageA (chooseEarliestNomA Θ S h) =
        sInf ({n : ℕ | ∃ b : NomA, S b ∧ Θ.introStageA b = n} : Set ℕ) := by
  let stages : Set ℕ := {n : ℕ | ∃ b : NomA, S b ∧ Θ.introStageA b = n}
  have hne : stages.Nonempty := let ⟨b, hb⟩ := h; ⟨Θ.introStageA b, b, hb, rfl⟩
  exact Classical.choose_spec (Nat.sInf_mem hne)

private noncomputable def chooseEarliestNomK {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (S : NomK → Prop) (h : ∃ l : NomK, S l) : NomK :=
  let stages : Set ℕ := {n : ℕ | ∃ l : NomK, S l ∧ Θ.introStageK l = n}
  have hne : stages.Nonempty := let ⟨l, hl⟩ := h; ⟨Θ.introStageK l, l, hl, rfl⟩
  have hmin : ∃ l : NomK, S l ∧ Θ.introStageK l = sInf stages := Nat.sInf_mem hne
  Classical.choose hmin

private lemma chooseEarliestNomK_spec {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK} {root : PrefixedFormula PropA PropK NomA NomK}
    {T : Tableau root} (Θ : T.Branch) (S : NomK → Prop) (h : ∃ l : NomK, S l) :
    S (chooseEarliestNomK Θ S h) ∧
      Θ.introStageK (chooseEarliestNomK Θ S h) =
        sInf ({n : ℕ | ∃ l : NomK, S l ∧ Θ.introStageK l = n} : Set ℕ) := by
  let stages : Set ℕ := {n : ℕ | ∃ l : NomK, S l ∧ Θ.introStageK l = n}
  have hne : stages.Nonempty := let ⟨l, hl⟩ := h; ⟨Θ.introStageK l, l, hl, rfl⟩
  exact Classical.choose_spec (Nat.sInf_mem hne)

/-- **Definition 5.11** (`main.tex:688-690`): urfather $u_\Theta(a)$, selecting an
earliest-introduced nominal $b$ (minimizing `Θ.introStageA b`) satisfying $a \sim^A_\Theta b$. -/
noncomputable def urfatherA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (a : NomA) : NomA := by
  classical
  exact if h : ∃ b : NomA, NomAEquiv Θ a b then
    chooseEarliestNomA Θ (NomAEquiv Θ a) h
  else a

/-- Every agent urfather belongs to the $\sim^A_\Theta$-class when that class is nonempty. -/
theorem urfatherA_equiv {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {a : NomA} (h : ∃ b : NomA, NomAEquiv Θ a b) :
    NomAEquiv Θ a (urfatherA Θ a) := by
  classical
  simp only [urfatherA, h, ↓reduceDIte]
  exact (chooseEarliestNomA_spec Θ (NomAEquiv Θ a) h).1

/-- `urfatherA Θ a` has minimal introduction stage among all nominals `b` with `NomAEquiv Θ a b`. -/
theorem urfatherA_earliest {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {a b : NomA} (hb : NomAEquiv Θ a b) :
    Θ.introStageA (urfatherA Θ a) ≤ Θ.introStageA b := by
  classical
  have h : ∃ c : NomA, NomAEquiv Θ a c := ⟨b, hb⟩
  simp only [urfatherA, h, ↓reduceDIte]
  rw [(chooseEarliestNomA_spec Θ (NomAEquiv Θ a) h).2]
  exact Nat.sInf_le ⟨b, hb, rfl⟩

/-- Two agent nominals with identical $\sim^A_\Theta$-classes (and nonempty class) share the same
urfather. -/
theorem urfatherA_congr {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {a₁ a₂ : NomA} (hne : ∃ b : NomA, NomAEquiv Θ a₁ b)
    (h : ∀ b : NomA, NomAEquiv Θ a₁ b ↔ NomAEquiv Θ a₂ b) :
    urfatherA Θ a₁ = urfatherA Θ a₂ := by
  classical
  have hEq : NomAEquiv Θ a₁ = NomAEquiv Θ a₂ := funext fun b => propext (h b)
  have hne₂ : ∃ b : NomA, NomAEquiv Θ a₂ b := let ⟨b, hb⟩ := hne; ⟨b, (h b).1 hb⟩
  simp only [urfatherA, hne₂, ↓reduceDIte, hEq]

/-- **Definition 5.11** (`main.tex:688-690`): urfather $u_\Theta(k)$, selecting an
earliest-introduced nominal $l$ (minimizing `Θ.introStageK l`) satisfying $k \sim^K_\Theta l$. -/
noncomputable def urfatherK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (k : NomK) : NomK := by
  classical
  exact if h : ∃ l : NomK, NomKEquiv Θ k l then
    chooseEarliestNomK Θ (NomKEquiv Θ k) h
  else k

/-- Every epistemic urfather belongs to the $\sim^K_\Theta$-class when that class is nonempty. -/
theorem urfatherK_equiv {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {k : NomK} (h : ∃ l : NomK, NomKEquiv Θ k l) :
    NomKEquiv Θ k (urfatherK Θ k) := by
  classical
  simp only [urfatherK, h, ↓reduceDIte]
  exact (chooseEarliestNomK_spec Θ (NomKEquiv Θ k) h).1

/-- `urfatherK Θ k` has minimal introduction stage among all nominals `l` with `NomKEquiv Θ k l`. -/
theorem urfatherK_earliest {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {k l : NomK} (hl : NomKEquiv Θ k l) :
    Θ.introStageK (urfatherK Θ k) ≤ Θ.introStageK l := by
  classical
  have h : ∃ m : NomK, NomKEquiv Θ k m := ⟨l, hl⟩
  simp only [urfatherK, h, ↓reduceDIte]
  rw [(chooseEarliestNomK_spec Θ (NomKEquiv Θ k) h).2]
  exact Nat.sInf_le ⟨l, hl, rfl⟩

/-- Two epistemic nominals with identical $\sim^K_\Theta$-classes (and nonempty class) share the
same urfather. -/
theorem urfatherK_congr {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {k₁ k₂ : NomK} (hne : ∃ l : NomK, NomKEquiv Θ k₁ l)
    (h : ∀ l : NomK, NomKEquiv Θ k₁ l ↔ NomKEquiv Θ k₂ l) :
    urfatherK Θ k₁ = urfatherK Θ k₂ := by
  classical
  have hEq : NomKEquiv Θ k₁ = NomKEquiv Θ k₂ := funext fun l => propext (h l)
  have hne₂ : ∃ l : NomK, NomKEquiv Θ k₂ l := let ⟨l, hl⟩ := hne; ⟨l, (h l).1 hl⟩
  simp only [urfatherK, hne₂, ↓reduceDIte, hEq]

/-- Root formula always occurs on every branch of a tableau. -/
theorem root_mem_branch {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch) :
    root ∈ Θ.formulas := by
  cases Θ with
  | finite p hLeaf =>
    rcases Option.isSome_iff_exists.1 hLeaf.1 with ⟨⟨hist, past⟩, hst⟩
    have h0 : ∀ q h pst, pathState root T.ruleAt q = some (h, pst) → ⟨root, false⟩ ∈ h := by
      intro q
      induction q with
      | nil =>
        intro h pst hq
        rcases Option.some.inj hq with ⟨rfl, _⟩
        simp
      | cons b rest ih =>
        intro h pst hq
        simp only [pathState] at hq
        split at hq
        · cases hq
        · rename_i h' pst' hr
          split at hq
          · cases hq
          · rename_i r hru
            split at hq
            · cases hq
            · rename_i added hc
              rcases Option.some.inj hq with ⟨rfl, _⟩
              exact List.mem_append_left added (ih h' pst' hr)
    exact ⟨⟨root, false⟩, ⟨hist, past, hst, h0 p hist past hst⟩, rfl⟩
  | infinite β _ =>
    exact ⟨⟨root, false⟩, ⟨0, [⟨root, false⟩], [], rfl, by simp⟩, rfl⟩

/-- The root agent nominal occurs on every branch of a tableau. -/
theorem root_nomA_occursOn {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch) :
    NomAOccursOn Θ root.nomA :=
  ⟨root, root_mem_branch Θ, Or.inl rfl⟩

/-- The root epistemic nominal occurs on every branch of a tableau. -/
theorem root_nomK_occursOn {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch) :
    NomKOccursOn Θ root.nomK :=
  ⟨root, root_mem_branch Θ, Or.inl rfl⟩

/-- **Definition 5.12** (`main.tex:692-704`): the AK model $\mathcal{M}_{\mathrm{AK}}^\Theta$
generated from a branch $\Theta$. -/
@[expose] noncomputable def branchModel {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch) :
    AKModel.{u, v, uA, uK, uA, uK} PropA PropK NomA NomK := by
  classical
  exact
    { WorldA := {x : NomA // ∃ a, NomAOccursOn Θ a ∧ x = urfatherA Θ a}
      WorldK := {y : NomK // ∃ k, NomKOccursOn Θ k ∧ y = urfatherK Θ k}
      nonemptyA := ⟨⟨urfatherA Θ root.nomA, root.nomA, root_nomA_occursOn Θ, rfl⟩⟩
      nonemptyK := ⟨⟨urfatherK Θ root.nomK, root.nomK, root_nomK_occursOn Θ, rfl⟩⟩
      relA := fun y =>
        {(x₁, x₂) | ∃ a b k,
          ⟨⟨a, k, .diaA (.nomA b)⟩, true⟩ ∈ Θ.entries ∧
          y.1 = urfatherK Θ k ∧ x₁.1 = urfatherA Θ a ∧ x₂.1 = urfatherA Θ b}
      relK := fun x =>
        {(y₁, y₂) | ∃ a k l,
          ⟨⟨a, k, .diaK (.nomK l)⟩, true⟩ ∈ Θ.entries ∧
          x.1 = urfatherA Θ a ∧ y₁.1 = urfatherK Θ k ∧ y₂.1 = urfatherK Θ l}
      valA := fun p =>
        {x | ∃ a k, (⟨a, k, .varA p⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
          x.1 = urfatherA Θ a}
      valK := fun p =>
        {y | ∃ a k, (⟨a, k, .varK p⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
          y.1 = urfatherK Θ k}
      nomValA := fun a =>
        if h : NomAOccursOn Θ a then ⟨urfatherA Θ a, a, h, rfl⟩
        else ⟨urfatherA Θ root.nomA, root.nomA, root_nomA_occursOn Θ, rfl⟩
      nomValK := fun k =>
        if h : NomKOccursOn Θ k then ⟨urfatherK Θ k, k, h, rfl⟩
        else ⟨urfatherK Θ root.nomK, root.nomK, root_nomK_occursOn Θ, rfl⟩ }

/-- Valuation membership for agent propositions in `branchModel Θ`. -/
theorem branchModel_mem_valA_iff {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    (p : PropA) (x : (branchModel Θ).WorldA) :
    x ∈ (branchModel Θ).valA p ↔
      ∃ a k, (⟨a, k, .varA p⟩ : PrefixedFormula PropA PropK NomA NomK) ∈ Θ.formulas ∧
        x.1 = urfatherA Θ a := by rfl

/-- Underlying urfather coordinate of `(branchModel Θ).nomValA a` when `a` occurs on `Θ`. -/
theorem branchModel_nomValA_val_of_occurs {PropA : Type u} {PropK : Type v}
    {NomA : Type uA} {NomK : Type uK}
    {root : PrefixedFormula PropA PropK NomA NomK} {T : Tableau root} (Θ : T.Branch)
    {a : NomA} (h : NomAOccursOn Θ a) :
    ((branchModel Θ).nomValA a).1 = urfatherA Θ a := by
  simp only [branchModel, h, ↓reduceDIte]

end

end Papers.arxiv_2405_13398
