module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Kozhemiachenko and Liubov
   Vashentseva, "Non-contingecy in a paraconsistent setting", arXiv:2402.11249 (v1),
   https://arxiv.org/abs/2402.11249 (DOI: https://doi.org/10.1093/jigpal/jzac081). Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Order.Lattice.BelnapBilattice

/-!
# Foundations for Paraconsistent Non-Contingency Logic $\mathbf{K}^\blacktriangle_\mathbf{FDE}$

Foundational definitions and `@[simp]`/`_def`/`_iff` APIs for formalizing the paraconsistent
non-contingency logic $\mathbf{K}^\blacktriangle_\mathbf{FDE}$, its Belnapian semantics, dual
valuations, analytic cut proof system $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$,
comparison language $\mathcal{L}_\Box$ ($\mathbf{K}_\mathbf{FDE}$), and frame definability classes.

## Main declarations

- `SetRel.IsPartialFunctional`, `SetRel.IsCoreflexive`, `SetRel.isEquiv_iff_isRefl_isEuclidean`:
  relational frame conditions and the reflexive-Euclidean equivalence characterization.
- `ParaconsistentModal.TriFormula`, `ParaconsistentModal.TriFormula.nabla`,
  `ParaconsistentModal.TriFormula.vars`, `ParaconsistentModal.TriFormula.modalDepth`,
  `ParaconsistentModal.TriFormula.size`, `ParaconsistentModal.TriFormula.Subformula`,
  `ParaconsistentModal.TriFormula.subformulaList`: syntax and structural API of
  $\mathcal{L}_\blacktriangle$.
- `ParaconsistentModal.t1`, `ParaconsistentModal.t2`, `ParaconsistentModal.f1`,
  `ParaconsistentModal.f2`, `ParaconsistentModal.f3`,
  `ParaconsistentModal.TriFormula.evalTruthFals`, `ParaconsistentModal.TriFormula.Sat`,
  `ParaconsistentModal.TriFormula.Fals`, `ParaconsistentModal.TriFormula.evalBelnap`,
  `ParaconsistentModal.TriFormula.dualPlus`, `ParaconsistentModal.TriFormula.dualMinus`,
  `ParaconsistentModal.TriFormula.ValidSequentOnFrame`,
  `ParaconsistentModal.TriFormula.ValidFormulaOnFrame`,
  `ParaconsistentModal.TriFormula.ValidSequent`: semantics, Belnapian evaluation, dual
  valuations, and frame/general validity.
- `ParaconsistentModal.BoxFormula`, `ParaconsistentModal.BoxFormula.dia`,
  `ParaconsistentModal.BoxFormula.evalTruthFals`, `ParaconsistentModal.BoxFormula.Sat`,
  `ParaconsistentModal.BoxFormula.Fals`, `ParaconsistentModal.BoxDefinesTri`,
  `ParaconsistentModal.TriDefinesBox`, `ParaconsistentModal.DefinesFrameClass`: comparison
  language $\mathcal{L}_\Box$ and formula/frame definability.
- `ParaconsistentModal.ValLabel`, `ParaconsistentModal.BranchEntry`,
  `ParaconsistentModal.LinearRule`, `ParaconsistentModal.BranchRule`,
  `ParaconsistentModal.CutTree`, `ParaconsistentModal.Provable`,
  `ParaconsistentModal.ProvableSequent`, `ParaconsistentModal.CompleteOpenBranch`,
  `ParaconsistentModal.branchWorlds`, `ParaconsistentModal.branchRel`,
  `ParaconsistentModal.branchValPlus`, `ParaconsistentModal.branchValMinus`: the analytic cut
  calculus $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ and canonical branch model.

## Source correspondence

- `main.tex` (`\label{sec:languageandsemantics}`,
  `\label{def:AFDEsemantics}`, `\label{t1conditionI}`, `\label{t2conditionI}`,
  `\label{f1conditionI}`, `\label{f2conditionI}`, `\label{fconditionS}`, `\label{def:validity}`,
  `\label{dualvaluationsdefinition}`): `TriFormula`, `t1`, `t2`, `f1`, `f2`, `f3`,
  `TriFormula.evalTruthFals`, `TriFormula.Sat`, `TriFormula.Fals`, `TriFormula.evalBelnap`,
  `TriFormula.dualPlus`, `TriFormula.dualMinus`, `TriFormula.ValidSequentOnFrame`,
  `TriFormula.ValidFormulaOnFrame`, `TriFormula.ValidSequent`.
- `main.tex` (`\label{def:labelledformulas}`,
  `\label{conv:conjugatesandinverses}`, `\label{def:AFDErules}`, `\label{branchrealisation}`):
  `ValLabel`, `BranchEntry`, `OccursIn`, `FreshIn`, `BranchClosed`, `BranchEntry.SatOn`,
  `Realises`, `RealisesSet`, `LinearRule`, `BranchRule`, `CutTree`, `Provable`,
  `ProvableSequent`, `CompleteOpenBranch`, `branchWorlds`, `branchRel`, `branchValPlus`,
  `branchValMinus`.
- `main.tex` (`\label{tconditionBox}`, `\label{fconditionBox}`,
  `\label{def:formuladefinability}`, `\label{sec:framedefinability}`,
  `\label{conv:classesofframes}`): `BoxFormula`, `BoxFormula.dia`, `BoxFormula.evalTruthFals`,
  `BoxFormula.Sat`, `BoxFormula.Fals`, `BoxDefinesTri`, `TriDefinesBox`, `DefinesFrameClass`,
  `SetRel.IsPartialFunctional`, `SetRel.IsCoreflexive`, `SetRel.isEquiv_iff_isRefl_isEuclidean`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

section SetRelAdditions
universe w
variable {W : Type w}

/-- A homogeneous relation `R : SetRel W W` is *partial-functional* if every world has at most
one $R$-successor. -/
def IsPartialFunctional (R : SetRel W W) : Prop :=
  ∀ ⦃x y z : W⦄, (x, y) ∈ R → (x, z) ∈ R → y = z

lemma isPartialFunctional_def (R : SetRel W W) :
    IsPartialFunctional R = ∀ ⦃x y z : W⦄, (x, y) ∈ R → (x, z) ∈ R → y = z := rfl

@[simp, grind =] theorem isPartialFunctional_iff {R : SetRel W W} :
    IsPartialFunctional R ↔ ∀ ⦃x y z : W⦄, (x, y) ∈ R → (x, z) ∈ R → y = z := Iff.rfl

/-- A homogeneous relation `R : SetRel W W` is *coreflexive* if $(x, y) \in R$ implies $x = y$. -/
def IsCoreflexive (R : SetRel W W) : Prop :=
  ∀ ⦃x y : W⦄, (x, y) ∈ R → x = y

lemma isCoreflexive_def (R : SetRel W W) :
    IsCoreflexive R = ∀ ⦃x y : W⦄, (x, y) ∈ R → x = y := rfl

@[simp, grind =] theorem isCoreflexive_iff {R : SetRel W W} :
    IsCoreflexive R ↔ ∀ ⦃x y : W⦄, (x, y) ∈ R → x = y := Iff.rfl

/-- A relation is an equivalence (reflexive, symmetric, and transitive) iff it is reflexive and
Euclidean. -/
theorem isEquiv_iff_isRefl_isEuclidean (R : SetRel W W) :
    (R.IsRefl ∧ R.IsSymm ∧ R.IsTrans) ↔ (R.IsRefl ∧ R.IsEuclidean) := by
  refine ⟨fun ⟨hr, hsym, htrans⟩ ↦
      ⟨hr, fun _ _ _ hxy hxz ↦ htrans.trans _ _ _ (hsym.symm _ _ hxy) hxz⟩,
    fun ⟨hr, heuc⟩ ↦ ?_⟩
  have hsym : R.IsSymm := ⟨fun x _ hxy ↦ heuc hxy (hr.refl x)⟩
  exact ⟨hr, hsym, ⟨fun _ _ _ hxy hyz ↦ heuc (hsym.symm _ _ hxy) hyz⟩⟩

end SetRelAdditions

namespace ParaconsistentModal

section TriFormulaSyntax
universe u

/-- Formulas of the paraconsistent non-contingency language $\mathcal{L}_\blacktriangle$ over
propositional variables `α`. -/
inductive TriFormula (α : Type u) : Type u
  | var (a : α) : TriFormula α
  | neg (φ : TriFormula α) : TriFormula α
  | and (φ ψ : TriFormula α) : TriFormula α
  | or (φ ψ : TriFormula α) : TriFormula α
  | tri (φ : TriFormula α) : TriFormula α
  deriving DecidableEq

namespace TriFormula
variable {α : Type u}

/-- Contingency modality $\blacktriangledown \varphi := \neg \blacktriangle \varphi$. -/
def nabla (φ : TriFormula α) : TriFormula α := .neg (.tri φ)

lemma nabla_def (φ : TriFormula α) : φ.nabla = .neg (.tri φ) := rfl

/-- Set $\mathsf{Var}(\varphi)$ of propositional variables occurring in `φ`. -/
def vars : TriFormula α → Set α
  | .var a => {a}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .tri φ => φ.vars

lemma vars_def (φ : TriFormula α) : φ.vars = match φ with
    | .var a => {a} | .neg ψ => ψ.vars | .and ψ χ => ψ.vars ∪ χ.vars
    | .or ψ χ => ψ.vars ∪ χ.vars | .tri ψ => ψ.vars := by cases φ <;> rfl

@[simp, grind =] theorem vars_var (a : α) : (var a).vars = {a} := rfl
@[simp, grind =] theorem vars_neg (φ : TriFormula α) : φ.neg.vars = φ.vars := rfl
@[simp, grind =] theorem vars_and (φ ψ : TriFormula α) : (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] theorem vars_or (φ ψ : TriFormula α) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] theorem vars_tri (φ : TriFormula α) : φ.tri.vars = φ.vars := rfl
@[simp, grind =] theorem vars_nabla (φ : TriFormula α) : φ.nabla.vars = φ.vars := rfl

/-- Modal nesting depth of `φ : TriFormula α`. -/
def modalDepth : TriFormula α → ℕ
  | .var _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .or φ ψ => max φ.modalDepth ψ.modalDepth
  | .tri φ => φ.modalDepth + 1

lemma modalDepth_def (φ : TriFormula α) : φ.modalDepth = match φ with
    | .var _ => 0 | .neg ψ => ψ.modalDepth | .and ψ χ => max ψ.modalDepth χ.modalDepth
    | .or ψ χ => max ψ.modalDepth χ.modalDepth | .tri ψ => ψ.modalDepth + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem modalDepth_var (a : α) : (var a).modalDepth = 0 := rfl
@[simp, grind =] theorem modalDepth_neg (φ : TriFormula α) : φ.neg.modalDepth = φ.modalDepth := rfl
@[simp, grind =] theorem modalDepth_and (φ ψ : TriFormula α) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =] theorem modalDepth_or (φ ψ : TriFormula α) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =] theorem modalDepth_tri (φ : TriFormula α) :
    φ.tri.modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] theorem modalDepth_nabla (φ : TriFormula α) :
    φ.nabla.modalDepth = φ.modalDepth + 1 := rfl

/-- Positive structural size of `φ : TriFormula α`. -/
def size : TriFormula α → ℕ
  | .var _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .tri φ => φ.size + 1

lemma size_def (φ : TriFormula α) : φ.size = match φ with
    | .var _ => 1 | .neg ψ => ψ.size + 1 | .and ψ χ => ψ.size + χ.size + 1
    | .or ψ χ => ψ.size + χ.size + 1 | .tri ψ => ψ.size + 1 := by cases φ <;> rfl

@[simp] theorem size_var (a : α) : (var a).size = 1 := rfl
@[simp] theorem size_neg (φ : TriFormula α) : φ.neg.size = φ.size + 1 := rfl
@[simp] theorem size_and (φ ψ : TriFormula α) : (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_or (φ ψ : TriFormula α) : (φ.or ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_tri (φ : TriFormula α) : φ.tri.size = φ.size + 1 := rfl
@[simp] theorem size_nabla (φ : TriFormula α) : φ.nabla.size = φ.size + 2 := rfl

/-- Every formula has strictly positive structural size. -/
theorem size_pos (φ : TriFormula α) : 0 < φ.size := by cases φ <;> simp

/-- Subformula relation `ψ.Subformula φ` defined by structural recursion on `φ`. -/
def Subformula (ψ : TriFormula α) : TriFormula α → Prop
  | .var a => ψ = .var a
  | .neg φ' => ψ = .neg φ' ∨ ψ.Subformula φ'
  | .and φ₁ φ₂ => ψ = .and φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂
  | .or φ₁ φ₂ => ψ = .or φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂
  | .tri φ' => ψ = .tri φ' ∨ ψ.Subformula φ'

lemma subformula_def (ψ φ : TriFormula α) : ψ.Subformula φ = match φ with
    | .var a => ψ = .var a | .neg φ' => ψ = .neg φ' ∨ ψ.Subformula φ'
    | .and φ₁ φ₂ => ψ = .and φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂
    | .or φ₁ φ₂ => ψ = .or φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂
    | .tri φ' => ψ = .tri φ' ∨ ψ.Subformula φ' := by cases φ <;> rfl

@[simp, grind =] theorem subformula_var_iff {ψ : TriFormula α} {a : α} :
    ψ.Subformula (.var a) ↔ ψ = .var a := Iff.rfl
@[simp, grind =] theorem subformula_neg_iff {ψ φ : TriFormula α} :
    ψ.Subformula (.neg φ) ↔ ψ = .neg φ ∨ ψ.Subformula φ := Iff.rfl
@[simp, grind =] theorem subformula_and_iff {ψ φ₁ φ₂ : TriFormula α} :
    ψ.Subformula (.and φ₁ φ₂) ↔
      ψ = .and φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂ := Iff.rfl
@[simp, grind =] theorem subformula_or_iff {ψ φ₁ φ₂ : TriFormula α} :
    ψ.Subformula (.or φ₁ φ₂) ↔
      ψ = .or φ₁ φ₂ ∨ ψ.Subformula φ₁ ∨ ψ.Subformula φ₂ := Iff.rfl
@[simp, grind =] theorem subformula_tri_iff {ψ φ : TriFormula α} :
    ψ.Subformula (.tri φ) ↔ ψ = .tri φ ∨ ψ.Subformula φ := Iff.rfl

/-- Reflexivity of `TriFormula.Subformula`. -/
theorem Subformula.refl (φ : TriFormula α) : φ.Subformula φ := by cases φ <;> simp

/-- Transitivity of `TriFormula.Subformula`. -/
theorem Subformula.trans {θ ψ φ : TriFormula α} (h₁ : θ.Subformula ψ) (h₂ : ψ.Subformula φ) :
    θ.Subformula φ := by
  induction φ with
  | var _ => rwa [subformula_var_iff.mp h₂] at h₁
  | neg _ ih =>
    rcases subformula_neg_iff.mp h₂ with rfl | h'
    exacts [h₁, subformula_neg_iff.mpr (.inr (ih h'))]
  | and _ _ ih₁ ih₂ =>
    rcases subformula_and_iff.mp h₂ with rfl | h₁' | h₂'
    exacts [h₁, subformula_and_iff.mpr (.inr (.inl (ih₁ h₁'))),
      subformula_and_iff.mpr (.inr (.inr (ih₂ h₂')))]
  | or _ _ ih₁ ih₂ =>
    rcases subformula_or_iff.mp h₂ with rfl | h₁' | h₂'
    exacts [h₁, subformula_or_iff.mpr (.inr (.inl (ih₁ h₁'))),
      subformula_or_iff.mpr (.inr (.inr (ih₂ h₂')))]
  | tri _ ih =>
    rcases subformula_tri_iff.mp h₂ with rfl | h'
    exacts [h₁, subformula_tri_iff.mpr (.inr (ih h'))]

/-- Subformulas have modal depth at most that of the outer formula. -/
theorem Subformula.modalDepth_le {ψ φ : TriFormula α} (h : ψ.Subformula φ) :
    ψ.modalDepth ≤ φ.modalDepth := by
  induction φ with
  | var _ => rw [subformula_var_iff.mp h]
  | neg _ ih => rcases subformula_neg_iff.mp h with rfl | h'; exacts [le_rfl, ih h']
  | and _ _ ih₁ ih₂ =>
    rcases subformula_and_iff.mp h with rfl | h₁ | h₂
    exacts [le_rfl, le_trans (ih₁ h₁) (le_max_left _ _), le_trans (ih₂ h₂) (le_max_right _ _)]
  | or _ _ ih₁ ih₂ =>
    rcases subformula_or_iff.mp h with rfl | h₁ | h₂
    exacts [le_rfl, le_trans (ih₁ h₁) (le_max_left _ _), le_trans (ih₂ h₂) (le_max_right _ _)]
  | tri _ ih =>
    rcases subformula_tri_iff.mp h with rfl | h'
    exacts [le_rfl, Nat.le_succ_of_le (ih h')]

/-- Subformulas only use propositional variables of the outer formula. -/
theorem Subformula.vars_subset {ψ φ : TriFormula α} (h : ψ.Subformula φ) : ψ.vars ⊆ φ.vars := by
  induction φ with
  | var _ => rw [subformula_var_iff.mp h]
  | neg _ ih => rcases subformula_neg_iff.mp h with rfl | h'; exacts [Set.Subset.rfl, ih h']
  | and _ _ ih₁ ih₂ =>
    rcases subformula_and_iff.mp h with rfl | h₁ | h₂
    exacts [Set.Subset.rfl, (ih₁ h₁).trans Set.subset_union_left,
      (ih₂ h₂).trans Set.subset_union_right]
  | or _ _ ih₁ ih₂ =>
    rcases subformula_or_iff.mp h with rfl | h₁ | h₂
    exacts [Set.Subset.rfl, (ih₁ h₁).trans Set.subset_union_left,
      (ih₂ h₂).trans Set.subset_union_right]
  | tri _ ih => rcases subformula_tri_iff.mp h with rfl | h'; exacts [Set.Subset.rfl, ih h']

/-- Finite list of all subformulas of `φ : TriFormula α`. -/
def subformulaList : TriFormula α → List (TriFormula α)
  | .var a => [.var a]
  | .neg φ => .neg φ :: φ.subformulaList
  | .and φ₁ φ₂ => .and φ₁ φ₂ :: (φ₁.subformulaList ++ φ₂.subformulaList)
  | .or φ₁ φ₂ => .or φ₁ φ₂ :: (φ₁.subformulaList ++ φ₂.subformulaList)
  | .tri φ => .tri φ :: φ.subformulaList

lemma subformulaList_def (φ : TriFormula α) : φ.subformulaList = match φ with
    | .var a => [.var a] | .neg ψ => .neg ψ :: ψ.subformulaList
    | .and ψ₁ ψ₂ => .and ψ₁ ψ₂ :: (ψ₁.subformulaList ++ ψ₂.subformulaList)
    | .or ψ₁ ψ₂ => .or ψ₁ ψ₂ :: (ψ₁.subformulaList ++ ψ₂.subformulaList)
    | .tri ψ => .tri ψ :: ψ.subformulaList := by cases φ <;> rfl

@[simp, grind =] theorem subformulaList_var (a : α) : (var a).subformulaList = [.var a] := rfl
@[simp, grind =] theorem subformulaList_neg (φ : TriFormula α) :
    φ.neg.subformulaList = .neg φ :: φ.subformulaList := rfl
@[simp, grind =] theorem subformulaList_and (φ₁ φ₂ : TriFormula α) :
    (φ₁.and φ₂).subformulaList = .and φ₁ φ₂ :: (φ₁.subformulaList ++ φ₂.subformulaList) := rfl
@[simp, grind =] theorem subformulaList_or (φ₁ φ₂ : TriFormula α) :
    (φ₁.or φ₂).subformulaList = .or φ₁ φ₂ :: (φ₁.subformulaList ++ φ₂.subformulaList) := rfl
@[simp, grind =] theorem subformulaList_tri (φ : TriFormula α) :
    φ.tri.subformulaList = .tri φ :: φ.subformulaList := rfl

@[simp, grind =] theorem mem_subformulaList_iff {ψ φ : TriFormula α} :
    ψ ∈ φ.subformulaList ↔ ψ.Subformula φ := by
  induction φ with
  | var _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tri _ ih => simp [ih]

end TriFormula
end TriFormulaSyntax

section TriFormulaSemantics
universe u w w'
variable {α : Type u} {W : Type w}

/-- First positive non-contingency condition ($t_1\blacktriangle$). -/
def t1 (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) : Prop :=
  ∀ ⦃w₁ w₂ : W⦄, (w₀, w₁) ∈ R → (w₀, w₂) ∈ R → (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂)
lemma t1_def (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) : t1 R sat fals w₀ =
    ∀ ⦃w₁ w₂ : W⦄, (w₀, w₁) ∈ R → (w₀, w₂) ∈ R → (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂) := rfl
@[simp, grind =] theorem t1_iff {R : SetRel W W} {sat fals : W → Prop} {w₀ : W} :
    t1 R sat fals w₀ ↔
      ∀ ⦃w₁ w₂ : W⦄, (w₀, w₁) ∈ R → (w₀, w₂) ∈ R → (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂) :=
  Iff.rfl

/-- Second positive non-contingency condition ($t_2\blacktriangle$). -/
def t2 (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) : Prop :=
  ∀ ⦃w₁ : W⦄, (w₀, w₁) ∈ R → sat w₁ ∨ fals w₁
lemma t2_def (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) :
    t2 R sat fals w₀ = ∀ ⦃w₁ : W⦄, (w₀, w₁) ∈ R → sat w₁ ∨ fals w₁ := rfl
@[simp, grind =] theorem t2_iff {R : SetRel W W} {sat fals : W → Prop} {w₀ : W} :
    t2 R sat fals w₀ ↔ ∀ ⦃w₁ : W⦄, (w₀, w₁) ∈ R → sat w₁ ∨ fals w₁ := Iff.rfl

/-- First negative non-contingency condition ($f_1\blacktriangle$). -/
def f1 (R : SetRel W W) (sat : W → Prop) (w₀ : W) : Prop :=
  ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ ¬ sat w₂
lemma f1_def (R : SetRel W W) (sat : W → Prop) (w₀ : W) :
    f1 R sat w₀ = ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ ¬ sat w₂ := rfl
@[simp, grind =] theorem f1_iff {R : SetRel W W} {sat : W → Prop} {w₀ : W} :
    f1 R sat w₀ ↔ ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ ¬ sat w₂ := Iff.rfl

/-- Second negative non-contingency condition ($f_2\blacktriangle$). -/
def f2 (R : SetRel W W) (fals : W → Prop) (w₀ : W) : Prop :=
  ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ fals w₁ ∧ ¬ fals w₂
lemma f2_def (R : SetRel W W) (fals : W → Prop) (w₀ : W) :
    f2 R fals w₀ = ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ fals w₁ ∧ ¬ fals w₂ := rfl
@[simp, grind =] theorem f2_iff {R : SetRel W W} {fals : W → Prop} {w₀ : W} :
    f2 R fals w₀ ↔ ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ fals w₁ ∧ ¬ fals w₂ := Iff.rfl

/-- Third negative non-contingency condition ($f_3\blacktriangle$). -/
def f3 (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) : Prop :=
  ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ fals w₂
lemma f3_def (R : SetRel W W) (sat fals : W → Prop) (w₀ : W) :
    f3 R sat fals w₀ = ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ fals w₂ := rfl
@[simp, grind =] theorem f3_iff {R : SetRel W W} {sat fals : W → Prop} {w₀ : W} :
    f3 R sat fals w₀ ↔ ∃ w₁ w₂ : W, (w₀, w₁) ∈ R ∧ (w₀, w₂) ∈ R ∧ sat w₁ ∧ fals w₂ := Iff.rfl

namespace TriFormula

/-- Simultaneous truth-support ($\vDash^+$) and falsity-support ($\vDash^-$) predicates for
`TriFormula α`. -/
def evalTruthFals (R : SetRel W W) (vPlus vMinus : α → Set W) :
    TriFormula α → (W → Prop) × (W → Prop)
  | .var a => (fun w ↦ w ∈ vPlus a, fun w ↦ w ∈ vMinus a)
  | .neg φ => let p := evalTruthFals R vPlus vMinus φ; (p.2, p.1)
  | .and φ ψ => let p := evalTruthFals R vPlus vMinus φ; let q := evalTruthFals R vPlus vMinus ψ
      (fun w ↦ p.1 w ∧ q.1 w, fun w ↦ p.2 w ∨ q.2 w)
  | .or φ ψ => let p := evalTruthFals R vPlus vMinus φ; let q := evalTruthFals R vPlus vMinus ψ
      (fun w ↦ p.1 w ∨ q.1 w, fun w ↦ p.2 w ∧ q.2 w)
  | .tri φ => let p := evalTruthFals R vPlus vMinus φ
      (fun w ↦ t1 R p.1 p.2 w ∧ t2 R p.1 p.2 w, fun w ↦ f1 R p.1 w ∨ f2 R p.2 w ∨ f3 R p.1 p.2 w)

lemma evalTruthFals_def (R : SetRel W W) (vPlus vMinus : α → Set W) (φ : TriFormula α) :
    φ.evalTruthFals R vPlus vMinus = match φ with
      | .var a => (fun w ↦ w ∈ vPlus a, fun w ↦ w ∈ vMinus a)
      | .neg ψ => let p := ψ.evalTruthFals R vPlus vMinus; (p.2, p.1)
      | .and ψ χ => let p := ψ.evalTruthFals R vPlus vMinus; let q := χ.evalTruthFals R vPlus vMinus
          (fun w ↦ p.1 w ∧ q.1 w, fun w ↦ p.2 w ∨ q.2 w)
      | .or ψ χ => let p := ψ.evalTruthFals R vPlus vMinus; let q := χ.evalTruthFals R vPlus vMinus
          (fun w ↦ p.1 w ∨ q.1 w, fun w ↦ p.2 w ∧ q.2 w)
      | .tri ψ => let p := ψ.evalTruthFals R vPlus vMinus
          (fun w ↦ t1 R p.1 p.2 w ∧ t2 R p.1 p.2 w,
           fun w ↦ f1 R p.1 w ∨ f2 R p.2 w ∨ f3 R p.1 p.2 w) := by cases φ <;> rfl

/-- Support of truth $\mathfrak{M}, w \vDash^+ \varphi$ for `TriFormula α`. -/
def Sat (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) : Prop :=
  (φ.evalTruthFals R vPlus vMinus).1 w

/-- Support of falsity $\mathfrak{M}, w \vDash^- \varphi$ for `TriFormula α`. -/
def Fals (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) : Prop :=
  (φ.evalTruthFals R vPlus vMinus).2 w

lemma sat_def (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) :
    φ.Sat R vPlus vMinus w = (φ.evalTruthFals R vPlus vMinus).1 w := rfl
lemma fals_def (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) :
    φ.Fals R vPlus vMinus w = (φ.evalTruthFals R vPlus vMinus).2 w := rfl

@[simp, grind =] theorem sat_var {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W} {a : α} :
    (var a).Sat R vPlus vMinus w ↔ w ∈ vPlus a := Iff.rfl
@[simp, grind =] theorem fals_var {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W} {a : α} :
    (var a).Fals R vPlus vMinus w ↔ w ∈ vMinus a := Iff.rfl
@[simp, grind =] theorem sat_neg {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.neg.Sat R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_neg {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.neg.Fals R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_and {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : TriFormula α} :
    (φ.and ψ).Sat R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w ∧ ψ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_and {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : TriFormula α} :
    (φ.and ψ).Fals R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w ∨ ψ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_or {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : TriFormula α} :
    (φ.or ψ).Sat R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w ∨ ψ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_or {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : TriFormula α} :
    (φ.or ψ).Fals R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w ∧ ψ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_tri {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.tri.Sat R vPlus vMinus w ↔
      t1 R (fun x ↦ φ.Sat R vPlus vMinus x) (fun x ↦ φ.Fals R vPlus vMinus x) w ∧
        t2 R (fun x ↦ φ.Sat R vPlus vMinus x) (fun x ↦ φ.Fals R vPlus vMinus x) w := Iff.rfl
@[simp, grind =] theorem fals_tri {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.tri.Fals R vPlus vMinus w ↔
      f1 R (fun x ↦ φ.Sat R vPlus vMinus x) w ∨ f2 R (fun x ↦ φ.Fals R vPlus vMinus x) w ∨
        f3 R (fun x ↦ φ.Sat R vPlus vMinus x) (fun x ↦ φ.Fals R vPlus vMinus x) w := Iff.rfl
@[simp, grind =] theorem sat_nabla {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.nabla.Sat R vPlus vMinus w ↔ φ.tri.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_nabla {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : TriFormula α} : φ.nabla.Fals R vPlus vMinus w ↔ φ.tri.Sat R vPlus vMinus w := Iff.rfl

private theorem tri_sat_fals_congr {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {sat₁ fals₁ : W₁ → Prop} {sat₂ fals₂ : W₂ → Prop} {w₁ : W₁} {w₂ : W₂}
    (hfwd : ∀ v₁, (w₁, v₁) ∈ R₁ → ∃ v₂, (w₂, v₂) ∈ R₂ ∧ (sat₁ v₁ ↔ sat₂ v₂) ∧
      (fals₁ v₁ ↔ fals₂ v₂))
    (hback : ∀ v₂, (w₂, v₂) ∈ R₂ → ∃ v₁, (w₁, v₁) ∈ R₁ ∧ (sat₁ v₁ ↔ sat₂ v₂) ∧
      (fals₁ v₁ ↔ fals₂ v₂)) :
    ((t1 R₁ sat₁ fals₁ w₁ ∧ t2 R₁ sat₁ fals₁ w₁) ↔
      (t1 R₂ sat₂ fals₂ w₂ ∧ t2 R₂ sat₂ fals₂ w₂)) ∧
    ((f1 R₁ sat₁ w₁ ∨ f2 R₁ fals₁ w₁ ∨ f3 R₁ sat₁ fals₁ w₁) ↔
      (f1 R₂ sat₂ w₂ ∨ f2 R₂ fals₂ w₂ ∨ f3 R₂ sat₂ fals₂ w₂)) := by
  simp only [t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  constructor
  · refine and_congr ⟨fun h u₁ u₂ hu₁ hu₂ ↦ ?_, fun h v₁ v₂ hv₁ hv₂ ↦ ?_⟩
        ⟨fun h u₁ hu₁ ↦ ?_, fun h v₁ hv₁ ↦ ?_⟩
    · obtain ⟨v₁, hv₁, hs₁, hf₁⟩ := hback u₁ hu₁; obtain ⟨v₂, hv₂, hs₂, hf₂⟩ := hback u₂ hu₂
      have h' := h hv₁ hv₂
      exact ⟨fun hx ↦ hs₂.mp (h'.1 (hs₁.mpr hx)), fun hx ↦ hf₂.mp (h'.2 (hf₁.mpr hx))⟩
    · obtain ⟨u₁, hu₁, hs₁, hf₁⟩ := hfwd v₁ hv₁; obtain ⟨u₂, hu₂, hs₂, hf₂⟩ := hfwd v₂ hv₂
      have h' := h hu₁ hu₂
      exact ⟨fun hx ↦ hs₂.mpr (h'.1 (hs₁.mp hx)), fun hx ↦ hf₂.mpr (h'.2 (hf₁.mp hx))⟩
    · obtain ⟨v₁, hv₁, hs₁, hf₁⟩ := hback u₁ hu₁; exact (h hv₁).imp hs₁.mp hf₁.mp
    · obtain ⟨u₁, hu₁, hs₁, hf₁⟩ := hfwd v₁ hv₁; exact (h hu₁).imp hs₁.mpr hf₁.mpr
  · refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · rintro ⟨v₁, v₂, hv₁, hv₂, h1, h2⟩
      obtain ⟨u₁, hu₁, hs₁, _⟩ := hfwd v₁ hv₁; obtain ⟨u₂, hu₂, hs₂, _⟩ := hfwd v₂ hv₂
      exact ⟨u₁, u₂, hu₁, hu₂, hs₁.mp h1, mt hs₂.mpr h2⟩
    · rintro ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩
      obtain ⟨v₁, hv₁, hs₁, _⟩ := hback u₁ hu₁; obtain ⟨v₂, hv₂, hs₂, _⟩ := hback u₂ hu₂
      exact ⟨v₁, v₂, hv₁, hv₂, hs₁.mpr h1, mt hs₂.mp h2⟩
    · rintro ⟨v₁, v₂, hv₁, hv₂, h1, h2⟩
      obtain ⟨u₁, hu₁, _, hf₁⟩ := hfwd v₁ hv₁; obtain ⟨u₂, hu₂, _, hf₂⟩ := hfwd v₂ hv₂
      exact ⟨u₁, u₂, hu₁, hu₂, hf₁.mp h1, mt hf₂.mpr h2⟩
    · rintro ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩
      obtain ⟨v₁, hv₁, _, hf₁⟩ := hback u₁ hu₁; obtain ⟨v₂, hv₂, _, hf₂⟩ := hback u₂ hu₂
      exact ⟨v₁, v₂, hv₁, hv₂, hf₁.mpr h1, mt hf₂.mp h2⟩
    · rintro ⟨v₁, v₂, hv₁, hv₂, h1, h2⟩
      obtain ⟨u₁, hu₁, hs₁, _⟩ := hfwd v₁ hv₁; obtain ⟨u₂, hu₂, _, hf₂⟩ := hfwd v₂ hv₂
      exact ⟨u₁, u₂, hu₁, hu₂, hs₁.mp h1, hf₂.mp h2⟩
    · rintro ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩
      obtain ⟨v₁, hv₁, hs₁, _⟩ := hback u₁ hu₁; obtain ⟨v₂, hv₂, _, hf₂⟩ := hback u₂ hu₂
      exact ⟨v₁, v₂, hv₁, hv₂, hs₁.mpr h1, hf₂.mpr h2⟩

private theorem sat_fals_ulift_iff (R : SetRel W W) (vPlus vMinus : α → Set W)
    (u : ULift.{w'} W) (φ : TriFormula α) :
    (φ.Sat (Prod.map ULift.down.{w'} ULift.down.{w'} ⁻¹' R)
        (fun a ↦ ULift.down.{w'} ⁻¹' vPlus a) (fun a ↦ ULift.down.{w'} ⁻¹' vMinus a) u ↔
      φ.Sat R vPlus vMinus u.down) ∧
    (φ.Fals (Prod.map ULift.down.{w'} ULift.down.{w'} ⁻¹' R)
        (fun a ↦ ULift.down.{w'} ⁻¹' vPlus a) (fun a ↦ ULift.down.{w'} ⁻¹' vMinus a) u ↔
      φ.Fals R vPlus vMinus u.down) := by
  induction φ generalizing u with
  | var _ => simp
  | neg _ ih => simp only [sat_neg, fals_neg]; exact ⟨(ih u).2, (ih u).1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [sat_and, fals_and]
    exact ⟨and_congr (ih₁ u).1 (ih₂ u).1, or_congr (ih₁ u).2 (ih₂ u).2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [sat_or, fals_or]
    exact ⟨or_congr (ih₁ u).1 (ih₂ u).1, and_congr (ih₁ u).2 (ih₂ u).2⟩
  | tri _ ih =>
    simp only [sat_tri, fals_tri]
    exact tri_sat_fals_congr (fun v hv ↦ ⟨v.down, hv, ih v⟩)
      (fun v hv ↦ ⟨ULift.up.{w'} v, hv, ih (ULift.up.{w'} v)⟩)

/-- Lifting worlds to `ULift.{w'} W` preserves and reflects `TriFormula.Sat`. -/
theorem sat_ulift_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) :
    φ.Sat (Prod.map ULift.down.{w'} ULift.down.{w'} ⁻¹' R)
        (fun a ↦ ULift.down.{w'} ⁻¹' vPlus a) (fun a ↦ ULift.down.{w'} ⁻¹' vMinus a)
        (ULift.up.{w'} w) ↔ φ.Sat R vPlus vMinus w :=
  (sat_fals_ulift_iff.{u, w, w'} R vPlus vMinus (ULift.up.{w'} w) φ).1

/-- Lifting worlds to `ULift.{w'} W` preserves and reflects `TriFormula.Fals`. -/
theorem fals_ulift_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) :
    φ.Fals (Prod.map ULift.down.{w'} ULift.down.{w'} ⁻¹' R)
        (fun a ↦ ULift.down.{w'} ⁻¹' vPlus a) (fun a ↦ ULift.down.{w'} ⁻¹' vMinus a)
        (ULift.up.{w'} w) ↔ φ.Fals R vPlus vMinus w :=
  (sat_fals_ulift_iff.{u, w, w'} R vPlus vMinus (ULift.up.{w'} w) φ).2

/-- Belnapian four-valued evaluation of `φ : TriFormula α` at `w`. -/
noncomputable def evalBelnap (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) : BelnapFour := by
  classical
  exact BelnapFour.ofBool (decide (φ.Sat R vPlus vMinus w)) (decide (φ.Fals R vPlus vMinus w))

lemma evalBelnap_def (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : TriFormula α) :
    φ.evalBelnap R vPlus vMinus w =
      BelnapFour.ofBool (@decide (φ.Sat R vPlus vMinus w) (Classical.propDecidable _))
        (@decide (φ.Fals R vPlus vMinus w) (Classical.propDecidable _)) := rfl

@[simp, grind =] theorem toBoolPair_evalBelnap_fst_iff (R : SetRel W W) (vPlus vMinus : α → Set W)
    (w : W) (φ : TriFormula α) :
    (φ.evalBelnap R vPlus vMinus w).toBoolPair.1 = true ↔ φ.Sat R vPlus vMinus w := by
  classical simp [evalBelnap_def]
@[simp, grind =] theorem toBoolPair_evalBelnap_snd_iff (R : SetRel W W) (vPlus vMinus : α → Set W)
    (w : W) (φ : TriFormula α) :
    (φ.evalBelnap R vPlus vMinus w).toBoolPair.2 = true ↔ φ.Fals R vPlus vMinus w := by
  classical simp [evalBelnap_def]

/-- Both coordinates of `(φ.evalBelnap R vPlus vMinus w).toBoolPair` match truth and falsity
support. -/
theorem toBoolPair_evalBelnap (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    ((φ.evalBelnap R vPlus vMinus w).toBoolPair.1 = true ↔ φ.Sat R vPlus vMinus w) ∧
      ((φ.evalBelnap R vPlus vMinus w).toBoolPair.2 = true ↔ φ.Fals R vPlus vMinus w) :=
  ⟨toBoolPair_evalBelnap_fst_iff R vPlus vMinus w φ,
    toBoolPair_evalBelnap_snd_iff R vPlus vMinus w φ⟩

@[grind =] theorem isDesignated_evalBelnap_iff (R : SetRel W W) (vPlus vMinus : α → Set W)
    (w : W) (φ : TriFormula α) :
    (φ.evalBelnap R vPlus vMinus w).IsDesignated ↔ φ.Sat R vPlus vMinus w := by simp

private theorem belnapFour_ext_boolPair {x y : BelnapFour}
    (h₁ : x.toBoolPair.1 = true ↔ y.toBoolPair.1 = true)
    (h₂ : x.toBoolPair.2 = true ↔ y.toBoolPair.2 = true) : x = y := by
  apply BelnapFour.equivBoolProd.injective
  ext <;> simp only [BelnapFour.equivBoolProd_apply] <;> rw [Bool.eq_iff_iff]
  exacts [h₁, h₂]

@[simp, grind =] theorem evalBelnap_neg (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    φ.neg.evalBelnap R vPlus vMinus w = BelnapFour.neg (φ.evalBelnap R vPlus vMinus w) := by
  apply belnapFour_ext_boolPair <;> simp
@[simp, grind =] theorem evalBelnap_and (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ ψ : TriFormula α) : (φ.and ψ).evalBelnap R vPlus vMinus w =
      φ.evalBelnap R vPlus vMinus w ⊓ ψ.evalBelnap R vPlus vMinus w := by
  apply belnapFour_ext_boolPair <;> simp
@[simp, grind =] theorem evalBelnap_or (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ ψ : TriFormula α) : (φ.or ψ).evalBelnap R vPlus vMinus w =
      φ.evalBelnap R vPlus vMinus w ⊔ ψ.evalBelnap R vPlus vMinus w := by
  apply belnapFour_ext_boolPair <;> simp

/-- Dual positive valuation $v^+_d(p) := (v^-(p))^c$. -/
def dualPlus (vMinus : α → Set W) : α → Set W := fun p ↦ (vMinus p)ᶜ
lemma dualPlus_def (vMinus : α → Set W) : dualPlus vMinus = fun p ↦ (vMinus p)ᶜ := rfl
@[simp, grind =] theorem mem_dualPlus_iff {vMinus : α → Set W} {p : α} {w : W} :
    w ∈ dualPlus vMinus p ↔ w ∉ vMinus p := Iff.rfl

/-- Dual negative valuation $v^-_d(p) := (v^+(p))^c$. -/
def dualMinus (vPlus : α → Set W) : α → Set W := fun p ↦ (vPlus p)ᶜ
lemma dualMinus_def (vPlus : α → Set W) : dualMinus vPlus = fun p ↦ (vPlus p)ᶜ := rfl
@[simp, grind =] theorem mem_dualMinus_iff {vPlus : α → Set W} {p : α} {w : W} :
    w ∈ dualMinus vPlus p ↔ w ∉ vPlus p := Iff.rfl

/-- Frame validity of a sequent $\varphi \vdash \chi$ on `(W, R)`. -/
def ValidSequentOnFrame (R : SetRel W W) (φ χ : TriFormula α) : Prop :=
  ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w → χ.Sat R vPlus vMinus w
lemma validSequentOnFrame_def (R : SetRel W W) (φ χ : TriFormula α) : ValidSequentOnFrame R φ χ =
    ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w → χ.Sat R vPlus vMinus w := rfl
@[simp, grind =] theorem validSequentOnFrame_iff {R : SetRel W W} {φ χ : TriFormula α} :
    ValidSequentOnFrame R φ χ ↔
      ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w → χ.Sat R vPlus vMinus w :=
  Iff.rfl

/-- Frame validity of a single formula $\varphi$ on `(W, R)`. -/
def ValidFormulaOnFrame (R : SetRel W W) (φ : TriFormula α) : Prop :=
  ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w
lemma validFormulaOnFrame_def (R : SetRel W W) (φ : TriFormula α) :
    ValidFormulaOnFrame R φ = ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w := rfl
@[simp, grind =] theorem validFormulaOnFrame_iff {R : SetRel W W} {φ : TriFormula α} :
    ValidFormulaOnFrame R φ ↔ ∀ (vPlus vMinus : α → Set W) (w : W), φ.Sat R vPlus vMinus w :=
  Iff.rfl

/-- General $\mathbf{K}^\blacktriangle_\mathbf{FDE}$ sequent validity across all nonempty frames
in `Type w`. -/
def ValidSequent (φ χ : TriFormula α) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W), ValidSequentOnFrame R φ χ
lemma validSequent_def (φ χ : TriFormula α) : ValidSequent.{u, w} φ χ =
    ∀ (W : Type w) [Nonempty W] (R : SetRel W W), ValidSequentOnFrame R φ χ := rfl
@[simp, grind =] theorem validSequent_iff {φ χ : TriFormula α} : ValidSequent.{u, w} φ χ ↔
    ∀ (W : Type w) [Nonempty W] (R : SetRel W W), ValidSequentOnFrame R φ χ := Iff.rfl

private noncomputable def witnessNextWorlds (R : SetRel W W) (vPlus vMinus : α → Set W)
    (L : List (TriFormula α)) (u : W) : List W := by
  classical
  exact L.flatMap fun ψ ↦
    [(true, true), (true, false), (false, true), (false, false)].flatMap fun b ↦
      if h : ∃ v : W, (u, v) ∈ R ∧ (ψ.Sat R vPlus vMinus v ↔ b.1 = true) ∧
          (ψ.Fals R vPlus vMinus v ↔ b.2 = true)
      then [Classical.choose h] else []

private theorem witnessNextWorlds_rel {R : SetRel W W} {vPlus vMinus : α → Set W}
    {L : List (TriFormula α)} {u v : W}
    (hv : v ∈ witnessNextWorlds R vPlus vMinus L u) : (u, v) ∈ R := by
  classical
  simp only [witnessNextWorlds, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨ψ, -, b, -, hmem⟩
  split_ifs at hmem with hex
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact hmem ▸ (Classical.choose_spec hex).1
  · simp at hmem

private theorem exists_witnessNextWorlds {R : SetRel W W} {vPlus vMinus : α → Set W}
    {L : List (TriFormula α)} {u v : W} {ψ : TriFormula α} (hψ : ψ ∈ L) (huv : (u, v) ∈ R) :
    ∃ v' ∈ witnessNextWorlds R vPlus vMinus L u,
      (ψ.Sat R vPlus vMinus v' ↔ ψ.Sat R vPlus vMinus v) ∧
      (ψ.Fals R vPlus vMinus v' ↔ ψ.Fals R vPlus vMinus v) := by
  classical
  let b1 := decide (ψ.Sat R vPlus vMinus v)
  let b2 := decide (ψ.Fals R vPlus vMinus v)
  have hex : ∃ v' : W, (u, v') ∈ R ∧ (ψ.Sat R vPlus vMinus v' ↔ b1 = true) ∧
      (ψ.Fals R vPlus vMinus v' ↔ b2 = true) := ⟨v, huv, by simp [b1], by simp [b2]⟩
  refine ⟨Classical.choose hex, ?_, ?_⟩
  · simp only [witnessNextWorlds, List.mem_flatMap]
    refine ⟨ψ, hψ, (b1, b2), ?_, ?_⟩
    · cases b1 <;> cases b2 <;> simp
    · simp [hex]
  · have hspec := Classical.choose_spec hex
    exact ⟨hspec.2.1.trans (by simp [b1]), hspec.2.2.trans (by simp [b2])⟩

private noncomputable def mapWitnessPath (R : SetRel W W) (vPlus vMinus : α → Set W)
    (L : List (TriFormula α)) (w₀ : W) : List ℕ → W
  | [] => w₀
  | i :: rest =>
      let ws := witnessNextWorlds R vPlus vMinus L (mapWitnessPath R vPlus vMinus L w₀ rest)
      if h : i < ws.length then ws[i] else w₀

private theorem sat_fals_mapWitnessPath {R : SetRel W W} {vPlus vMinus : α → Set W}
    {L : List (TriFormula α)} (hclosed : ∀ {θ ψ : TriFormula α}, ψ ∈ L → θ.Subformula ψ → θ ∈ L)
    (w₀ : W) (d : ℕ) :
    ∀ {ψ : TriFormula α} {p : List ℕ}, ψ ∈ L → p.length + ψ.modalDepth ≤ d →
      (ψ.Sat {q : List ℕ × List ℕ | ∃ i < (witnessNextWorlds R vPlus vMinus L
          (mapWitnessPath R vPlus vMinus L w₀ q.1)).length, q.2 = i :: q.1}
          (fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vPlus a})
          (fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vMinus a}) p ↔
        ψ.Sat R vPlus vMinus (mapWitnessPath R vPlus vMinus L w₀ p)) ∧
      (ψ.Fals {q : List ℕ × List ℕ | ∃ i < (witnessNextWorlds R vPlus vMinus L
          (mapWitnessPath R vPlus vMinus L w₀ q.1)).length, q.2 = i :: q.1}
          (fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vPlus a})
          (fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vMinus a}) p ↔
        ψ.Fals R vPlus vMinus (mapWitnessPath R vPlus vMinus L w₀ p)) := by
  intro ψ
  induction ψ with
  | var _ => intro p _ _; exact ⟨Iff.rfl, Iff.rfl⟩
  | neg ψ' ih =>
    intro p hψ hd
    have hmem := hclosed hψ (subformula_neg_iff.mpr (.inr (Subformula.refl ψ')))
    simp only [sat_neg, fals_neg]; exact ⟨(ih hmem hd).2, (ih hmem hd).1⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro p hψ hd
    have h₁ := hclosed hψ (subformula_and_iff.mpr (.inr (.inl (Subformula.refl ψ₁))))
    have h₂ := hclosed hψ (subformula_and_iff.mpr (.inr (.inr (Subformula.refl ψ₂))))
    simp only [modalDepth_and] at hd; simp only [sat_and, fals_and]
    exact ⟨and_congr (ih₁ h₁ (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hd)).1
        (ih₂ h₂ (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hd)).1,
      or_congr (ih₁ h₁ (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hd)).2
        (ih₂ h₂ (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hd)).2⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro p hψ hd
    have h₁ := hclosed hψ (subformula_or_iff.mpr (.inr (.inl (Subformula.refl ψ₁))))
    have h₂ := hclosed hψ (subformula_or_iff.mpr (.inr (.inr (Subformula.refl ψ₂))))
    simp only [modalDepth_or] at hd; simp only [sat_or, fals_or]
    exact ⟨or_congr (ih₁ h₁ (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hd)).1
        (ih₂ h₂ (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hd)).1,
      and_congr (ih₁ h₁ (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hd)).2
        (ih₂ h₂ (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hd)).2⟩
  | tri ψ' ih =>
    intro p hψ hd
    have h' := hclosed hψ (subformula_tri_iff.mpr (.inr (Subformula.refl ψ')))
    simp only [modalDepth_tri] at hd; simp only [sat_tri, fals_tri]
    refine tri_sat_fals_congr (fun q hq ↦ ?_) (fun v hv ↦ ?_)
    · rcases hq with ⟨i, hi, hq⟩
      dsimp only at hi hq
      subst hq
      have hlen : (i :: p).length + ψ'.modalDepth ≤ d := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd
      have hmap : mapWitnessPath R vPlus vMinus L w₀ (i :: p) =
          (witnessNextWorlds R vPlus vMinus L (mapWitnessPath R vPlus vMinus L w₀ p))[i]'hi := by
        simp [mapWitnessPath, hi]
      exact ⟨mapWitnessPath R vPlus vMinus L w₀ (i :: p),
        hmap ▸ witnessNextWorlds_rel (List.getElem_mem hi), ih h' hlen⟩
    · obtain ⟨v', hvmem, hvsat, hvfals⟩ := exists_witnessNextWorlds h' hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvmem
      have hlen : (i :: p).length + ψ'.modalDepth ≤ d := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd
      have hmap : mapWitnessPath R vPlus vMinus L w₀ (i :: p) =
          (witnessNextWorlds R vPlus vMinus L (mapWitnessPath R vPlus vMinus L w₀ p))[i]'hi := by
        simp [mapWitnessPath, hi]
      have hih := ih h' hlen
      rw [hmap] at hih
      exact ⟨i :: p, ⟨i, hi, rfl⟩, hih.1.trans hvsat, hih.2.trans hvfals⟩

/-- Sequent validity across any universe `Type w` is equivalent to sequent validity over `Type`.
-/
theorem validSequent_iff_type0 {φ χ : TriFormula α} :
    ValidSequent.{u, w} φ χ ↔ ValidSequent.{u, 0} φ χ := by
  constructor
  · intro h W _ R vPlus vMinus w hφ
    have hsat := (sat_ulift_iff.{u, 0, w} R vPlus vMinus w φ).mpr hφ
    have hχ := h (ULift.{w} W) (Prod.map ULift.down ULift.down ⁻¹' R)
      (fun a ↦ ULift.down ⁻¹' vPlus a) (fun a ↦ ULift.down ⁻¹' vMinus a) (ULift.up w) hsat
    exact (sat_ulift_iff.{u, 0, w} R vPlus vMinus w χ).mp hχ
  · intro h W _ R vPlus vMinus w₀ hφ
    let L : List (TriFormula α) := φ.subformulaList ++ χ.subformulaList
    have hclosed : ∀ {θ ψ : TriFormula α}, ψ ∈ L → θ.Subformula ψ → θ ∈ L := by
      intro θ ψ hψ hθ
      simp only [L, List.mem_append, mem_subformulaList_iff] at hψ ⊢
      exact hψ.imp (Subformula.trans hθ) (Subformula.trans hθ)
    let d : ℕ := max φ.modalDepth χ.modalDepth
    let R₀ : SetRel (List ℕ) (List ℕ) :=
      {q : List ℕ × List ℕ | ∃ i < (witnessNextWorlds R vPlus vMinus L
        (mapWitnessPath R vPlus vMinus L w₀ q.1)).length, q.2 = i :: q.1}
    let vp₀ : α → Set (List ℕ) :=
      fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vPlus a}
    let vm₀ : α → Set (List ℕ) :=
      fun a ↦ {q : List ℕ | mapWitnessPath R vPlus vMinus L w₀ q ∈ vMinus a}
    have hφ_mem : φ ∈ L := List.mem_append_left _ (mem_subformulaList_iff.mpr (Subformula.refl φ))
    have hχ_mem : χ ∈ L := List.mem_append_right _ (mem_subformulaList_iff.mpr (Subformula.refl χ))
    have hφ0 := (sat_fals_mapWitnessPath (R := R) (vPlus := vPlus) (vMinus := vMinus)
      hclosed w₀ d (p := []) hφ_mem (by simp [d])).1
    have hχ0 := (sat_fals_mapWitnessPath (R := R) (vPlus := vPlus) (vMinus := vMinus)
      hclosed w₀ d (p := []) hχ_mem (by simp [d])).1
    exact hχ0.mp (h (List ℕ) R₀ vp₀ vm₀ [] (hφ0.mpr hφ))

end TriFormula
end TriFormulaSemantics

section BoxFormulaComparison
universe u w
variable {α : Type u} {W : Type w}

/-- Comparison modal formulas $\mathcal{L}_\Box$ ($\mathbf{K}_\mathbf{FDE}$) over propositional
variables `α`. -/
inductive BoxFormula (α : Type u) : Type u
  | var (a : α) : BoxFormula α
  | neg (φ : BoxFormula α) : BoxFormula α
  | and (φ ψ : BoxFormula α) : BoxFormula α
  | or (φ ψ : BoxFormula α) : BoxFormula α
  | box (φ : BoxFormula α) : BoxFormula α
  deriving DecidableEq

namespace BoxFormula

/-- Possibility modality $\lozenge \varphi := \neg \Box \neg \varphi$. -/
def dia (φ : BoxFormula α) : BoxFormula α := .neg (.box (.neg φ))
lemma dia_def (φ : BoxFormula α) : φ.dia = .neg (.box (.neg φ)) := rfl

/-- Simultaneous truth-support ($\vDash^+$) and falsity-support ($\vDash^-$) predicates for
`BoxFormula α`. -/
def evalTruthFals (R : SetRel W W) (vPlus vMinus : α → Set W) :
    BoxFormula α → (W → Prop) × (W → Prop)
  | .var a => (fun w ↦ w ∈ vPlus a, fun w ↦ w ∈ vMinus a)
  | .neg φ => let p := evalTruthFals R vPlus vMinus φ; (p.2, p.1)
  | .and φ ψ => let p := evalTruthFals R vPlus vMinus φ; let q := evalTruthFals R vPlus vMinus ψ
      (fun w ↦ p.1 w ∧ q.1 w, fun w ↦ p.2 w ∨ q.2 w)
  | .or φ ψ => let p := evalTruthFals R vPlus vMinus φ; let q := evalTruthFals R vPlus vMinus ψ
      (fun w ↦ p.1 w ∨ q.1 w, fun w ↦ p.2 w ∧ q.2 w)
  | .box φ => let p := evalTruthFals R vPlus vMinus φ
      (fun w ↦ ∀ w' : W, (w, w') ∈ R → p.1 w', fun w ↦ ∃ w' : W, (w, w') ∈ R ∧ p.2 w')

lemma evalTruthFals_def (R : SetRel W W) (vPlus vMinus : α → Set W) (φ : BoxFormula α) :
    φ.evalTruthFals R vPlus vMinus = match φ with
      | .var a => (fun w ↦ w ∈ vPlus a, fun w ↦ w ∈ vMinus a)
      | .neg ψ => let p := ψ.evalTruthFals R vPlus vMinus; (p.2, p.1)
      | .and ψ χ => let p := ψ.evalTruthFals R vPlus vMinus; let q := χ.evalTruthFals R vPlus vMinus
          (fun w ↦ p.1 w ∧ q.1 w, fun w ↦ p.2 w ∨ q.2 w)
      | .or ψ χ => let p := ψ.evalTruthFals R vPlus vMinus; let q := χ.evalTruthFals R vPlus vMinus
          (fun w ↦ p.1 w ∨ q.1 w, fun w ↦ p.2 w ∧ q.2 w)
      | .box ψ => let p := ψ.evalTruthFals R vPlus vMinus
          (fun w ↦ ∀ w' : W, (w, w') ∈ R → p.1 w', fun w ↦ ∃ w' : W, (w, w') ∈ R ∧ p.2 w') := by
  cases φ <;> rfl

/-- Support of truth $\mathfrak{M}, w \vDash^+ \varphi$ for `BoxFormula α`. -/
def Sat (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : BoxFormula α) : Prop :=
  (φ.evalTruthFals R vPlus vMinus).1 w

/-- Support of falsity $\mathfrak{M}, w \vDash^- \varphi$ for `BoxFormula α`. -/
def Fals (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : BoxFormula α) : Prop :=
  (φ.evalTruthFals R vPlus vMinus).2 w

lemma sat_def (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : BoxFormula α) :
    φ.Sat R vPlus vMinus w = (φ.evalTruthFals R vPlus vMinus).1 w := rfl
lemma fals_def (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W) (φ : BoxFormula α) :
    φ.Fals R vPlus vMinus w = (φ.evalTruthFals R vPlus vMinus).2 w := rfl

@[simp, grind =] theorem sat_var {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W} {a : α} :
    (var a).Sat R vPlus vMinus w ↔ w ∈ vPlus a := Iff.rfl
@[simp, grind =] theorem fals_var {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W} {a : α} :
    (var a).Fals R vPlus vMinus w ↔ w ∈ vMinus a := Iff.rfl
@[simp, grind =] theorem sat_neg {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} : φ.neg.Sat R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_neg {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} : φ.neg.Fals R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_and {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : BoxFormula α} :
    (φ.and ψ).Sat R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w ∧ ψ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_and {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : BoxFormula α} :
    (φ.and ψ).Fals R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w ∨ ψ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_or {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : BoxFormula α} :
    (φ.or ψ).Sat R vPlus vMinus w ↔ φ.Sat R vPlus vMinus w ∨ ψ.Sat R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem fals_or {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ ψ : BoxFormula α} :
    (φ.or ψ).Fals R vPlus vMinus w ↔ φ.Fals R vPlus vMinus w ∧ ψ.Fals R vPlus vMinus w := Iff.rfl
@[simp, grind =] theorem sat_box {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} :
    φ.box.Sat R vPlus vMinus w ↔ ∀ w' : W, (w, w') ∈ R → φ.Sat R vPlus vMinus w' := Iff.rfl
@[simp, grind =] theorem fals_box {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} :
    φ.box.Fals R vPlus vMinus w ↔ ∃ w' : W, (w, w') ∈ R ∧ φ.Fals R vPlus vMinus w' := Iff.rfl
@[simp, grind =] theorem sat_dia {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} :
    φ.dia.Sat R vPlus vMinus w ↔ ∃ w' : W, (w, w') ∈ R ∧ φ.Sat R vPlus vMinus w' := Iff.rfl
@[simp, grind =] theorem fals_dia {R : SetRel W W} {vPlus vMinus : α → Set W} {w : W}
    {φ : BoxFormula α} :
    φ.dia.Fals R vPlus vMinus w ↔ ∀ w' : W, (w, w') ∈ R → φ.Fals R vPlus vMinus w' := Iff.rfl

end BoxFormula

/-- `BoxFormula` `φ` defines `TriFormula` `χ` on frame class `C`. -/
def BoxDefinesTri (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (φ : BoxFormula α) (χ : TriFormula α) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
    (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
    (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w)
lemma boxDefinesTri_def (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (φ : BoxFormula α) (χ : TriFormula α) : BoxDefinesTri C φ χ =
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
        (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
        (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w) := rfl
@[simp, grind =] theorem boxDefinesTri_iff
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop} {φ : BoxFormula α} {χ : TriFormula α} :
    BoxDefinesTri C φ χ ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
        (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
        (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w) := Iff.rfl

/-- `TriFormula` `φ` defines `BoxFormula` `χ` on frame class `C`. -/
def TriDefinesBox (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (φ : TriFormula α) (χ : BoxFormula α) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
    (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
    (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w)
lemma triDefinesBox_def (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (φ : TriFormula α) (χ : BoxFormula α) : TriDefinesBox C φ χ =
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
        (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
        (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w) := rfl
@[simp, grind =] theorem triDefinesBox_iff
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop} {φ : TriFormula α} {χ : BoxFormula α} :
    TriDefinesBox C φ χ ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R → ∀ (vPlus vMinus : α → Set W) (w : W),
        (φ.Sat R vPlus vMinus w ↔ χ.Sat R vPlus vMinus w) ∧
        (φ.Fals R vPlus vMinus w ↔ χ.Fals R vPlus vMinus w) := Iff.rfl

/-- A set of sequents `S` defines a frame class `C`. -/
def DefinesFrameClass (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (S : Set (TriFormula α × TriFormula α)) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R ↔
    ∀ s ∈ S, TriFormula.ValidSequentOnFrame R s.1 s.2
lemma definesFrameClass_def (C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop)
    (S : Set (TriFormula α × TriFormula α)) : DefinesFrameClass C S =
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R ↔
        ∀ s ∈ S, TriFormula.ValidSequentOnFrame R s.1 s.2 := rfl
@[simp, grind =] theorem definesFrameClass_iff
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop}
    {S : Set (TriFormula α × TriFormula α)} : DefinesFrameClass C S ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), C R ↔
        ∀ s ∈ S, TriFormula.ValidSequentOnFrame R s.1 s.2 := Iff.rfl

end BoxFormulaComparison

section ProofSystem
universe u w
variable {α : Type u} {W : Type w}

/-- Value labels $\mathfrak{t}, \mathfrak{f}, \overline{\mathfrak{t}}, \overline{\mathfrak{f}}$
for the analytic cut calculus $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
inductive ValLabel : Type
  | t | f | tBar | fBar
  deriving DecidableEq, Repr

namespace ValLabel

/-- Conjugate value label $\overline{\mathfrak{v}}$. -/
def conj : ValLabel → ValLabel
  | .t => .tBar | .f => .fBar | .tBar => .t | .fBar => .f
lemma conj_def (v : ValLabel) : v.conj = match v with
    | .t => .tBar | .f => .fBar | .tBar => .t | .fBar => .f := by cases v <;> rfl

/-- Inverted value label $\mathfrak{v}^\neg$. -/
def inv : ValLabel → ValLabel
  | .t => .f | .f => .t | .tBar => .fBar | .fBar => .tBar
lemma inv_def (v : ValLabel) : v.inv = match v with
    | .t => .f | .f => .t | .tBar => .fBar | .fBar => .tBar := by cases v <;> rfl

@[simp] theorem conj_t : ValLabel.t.conj = .tBar := rfl
@[simp] theorem conj_f : ValLabel.f.conj = .fBar := rfl
@[simp] theorem conj_tBar : ValLabel.tBar.conj = .t := rfl
@[simp] theorem conj_fBar : ValLabel.fBar.conj = .f := rfl
@[simp] theorem inv_t : ValLabel.t.inv = .f := rfl
@[simp] theorem inv_f : ValLabel.f.inv = .t := rfl
@[simp] theorem inv_tBar : ValLabel.tBar.inv = .fBar := rfl
@[simp] theorem inv_fBar : ValLabel.fBar.inv = .tBar := rfl
@[simp] theorem conj_conj (v : ValLabel) : v.conj.conj = v := by cases v <;> rfl
@[simp] theorem inv_inv (v : ValLabel) : v.inv.inv = v := by cases v <;> rfl
@[simp] theorem conj_inv_eq_inv_conj (v : ValLabel) : v.conj.inv = v.inv.conj := by
  cases v <;> rfl

end ValLabel

/-- Labelled branch entries: labelled formulas $w : \varphi ; \mathfrak{v}$ and relational
expressions $w_1 \mathsf{R} w_2$. -/
inductive BranchEntry (α : Type u) : Type u
  | form (w : ℕ) (φ : TriFormula α) (v : ValLabel) : BranchEntry α
  | rel (w₁ w₂ : ℕ) : BranchEntry α
  deriving DecidableEq

namespace BranchEntry

/-- Predicate indicating whether world label `w` occurs in a `BranchEntry`. -/
def mentions (w : ℕ) : BranchEntry α → Prop
  | .form w' _ _ => w = w' | .rel w₁ w₂ => w = w₁ ∨ w = w₂
lemma mentions_def (w : ℕ) (e : BranchEntry α) : e.mentions w = match e with
    | .form w' _ _ => w = w' | .rel w₁ w₂ => w = w₁ ∨ w = w₂ := by cases e <;> rfl
@[simp, grind =] theorem mentions_form_iff {w w' : ℕ} {φ : TriFormula α} {v : ValLabel} :
    (BranchEntry.form w' φ v).mentions w ↔ w = w' := Iff.rfl
@[simp, grind =] theorem mentions_rel_iff {w w₁ w₂ : ℕ} :
    (BranchEntry.rel (α := α) w₁ w₂).mentions w ↔ w = w₁ ∨ w = w₂ := Iff.rfl

/-- Realisation of a single `BranchEntry` under `I : ℕ → W` on `(W, R, vPlus, vMinus)`. -/
def SatOn (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W) : BranchEntry α → Prop
  | .form w φ .t => φ.Sat R vPlus vMinus (I w)
  | .form w φ .f => φ.Fals R vPlus vMinus (I w)
  | .form w φ .tBar => ¬ φ.Sat R vPlus vMinus (I w)
  | .form w φ .fBar => ¬ φ.Fals R vPlus vMinus (I w)
  | .rel w₁ w₂ => (I w₁, I w₂) ∈ R
lemma satOn_def (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W) (e : BranchEntry α) :
    e.SatOn R vPlus vMinus I = match e with
      | .form w φ .t => φ.Sat R vPlus vMinus (I w) | .form w φ .f => φ.Fals R vPlus vMinus (I w)
      | .form w φ .tBar => ¬ φ.Sat R vPlus vMinus (I w)
      | .form w φ .fBar => ¬ φ.Fals R vPlus vMinus (I w)
      | .rel w₁ w₂ => (I w₁, I w₂) ∈ R := by
  cases e with | form _ _ v => cases v <;> rfl | rel _ _ => rfl

@[simp, grind =] theorem satOn_form_t {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {w : ℕ} {φ : TriFormula α} :
    (BranchEntry.form w φ .t).SatOn R vPlus vMinus I ↔ φ.Sat R vPlus vMinus (I w) := Iff.rfl
@[simp, grind =] theorem satOn_form_f {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {w : ℕ} {φ : TriFormula α} :
    (BranchEntry.form w φ .f).SatOn R vPlus vMinus I ↔ φ.Fals R vPlus vMinus (I w) := Iff.rfl
@[simp, grind =] theorem satOn_form_tBar {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {w : ℕ} {φ : TriFormula α} :
    (BranchEntry.form w φ .tBar).SatOn R vPlus vMinus I ↔ ¬ φ.Sat R vPlus vMinus (I w) := Iff.rfl
@[simp, grind =] theorem satOn_form_fBar {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {w : ℕ} {φ : TriFormula α} :
    (BranchEntry.form w φ .fBar).SatOn R vPlus vMinus I ↔ ¬ φ.Fals R vPlus vMinus (I w) := Iff.rfl
@[simp, grind =] theorem satOn_rel {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {w₁ w₂ : ℕ} :
    (BranchEntry.rel (α := α) w₁ w₂).SatOn R vPlus vMinus I ↔ (I w₁, I w₂) ∈ R := Iff.rfl
@[simp, grind =] theorem satOn_form_conj_iff {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {w : ℕ} {φ : TriFormula α} {v : ValLabel} :
    (BranchEntry.form w φ v.conj).SatOn R vPlus vMinus I ↔
      ¬ (BranchEntry.form w φ v).SatOn R vPlus vMinus I := by cases v <;> simp

end BranchEntry

/-- World label `w` occurs in a list branch `B`. -/
def OccursIn (B : List (BranchEntry α)) (w : ℕ) : Prop := ∃ e ∈ B, e.mentions w
lemma occursIn_def (B : List (BranchEntry α)) (w : ℕ) : OccursIn B w = ∃ e ∈ B, e.mentions w := rfl
@[simp, grind =] theorem occursIn_iff {B : List (BranchEntry α)} {w : ℕ} :
    OccursIn B w ↔ ∃ e ∈ B, e.mentions w := Iff.rfl

/-- World label `w` is fresh in a list branch `B`. -/
def FreshIn (B : List (BranchEntry α)) (w : ℕ) : Prop := ¬ OccursIn B w
lemma freshIn_def (B : List (BranchEntry α)) (w : ℕ) : FreshIn B w = ¬ OccursIn B w := rfl
@[simp, grind =] theorem freshIn_iff {B : List (BranchEntry α)} {w : ℕ} :
    FreshIn B w ↔ ¬ OccursIn B w := Iff.rfl

/-- List branch `B` is closed iff it contains a conjugate pair. -/
def BranchClosed (B : List (BranchEntry α)) : Prop :=
  ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B
lemma branchClosed_def (B : List (BranchEntry α)) :
    BranchClosed B = ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B := rfl
@[simp, grind =] theorem branchClosed_iff {B : List (BranchEntry α)} :
    BranchClosed B ↔ ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B :=
  Iff.rfl

/-- World label `w` occurs in a set branch `B`. -/
def OccursInSet (B : Set (BranchEntry α)) (w : ℕ) : Prop := ∃ e ∈ B, e.mentions w
lemma occursInSet_def (B : Set (BranchEntry α)) (w : ℕ) :
    OccursInSet B w = ∃ e ∈ B, e.mentions w := rfl
@[simp, grind =] theorem occursInSet_iff {B : Set (BranchEntry α)} {w : ℕ} :
    OccursInSet B w ↔ ∃ e ∈ B, e.mentions w := Iff.rfl

/-- Set branch `B` is closed iff it contains a conjugate pair. -/
def BranchClosedSet (B : Set (BranchEntry α)) : Prop :=
  ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B
lemma branchClosedSet_def (B : Set (BranchEntry α)) :
    BranchClosedSet B = ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B := rfl
@[simp, grind =] theorem branchClosedSet_iff {B : Set (BranchEntry α)} :
    BranchClosedSet B ↔ ∃ w φ v, BranchEntry.form w φ v ∈ B ∧ BranchEntry.form w φ v.conj ∈ B :=
  Iff.rfl

/-- Realisation of a finite branch `B` under `I : ℕ → W`. -/
def Realises (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W)
    (B : List (BranchEntry α)) : Prop := ∀ e ∈ B, e.SatOn R vPlus vMinus I
lemma realises_def (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W)
    (B : List (BranchEntry α)) : Realises R vPlus vMinus I B = ∀ e ∈ B, e.SatOn R vPlus vMinus I :=
  rfl
@[simp, grind =] theorem realises_iff {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {B : List (BranchEntry α)} :
    Realises R vPlus vMinus I B ↔ ∀ e ∈ B, e.SatOn R vPlus vMinus I := Iff.rfl

/-- Realisation of a set branch `B` under `I : ℕ → W`. -/
def RealisesSet (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W)
    (B : Set (BranchEntry α)) : Prop := ∀ e ∈ B, e.SatOn R vPlus vMinus I
lemma realisesSet_def (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W)
    (B : Set (BranchEntry α)) :
    RealisesSet R vPlus vMinus I B = ∀ e ∈ B, e.SatOn R vPlus vMinus I := rfl
@[simp, grind =] theorem realisesSet_iff {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W}
    {B : Set (BranchEntry α)} :
    RealisesSet R vPlus vMinus I B ↔ ∀ e ∈ B, e.SatOn R vPlus vMinus I := Iff.rfl

/-- Non-branching (linear) rules of the analytic cut system
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
inductive LinearRule {α : Type u} (B : List (BranchEntry α)) : List (BranchEntry α) → Prop
  | negT {w φ} : .form w (.neg φ) .t ∈ B → LinearRule B [.form w φ .f]
  | negF {w φ} : .form w (.neg φ) .f ∈ B → LinearRule B [.form w φ .t]
  | negTBar {w φ} : .form w (.neg φ) .tBar ∈ B → LinearRule B [.form w φ .fBar]
  | negFBar {w φ} : .form w (.neg φ) .fBar ∈ B → LinearRule B [.form w φ .tBar]
  | andT {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .t ∈ B →
      LinearRule B [.form w φ₁ .t, .form w φ₂ .t]
  | andFLeft {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .f ∈ B → .form w φ₁ .fBar ∈ B →
      LinearRule B [.form w φ₂ .f]
  | andFRight {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .f ∈ B → .form w φ₂ .fBar ∈ B →
      LinearRule B [.form w φ₁ .f]
  | andTBarLeft {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .tBar ∈ B → .form w φ₁ .t ∈ B →
      LinearRule B [.form w φ₂ .tBar]
  | andTBarRight {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .tBar ∈ B → .form w φ₂ .t ∈ B →
      LinearRule B [.form w φ₁ .tBar]
  | andFBar {w φ₁ φ₂} : .form w (.and φ₁ φ₂) .fBar ∈ B →
      LinearRule B [.form w φ₁ .fBar, .form w φ₂ .fBar]
  | orTLeft {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .t ∈ B → .form w φ₁ .tBar ∈ B →
      LinearRule B [.form w φ₂ .t]
  | orTRight {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .t ∈ B → .form w φ₂ .tBar ∈ B →
      LinearRule B [.form w φ₁ .t]
  | orF {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .f ∈ B →
      LinearRule B [.form w φ₁ .f, .form w φ₂ .f]
  | orTBar {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .tBar ∈ B →
      LinearRule B [.form w φ₁ .tBar, .form w φ₂ .tBar]
  | orFBarLeft {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .fBar ∈ B → .form w φ₁ .f ∈ B →
      LinearRule B [.form w φ₂ .fBar]
  | orFBarRight {w φ₁ φ₂} : .form w (.or φ₁ φ₂) .fBar ∈ B → .form w φ₂ .f ∈ B →
      LinearRule B [.form w φ₁ .fBar]
  | triT {wᵢ wⱼ φ v} : .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .fBar ∈ B →
      .rel wᵢ wⱼ ∈ B → .form wⱼ φ v ∈ B → LinearRule B [.form wⱼ φ v.conj.inv]
  | triT' {wᵢ w₁ w₂ φ v} : .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .fBar ∈ B →
      .rel wᵢ w₁ ∈ B → .rel wᵢ w₂ ∈ B → .form w₁ φ v ∈ B → .form w₁ φ v.conj.inv ∈ B →
      LinearRule B [.form w₂ φ v, .form w₂ φ v.conj.inv]
  | triB {wᵢ wⱼ φ} : .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .f ∈ B →
      .rel wᵢ wⱼ ∈ B → LinearRule B [.form wⱼ φ .t, .form wⱼ φ .f]
  | triBPlus {wᵢ wₖ φ} : .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .f ∈ B →
      FreshIn B wₖ → LinearRule B [.rel wᵢ wₖ, .form wₖ φ .t, .form wₖ φ .f]
  | triN {wᵢ wⱼ φ} : .form wᵢ (.tri φ) .tBar ∈ B → .form wᵢ (.tri φ) .fBar ∈ B →
      .rel wᵢ wⱼ ∈ B → LinearRule B [.form wⱼ φ .tBar, .form wⱼ φ .fBar]
  | triNPlus {wᵢ wₖ φ} : .form wᵢ (.tri φ) .tBar ∈ B → .form wᵢ (.tri φ) .fBar ∈ B →
      FreshIn B wₖ → LinearRule B [.rel wᵢ wₖ, .form wₖ φ .tBar, .form wₖ φ .fBar]

/-- Two-way branching rules of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$: analytic cut
and $\blacktriangle_F$. -/
inductive BranchRule {α : Type u} (B : List (BranchEntry α)) :
    List (BranchEntry α) → List (BranchEntry α) → Prop
  | analyticCut {w φ v} : (∃ w' ψ v', .form w' ψ v' ∈ B ∧ φ.Subformula ψ) → OccursIn B w →
      BranchRule B [.form w φ v] [.form w φ v.conj]
  | triF {wᵢ w₁ w₂ φ} : .form wᵢ (.tri φ) .f ∈ B → .form wᵢ (.tri φ) .tBar ∈ B →
      FreshIn B w₁ → FreshIn B w₂ → w₁ ≠ w₂ →
      BranchRule B [.rel wᵢ w₁, .rel wᵢ w₂, .form w₁ φ .t, .form w₂ φ .tBar]
        [.rel wᵢ w₁, .rel wᵢ w₂, .form w₁ φ .f, .form w₂ φ .fBar]

/-- Finite proof trees in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ rooted at branch
`B`. -/
inductive CutTree (α : Type u) : List (BranchEntry α) → Type u
  | leaf {B : List (BranchEntry α)} : CutTree α B
  | step1 {B Δ : List (BranchEntry α)} (hr : LinearRule B Δ) (sub : CutTree α (B ++ Δ)) :
      CutTree α B
  | step2 {B Δ₁ Δ₂ : List (BranchEntry α)} (hr : BranchRule B Δ₁ Δ₂)
      (left : CutTree α (B ++ Δ₁)) (right : CutTree α (B ++ Δ₂)) : CutTree α B

namespace CutTree

/-- A proof tree is closed iff every leaf branch is closed. -/
def IsClosed : ∀ {B : List (BranchEntry α)}, CutTree α B → Prop
  | B, .leaf => BranchClosed B
  | _, .step1 _ sub => sub.IsClosed
  | _, .step2 _ left right => left.IsClosed ∧ right.IsClosed
lemma isClosed_def {B : List (BranchEntry α)} (t : CutTree α B) : t.IsClosed = match t with
    | @leaf _ B' => BranchClosed B' | .step1 _ sub => sub.IsClosed
    | .step2 _ left right => left.IsClosed ∧ right.IsClosed := by cases t <;> rfl
@[simp, grind =] theorem isClosed_leaf {B : List (BranchEntry α)} :
    (leaf (B := B)).IsClosed ↔ BranchClosed B := Iff.rfl
@[simp, grind =] theorem isClosed_step1 {B Δ : List (BranchEntry α)} {hr : LinearRule B Δ}
    {sub : CutTree α (B ++ Δ)} : (step1 hr sub).IsClosed ↔ sub.IsClosed := Iff.rfl
@[simp, grind =] theorem isClosed_step2 {B Δ₁ Δ₂ : List (BranchEntry α)}
    {hr : BranchRule B Δ₁ Δ₂} {left : CutTree α (B ++ Δ₁)} {right : CutTree α (B ++ Δ₂)} :
    (step2 hr left right).IsClosed ↔ left.IsClosed ∧ right.IsClosed := Iff.rfl

/-- List of all leaf branches of a proof tree. -/
def branches : ∀ {B : List (BranchEntry α)}, CutTree α B → List (List (BranchEntry α))
  | B, .leaf => [B]
  | _, .step1 _ sub => sub.branches
  | _, .step2 _ left right => left.branches ++ right.branches
lemma branches_def {B : List (BranchEntry α)} (t : CutTree α B) : t.branches = match t with
    | @leaf _ B' => [B'] | .step1 _ sub => sub.branches
    | .step2 _ left right => left.branches ++ right.branches := by cases t <;> rfl
@[simp, grind =] theorem branches_leaf {B : List (BranchEntry α)} :
    (leaf (B := B)).branches = [B] := rfl
@[simp, grind =] theorem branches_step1 {B Δ : List (BranchEntry α)} {hr : LinearRule B Δ}
    {sub : CutTree α (B ++ Δ)} : (step1 hr sub).branches = sub.branches := rfl
@[simp, grind =] theorem branches_step2 {B Δ₁ Δ₂ : List (BranchEntry α)}
    {hr : BranchRule B Δ₁ Δ₂} {left : CutTree α (B ++ Δ₁)} {right : CutTree α (B ++ Δ₂)} :
    (step2 hr left right).branches = left.branches ++ right.branches := rfl

/-- A proof tree is closed iff all of its leaf branches are closed. -/
theorem isClosed_iff_branches {B : List (BranchEntry α)} (t : CutTree α B) :
    t.IsClosed ↔ ∀ B' ∈ t.branches, BranchClosed B' := by
  induction t with
  | leaf => simp
  | step1 _ sub ih => simp [ih]
  | step2 _ left right ihl ihr =>
    simp only [isClosed_step2, branches_step2, List.mem_append, ihl, ihr]
    exact ⟨fun ⟨hl, hr⟩ B' h ↦ h.elim (hl B') (hr B'),
      fun h ↦ ⟨fun B' h' ↦ h B' (.inl h'), fun B' h' ↦ h B' (.inr h')⟩⟩

/-- Predicate expressing that `e : BranchEntry α` appears at some node of proof tree `t`. -/
def EntryAppears (e : BranchEntry α) : ∀ {B : List (BranchEntry α)}, CutTree α B → Prop
  | B, .leaf => e ∈ B
  | B, .step1 _ sub => e ∈ B ∨ sub.EntryAppears e
  | B, .step2 _ left right => e ∈ B ∨ left.EntryAppears e ∨ right.EntryAppears e
lemma entryAppears_def (e : BranchEntry α) {B : List (BranchEntry α)} (t : CutTree α B) :
    t.EntryAppears e = match t with
      | @leaf _ B' => e ∈ B' | @step1 _ B' _ _ sub => e ∈ B' ∨ sub.EntryAppears e
      | @step2 _ B' _ _ _ left right => e ∈ B' ∨ left.EntryAppears e ∨ right.EntryAppears e := by
  cases t <;> rfl
@[simp, grind =] theorem entryAppears_leaf {e : BranchEntry α} {B : List (BranchEntry α)} :
    (leaf (B := B)).EntryAppears e ↔ e ∈ B := Iff.rfl
@[simp, grind =] theorem entryAppears_step1 {e : BranchEntry α} {B Δ : List (BranchEntry α)}
    {hr : LinearRule B Δ} {sub : CutTree α (B ++ Δ)} :
    (step1 hr sub).EntryAppears e ↔ e ∈ B ∨ sub.EntryAppears e := Iff.rfl
@[simp, grind =] theorem entryAppears_step2 {e : BranchEntry α} {B Δ₁ Δ₂ : List (BranchEntry α)}
    {hr : BranchRule B Δ₁ Δ₂} {left : CutTree α (B ++ Δ₁)} {right : CutTree α (B ++ Δ₂)} :
    (step2 hr left right).EntryAppears e ↔ e ∈ B ∨ left.EntryAppears e ∨ right.EntryAppears e :=
  Iff.rfl

private theorem mem_of_mem_branches {e : BranchEntry α} :
    ∀ {B : List (BranchEntry α)} (t : CutTree α B) {B' : List (BranchEntry α)},
      B' ∈ t.branches → e ∈ B → e ∈ B'
  | _, .leaf, _, hB', he => by simp only [branches_leaf, List.mem_singleton] at hB'; exact hB' ▸ he
  | _, .step1 _ sub, B', hB', he => mem_of_mem_branches sub hB' (List.mem_append_left _ he)
  | _, .step2 _ left right, B', hB', he => by
    simp only [branches_step2, List.mem_append] at hB'
    rcases hB' with hl | hr
    · exact mem_of_mem_branches left hl (List.mem_append_left _ he)
    · exact mem_of_mem_branches right hr (List.mem_append_left _ he)

private theorem branches_nonempty : ∀ {B : List (BranchEntry α)} (t : CutTree α B),
    t.branches ≠ []
  | _, .leaf => by simp
  | _, .step1 _ sub => branches_nonempty sub
  | _, .step2 _ left _ => by
    simp only [branches_step2, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h _ ↦ branches_nonempty left h

/-- An entry appears in proof tree `t` iff it belongs to some leaf branch of `t`. -/
theorem entryAppears_iff_branches {e : BranchEntry α} {B : List (BranchEntry α)}
    (t : CutTree α B) : t.EntryAppears e ↔ ∃ B' ∈ t.branches, e ∈ B' := by
  induction t with
  | leaf => simp
  | step1 _ sub ih =>
    simp only [entryAppears_step1, branches_step1, ih]
    refine ⟨fun h ↦ h.elim (fun he ↦ ?_) id, Or.inr⟩
    obtain ⟨B', hB'⟩ := List.exists_mem_of_ne_nil _ (branches_nonempty sub)
    exact ⟨B', hB', mem_of_mem_branches sub hB' (List.mem_append_left _ he)⟩
  | step2 _ left right ihl ihr =>
    simp only [entryAppears_step2, branches_step2, List.mem_append, ihl, ihr]
    constructor
    · rintro (he | ⟨B', hB', he'⟩ | ⟨B', hB', he'⟩)
      · obtain ⟨B', hB'⟩ := List.exists_mem_of_ne_nil _ (branches_nonempty left)
        exact ⟨B', .inl hB', mem_of_mem_branches left hB' (List.mem_append_left _ he)⟩
      · exact ⟨B', .inl hB', he'⟩
      · exact ⟨B', .inr hB', he'⟩
    · rintro ⟨B', hB' | hB', he'⟩
      · exact .inr (.inl ⟨B', hB', he'⟩)
      · exact .inr (.inr ⟨B', hB', he'⟩)

end CutTree

/-- Provability of a finite branch `B` in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
def Provable (B : List (BranchEntry α)) : Prop := ∃ t : CutTree α B, t.IsClosed
lemma provable_def (B : List (BranchEntry α)) : Provable B = ∃ t : CutTree α B, t.IsClosed := rfl
@[simp, grind =] theorem provable_iff {B : List (BranchEntry α)} :
    Provable B ↔ ∃ t : CutTree α B, t.IsClosed := Iff.rfl

/-- Provability of a sequent $\varphi \vdash \chi$ in
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
def ProvableSequent (φ χ : TriFormula α) : Prop := Provable [.form 0 φ .t, .form 0 χ .tBar]
lemma provableSequent_def (φ χ : TriFormula α) :
    ProvableSequent φ χ = Provable [.form 0 φ .t, .form 0 χ .tBar] := rfl
@[simp, grind =] theorem provableSequent_iff {φ χ : TriFormula α} :
    ProvableSequent φ χ ↔ Provable [.form 0 φ .t, .form 0 χ .tBar] := Iff.rfl

/-- A complete open branch `B : Set (BranchEntry α)` for
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ completeness. -/
structure CompleteOpenBranch (B : Set (BranchEntry α)) : Prop where
  /-- `B` is nonempty. -/
  nonempty : B.Nonempty
  /-- `B` is open (contains no conjugate pair). -/
  not_closed : ¬ BranchClosedSet B
  /-- Closure under $\neg\mathfrak{t}$. -/
  negT {w : ℕ} {φ : TriFormula α} : .form w (.neg φ) .t ∈ B → .form w φ .f ∈ B
  /-- Closure under $\neg\mathfrak{f}$. -/
  negF {w : ℕ} {φ : TriFormula α} : .form w (.neg φ) .f ∈ B → .form w φ .t ∈ B
  /-- Closure under $\neg\overline{\mathfrak{t}}$. -/
  negTBar {w : ℕ} {φ : TriFormula α} : .form w (.neg φ) .tBar ∈ B → .form w φ .fBar ∈ B
  /-- Closure under $\neg\overline{\mathfrak{f}}$. -/
  negFBar {w : ℕ} {φ : TriFormula α} : .form w (.neg φ) .fBar ∈ B → .form w φ .tBar ∈ B
  /-- Closure under $\land\mathfrak{t}$. -/
  andT {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .t ∈ B → .form w φ₁ .t ∈ B ∧ .form w φ₂ .t ∈ B
  /-- Left closure under $\land\mathfrak{f}$. -/
  andFLeft {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .f ∈ B → .form w φ₁ .fBar ∈ B → .form w φ₂ .f ∈ B
  /-- Right closure under $\land\mathfrak{f}$. -/
  andFRight {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .f ∈ B → .form w φ₂ .fBar ∈ B → .form w φ₁ .f ∈ B
  /-- Left closure under $\land\overline{\mathfrak{t}}$. -/
  andTBarLeft {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .tBar ∈ B → .form w φ₁ .t ∈ B → .form w φ₂ .tBar ∈ B
  /-- Right closure under $\land\overline{\mathfrak{t}}$. -/
  andTBarRight {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .tBar ∈ B → .form w φ₂ .t ∈ B → .form w φ₁ .tBar ∈ B
  /-- Closure under $\land\overline{\mathfrak{f}}$. -/
  andFBar {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.and φ₁ φ₂) .fBar ∈ B → .form w φ₁ .fBar ∈ B ∧ .form w φ₂ .fBar ∈ B
  /-- Left closure under $\lor\mathfrak{t}$. -/
  orTLeft {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .t ∈ B → .form w φ₁ .tBar ∈ B → .form w φ₂ .t ∈ B
  /-- Right closure under $\lor\mathfrak{t}$. -/
  orTRight {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .t ∈ B → .form w φ₂ .tBar ∈ B → .form w φ₁ .t ∈ B
  /-- Closure under $\lor\mathfrak{f}$. -/
  orF {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .f ∈ B → .form w φ₁ .f ∈ B ∧ .form w φ₂ .f ∈ B
  /-- Closure under $\lor\overline{\mathfrak{t}}$. -/
  orTBar {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .tBar ∈ B → .form w φ₁ .tBar ∈ B ∧ .form w φ₂ .tBar ∈ B
  /-- Left closure under $\lor\overline{\mathfrak{f}}$. -/
  orFBarLeft {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .fBar ∈ B → .form w φ₁ .f ∈ B → .form w φ₂ .fBar ∈ B
  /-- Right closure under $\lor\overline{\mathfrak{f}}$. -/
  orFBarRight {w : ℕ} {φ₁ φ₂ : TriFormula α} :
    .form w (.or φ₁ φ₂) .fBar ∈ B → .form w φ₂ .f ∈ B → .form w φ₁ .fBar ∈ B
  /-- Closure under $\blacktriangle_T$. -/
  triT {wᵢ wⱼ : ℕ} {φ : TriFormula α} {v : ValLabel} :
    .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .fBar ∈ B → .rel wᵢ wⱼ ∈ B →
    .form wⱼ φ v ∈ B → .form wⱼ φ v.conj.inv ∈ B
  /-- Closure under $\blacktriangle'_T$. -/
  triT' {wᵢ w₁ w₂ : ℕ} {φ : TriFormula α} {v : ValLabel} :
    .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .fBar ∈ B → .rel wᵢ w₁ ∈ B → .rel wᵢ w₂ ∈ B →
    .form w₁ φ v ∈ B → .form w₁ φ v.conj.inv ∈ B →
    .form w₂ φ v ∈ B ∧ .form w₂ φ v.conj.inv ∈ B
  /-- Closure under $\blacktriangle_B$. -/
  triB {wᵢ wⱼ : ℕ} {φ : TriFormula α} :
    .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .f ∈ B → .rel wᵢ wⱼ ∈ B →
    .form wⱼ φ .t ∈ B ∧ .form wⱼ φ .f ∈ B
  /-- Existential witness closure under $\blacktriangle^+_B$. -/
  triBPlus {wᵢ : ℕ} {φ : TriFormula α} :
    .form wᵢ (.tri φ) .t ∈ B → .form wᵢ (.tri φ) .f ∈ B →
    ∃ wₖ : ℕ, .rel wᵢ wₖ ∈ B ∧ .form wₖ φ .t ∈ B ∧ .form wₖ φ .f ∈ B
  /-- Closure under $\blacktriangle_N$. -/
  triN {wᵢ wⱼ : ℕ} {φ : TriFormula α} :
    .form wᵢ (.tri φ) .tBar ∈ B → .form wᵢ (.tri φ) .fBar ∈ B → .rel wᵢ wⱼ ∈ B →
    .form wⱼ φ .tBar ∈ B ∧ .form wⱼ φ .fBar ∈ B
  /-- Existential witness closure under $\blacktriangle^+_N$. -/
  triNPlus {wᵢ : ℕ} {φ : TriFormula α} :
    .form wᵢ (.tri φ) .tBar ∈ B → .form wᵢ (.tri φ) .fBar ∈ B →
    ∃ wₖ : ℕ, .rel wᵢ wₖ ∈ B ∧ .form wₖ φ .tBar ∈ B ∧ .form wₖ φ .fBar ∈ B
  /-- Existential branching witness closure under $\blacktriangle_F$. -/
  triF {wᵢ : ℕ} {φ : TriFormula α} :
    .form wᵢ (.tri φ) .f ∈ B → .form wᵢ (.tri φ) .tBar ∈ B →
    ∃ w₁ w₂ : ℕ, w₁ ≠ w₂ ∧ .rel wᵢ w₁ ∈ B ∧ .rel wᵢ w₂ ∈ B ∧
      ((.form w₁ φ .t ∈ B ∧ .form w₂ φ .tBar ∈ B) ∨ (.form w₁ φ .f ∈ B ∧ .form w₂ φ .fBar ∈ B))
  /-- Analytic-cut completeness for subformulas of formulas on `B` at occurring worlds. -/
  analyticCut {w w' : ℕ} {φ ψ : TriFormula α} {v' : ValLabel} (v : ValLabel) :
    OccursInSet B w → .form w' ψ v' ∈ B → φ.Subformula ψ →
    .form w φ v ∈ B ∨ .form w φ v.conj ∈ B

/-- Carrier of worlds occurring in a branch `B : Set (BranchEntry α)`. -/
def branchWorlds (B : Set (BranchEntry α)) : Type := {w : ℕ // OccursInSet B w}
lemma branchWorlds_def (B : Set (BranchEntry α)) :
    branchWorlds B = {w : ℕ // OccursInSet B w} := rfl

namespace branchWorlds
/-- Construct a canonical branch world from a world label occurring in `B`. -/
def mk {B : Set (BranchEntry α)} (w : ℕ) (hw : OccursInSet B w) : branchWorlds B := ⟨w, hw⟩
/-- Underlying natural number label of a canonical branch world. -/
def val {B : Set (BranchEntry α)} (w : branchWorlds B) : ℕ := w.1
/-- Witness that `w.val` occurs in `B`. -/
theorem prop {B : Set (BranchEntry α)} (w : branchWorlds B) : OccursInSet B w.val := w.2
@[simp, grind =] theorem val_mk {B : Set (BranchEntry α)} (w : ℕ) (hw : OccursInSet B w) :
    (mk w hw).val = w := rfl
@[ext] theorem ext {B : Set (BranchEntry α)} {u v : branchWorlds B} (h : u.val = v.val) :
    u = v := Subtype.ext h
end branchWorlds

/-- A complete open branch induces a nonempty canonical world type `branchWorlds B`. -/
theorem CompleteOpenBranch.nonempty_branchWorlds {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) : Nonempty (branchWorlds B) := by
  obtain ⟨e, he⟩ := hB.nonempty
  cases e with
  | form w _ _ => exact ⟨branchWorlds.mk w ⟨_, he, rfl⟩⟩
  | rel w₁ _ => exact ⟨branchWorlds.mk w₁ ⟨_, he, Or.inl rfl⟩⟩

/-- Canonical accessibility relation induced by a branch `B`. -/
def branchRel (B : Set (BranchEntry α)) : SetRel (branchWorlds B) (branchWorlds B) :=
  {p | BranchEntry.rel p.1.val p.2.val ∈ B}
lemma branchRel_def (B : Set (BranchEntry α)) :
    branchRel B = {p | BranchEntry.rel p.1.val p.2.val ∈ B} := rfl
@[simp, grind =] theorem mem_branchRel_iff {B : Set (BranchEntry α)} {u v : branchWorlds B} :
    (u, v) ∈ branchRel B ↔ BranchEntry.rel u.val v.val ∈ B := Iff.rfl

/-- Canonical positive valuation $v^+$ induced by a branch `B`. -/
def branchValPlus (B : Set (BranchEntry α)) (a : α) : Set (branchWorlds B) :=
  {u | BranchEntry.form u.val (.var a) .t ∈ B}
lemma branchValPlus_def (B : Set (BranchEntry α)) (a : α) :
    branchValPlus B a = {u | BranchEntry.form u.val (.var a) .t ∈ B} := rfl
@[simp, grind =] theorem mem_branchValPlus_iff {B : Set (BranchEntry α)} {a : α}
    {u : branchWorlds B} :
    u ∈ branchValPlus B a ↔ BranchEntry.form u.val (.var a) .t ∈ B := Iff.rfl

/-- Canonical negative valuation $v^-$ induced by a branch `B`. -/
def branchValMinus (B : Set (BranchEntry α)) (a : α) : Set (branchWorlds B) :=
  {u | BranchEntry.form u.val (.var a) .f ∈ B}
lemma branchValMinus_def (B : Set (BranchEntry α)) (a : α) :
    branchValMinus B a = {u | BranchEntry.form u.val (.var a) .f ∈ B} := rfl
@[simp, grind =] theorem mem_branchValMinus_iff {B : Set (BranchEntry α)} {a : α}
    {u : branchWorlds B} :
    u ∈ branchValMinus B a ↔ BranchEntry.form u.val (.var a) .f ∈ B := Iff.rfl

end ProofSystem

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
