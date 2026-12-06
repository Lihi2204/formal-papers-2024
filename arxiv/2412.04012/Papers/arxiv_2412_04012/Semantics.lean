module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "On Explicit Solutions to
   Fixed-Point Equations in Propositional Dynamic Logic", arXiv:2412.04012 (v1),
   https://arxiv.org/abs/2412.04012. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04012.Syntax
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Insert

/-!
# Kripke Semantics and PDL Equivalences (Section 2)

This module formalizes Definition 1 (`def:semantics-pdl`, `body-logical-prelims.tex`,
lines 17--55) and the useful `PDL` equivalences of Figure 1 (`fig:equivs`,
`body-logical-prelims.tex`, lines 61--91) of Tim S. Lyon,
*On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `Model`: Kripke model `M = (W, R, V)` with a non-empty set of worlds `W`, atomic program
  relations `rel`, and valuation `val : PropAtom ⊕ Var → Set W`.
- `Formula.Sat`, `Program.Rel`, `Formula.Valid`, `Formula.PDLSet`: Recursive satisfaction
  `M, w ⊨ φ`, complex program relations `R_α`, validity `⊨ φ`, and `PDL ⊆ L_PDL`.
- `Formula.SemEquiv`, `Program.SemEquiv`: Semantic equivalence with congruence lemmas.
- `equiv_E1`--`equiv_E9`, `equiv_E7_of_isPDL`, `equiv_E7_trueNeg`, `equiv_E10_repaired`:
  All equivalences from Figure 1 (including the sharp repairs of E7 for variable-bearing
  formulae and E10).
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w t

/-- A Kripke model `M = (W, R, V)` for `PDL` (`def:semantics-pdl`,
`body-logical-prelims.tex`, lines 17--18). -/
structure Model (PropAtom : Type u) (Var : Type v) (AtomProg : Type w) (W : Type t) where
  /-- Condition (1): `W` is a non-empty set of worlds. -/
  nonempty : Nonempty W
  /-- Condition (2): family of binary relations `R_a ⊆ W × W` indexed by atomic programs. -/
  rel : AtomProg → W → W → Prop
  /-- Condition (3): valuation `V : (Prop ∪ Var) → 2^W`. -/
  val : PropAtom ⊕ Var → Set W

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w} {W : Type t}

mutual
private def satAux (M : Model PropAtom Var AtomProg W) :
    Formula PropAtom Var AtomProg → W → Prop
  | .var x => fun w => w ∈ M.val (.inr x)
  | .posAtom p => fun w => w ∈ M.val (.inl p)
  | .negAtom p => fun w => w ∉ M.val (.inl p)
  | .or φ ψ => fun w => satAux M φ w ∨ satAux M ψ w
  | .and φ ψ => fun w => satAux M φ w ∧ satAux M ψ w
  | .dia α φ => fun w => ∃ u, relAux M α w u ∧ satAux M φ u
  | .box α φ => fun w => ∀ u, relAux M α w u → satAux M φ u

private def relAux (M : Model PropAtom Var AtomProg W) :
    Program PropAtom Var AtomProg → W → W → Prop
  | .atom a => M.rel a
  | .test φ => fun w u => w = u ∧ satAux M φ w
  | .comp α β => fun w v => ∃ u, relAux M α w u ∧ relAux M β u v
  | .choice α β => fun w u => relAux M α w u ∨ relAux M β w u
  | .star α => Relation.ReflTransGen (relAux M α)
end

/-- Satisfaction `M, w ⊨ φ` of a formula `φ` in model `M` at world `w`
(`def:semantics-pdl`, `body-logical-prelims.tex`, lines 33--51). -/
def Formula.Sat (φ : Formula PropAtom Var AtomProg) (M : Model PropAtom Var AtomProg W)
    (w : W) : Prop :=
  satAux M φ w

/-- Accessibility relation `R_α` of a complex program `α` in model `M`
(`def:semantics-pdl`, `body-logical-prelims.tex`, lines 18--30). -/
def Program.Rel (α : Program PropAtom Var AtomProg) (M : Model PropAtom Var AtomProg W)
    (w u : W) : Prop :=
  relAux M α w u

@[simp] theorem Formula.sat_var (M : Model PropAtom Var AtomProg W) (w : W) (x : Var) :
    (Formula.var x).Sat M w ↔ w ∈ M.val (.inr x) := by rfl

@[simp] theorem Formula.sat_posAtom (M : Model PropAtom Var AtomProg W) (w : W) (p : PropAtom) :
    (Formula.posAtom p).Sat M w ↔ w ∈ M.val (.inl p) := by rfl

@[simp] theorem Formula.sat_negAtom (M : Model PropAtom Var AtomProg W) (w : W) (p : PropAtom) :
    (Formula.negAtom p).Sat M w ↔ w ∉ M.val (.inl p) := by rfl

@[simp] theorem Formula.sat_or (M : Model PropAtom Var AtomProg W) (w : W)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.or ψ).Sat M w ↔ φ.Sat M w ∨ ψ.Sat M w := by rfl

@[simp] theorem Formula.sat_and (M : Model PropAtom Var AtomProg W) (w : W)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.and ψ).Sat M w ↔ φ.Sat M w ∧ ψ.Sat M w := by rfl

@[simp] theorem Formula.sat_dia (M : Model PropAtom Var AtomProg W) (w : W)
    (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).Sat M w ↔ ∃ u, α.Rel M w u ∧ φ.Sat M u := by rfl

@[simp] theorem Formula.sat_box (M : Model PropAtom Var AtomProg W) (w : W)
    (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).Sat M w ↔ ∀ u, α.Rel M w u → φ.Sat M u := by rfl

@[simp] theorem Program.rel_atom (M : Model PropAtom Var AtomProg W) (a : AtomProg) (w u : W) :
    (Program.atom a).Rel M w u ↔ M.rel a w u := by rfl

@[simp] theorem Program.rel_test (M : Model PropAtom Var AtomProg W)
    (φ : Formula PropAtom Var AtomProg) (w u : W) :
    (Program.test φ).Rel M w u ↔ w = u ∧ φ.Sat M w := by rfl

@[simp] theorem Program.rel_comp (M : Model PropAtom Var AtomProg W)
    (α β : Program PropAtom Var AtomProg) (w v : W) :
    (α.comp β).Rel M w v ↔ ∃ u, α.Rel M w u ∧ β.Rel M u v := by rfl

@[simp] theorem Program.rel_choice (M : Model PropAtom Var AtomProg W)
    (α β : Program PropAtom Var AtomProg) (w u : W) :
    (α.choice β).Rel M w u ↔ α.Rel M w u ∨ β.Rel M w u := by rfl

@[simp] theorem Program.rel_star (M : Model PropAtom Var AtomProg W)
    (α : Program PropAtom Var AtomProg) (w u : W) :
    α.star.Rel M w u ↔ Relation.ReflTransGen (α.Rel M) w u := by rfl

@[simp] theorem Formula.sat_top (M : Model PropAtom Var AtomProg W) (w : W) (p₀ : PropAtom) :
    (Formula.top p₀).Sat M w ↔ True := by
  simp [Formula.top_def, em]

@[simp] theorem Formula.sat_bot (M : Model PropAtom Var AtomProg W) (w : W) (p₀ : PropAtom) :
    (Formula.bot p₀).Sat M w ↔ False := by
  simp [Formula.bot_def]

@[simp] theorem Formula.sat_trueNeg (M : Model PropAtom Var AtomProg W) (w : W) (p₀ : PropAtom)
    (φ : Formula PropAtom Var AtomProg) :
    (φ.trueNeg p₀).Sat M w ↔ ¬ φ.Sat M w := by
  simp [Formula.trueNeg_def]

@[simp] theorem Formula.sat_imp (M : Model PropAtom Var AtomProg W) (w : W)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.imp ψ).Sat M w ↔ φ.negNNF.Sat M w ∨ ψ.Sat M w := by
  simp [Formula.imp_def]

@[simp] theorem Formula.sat_iffLit (M : Model PropAtom Var AtomProg W) (w : W)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.iffLit ψ).Sat M w ↔ (ψ.negNNF.Sat M w ∨ φ.Sat M w) := by
  simp [Formula.iffLit_def]

@[simp] theorem Formula.sat_iffSyn (M : Model PropAtom Var AtomProg W) (w : W)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.iffSyn ψ).Sat M w ↔
      (φ.negNNF.Sat M w ∨ ψ.Sat M w) ∧ (ψ.negNNF.Sat M w ∨ φ.Sat M w) := by
  simp [Formula.iffSyn_def]

@[simp] theorem Formula.sat_iffTrue (M : Model PropAtom Var AtomProg W) (w : W) (p₀ : PropAtom)
    (φ ψ : Formula PropAtom Var AtomProg) :
    (Formula.iffTrue p₀ φ ψ).Sat M w ↔ (φ.Sat M w ↔ ψ.Sat M w) := by
  simp only [Formula.iffTrue_def, Formula.sat_and, Formula.sat_or, Formula.sat_trueNeg,
    or_iff_not_imp_left, not_not, iff_def]

/-- Validity `⊨ φ` across all Kripke models in universe `t` (`def:semantics-pdl`,
`body-logical-prelims.tex`, line 53). -/
def Formula.Valid (φ : Formula PropAtom Var AtomProg) : Prop :=
  ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w : W), φ.Sat M w

theorem Formula.valid_def (φ : Formula PropAtom Var AtomProg) :
    φ.Valid.{u, v, w, t} ↔
      ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w : W), φ.Sat M w := by rfl

/-- Propositional Dynamic Logic `PDL ⊆ L_PDL`: the set of all valid variable-free formulae
(`def:semantics-pdl`, `body-logical-prelims.tex`, line 54). -/
def Formula.PDLSet : Set (Formula PropAtom Var AtomProg) :=
  { φ | φ.IsPDL ∧ φ.Valid.{u, v, w, t} }

theorem Formula.mem_pdlSet_iff (φ : Formula PropAtom Var AtomProg) :
    φ ∈ Formula.PDLSet.{u, v, w, t} ↔ φ.IsPDL ∧ φ.Valid.{u, v, w, t} := by rfl

/-- Semantic equivalence of formulae across all Kripke models in universe `t`. -/
def Formula.SemEquiv (φ ψ : Formula PropAtom Var AtomProg) : Prop :=
  ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w : W), φ.Sat M w ↔ ψ.Sat M w

/-- Semantic equivalence of programs across all Kripke models in universe `t`. -/
def Program.SemEquiv (α β : Program PropAtom Var AtomProg) : Prop :=
  ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w u : W), α.Rel M w u ↔ β.Rel M w u

theorem Formula.semEquiv_def (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} φ ψ ↔
      ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w : W), φ.Sat M w ↔ ψ.Sat M w := by rfl

theorem Program.semEquiv_def (α β : Program PropAtom Var AtomProg) :
    Program.SemEquiv.{u, v, w, t} α β ↔
      ∀ (W : Type t) (M : Model PropAtom Var AtomProg W) (w u : W),
        α.Rel M w u ↔ β.Rel M w u := by rfl

theorem Formula.SemEquiv.refl (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} φ φ :=
  fun _ _ _ => Iff.rfl

theorem Formula.SemEquiv.symm {φ ψ : Formula PropAtom Var AtomProg}
    (h : Formula.SemEquiv.{u, v, w, t} φ ψ) :
    Formula.SemEquiv.{u, v, w, t} ψ φ :=
  fun W M w => (h W M w).symm

theorem Formula.SemEquiv.trans {φ ψ χ : Formula PropAtom Var AtomProg}
    (h₁ : Formula.SemEquiv.{u, v, w, t} φ ψ) (h₂ : Formula.SemEquiv.{u, v, w, t} ψ χ) :
    Formula.SemEquiv.{u, v, w, t} φ χ :=
  fun W M w => (h₁ W M w).trans (h₂ W M w)

theorem Program.SemEquiv.refl (α : Program PropAtom Var AtomProg) :
    Program.SemEquiv.{u, v, w, t} α α :=
  fun _ _ _ _ => Iff.rfl

theorem Program.SemEquiv.symm {α β : Program PropAtom Var AtomProg}
    (h : Program.SemEquiv.{u, v, w, t} α β) :
    Program.SemEquiv.{u, v, w, t} β α :=
  fun W M w u => (h W M w u).symm

theorem Program.SemEquiv.trans {α β γ : Program PropAtom Var AtomProg}
    (h₁ : Program.SemEquiv.{u, v, w, t} α β) (h₂ : Program.SemEquiv.{u, v, w, t} β γ) :
    Program.SemEquiv.{u, v, w, t} α γ :=
  fun W M w u => (h₁ W M w u).trans (h₂ W M w u)

theorem Formula.SemEquiv.or_congr {φ₁ φ₂ ψ₁ ψ₂ : Formula PropAtom Var AtomProg}
    (hφ : Formula.SemEquiv.{u, v, w, t} φ₁ φ₂) (hψ : Formula.SemEquiv.{u, v, w, t} ψ₁ ψ₂) :
    Formula.SemEquiv.{u, v, w, t} (φ₁.or ψ₁) (φ₂.or ψ₂) :=
  fun W M w => by simp [hφ W M w, hψ W M w]

theorem Formula.SemEquiv.and_congr {φ₁ φ₂ ψ₁ ψ₂ : Formula PropAtom Var AtomProg}
    (hφ : Formula.SemEquiv.{u, v, w, t} φ₁ φ₂) (hψ : Formula.SemEquiv.{u, v, w, t} ψ₁ ψ₂) :
    Formula.SemEquiv.{u, v, w, t} (φ₁.and ψ₁) (φ₂.and ψ₂) :=
  fun W M w => by simp [hφ W M w, hψ W M w]

theorem Formula.SemEquiv.dia_congr {α₁ α₂ : Program PropAtom Var AtomProg}
    {φ₁ φ₂ : Formula PropAtom Var AtomProg}
    (hα : Program.SemEquiv.{u, v, w, t} α₁ α₂) (hφ : Formula.SemEquiv.{u, v, w, t} φ₁ φ₂) :
    Formula.SemEquiv.{u, v, w, t} (.dia α₁ φ₁) (.dia α₂ φ₂) :=
  fun W M w => by simp [hα W M w, hφ W M]

theorem Formula.SemEquiv.box_congr {α₁ α₂ : Program PropAtom Var AtomProg}
    {φ₁ φ₂ : Formula PropAtom Var AtomProg}
    (hα : Program.SemEquiv.{u, v, w, t} α₁ α₂) (hφ : Formula.SemEquiv.{u, v, w, t} φ₁ φ₂) :
    Formula.SemEquiv.{u, v, w, t} (.box α₁ φ₁) (.box α₂ φ₂) :=
  fun W M w => by simp [hα W M w, hφ W M]

theorem Program.SemEquiv.test_congr {φ₁ φ₂ : Formula PropAtom Var AtomProg}
    (hφ : Formula.SemEquiv.{u, v, w, t} φ₁ φ₂) :
    Program.SemEquiv.{u, v, w, t} (.test φ₁) (.test φ₂) :=
  fun W M w u => by simp [hφ W M w]

theorem Program.SemEquiv.comp_congr {α₁ α₂ β₁ β₂ : Program PropAtom Var AtomProg}
    (hα : Program.SemEquiv.{u, v, w, t} α₁ α₂) (hβ : Program.SemEquiv.{u, v, w, t} β₁ β₂) :
    Program.SemEquiv.{u, v, w, t} (α₁.comp β₁) (α₂.comp β₂) :=
  fun W M w v => by simp [hα W M w, hβ W M]

theorem Program.SemEquiv.choice_congr {α₁ α₂ β₁ β₂ : Program PropAtom Var AtomProg}
    (hα : Program.SemEquiv.{u, v, w, t} α₁ α₂) (hβ : Program.SemEquiv.{u, v, w, t} β₁ β₂) :
    Program.SemEquiv.{u, v, w, t} (α₁.choice β₁) (α₂.choice β₂) :=
  fun W M w u => by simp [hα W M w u, hβ W M w u]

theorem Program.SemEquiv.star_congr {α₁ α₂ : Program PropAtom Var AtomProg}
    (hα : Program.SemEquiv.{u, v, w, t} α₁ α₂) :
    Program.SemEquiv.{u, v, w, t} α₁.star α₂.star := by
  intro W M w u
  have hEq : α₁.Rel M = α₂.Rel M := by
    funext x y
    exact propext (hα W M x y)
  simp [hEq]

/-- Program composition is semantically associative. -/
theorem Program.semEquiv_comp_assoc (α β γ : Program PropAtom Var AtomProg) :
    Program.SemEquiv.{u, v, w, t} ((α.comp β).comp γ) (α.comp (β.comp γ)) := by
  intro W M w v
  simp only [Program.rel_comp]
  constructor
  · rintro ⟨u, ⟨s, hα, hβ⟩, hγ⟩
    exact ⟨s, hα, u, hβ, hγ⟩
  · rintro ⟨s, hα, u, hβ, hγ⟩
    exact ⟨u, ⟨s, hα, hβ⟩, hγ⟩

/-- On variable-free formulae `φ ∈ L_PDL`, syntactic NNF negation `φ̄` is exact semantic
negation. -/
theorem Formula.sat_negNNF_iff_of_isPDL (M : Model PropAtom Var AtomProg W)
    (φ : Formula PropAtom Var AtomProg) (hφ : φ.IsPDL) :
    ∀ w : W, φ.negNNF.Sat M w ↔ ¬ φ.Sat M w := by
  match φ with
  | .var x =>
    exfalso
    have hx : x ∈ (Formula.var x : Formula PropAtom Var AtomProg).vars := by simp
    rw [(Formula.isPDL_def _).mp hφ] at hx
    exact hx
  | .posAtom p =>
    intro w; simp
  | .negAtom p =>
    intro w; simp
  | .or φ₁ φ₂ =>
    rw [Formula.isPDL_or] at hφ
    intro w
    simp [Formula.sat_negNNF_iff_of_isPDL M φ₁ hφ.1 w,
      Formula.sat_negNNF_iff_of_isPDL M φ₂ hφ.2 w, not_or]
  | .and φ₁ φ₂ =>
    rw [Formula.isPDL_and] at hφ
    intro w
    simp [Formula.sat_negNNF_iff_of_isPDL M φ₁ hφ.1 w,
      Formula.sat_negNNF_iff_of_isPDL M φ₂ hφ.2 w, or_iff_not_imp_left]
  | .dia α φ₁ =>
    rw [Formula.isPDL_dia] at hφ
    intro w
    simp [Formula.sat_negNNF_iff_of_isPDL M φ₁ hφ.2]
  | .box α φ₁ =>
    rw [Formula.isPDL_box] at hφ
    intro w
    simp [Formula.sat_negNNF_iff_of_isPDL M φ₁ hφ.2]

/-- On variable-free formulae `φ, ψ ∈ L_PDL`, validity of the repaired syntactic biconditional
`iffSyn` coincides with semantic equivalence. -/
theorem Formula.valid_iffSyn_iff_semEquiv_of_isPDL {φ ψ : Formula PropAtom Var AtomProg}
    (hφ : φ.IsPDL) (hψ : ψ.IsPDL) :
    (φ.iffSyn ψ).Valid.{u, v, w, t} ↔ Formula.SemEquiv.{u, v, w, t} φ ψ := by
  simp only [Formula.valid_def, Formula.semEquiv_def, Formula.sat_iffSyn]
  constructor
  · intro h W M w
    have hw := h W M w
    rw [Formula.sat_negNNF_iff_of_isPDL M φ hφ w,
      Formula.sat_negNNF_iff_of_isPDL M ψ hψ w,
      or_iff_not_imp_left, or_iff_not_imp_left, not_not, not_not] at hw
    exact ⟨hw.1, hw.2⟩
  · intro h W M w
    rw [Formula.sat_negNNF_iff_of_isPDL M φ hφ w,
      Formula.sat_negNNF_iff_of_isPDL M ψ hψ w,
      or_iff_not_imp_left, or_iff_not_imp_left, not_not, not_not]
    exact ⟨(h W M w).mp, (h W M w).mpr⟩

/-- For arbitrary formulae `φ, ψ ∈ L` (including variable-bearing ones), validity of the
true-negation biconditional `iffTrue` coincides with semantic equivalence. -/
theorem Formula.valid_iffTrue_iff_semEquiv (p₀ : PropAtom) (φ ψ : Formula PropAtom Var AtomProg) :
    (Formula.iffTrue p₀ φ ψ).Valid.{u, v, w, t} ↔ Formula.SemEquiv.{u, v, w, t} φ ψ := by
  simp [Formula.valid_def, Formula.semEquiv_def]

/-- In any model where every variable has empty valuation, no formula and its syntactic NNF
negation can be simultaneously satisfied at the same world. Used in `Errata.lean`. -/
theorem Formula.not_sat_and_negNNF_of_valVar_empty (M : Model PropAtom Var AtomProg W)
    (hV : ∀ z : Var, M.val (.inr z) = ∅) (φ : Formula PropAtom Var AtomProg) :
    ∀ w : W, ¬ (φ.Sat M w ∧ φ.negNNF.Sat M w) := by
  match φ with
  | .var x =>
    intro w ⟨h₁, _⟩
    simp [hV x] at h₁
  | .posAtom p =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_posAtom, Formula.sat_posAtom, Formula.sat_negAtom] at h₁ h₂
    exact h₂ h₁
  | .negAtom p =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_negAtom, Formula.sat_posAtom, Formula.sat_negAtom] at h₁ h₂
    exact h₁ h₂
  | .or φ₁ φ₂ =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_or, Formula.sat_or, Formula.sat_and] at h₁ h₂
    rcases h₁ with h | h
    · exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₁ w ⟨h, h₂.1⟩
    · exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₂ w ⟨h, h₂.2⟩
  | .and φ₁ φ₂ =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_and, Formula.sat_and, Formula.sat_or] at h₁ h₂
    rcases h₂ with h | h
    · exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₁ w ⟨h₁.1, h⟩
    · exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₂ w ⟨h₁.2, h⟩
  | .dia α φ₁ =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_dia, Formula.sat_dia, Formula.sat_box] at h₁ h₂
    rcases h₁ with ⟨u, hα, hφ⟩
    exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₁ u ⟨hφ, h₂ u hα⟩
  | .box α φ₁ =>
    intro w ⟨h₁, h₂⟩
    simp only [Formula.negNNF_box, Formula.sat_box, Formula.sat_dia] at h₁ h₂
    rcases h₂ with ⟨u, hα, hφ⟩
    exact Formula.not_sat_and_negNNF_of_valVar_empty M hV φ₁ u ⟨h₁ u hα, hφ⟩

/-! ### Figure 1 (`fig:equivs`): Useful `PDL` equivalences E1--E10 -/

/-- Equivalence E1 (`body-logical-prelims.tex:67`): `[α][β]φ ≡ [α ; β]φ`. -/
theorem equiv_E1 (α β : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.box α (.box β φ)) (.box (α.comp β) φ) := by
  intro W M w
  simp only [Formula.sat_box, Program.rel_comp]
  constructor
  · rintro h v ⟨u, hα, hβ⟩
    exact h u hα v hβ
  · intro h u hα v hβ
    exact h v ⟨u, hα, hβ⟩

/-- Equivalence E2 (`body-logical-prelims.tex:69`): `φ ∧ ψ ≡ ⟨φ?⟩ψ`. -/
theorem equiv_E2 (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (φ.and ψ) (.dia (.test φ) ψ) := by
  intro W M w
  simp only [Formula.sat_and, Formula.sat_dia, Program.rel_test]
  exact ⟨fun ⟨hφ, hψ⟩ => ⟨w, ⟨rfl, hφ⟩, hψ⟩, fun ⟨_, ⟨rfl, hφ⟩, hψ⟩ => ⟨hφ, hψ⟩⟩

/-- Equivalence E3 (`body-logical-prelims.tex:71`): `[α](φ ∧ ψ) ≡ [α]φ ∧ [α]ψ`. -/
theorem equiv_E3 (α : Program PropAtom Var AtomProg) (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.box α (φ.and ψ)) ((Formula.box α φ).and (Formula.box α ψ)) := by
  intro W M w
  simp only [Formula.sat_box, Formula.sat_and]
  constructor
  · intro h
    exact ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩
  · rintro ⟨h₁, h₂⟩ u hu
    exact ⟨h₁ u hu, h₂ u hu⟩

/-- Equivalence E4 (`body-logical-prelims.tex:73`): `[α*]φ ≡ φ ∧ [α][α*]φ`. -/
theorem equiv_E4 (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.box α.star φ) (φ.and (.box α (.box α.star φ))) := by
  intro W M w
  simp only [Formula.sat_box, Formula.sat_and, Program.rel_star]
  constructor
  · intro h
    refine ⟨h w Relation.ReflTransGen.refl, fun u hu v hv => h v (Relation.ReflTransGen.head hu hv)⟩
  · rintro ⟨h₀, hstep⟩ v hv
    rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨u, hu, huv⟩
    · exact h₀
    · exact hstep u hu v huv

/-- Equivalence E5 (`body-logical-prelims.tex:75`): `[⊤?]φ ≡ φ`. -/
theorem equiv_E5 (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.box (.test (.top p₀)) φ) φ := by
  intro W M w
  simp

/-- Equivalence E6 (`body-logical-prelims.tex:77`): `⟨α⟩⟨β⟩φ ≡ ⟨α ; β⟩φ`. -/
theorem equiv_E6 (α β : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.dia α (.dia β φ)) (.dia (α.comp β) φ) := by
  intro W M w
  simp only [Formula.sat_dia, Program.rel_comp]
  constructor
  · rintro ⟨u, hα, v, hβ, hφ⟩
    exact ⟨v, ⟨u, hα, hβ⟩, hφ⟩
  · rintro ⟨v, ⟨u, hα, hβ⟩, hφ⟩
    exact ⟨u, hα, v, hβ, hφ⟩

/-- Equivalence E7 on variable-free `φ ∈ L_PDL` (`body-logical-prelims.tex:79`):
`φ ∨ ψ ≡ [φ̄?]ψ`. -/
theorem equiv_E7_of_isPDL {φ : Formula PropAtom Var AtomProg} (hφ : φ.IsPDL)
    (ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (φ.or ψ) (.box (.test φ.negNNF) ψ) := by
  intro W M w
  simp only [Formula.sat_or, Formula.sat_box, Program.rel_test, and_imp, forall_eq']
  rw [Formula.sat_negNNF_iff_of_isPDL M φ hφ w, or_iff_not_imp_left]

/-- Equivalence E7 repaired for arbitrary `φ, ψ ∈ L` via PDL-definable negation `trueNeg`:
`φ ∨ ψ ≡ [([φ?]⊥)?]ψ`. -/
theorem equiv_E7_trueNeg (p₀ : PropAtom) (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (φ.or ψ) (.box (.test (φ.trueNeg p₀)) ψ) := by
  intro W M w
  simp only [Formula.sat_or, Formula.sat_box, Program.rel_test, Formula.sat_trueNeg, and_imp,
    forall_eq', or_iff_not_imp_left]

/-- Equivalence E8 (`body-logical-prelims.tex:81`): `⟨α⟩(φ ∨ ψ) ≡ ⟨α⟩φ ∨ ⟨α⟩ψ`. -/
theorem equiv_E8 (α : Program PropAtom Var AtomProg) (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.dia α (φ.or ψ)) ((Formula.dia α φ).or (Formula.dia α ψ)) := by
  intro W M w
  simp only [Formula.sat_dia, Formula.sat_or]
  constructor
  · rintro ⟨u, hu, h | h⟩
    · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr ⟨u, hu, h⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨u, hu, Or.inl h⟩
    · exact ⟨u, hu, Or.inr h⟩

/-- Equivalence E9 (`body-logical-prelims.tex:83`): `⟨α*⟩φ ≡ φ ∨ ⟨α⟩⟨α*⟩φ`. -/
theorem equiv_E9 (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.dia α.star φ) (φ.or (.dia α (.dia α.star φ))) := by
  intro W M w
  simp only [Formula.sat_dia, Formula.sat_or, Program.rel_star]
  constructor
  · rintro ⟨v, hv, hφ⟩
    rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨u, hu, huv⟩
    · exact Or.inl hφ
    · exact Or.inr ⟨u, hu, v, huv, hφ⟩
  · rintro (h₀ | ⟨u, hu, v, huv, hφ⟩)
    · exact ⟨w, Relation.ReflTransGen.refl, h₀⟩
    · exact ⟨v, Relation.ReflTransGen.head hu huv, hφ⟩

/-- Repaired Equivalence E10 (`body-logical-prelims.tex:85`; dual of E5): `⟨⊤?⟩φ ≡ φ`.
The literal source text prints `⟨⊥?⟩φ ≡ φ`, which is disproved in `Errata.lean`. -/
theorem equiv_E10_repaired (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.dia (.test (.top p₀)) φ) φ := by
  intro W M w
  simp

/-- Complementary identity for the literal left-hand side of E10: `⟨⊥?⟩φ ≡ ⊥`. -/
theorem equiv_E10_bot (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (.dia (.test (.bot p₀)) φ) (.bot p₀) := by
  intro W M w
  simp

/-- Syntactic validity in `PDL` of Figure 1 equivalence E1 (`body-logical-prelims.tex:67`). -/
theorem valid_E1_pdl {α β : Program PropAtom Var AtomProg} {φ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hβ : β.IsPDL) (hφ : φ.IsPDL) :
    ((Formula.box α (.box β φ)).iffSyn (.box (α.comp β) φ)).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hβ, hφ]) (by simp [hα, hβ, hφ])).mpr
    (equiv_E1 α β φ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E2 (`body-logical-prelims.tex:69`). -/
theorem valid_E2_pdl {φ ψ : Formula PropAtom Var AtomProg} (hφ : φ.IsPDL) (hψ : ψ.IsPDL) :
    ((φ.and ψ).iffSyn (.dia (.test φ) ψ)).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hφ, hψ]) (by simp [hφ, hψ])).mpr
    (equiv_E2 φ ψ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E3 (`body-logical-prelims.tex:71`). -/
theorem valid_E3_pdl {α : Program PropAtom Var AtomProg} {φ ψ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hφ : φ.IsPDL) (hψ : ψ.IsPDL) :
    ((Formula.box α (φ.and ψ)).iffSyn
      ((Formula.box α φ).and (Formula.box α ψ))).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hφ, hψ]) (by simp [hα, hφ, hψ])).mpr
    (equiv_E3 α φ ψ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E4 (`body-logical-prelims.tex:73`). -/
theorem valid_E4_pdl {α : Program PropAtom Var AtomProg} {φ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hφ : φ.IsPDL) :
    ((Formula.box α.star φ).iffSyn (φ.and (.box α (.box α.star φ)))).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hφ]) (by simp [hα, hφ])).mpr
    (equiv_E4 α φ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E5 (`body-logical-prelims.tex:75`). -/
theorem valid_E5_pdl (p₀ : PropAtom) {φ : Formula PropAtom Var AtomProg} (hφ : φ.IsPDL) :
    ((Formula.box (.test (.top p₀)) φ).iffSyn φ).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hφ]) hφ).mpr (equiv_E5 p₀ φ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E6 (`body-logical-prelims.tex:77`). -/
theorem valid_E6_pdl {α β : Program PropAtom Var AtomProg} {φ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hβ : β.IsPDL) (hφ : φ.IsPDL) :
    ((Formula.dia α (.dia β φ)).iffSyn (.dia (α.comp β) φ)).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hβ, hφ]) (by simp [hα, hβ, hφ])).mpr
    (equiv_E6 α β φ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E7 (`body-logical-prelims.tex:79`). -/
theorem valid_E7_pdl {φ ψ : Formula PropAtom Var AtomProg} (hφ : φ.IsPDL) (hψ : ψ.IsPDL) :
    ((φ.or ψ).iffSyn (.box (.test φ.negNNF) ψ)).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hφ, hψ]) (by simp [hφ, hψ])).mpr
    (equiv_E7_of_isPDL hφ ψ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E8 (`body-logical-prelims.tex:81`). -/
theorem valid_E8_pdl {α : Program PropAtom Var AtomProg} {φ ψ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hφ : φ.IsPDL) (hψ : ψ.IsPDL) :
    ((Formula.dia α (φ.or ψ)).iffSyn
      ((Formula.dia α φ).or (Formula.dia α ψ))).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hφ, hψ]) (by simp [hα, hφ, hψ])).mpr
    (equiv_E8 α φ ψ)

/-- Syntactic validity in `PDL` of Figure 1 equivalence E9 (`body-logical-prelims.tex:83`). -/
theorem valid_E9_pdl {α : Program PropAtom Var AtomProg} {φ : Formula PropAtom Var AtomProg}
    (hα : α.IsPDL) (hφ : φ.IsPDL) :
    ((Formula.dia α.star φ).iffSyn (φ.or (.dia α (.dia α.star φ)))).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hα, hφ]) (by simp [hα, hφ])).mpr
    (equiv_E9 α φ)

/-- Syntactic validity in `PDL` of repaired Figure 1 equivalence E10
(`body-logical-prelims.tex:85`). -/
theorem valid_E10_repaired_pdl (p₀ : PropAtom) {φ : Formula PropAtom Var AtomProg} (hφ : φ.IsPDL) :
    ((Formula.dia (.test (.top p₀)) φ).iffSyn φ).Valid.{u, v, w, t} :=
  (Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp [hφ]) hφ).mpr (equiv_E10_repaired p₀ φ)

end Papers.arxiv_2412_04012

end
