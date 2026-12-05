module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_2406_09300.Context

/-!
# Hilbert Calculus for Quasi-Transitive Modal Logics $\mathsf{K} + \mathsf{4}^{\mathsf{X}}$

This module formalizes the Hilbert calculus $\mathsf{K} + \mathsf{4}^{\mathsf{X}}$ from
Section 2 (`\label{sec:prelim}`, lines 132–145), the Kripke frame correspondence for
quasi-transitivity (`\label{fig:frame-cond}`, lines 86–112), the exact equivalence with
`MultiModal.normalLogicClosure` (`PaperLib.Logic.NeighborhoodModal.Syntax`), the Hilbert
invariance of `NestedSequent.form` across nested-sequent algebraic operations, and **Lemma 3**
(`\label{lem:soundnesslemma}`, lines 989–995) of Sonia Marin and Paaras Padhiar,
*"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`).

## Main declarations

- `HilbertProves`, `HilbertEquiv`, `HilbertProves.mono`, `HilbertProves.subst`.
- `quasiTransMultiModalAxioms`, `toMultiModal_mem_normalLogicClosure_of_hilbertProves`,
  `hilbertProves_fromMultiModal_iff`.
- `RelPow`, `IsQuasiTransitive`, `isQuasiTransitive_iff_validOnFrame_ax4`,
  `HilbertProves.validOnFrame`.
- `hilbertEquiv_form_of_formRel`, `hilbertEquiv_form_zero`, `hilbertEquiv_form_singleton_add`,
  `hilbertEquiv_form_add_box`, `hilbertEquiv_form_add`.
- `lem_soundnesslemma` (Lemma 3), `hilbertProves_form_context_and`.

## Source correspondence

- `main.tex`:
  - Introduction & Figure 1 (`\label{fig:frame-cond}`, lines 86–112): `RelPow`,
    `IsQuasiTransitive`, `isQuasiTransitive_iff_validOnFrame_ax4`.
  - Section 2 (`\label{sec:prelim}`, lines 132–145): `HilbertProves`.
  - Section 4 (`\label{lem:soundnesslemma}`, lines 989–995): `lem_soundnesslemma`.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section HilbertCalculus

variable {Atm : Type u}

/-! ### Hilbert Calculus `K + 4^X` -/

/-- Hilbert derivability `K + 4^X ⊢ A` (`main.tex:132-145`). -/
inductive HilbertProves (X : Set ℕ) : Formula Atm → Prop
  /-- Every classical propositional tautology is derivable. -/
  | taut {A : Formula Atm} : A.IsPropTautology → HilbertProves X A
  /-- Distribution axiom `k : □(A ⊃ B) ⊃ (□A ⊃ □B)`. -/
  | axK (A B : Formula Atm) : HilbertProves X ((A.imp B).box.imp (A.box.imp B.box))
  /-- Quasi-transitivity axiom `4^n : ◇^n A ⊃ ◇ A` for `n ∈ X`. -/
  | ax4 {n : ℕ} (hn : n ∈ X) (A : Formula Atm) :
      HilbertProves X ((Formula.diaIter n A).imp (.dia A))
  /-- Modus ponens `mp`. -/
  | mp {A B : Formula Atm} :
      HilbertProves X (A.imp B) → HilbertProves X A → HilbertProves X B
  /-- Necessitation `nec`. -/
  | nec {A : Formula Atm} : HilbertProves X A → HilbertProves X (.box A)

/-- Mutual Hilbert provability `K + 4^X ⊢ A ⊃ B` and `K + 4^X ⊢ B ⊃ A`. -/
@[expose] def HilbertEquiv (X : Set ℕ) (A B : Formula Atm) : Prop :=
  HilbertProves X (A.imp B) ∧ HilbertProves X (B.imp A)

theorem HilbertEquiv.mp {X : Set ℕ} {A B : Formula Atm} (h : HilbertEquiv X A B) :
    HilbertProves X (A.imp B) := h.1

theorem HilbertEquiv.mpr {X : Set ℕ} {A B : Formula Atm} (h : HilbertEquiv X A B) :
    HilbertProves X (B.imp A) := h.2

namespace HilbertProves

/-- Monotonicity of Hilbert derivability in the axiom index set `X`. -/
theorem mono {X Y : Set ℕ} (hXY : X ⊆ Y) {A : Formula Atm}
    (h : HilbertProves X A) : HilbertProves Y A := by
  induction h with
  | taut ht => exact .taut ht
  | axK A B => exact .axK A B
  | ax4 hn A => exact .ax4 (hXY hn) A
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Simultaneous substitution preserves Hilbert derivability. -/
theorem subst {X : Set ℕ} {A : Formula Atm} (h : HilbertProves X A)
    (σ : Atm → Formula Atm) : HilbertProves X (A.subst σ) := by
  induction h with
  | taut ht => exact .taut (ht.subst σ)
  | axK A B =>
    simpa only [Formula.subst_imp, Formula.subst_box] using axK (A.subst σ) (B.subst σ)
  | ax4 hn A =>
    have hdia : ∀ k : ℕ, (Formula.diaIter k A).subst σ = Formula.diaIter k (A.subst σ) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp [Formula.diaIter_succ, ihk]
    simpa only [Formula.subst_imp, Formula.subst_dia, hdia] using ax4 hn (A.subst σ)
  | mp _ _ ih₁ ih₂ =>
    rw [Formula.subst_imp] at ih₁
    exact .mp ih₁ ih₂
  | nec _ ih =>
    simpa only [Formula.subst_box] using nec ih

/-- Reflexivity of implication `K + 4^X ⊢ A ⊃ A`. -/
theorem imp_refl (X : Set ℕ) (A : Formula Atm) : HilbertProves X (A.imp A) :=
  .taut fun v bBox ↦ by simp [Bool.or_comm]

/-- Transitivity of implication in `K + 4^X`. -/
theorem imp_trans {X : Set ℕ} {A B C : Formula Atm}
    (h₁ : HilbertProves X (A.imp B)) (h₂ : HilbertProves X (B.imp C)) :
    HilbertProves X (A.imp C) := by
  have ht : HilbertProves X ((A.imp B).imp ((B.imp C).imp (A.imp C))) := .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> cases C.propEval v bBox <;> rfl
  exact .mp (.mp ht h₁) h₂

/-- Monotonicity of disjunction in `K + 4^X`. -/
theorem or_mono {X : Set ℕ} {A₁ A₂ B₁ B₂ : Formula Atm}
    (hA : HilbertProves X (A₁.imp A₂)) (hB : HilbertProves X (B₁.imp B₂)) :
    HilbertProves X ((A₁.or B₁).imp (A₂.or B₂)) := by
  have ht : HilbertProves X ((A₁.imp A₂).imp ((B₁.imp B₂).imp ((A₁.or B₁).imp (A₂.or B₂)))) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or]
      cases A₁.propEval v bBox <;> cases A₂.propEval v bBox <;>
        cases B₁.propEval v bBox <;> cases B₂.propEval v bBox <;> rfl
  exact .mp (.mp ht hA) hB

/-- Left disjunct introduction `K + 4^X ⊢ A ⊃ (A ∨ B)`. -/
theorem or_intro_left (X : Set ℕ) (A B : Formula Atm) : HilbertProves X (A.imp (A.or B)) :=
  .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_or]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl

/-- Right disjunct introduction `K + 4^X ⊢ B ⊃ (A ∨ B)`. -/
theorem or_intro_right (X : Set ℕ) (A B : Formula Atm) : HilbertProves X (B.imp (A.or B)) :=
  .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_or]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl

/-- Disjunction elimination `K + 4^X ⊢ (A ∨ B) ⊃ C`. -/
theorem or_elim {X : Set ℕ} {A B C : Formula Atm}
    (hA : HilbertProves X (A.imp C)) (hB : HilbertProves X (B.imp C)) :
    HilbertProves X ((A.or B).imp C) := by
  have ht : HilbertProves X ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C))) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or]
      cases A.propEval v bBox <;> cases B.propEval v bBox <;> cases C.propEval v bBox <;> rfl
  exact .mp (.mp ht hA) hB

/-- Monotonicity of `□` in `K + 4^X`: if `⊢ A ⊃ B`, then `⊢ □A ⊃ □B`. -/
theorem box_mono {X : Set ℕ} {A B : Formula Atm}
    (h : HilbertProves X (A.imp B)) : HilbertProves X (A.box.imp B.box) :=
  .mp (.axK A B) (.nec h)

/-- Conjunction introduction under `□`: `K + 4^X ⊢ (□A ∧ □B) ⊃ □(A ∧ B)`. -/
theorem box_and_box_imp (X : Set ℕ) (A B : Formula Atm) :
    HilbertProves X ((A.box.and B.box).imp (A.and B).box) := by
  have ht1 : HilbertProves X (A.imp (B.imp (A.and B))) := .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl
  have h1 : HilbertProves X (A.box.imp (B.box.imp (A.and B).box)) :=
    imp_trans (box_mono ht1) (.axK B (A.and B))
  have ht2 : HilbertProves X
      ((A.box.imp (B.box.imp (A.and B).box)).imp ((A.box.and B.box).imp (A.and B).box)) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_box]
      cases bBox A <;> cases bBox B <;> cases bBox (A.and B) <;> rfl
  exact .mp ht2 h1

/-- Monotonicity of `◇` in `K + 4^X`: if `⊢ A ⊃ B`, then `⊢ ◇A ⊃ ◇B`. -/
theorem dia_mono {X : Set ℕ} {A B : Formula Atm}
    (h : HilbertProves X (A.imp B)) : HilbertProves X (A.dia.imp B.dia) := by
  have hneg : HilbertProves X (B.neg.imp A.neg) := by
    have ht : HilbertProves X ((A.imp B).imp (B.neg.imp A.neg)) := .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg]
      cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl
    exact .mp ht h
  have hbox := box_mono hneg
  have ht2 : HilbertProves X ((B.neg.box.imp A.neg.box).imp (A.dia.imp B.dia)) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_box, Formula.propEval_dia]
      cases bBox B.neg <;> cases bBox A.neg <;> rfl
  exact .mp ht2 hbox

/-- Monotonicity of `◇^k` in `K + 4^X`. -/
theorem diaIter_mono {X : Set ℕ} (k : ℕ) {A B : Formula Atm}
    (h : HilbertProves X (A.imp B)) :
    HilbertProves X ((Formula.diaIter k A).imp (Formula.diaIter k B)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact dia_mono ih

/-- Modal distribution over disjunction: `K + 4^X ⊢ □(A ∨ B) ⊃ (◇A ∨ □B)`. -/
theorem box_or_imp_dia_or_box (X : Set ℕ) (A B : Formula Atm) :
    HilbertProves X ((A.or B).box.imp (A.dia.or B.box)) := by
  have ht1 : HilbertProves X (A.neg.imp ((A.or B).imp B)) := .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_or]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl
  have h1 : HilbertProves X (A.neg.box.imp ((A.or B).box.imp B.box)) :=
    imp_trans (box_mono ht1) (.axK (A.or B) B)
  have ht2 : HilbertProves X
      ((A.neg.box.imp ((A.or B).box.imp B.box)).imp ((A.or B).box.imp (A.dia.or B.box))) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_box, Formula.propEval_dia,
        Formula.propEval_or]
      cases bBox A.neg <;> cases bBox (A.or B) <;> cases bBox B <;> rfl
  exact .mp ht2 h1

/-- Modal `◇`-elimination step: `K + 4^X ⊢ (◇A ∨ □(A ∨ B)) ⊃ (◇A ∨ □B)`. -/
theorem dia_or_box_or_imp (X : Set ℕ) (A B : Formula Atm) :
    HilbertProves X ((A.dia.or (A.or B).box).imp (A.dia.or B.box)) := by
  have h1 := box_or_imp_dia_or_box X A B
  have ht : HilbertProves X
      (((A.or B).box.imp (A.dia.or B.box)).imp ((A.dia.or (A.or B).box).imp (A.dia.or B.box))) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_dia,
        Formula.propEval_box]
      cases bBox A.neg <;> cases bBox (A.or B) <;> cases bBox B <;> rfl
  exact .mp ht h1

end HilbertProves

namespace HilbertEquiv

theorem refl (X : Set ℕ) (A : Formula Atm) : HilbertEquiv X A A :=
  ⟨HilbertProves.imp_refl X A, HilbertProves.imp_refl X A⟩

theorem symm {X : Set ℕ} {A B : Formula Atm} (h : HilbertEquiv X A B) : HilbertEquiv X B A :=
  ⟨h.2, h.1⟩

theorem trans {X : Set ℕ} {A B C : Formula Atm}
    (h₁ : HilbertEquiv X A B) (h₂ : HilbertEquiv X B C) : HilbertEquiv X A C :=
  ⟨HilbertProves.imp_trans h₁.1 h₂.1, HilbertProves.imp_trans h₂.2 h₁.2⟩

theorem or_congr {X : Set ℕ} {A₁ A₂ B₁ B₂ : Formula Atm}
    (hA : HilbertEquiv X A₁ A₂) (hB : HilbertEquiv X B₁ B₂) :
    HilbertEquiv X (A₁.or B₁) (A₂.or B₂) :=
  ⟨HilbertProves.or_mono hA.1 hB.1, HilbertProves.or_mono hA.2 hB.2⟩

theorem box_congr {X : Set ℕ} {A B : Formula Atm}
    (h : HilbertEquiv X A B) : HilbertEquiv X A.box B.box :=
  ⟨HilbertProves.box_mono h.1, HilbertProves.box_mono h.2⟩

end HilbertEquiv

/-! ### Equivalence with `MultiModal.normalLogicClosure` -/

section MultiModalBridge

/-- Iterated modal possibility `◇^n φ` in `MultiModal.Formula Unit Atm`. -/
def multiDiaIter : ℕ → MultiModal.Formula Unit Atm → MultiModal.Formula Unit Atm
  | 0, φ => φ
  | n + 1, φ => MultiModal.Formula.dia () (multiDiaIter n φ)

@[simp] theorem multiDiaIter_zero (φ : MultiModal.Formula Unit Atm) : multiDiaIter 0 φ = φ := by
  simp [multiDiaIter]
@[simp] theorem multiDiaIter_succ (n : ℕ) (φ : MultiModal.Formula Unit Atm) :
    multiDiaIter (n + 1) φ = MultiModal.Formula.dia () (multiDiaIter n φ) := by
  simp [multiDiaIter]

@[simp] theorem toMultiModal_diaIter (n : ℕ) (A : Formula Atm) :
    (Formula.diaIter n A).toMultiModal = multiDiaIter n A.toMultiModal := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Formula.diaIter_succ, multiDiaIter_succ, ih]

@[simp] theorem fromMultiModal_multiDiaIter [Inhabited Atm] (n : ℕ)
    (φ : MultiModal.Formula Unit Atm) :
    Formula.fromMultiModal (multiDiaIter n φ) = Formula.diaIter n (Formula.fromMultiModal φ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [multiDiaIter_succ, Formula.diaIter_succ, ih]

/-- Quasi-transitivity axiom schemas `4^X` in `MultiModal.Formula Unit Atm`. -/
def quasiTransMultiModalAxioms (X : Set ℕ) : Set (MultiModal.Formula Unit Atm) :=
  {φ | ∃ n ∈ X, ∃ ψ : MultiModal.Formula Unit Atm, φ = (multiDiaIter n ψ).imp (multiDiaIter 1 ψ)}

private def toMultiModalNNF : Formula Atm → MultiModal.Formula Unit Atm
  | .var p => .var p
  | .negVar p => .neg (.var p)
  | .and A B => .and (toMultiModalNNF A) (toMultiModalNNF B)
  | .or A B => (toMultiModalNNF A).or (toMultiModalNNF B)
  | .box A => .box () A.toMultiModal
  | .dia A => .neg (.box () A.neg.toMultiModal)

private theorem toMultiModalNNF_isPropTautology {A : Formula Atm} (h : A.IsPropTautology) :
    (toMultiModalNNF A).IsPropositionalTautology := by
  classical
  intro v
  let vBool : Atm → Bool := fun p ↦ decide (v (.var p))
  let bBox : Formula Atm → Bool := fun C ↦ decide (v (.box () C.toMultiModal))
  have heval : ∀ B : Formula Atm,
      (toMultiModalNNF B).propEval v ↔ B.propEval vBool bBox = true := by
    intro B
    induction B with
    | var p => simp [toMultiModalNNF, vBool]
    | negVar p => simp [toMultiModalNNF, vBool]
    | and B C ihB ihC => simp [toMultiModalNNF, ihB, ihC]
    | or B C ihB ihC => simp [toMultiModalNNF, ihB, ihC]
    | box B _ => simp [toMultiModalNNF, bBox]
    | dia B _ => simp [toMultiModalNNF, bBox]
  exact (heval A).mpr (h vBool bBox)

private theorem toMultiModal_neg_iff {Λ : Set (MultiModal.Formula Unit Atm)}
    (hΛ : MultiModal.IsNormalLogic Λ) (A : Formula Atm) :
    (A.neg.toMultiModal.iff A.toMultiModal.neg) ∈ Λ := by
  induction A with
  | var p | negVar p =>
    exact hΛ.taut _ fun v ↦ by simp
  | and A B ihA ihB =>
    have ht : ((A.neg.toMultiModal.iff A.toMultiModal.neg).imp
        ((B.neg.toMultiModal.iff B.toMultiModal.neg).imp
          (((A.and B).neg.toMultiModal).iff ((A.and B).toMultiModal.neg)))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    exact hΛ.mp ihB (hΛ.mp ihA ht)
  | or A B ihA ihB =>
    have ht : ((A.neg.toMultiModal.iff A.toMultiModal.neg).imp
        ((B.neg.toMultiModal.iff B.toMultiModal.neg).imp
          (((A.or B).neg.toMultiModal).iff ((A.or B).toMultiModal.neg)))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    exact hΛ.mp ihB (hΛ.mp ihA ht)
  | box A ihA =>
    have ht1 : ((A.neg.toMultiModal.iff A.toMultiModal.neg).imp
        (A.neg.toMultiModal.neg.iff A.toMultiModal)) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    have hnn := hΛ.mp ihA ht1
    have hbox := hΛ.mem_iff_intro
      (hΛ.mem_box_mono () (hΛ.mem_iff_left hnn))
      (hΛ.mem_box_mono () (hΛ.mem_iff_right hnn))
    have ht2 : (((MultiModal.Formula.box () A.neg.toMultiModal.neg).iff
          (MultiModal.Formula.box () A.toMultiModal)).imp
        (((A.box).neg.toMultiModal).iff ((A.box).toMultiModal.neg))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp [MultiModal.Formula.dia_def]; tauto
    exact hΛ.mp hbox ht2
  | dia A ihA =>
    have hbox := hΛ.mem_iff_intro
      (hΛ.mem_box_mono () (hΛ.mem_iff_left ihA))
      (hΛ.mem_box_mono () (hΛ.mem_iff_right ihA))
    have ht : (((MultiModal.Formula.box () A.neg.toMultiModal).iff
          (MultiModal.Formula.box () A.toMultiModal.neg)).imp
        (((A.dia).neg.toMultiModal).iff ((A.dia).toMultiModal.neg))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp [MultiModal.Formula.dia_def]
    exact hΛ.mp hbox ht

private theorem toMultiModal_iff_toMultiModalNNF {Λ : Set (MultiModal.Formula Unit Atm)}
    (hΛ : MultiModal.IsNormalLogic Λ) (A : Formula Atm) :
    (A.toMultiModal.iff (toMultiModalNNF A)) ∈ Λ := by
  induction A with
  | var p | negVar p | box _ =>
    exact hΛ.taut _ fun v ↦ by simp [toMultiModalNNF]
  | and A B ihA ihB =>
    have ht : ((A.toMultiModal.iff (toMultiModalNNF A)).imp
        ((B.toMultiModal.iff (toMultiModalNNF B)).imp
          ((A.toMultiModal.and B.toMultiModal).iff
            ((toMultiModalNNF A).and (toMultiModalNNF B))))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    exact hΛ.mp ihB (hΛ.mp ihA ht)
  | or A B ihA ihB =>
    have ht : ((A.toMultiModal.iff (toMultiModalNNF A)).imp
        ((B.toMultiModal.iff (toMultiModalNNF B)).imp
          ((A.toMultiModal.or B.toMultiModal).iff
            ((toMultiModalNNF A).or (toMultiModalNNF B))))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    exact hΛ.mp ihB (hΛ.mp ihA ht)
  | dia A _ =>
    have hneg := toMultiModal_neg_iff hΛ A
    have hbox : ((MultiModal.Formula.box () A.neg.toMultiModal).iff
        (MultiModal.Formula.box () A.toMultiModal.neg)) ∈ Λ :=
      hΛ.mem_iff_intro
        (hΛ.mem_box_mono () (hΛ.mem_iff_left hneg))
        (hΛ.mem_box_mono () (hΛ.mem_iff_right hneg))
    have ht : (((MultiModal.Formula.box () A.neg.toMultiModal).iff
          (MultiModal.Formula.box () A.toMultiModal.neg)).imp
        ((MultiModal.Formula.dia () A.toMultiModal).iff
          (MultiModal.Formula.neg (MultiModal.Formula.box () A.neg.toMultiModal)))) ∈ Λ :=
      hΛ.taut _ fun v ↦ by simp; tauto
    simpa [toMultiModalNNF] using hΛ.mp hbox ht

private theorem toMultiModal_imp_iff {Λ : Set (MultiModal.Formula Unit Atm)}
    (hΛ : MultiModal.IsNormalLogic Λ) (A B : Formula Atm) :
    ((A.imp B).toMultiModal.iff (A.toMultiModal.imp B.toMultiModal)) ∈ Λ := by
  have hneg := toMultiModal_neg_iff hΛ A
  have ht : ((A.neg.toMultiModal.iff A.toMultiModal.neg).imp
      (((A.imp B).toMultiModal).iff (A.toMultiModal.imp B.toMultiModal))) ∈ Λ :=
    hΛ.taut _ fun v ↦ by simp [Formula.imp_def]; tauto
  exact hΛ.mp hneg ht

private theorem fromMultiModal_isPropTautology [Inhabited Atm] {φ : MultiModal.Formula Unit Atm}
    (h : φ.IsPropositionalTautology) : (Formula.fromMultiModal φ).IsPropTautology := by
  intro v bBox
  let vProp : MultiModal.Formula Unit Atm → Prop := fun ψ ↦
    match ψ with
    | .var p => v p = true
    | .box _ χ => bBox (Formula.fromMultiModal χ) = true
    | _ => False
  have heval : ∀ ψ : MultiModal.Formula Unit Atm,
      (Formula.fromMultiModal ψ).propEval v bBox = true ↔ ψ.propEval vProp := by
    intro ψ
    induction ψ with
    | bot => simp [vProp]
    | var p => simp [vProp]
    | neg ψ ih =>
      simp only [Formula.fromMultiModal_neg, Formula.propEval_neg,
        MultiModal.Formula.propEval_neg, Bool.not_eq_true']
      rw [← Bool.not_eq_true, ih]
    | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
    | box i ψ _ => cases i; simp [vProp]
  exact (heval φ).mpr (h vProp)

/-- Every Hilbert theorem of `K + 4^X` embeds into `MultiModal.normalLogicClosure`. -/
theorem toMultiModal_mem_normalLogicClosure_of_hilbertProves {X : Set ℕ} {A : Formula Atm}
    (h : HilbertProves X A) :
    A.toMultiModal ∈ MultiModal.normalLogicClosure (quasiTransMultiModalAxioms X) := by
  let Λ : Set (MultiModal.Formula Unit Atm) :=
    MultiModal.normalLogicClosure (quasiTransMultiModalAxioms X)
  have hnorm : MultiModal.IsNormalLogic Λ :=
    MultiModal.isNormalLogic_normalLogicClosure (quasiTransMultiModalAxioms X)
  induction h with
  | taut ht =>
    have hnnf := hnorm.taut _ (toMultiModalNNF_isPropTautology ht)
    exact hnorm.mp hnnf (hnorm.mem_iff_right (toMultiModal_iff_toMultiModalNNF hnorm _))
  | axK A B =>
    have hk := hnorm.k_axiom () A.toMultiModal B.toMultiModal
    have h1 := toMultiModal_imp_iff hnorm A B
    have hbox := hnorm.mem_iff_intro
      (hnorm.mem_box_mono () (hnorm.mem_iff_left h1))
      (hnorm.mem_box_mono () (hnorm.mem_iff_right h1))
    have h2 := toMultiModal_imp_iff hnorm A.box B.box
    have h3 := toMultiModal_imp_iff hnorm (A.imp B).box (A.box.imp B.box)
    have ht : (((A.imp B).box.toMultiModal.iff (MultiModal.Formula.box ()
          (A.toMultiModal.imp B.toMultiModal))).imp
        (((A.box.imp B.box).toMultiModal.iff
          (A.box.toMultiModal.imp B.box.toMultiModal)).imp
          (((((A.imp B).box.imp (A.box.imp B.box)).toMultiModal).iff
            ((A.imp B).box.toMultiModal.imp (A.box.imp B.box).toMultiModal)).imp
            ((MultiModal.Formula.axiomK () A.toMultiModal B.toMultiModal).imp
              (((A.imp B).box.imp (A.box.imp B.box)).toMultiModal))))) ∈ Λ :=
      hnorm.taut _ fun v ↦ by simp [MultiModal.Formula.axiomK_def]; tauto
    exact hnorm.mp hk (hnorm.mp h3 (hnorm.mp h2 (hnorm.mp hbox ht)))
  | @ax4 n hn A =>
    have hgen : ((multiDiaIter n A.toMultiModal).imp (multiDiaIter 1 A.toMultiModal)) ∈ Λ :=
      MultiModal.subset_normalLogicClosure _ ⟨n, hn, A.toMultiModal, rfl⟩
    have hiff := toMultiModal_imp_iff hnorm (Formula.diaIter n A) (Formula.dia A)
    have ht : (((Formula.diaIter n A).imp (Formula.dia A)).toMultiModal.iff
        ((Formula.diaIter n A).toMultiModal.imp (Formula.dia A).toMultiModal)).imp
        (((multiDiaIter n A.toMultiModal).imp (multiDiaIter 1 A.toMultiModal)).imp
          (((Formula.diaIter n A).imp (Formula.dia A)).toMultiModal)) ∈ Λ :=
      hnorm.taut _ fun v ↦ by simp [multiDiaIter]; tauto
    exact hnorm.mp hgen (hnorm.mp hiff ht)
  | @mp A B _ _ ih₁ ih₂ =>
    have hiff := toMultiModal_imp_iff hnorm A B
    exact hnorm.mp ih₂ (hnorm.mp ih₁ (hnorm.mem_iff_left hiff))
  | nec _ ih =>
    simpa [Λ] using hnorm.nec () ih

/-- Exact equivalence between `HilbertProves X` and `MultiModal.normalLogicClosure`
(`PaperLib.Logic.NeighborhoodModal.Syntax`). -/
theorem hilbertProves_fromMultiModal_iff [Inhabited Atm] (X : Set ℕ)
    (φ : MultiModal.Formula Unit Atm) :
    HilbertProves X (Formula.fromMultiModal φ) ↔
      φ ∈ MultiModal.normalLogicClosure (quasiTransMultiModalAxioms X) := by
  constructor
  · intro h
    let Λ : Set (MultiModal.Formula Unit Atm) :=
      MultiModal.normalLogicClosure (quasiTransMultiModalAxioms X)
    have hnorm : MultiModal.IsNormalLogic Λ :=
      MultiModal.isNormalLogic_normalLogicClosure (quasiTransMultiModalAxioms X)
    have h1 : (Formula.fromMultiModal φ).toMultiModal ∈ Λ :=
      toMultiModal_mem_normalLogicClosure_of_hilbertProves h
    have hiff : ∀ ψ : MultiModal.Formula Unit Atm,
        ((Formula.fromMultiModal ψ).toMultiModal.iff ψ) ∈ Λ := by
      intro ψ
      induction ψ with
      | bot =>
        exact hnorm.taut _ fun v ↦ by simp [Formula.bot_def]
      | var p =>
        exact hnorm.taut _ fun v ↦ by simp
      | neg ψ ih =>
        have hneg := toMultiModal_neg_iff hnorm (Formula.fromMultiModal ψ)
        have ht : ((Formula.fromMultiModal ψ).toMultiModal.iff ψ).imp
            ((Formula.fromMultiModal ψ).toMultiModal.neg.iff ψ.neg) ∈ Λ :=
          hnorm.taut _ fun v ↦ by simp; tauto
        have hstep1 := hnorm.mp ih ht
        have ht2 : ((Formula.fromMultiModal ψ).neg.toMultiModal.iff
              (Formula.fromMultiModal ψ).toMultiModal.neg).imp
            (((Formula.fromMultiModal ψ).toMultiModal.neg.iff ψ.neg).imp
              ((Formula.fromMultiModal ψ).neg.toMultiModal.iff ψ.neg)) ∈ Λ :=
          hnorm.taut _ fun v ↦ by simp; tauto
        simpa [Formula.fromMultiModal_neg] using hnorm.mp hstep1 (hnorm.mp hneg ht2)
      | and ψ χ ih₁ ih₂ =>
        have ht : ((Formula.fromMultiModal ψ).toMultiModal.iff ψ).imp
            (((Formula.fromMultiModal χ).toMultiModal.iff χ).imp
              (((Formula.fromMultiModal ψ).and (Formula.fromMultiModal χ)).toMultiModal.iff
                (ψ.and χ))) ∈ Λ :=
          hnorm.taut _ fun v ↦ by simp; tauto
        simpa [Formula.fromMultiModal_and] using hnorm.mp ih₂ (hnorm.mp ih₁ ht)
      | box i ψ ih =>
        cases i
        have hbox := hnorm.mem_iff_intro
          (hnorm.mem_box_mono () (hnorm.mem_iff_left ih))
          (hnorm.mem_box_mono () (hnorm.mem_iff_right ih))
        simpa [Formula.fromMultiModal_box] using hbox
    exact hnorm.mp h1 (hnorm.mem_iff_left (hiff φ))
  · intro h
    let Λ : Set (MultiModal.Formula Unit Atm) := {ψ | HilbertProves X (Formula.fromMultiModal ψ)}
    have hΛ : MultiModal.IsNormalLogic Λ := by
      refine ⟨fun ψ ht ↦ .taut (fromMultiModal_isPropTautology ht),
        fun i ψ χ ↦ ?_,
        fun {ψ χ} hψ himp ↦ ?_,
        fun i ψ hψ ↦ ?_,
        fun {ψ} hψ σ ↦ ?_⟩
      · cases i
        simpa [Λ, MultiModal.Formula.axiomK_def, Formula.imp_def, MultiModal.Formula.imp_def,
          MultiModal.Formula.or_def] using HilbertProves.axK (Formula.fromMultiModal ψ)
            (Formula.fromMultiModal χ)
      · have himp' :
            HilbertProves X ((Formula.fromMultiModal ψ).imp (Formula.fromMultiModal χ)) := by
          simpa [Λ, Formula.imp_def, MultiModal.Formula.imp_def, MultiModal.Formula.or_def]
            using himp
        exact .mp himp' hψ
      · cases i
        simpa [Λ] using HilbertProves.nec hψ
      · let τ : Atm → Formula Atm := fun p ↦ Formula.fromMultiModal (σ p)
        have hsub_equiv : ∀ χ : MultiModal.Formula Unit Atm,
            HilbertEquiv X (Formula.fromMultiModal (χ.subst σ))
              ((Formula.fromMultiModal χ).subst τ) := by
          intro χ
          induction χ with
          | bot =>
            refine ⟨.taut fun v bBox ↦ ?_, .taut fun v bBox ↦ ?_⟩ <;>
              simp [Formula.bot_def]
          | var p => exact HilbertEquiv.refl X _
          | neg χ ih =>
            refine ⟨?_, ?_⟩
            · have ht : HilbertProves X
                  ((((Formula.fromMultiModal χ).subst τ).imp
                      (Formula.fromMultiModal (χ.subst σ))).imp
                    ((Formula.fromMultiModal (χ.subst σ)).neg.imp
                      ((Formula.fromMultiModal χ).subst τ).neg)) :=
                .taut fun v bBox ↦ by
                  simp only [Formula.propEval_imp, Formula.propEval_neg]
                  cases (Formula.fromMultiModal (χ.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ).subst τ).propEval v bBox <;> rfl
              simpa using HilbertProves.mp ht ih.2
            · have ht : HilbertProves X
                  (((Formula.fromMultiModal (χ.subst σ)).imp
                      ((Formula.fromMultiModal χ).subst τ)).imp
                    (((Formula.fromMultiModal χ).subst τ).neg.imp
                      (Formula.fromMultiModal (χ.subst σ)).neg)) :=
                .taut fun v bBox ↦ by
                  simp only [Formula.propEval_imp, Formula.propEval_neg]
                  cases (Formula.fromMultiModal (χ.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ).subst τ).propEval v bBox <;> rfl
              simpa using HilbertProves.mp ht ih.1
          | and χ₁ χ₂ ih₁ ih₂ =>
            refine ⟨?_, ?_⟩
            · have ht : HilbertProves X
                  (((Formula.fromMultiModal (χ₁.subst σ)).imp
                      ((Formula.fromMultiModal χ₁).subst τ)).imp
                    (((Formula.fromMultiModal (χ₂.subst σ)).imp
                        ((Formula.fromMultiModal χ₂).subst τ)).imp
                      ((Formula.fromMultiModal ((χ₁.and χ₂).subst σ)).imp
                        ((Formula.fromMultiModal (χ₁.and χ₂)).subst τ)))) :=
                .taut fun v bBox ↦ by
                  simp only [MultiModal.Formula.subst_and, Formula.fromMultiModal_and,
                    Formula.subst_and, Formula.propEval_imp, Formula.propEval_and]
                  cases (Formula.fromMultiModal (χ₁.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ₁).subst τ).propEval v bBox <;>
                    cases (Formula.fromMultiModal (χ₂.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ₂).subst τ).propEval v bBox <;> rfl
              exact HilbertProves.mp (HilbertProves.mp ht ih₁.1) ih₂.1
            · have ht : HilbertProves X
                  ((((Formula.fromMultiModal χ₁).subst τ).imp
                      (Formula.fromMultiModal (χ₁.subst σ))).imp
                    ((((Formula.fromMultiModal χ₂).subst τ).imp
                        (Formula.fromMultiModal (χ₂.subst σ))).imp
                      (((Formula.fromMultiModal (χ₁.and χ₂)).subst τ).imp
                        (Formula.fromMultiModal ((χ₁.and χ₂).subst σ))))) :=
                .taut fun v bBox ↦ by
                  simp only [MultiModal.Formula.subst_and, Formula.fromMultiModal_and,
                    Formula.subst_and, Formula.propEval_imp, Formula.propEval_and]
                  cases (Formula.fromMultiModal (χ₁.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ₁).subst τ).propEval v bBox <;>
                    cases (Formula.fromMultiModal (χ₂.subst σ)).propEval v bBox <;>
                    cases ((Formula.fromMultiModal χ₂).subst τ).propEval v bBox <;> rfl
              exact HilbertProves.mp (HilbertProves.mp ht ih₁.2) ih₂.2
          | box i χ ih =>
            cases i
            simpa using HilbertEquiv.box_congr ih
        exact HilbertProves.mp (hsub_equiv ψ).2 (HilbertProves.subst hψ τ)
    refine MultiModal.normalLogicClosure_minimal ?_ hΛ h
    rintro _ ⟨n, hn, ψ, rfl⟩
    dsimp [Λ]
    simpa [Formula.imp_def, MultiModal.Formula.imp_def, MultiModal.Formula.or_def,
      multiDiaIter_succ] using HilbertProves.ax4 hn (Formula.fromMultiModal ψ)

end MultiModalBridge

/-! ### Kripke Frame Correspondence for Quasi-Transitivity (`fig:frame-cond`) -/

section FrameCorrespondence

/-- `n`-step relational composition `u R^n w` on a Kripke frame `(W, R)`. -/
def RelPow {W : Type*} : ℕ → SetRel W W → W → W → Prop
  | 0, _, u, w => u = w
  | n + 1, R, u, w => ∃ v : W, (u, v) ∈ R ∧ RelPow n R v w

/-- Quasi-transitivity frame condition `∀ u w, u R^n w → u R w` (`fig:frame-cond`, right). -/
def IsQuasiTransitive {W : Type*} (n : ℕ) (R : SetRel W W) : Prop :=
  ∀ u w : W, RelPow n R u w → (u, w) ∈ R

private theorem satisfies_diaIter_iff {W : Type*} (R : SetRel W W) (V : Atm → Set W) (u : W)
    (n : ℕ) (A : Formula Atm) :
    (Formula.diaIter n A).toModalFormula.Satisfies R V u ↔
      ∃ w : W, RelPow n R u w ∧ A.toModalFormula.Satisfies R V w := by
  induction n generalizing u with
  | zero =>
    simp [RelPow]
  | succ n ih =>
    simp only [Formula.diaIter_succ, Formula.toModalFormula_dia, ModalFormula.satisfies_dia,
      RelPow, ih]
    constructor
    · rintro ⟨v, huv, w, hvw, hw⟩
      exact ⟨w, ⟨v, huv, hvw⟩, hw⟩
    · rintro ⟨w, ⟨v, huv, hvw⟩, hw⟩
      exact ⟨v, huv, w, hvw, hw⟩

/-- Frame correspondence (`fig:frame-cond`): `4^n : ◇^n p ⊃ ◇ p` is valid on `(W, R)` iff `R`
is `n`-quasi-transitive (`∀ u w, u R^n w → u R w`). -/
theorem isQuasiTransitive_iff_validOnFrame_ax4 {W : Type*} (R : SetRel W W) (n : ℕ) (p : Atm) :
    IsQuasiTransitive n R ↔
      ((Formula.diaIter n (.var p)).imp (.dia (.var p))).toModalFormula.ValidOnFrame R := by
  constructor
  · intro hqt V u
    simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
      Formula.satisfies_toModalFormula_neg, satisfies_diaIter_iff, Formula.toModalFormula_dia,
      ModalFormula.satisfies_dia, Formula.toModalFormula_var, ModalFormula.satisfies_var]
    by_cases h : ∃ w, RelPow n R u w ∧ w ∈ V p
    · rcases h with ⟨w, huw, hw⟩
      exact Or.inr ⟨w, hqt u w huw, hw⟩
    · exact Or.inl h
  · intro hval u w huw
    have hinst := hval (fun _ ↦ {x : W | x = w}) u
    simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
      Formula.satisfies_toModalFormula_neg, satisfies_diaIter_iff, Formula.toModalFormula_dia,
      ModalFormula.satisfies_dia, Formula.toModalFormula_var, ModalFormula.satisfies_var,
      Set.mem_ofPred_eq] at hinst
    rcases hinst with hno | ⟨v, huv, rfl⟩
    · exfalso
      exact hno ⟨w, huw, rfl⟩
    · exact huv

private theorem propEval_iff_satisfies {W : Type*} (R : SetRel W W) (V : Atm → Set W) (u : W)
    (A : Formula Atm) :
    A.toModalFormula.Satisfies R V u ↔
      A.propEval (fun p ↦ by classical exact decide (u ∈ V p))
        (fun B ↦ by classical exact decide (∀ v, (u, v) ∈ R → B.toModalFormula.Satisfies R V v)) =
          true := by
  classical
  induction A with
  | var p => simp
  | negVar p => simp
  | and A B ihA ihB => simp [ihA, ihB]
  | or A B ihA ihB => simp [ihA, ihB]
  | box A _ => simp
  | dia A _ =>
    simp only [Formula.toModalFormula_dia, ModalFormula.satisfies_dia, Formula.propEval_dia]
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    simp [Formula.satisfies_toModalFormula_neg]

/-- Kripke frame soundness of `HilbertProves X`: every theorem of `K + 4^X` is valid on every
frame `(W, R)` satisfying `IsQuasiTransitive n R` for all `n ∈ X`. -/
theorem HilbertProves.validOnFrame {W : Type*} {R : SetRel W W} {X : Set ℕ}
    (hR : ∀ n ∈ X, IsQuasiTransitive n R) {A : Formula Atm} (h : HilbertProves X A) :
    A.toModalFormula.ValidOnFrame R := by
  induction h with
  | taut ht =>
    intro V u
    rw [propEval_iff_satisfies]
    exact ht _ _
  | axK A B =>
    intro V u
    simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
      Formula.satisfies_toModalFormula_neg, Formula.toModalFormula_box, ModalFormula.satisfies_box]
    by_cases h1 : ∀ v, (u, v) ∈ R →
        ¬ A.toModalFormula.Satisfies R V v ∨ B.toModalFormula.Satisfies R V v
    · right
      by_cases h2 : ∀ v, (u, v) ∈ R → A.toModalFormula.Satisfies R V v
      · right; intro v huv; exact (h1 v huv).resolve_left (not_not.mpr (h2 v huv))
      · left; exact h2
    · left; exact h1
  | @ax4 n hn A =>
    intro V u
    simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
      Formula.satisfies_toModalFormula_neg, satisfies_diaIter_iff, Formula.toModalFormula_dia,
      ModalFormula.satisfies_dia]
    by_cases h : ∃ w, RelPow n R u w ∧ A.toModalFormula.Satisfies R V w
    · rcases h with ⟨w, huw, hw⟩
      exact Or.inr ⟨w, hR n hn u w huw, hw⟩
    · exact Or.inl h
  | @mp A B _ _ ih₁ ih₂ =>
    intro V u
    have h1 := ih₁ V u
    have h2 := ih₂ V u
    simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
      Formula.satisfies_toModalFormula_neg] at h1
    exact h1.resolve_left (not_not.mpr h2)
  | nec _ ih =>
    intro V u v _
    exact ih V v

end FrameCorrespondence

/-! ### Hilbert Invariance of `NestedSequent.form` and Lemma 3 -/

section FormSoundness

variable [Inhabited Atm]

private def rawFormulaListForm : List (Formula Atm) → Formula Atm
  | [] => Formula.bot
  | A :: fs => A.or (rawFormulaListForm fs)

private def rawBoxListForm : List (RawSequent Atm) → Formula Atm
  | [] => Formula.bot
  | b :: bs => (rawBoxListForm bs).or (NestedSequent.rawForm b).box

private theorem rawForm_mk_nil_eq (bs : List (RawSequent Atm)) :
    NestedSequent.rawForm (.mk [] bs) = rawBoxListForm bs := by
  induction bs with
  | nil => rw [NestedSequent.rawForm_def]; rfl
  | cons b bs ih => rw [NestedSequent.rawForm_def]; simp [rawBoxListForm, ih]

private theorem rawForm_hilbertEquiv_split (X : Set ℕ) :
    (r : RawSequent Atm) →
      HilbertEquiv X (NestedSequent.rawForm r)
        ((rawFormulaListForm r.formulas).or (rawBoxListForm r.boxes))
  | .mk [] bs => by
    rw [rawForm_mk_nil_eq]
    simp only [rawFormulaListForm, RawSequent.formulas, RawSequent.boxes]
    exact ⟨.taut fun v bBox ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
        cases (rawBoxListForm bs).propEval v bBox <;> rfl,
      .taut fun v bBox ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
        cases (rawBoxListForm bs).propEval v bBox <;> rfl⟩
  | .mk (A :: fs) bs => by
    have ih := rawForm_hilbertEquiv_split X (.mk fs bs)
    have hstep := HilbertEquiv.or_congr (HilbertEquiv.refl X A) ih
    have hassoc : HilbertEquiv X
        (A.or ((rawFormulaListForm fs).or (rawBoxListForm bs)))
        ((A.or (rawFormulaListForm fs)).or (rawBoxListForm bs)) :=
      ⟨.taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases A.propEval v bBox <;> cases (rawFormulaListForm fs).propEval v bBox <;>
            cases (rawBoxListForm bs).propEval v bBox <;> rfl,
       .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases A.propEval v bBox <;> cases (rawFormulaListForm fs).propEval v bBox <;>
            cases (rawBoxListForm bs).propEval v bBox <;> rfl⟩
    rw [NestedSequent.rawForm_def]
    exact HilbertEquiv.trans hstep hassoc

private theorem rawFormulaListForm_hilbertEquiv_of_perm (X : Set ℕ)
    {f₁ f₂ : List (Formula Atm)} (h : List.Perm f₁ f₂) :
    HilbertEquiv X (rawFormulaListForm f₁) (rawFormulaListForm f₂) := by
  induction h with
  | nil => exact HilbertEquiv.refl (Atm := Atm) X Formula.bot
  | cons A _ ih => exact HilbertEquiv.or_congr (HilbertEquiv.refl X A) ih
  | swap A B fs =>
    exact ⟨.taut fun v bBox ↦ by
        simp only [rawFormulaListForm, Formula.propEval_imp, Formula.propEval_or]
        cases A.propEval v bBox <;> cases B.propEval v bBox <;>
          cases (rawFormulaListForm fs).propEval v bBox <;> rfl,
      .taut fun v bBox ↦ by
        simp only [rawFormulaListForm, Formula.propEval_imp, Formula.propEval_or]
        cases A.propEval v bBox <;> cases B.propEval v bBox <;>
          cases (rawFormulaListForm fs).propEval v bBox <;> rfl⟩
  | trans _ _ ih₁ ih₂ => exact HilbertEquiv.trans ih₁ ih₂

mutual
  private theorem rawForm_hilbertEquiv_of_perm (X : Set ℕ)
      {r₁ r₂ : RawSequent Atm} (h : RawPerm r₁ r₂) :
      HilbertEquiv X (NestedSequent.rawForm r₁) (NestedSequent.rawForm r₂) := by
    match h with
    | .mk (f₁ := f₁) (f₂ := f₂) (b₁ := b₁) (b₂ := b₂) hf hb =>
      have hs₁ := rawForm_hilbertEquiv_split X (.mk f₁ b₁)
      have hs₂ := rawForm_hilbertEquiv_split X (.mk f₂ b₂)
      have hmid := HilbertEquiv.or_congr
        (rawFormulaListForm_hilbertEquiv_of_perm X hf)
        (rawBoxListForm_hilbertEquiv_of_perm X hb)
      exact HilbertEquiv.trans hs₁ (HilbertEquiv.trans hmid (HilbertEquiv.symm hs₂))

  private theorem rawBoxListForm_hilbertEquiv_of_perm (X : Set ℕ)
      {b₁ b₂ : List (RawSequent Atm)} (h : RawListPerm b₁ b₂) :
      HilbertEquiv X (rawBoxListForm b₁) (rawBoxListForm b₂) := by
    match h with
    | .nil => exact HilbertEquiv.refl (Atm := Atm) X Formula.bot
    | .cons hxy hl =>
      exact HilbertEquiv.or_congr
        (rawBoxListForm_hilbertEquiv_of_perm X hl)
        (HilbertEquiv.box_congr (rawForm_hilbertEquiv_of_perm X hxy))
    | .swap x y bs =>
      exact ⟨.taut fun v bBox ↦ by
          simp only [rawBoxListForm, Formula.propEval_imp, Formula.propEval_or,
            Formula.propEval_box]
          cases (rawBoxListForm bs).propEval v bBox <;>
            cases bBox (NestedSequent.rawForm x) <;>
            cases bBox (NestedSequent.rawForm y) <;> rfl,
        .taut fun v bBox ↦ by
          simp only [rawBoxListForm, Formula.propEval_imp, Formula.propEval_or,
            Formula.propEval_box]
          cases (rawBoxListForm bs).propEval v bBox <;>
            cases bBox (NestedSequent.rawForm x) <;>
            cases bBox (NestedSequent.rawForm y) <;> rfl⟩
    | .trans h₁ h₂ =>
      exact HilbertEquiv.trans
        (rawBoxListForm_hilbertEquiv_of_perm X h₁)
        (rawBoxListForm_hilbertEquiv_of_perm X h₂)
end

/-- `NestedSequent.form` respects quotient equality up to `HilbertEquiv X`. -/
theorem rawForm_hilbertEquiv_form (X : Set ℕ) (r : RawSequent Atm) :
    HilbertEquiv X (NestedSequent.rawForm r)
      (NestedSequent.form (Quotient.mk (rawSequentSetoid Atm) r : NestedSequent Atm)) := by
  let Γ : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) r
  exact rawForm_hilbertEquiv_of_perm X (Quotient.exact (Quotient.out_eq Γ).symm)

/-- Every `FormRel` relation is Hilbert-equivalent to `NestedSequent.form`. -/
theorem hilbertEquiv_form_of_formRel (X : Set ℕ) {Γ : NestedSequent Atm} {F : Formula Atm}
    (h : NestedSequent.FormRel Γ F) : HilbertEquiv X F Γ.form := by
  induction h with
  | empty =>
    have h0 : (0 : NestedSequent Atm) = Quotient.mk (rawSequentSetoid Atm) (.mk [] []) := rfl
    rw [h0]
    have hmain := rawForm_hilbertEquiv_form (Atm := Atm) X (.mk [] [])
    rw [NestedSequent.rawForm_def] at hmain
    exact hmain
  | @singleton_add A Γ₀ F₀ hΓ ih =>
    cases hq_out : Quotient.out Γ₀ with
    | mk fs bs =>
      let Γ' : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) (.mk fs bs)
      let Γ'' : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) (.mk (A :: fs) bs)
      have hq : NestedSequent.singleton A + Γ' = Γ'' := rfl
      have hraw : NestedSequent.rawForm (.mk (A :: fs) bs) =
          A.or (NestedSequent.rawForm (.mk fs bs)) := by
        rw [NestedSequent.rawForm_def]
      have hΓ₀ : Γ' = Γ₀ := by
        dsimp [Γ']
        rw [← hq_out]
        exact Quotient.out_eq Γ₀
      have hstep := HilbertEquiv.or_congr (HilbertEquiv.refl X A) ih
      have hmain := rawForm_hilbertEquiv_form (Atm := Atm) X (.mk (A :: fs) bs)
      change HilbertEquiv X (NestedSequent.rawForm (.mk (A :: fs) bs)) Γ''.form at hmain
      rw [← hq, hΓ₀, hraw] at hmain
      have hform : NestedSequent.rawForm (.mk fs bs) = Γ₀.form := by
        rw [NestedSequent.form_def, hq_out]
      rw [hform] at hmain
      exact HilbertEquiv.trans hstep hmain
  | @add_box Γ₁ Γ₂ F₁ F₂ h₁ h₂ ih₁ ih₂ =>
    have h1 := HilbertEquiv.or_congr ih₁ (HilbertEquiv.box_congr ih₂)
    have h2 : HilbertEquiv X (Γ₁.form.or Γ₂.form.box) (Γ₂.form.box.or Γ₁.form) :=
      ⟨.taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases Γ₁.form.propEval v bBox <;> cases Γ₂.form.box.propEval v bBox <;> rfl,
       .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases Γ₁.form.propEval v bBox <;> cases Γ₂.form.box.propEval v bBox <;> rfl⟩
    let Γ₁' : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) (Quotient.out Γ₁)
    let Γ₂' : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) (Quotient.out Γ₂)
    let Γ₁₂ : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm)
      (.mk (Quotient.out Γ₁).formulas ((Quotient.out Γ₂) :: (Quotient.out Γ₁).boxes))
    have hq : NestedSequent.box Γ₂' + Γ₁' = Γ₁₂ := rfl
    have hsplit1 := rawForm_hilbertEquiv_split X
      (.mk (Quotient.out Γ₁).formulas ((Quotient.out Γ₂) :: (Quotient.out Γ₁).boxes))
    have hsplit2 := rawForm_hilbertEquiv_split X (Quotient.out Γ₁)
    have hcomm : HilbertEquiv X
        ((rawFormulaListForm (Quotient.out Γ₁).formulas).or
          ((rawBoxListForm (Quotient.out Γ₁).boxes).or
            (NestedSequent.rawForm (Quotient.out Γ₂)).box))
        ((NestedSequent.rawForm (Quotient.out Γ₂)).box.or
          ((rawFormulaListForm (Quotient.out Γ₁).formulas).or
            (rawBoxListForm (Quotient.out Γ₁).boxes))) :=
      ⟨.taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases (rawFormulaListForm (Quotient.out Γ₁).formulas).propEval v bBox <;>
            cases (rawBoxListForm (Quotient.out Γ₁).boxes).propEval v bBox <;>
            cases (NestedSequent.rawForm (Quotient.out Γ₂)).box.propEval v bBox <;> rfl,
       .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases (rawFormulaListForm (Quotient.out Γ₁).formulas).propEval v bBox <;>
            cases (rawBoxListForm (Quotient.out Γ₁).boxes).propEval v bBox <;>
            cases (NestedSequent.rawForm (Quotient.out Γ₂)).box.propEval v bBox <;> rfl⟩
    have h3 : HilbertEquiv X (Γ₂.form.box.or Γ₁.form) (Γ₁ + NestedSequent.box Γ₂).form := by
      have hrew : (Γ₁ + NestedSequent.box Γ₂).form = Γ₁₂.form := by
        rw [add_comm Γ₁ (NestedSequent.box Γ₂), ← hq]
        have he1 : Γ₁' = Γ₁ := Quotient.out_eq Γ₁
        have he2 : Γ₂' = Γ₂ := Quotient.out_eq Γ₂
        rw [he1, he2]
      rw [hrew]
      have hbox_eq : Γ₂.form.box = (NestedSequent.rawForm (Quotient.out Γ₂)).box := rfl
      have hform1_eq : Γ₁.form = NestedSequent.rawForm (Quotient.out Γ₁) := rfl
      rw [hbox_eq, hform1_eq]
      refine HilbertEquiv.trans ?_ (rawForm_hilbertEquiv_form (Atm := Atm) X _)
      refine HilbertEquiv.trans ?_ (HilbertEquiv.symm hsplit1)
      have hor : HilbertEquiv X
          ((NestedSequent.rawForm (Quotient.out Γ₂)).box.or
            (NestedSequent.rawForm (Quotient.out Γ₁)))
          ((NestedSequent.rawForm (Quotient.out Γ₂)).box.or
            ((rawFormulaListForm (Quotient.out Γ₁).formulas).or
              (rawBoxListForm (Quotient.out Γ₁).boxes))) :=
        HilbertEquiv.or_congr (HilbertEquiv.refl X _) hsplit2
      exact HilbertEquiv.trans hor (HilbertEquiv.symm hcomm)
    exact HilbertEquiv.trans h1 (HilbertEquiv.trans h2 h3)

/-- `form(∅)` is Hilbert-equivalent to `⊥`. -/
theorem hilbertEquiv_form_zero (X : Set ℕ) :
    HilbertEquiv X (0 : NestedSequent Atm).form Formula.bot :=
  HilbertEquiv.symm (hilbertEquiv_form_of_formRel (Atm := Atm) X .empty)

/-- `form(A, Γ)` is Hilbert-equivalent to `A ∨ form(Γ)`. -/
theorem hilbertEquiv_form_singleton_add (X : Set ℕ) (A : Formula Atm) (Γ : NestedSequent Atm) :
    HilbertEquiv X (NestedSequent.singleton A + Γ).form (A.or Γ.form) :=
  HilbertEquiv.symm
    (hilbertEquiv_form_of_formRel X (.singleton_add A (NestedSequent.formRel_form Γ)))

/-- `form(Γ₁, [Γ₂])` is Hilbert-equivalent to `form(Γ₁) ∨ □ form(Γ₂)`. -/
theorem hilbertEquiv_form_add_box (X : Set ℕ) (Γ₁ Γ₂ : NestedSequent Atm) :
    HilbertEquiv X (Γ₁ + NestedSequent.box Γ₂).form (Γ₁.form.or Γ₂.form.box) :=
  HilbertEquiv.symm (hilbertEquiv_form_of_formRel X
    (.add_box (NestedSequent.formRel_form Γ₁) (NestedSequent.formRel_form Γ₂)))

/-- `form(Γ₁ + Γ₂)` is Hilbert-equivalent to `form(Γ₁) ∨ form(Γ₂)`. -/
theorem hilbertEquiv_form_add (X : Set ℕ) (Γ₁ Γ₂ : NestedSequent Atm) :
    HilbertEquiv X (Γ₁ + Γ₂).form (Γ₁.form.or Γ₂.form) := by
  induction Γ₁ using NestedSequent.induction with
  | hzero =>
    rw [zero_add]
    have h0 := hilbertEquiv_form_zero (Atm := Atm) X
    have hbot : HilbertProves X ((0 : NestedSequent Atm).form.imp Γ₂.form) :=
      HilbertProves.imp_trans h0.1 (.taut fun v bBox ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_bot]
        rfl)
    refine ⟨.taut fun v bBox ↦ ?_, HilbertProves.or_elim hbot (.imp_refl X _)⟩
    simp only [Formula.propEval_imp, Formula.propEval_or]
    cases Γ₂.form.propEval v bBox <;> cases (0 : NestedSequent Atm).form.propEval v bBox <;> rfl
  | hsingleton A Γ₁ ih =>
    rw [add_assoc]
    have h1 := hilbertEquiv_form_singleton_add X A (Γ₁ + Γ₂)
    have h2 := hilbertEquiv_form_singleton_add X A Γ₁
    have hstep := HilbertEquiv.or_congr (HilbertEquiv.refl X A) ih
    have hassoc : HilbertEquiv X (A.or (Γ₁.form.or Γ₂.form)) ((A.or Γ₁.form).or Γ₂.form) :=
      ⟨.taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases A.propEval v bBox <;> cases Γ₁.form.propEval v bBox <;>
            cases Γ₂.form.propEval v bBox <;> rfl,
       .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases A.propEval v bBox <;> cases Γ₁.form.propEval v bBox <;>
            cases Γ₂.form.propEval v bBox <;> rfl⟩
    exact HilbertEquiv.trans h1 (HilbertEquiv.trans hstep
      (HilbertEquiv.trans hassoc
        (HilbertEquiv.or_congr (HilbertEquiv.symm h2) (HilbertEquiv.refl X _))))
  | hbox Γ' Γ₁ _ ih =>
    have hrew : (NestedSequent.box Γ' + Γ₁) + Γ₂ = (Γ₁ + Γ₂) + NestedSequent.box Γ' := by ac_rfl
    have hrew2 : NestedSequent.box Γ' + Γ₁ = Γ₁ + NestedSequent.box Γ' := by ac_rfl
    rw [hrew, hrew2]
    have h1 := hilbertEquiv_form_add_box X (Γ₁ + Γ₂) Γ'
    have h2 := hilbertEquiv_form_add_box X Γ₁ Γ'
    have hstep := HilbertEquiv.or_congr ih (HilbertEquiv.refl X Γ'.form.box)
    have hcomm : HilbertEquiv X ((Γ₁.form.or Γ₂.form).or Γ'.form.box)
        ((Γ₁.form.or Γ'.form.box).or Γ₂.form) :=
      ⟨.taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases Γ₁.form.propEval v bBox <;> cases Γ₂.form.propEval v bBox <;>
            cases Γ'.form.box.propEval v bBox <;> rfl,
       .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]
          cases Γ₁.form.propEval v bBox <;> cases Γ₂.form.propEval v bBox <;>
            cases Γ'.form.box.propEval v bBox <;> rfl⟩
    have h23 := HilbertEquiv.or_congr (HilbertEquiv.symm h2) (HilbertEquiv.refl X Γ₂.form)
    exact HilbertEquiv.trans h1 (HilbertEquiv.trans hstep (HilbertEquiv.trans hcomm h23))

/-- **Lemma 3** (`lem:soundnesslemma`, `main.tex:989-995`): if `K + 4^X ⊢ A ⊃ B`, then
`K + 4^X ⊢ form(Γ { A }) ⊃ form(Γ { B })` for every context `Γ { }`. -/
theorem lem_soundnesslemma {X : Set ℕ} (C : Context Atm) {A B : Formula Atm}
    (h : HilbertProves X (A.imp B)) :
    HilbertProves X
      ((C.fill (NestedSequent.singleton A)).form.imp
        (C.fill (NestedSequent.singleton B)).form) := by
  induction C with
  | hole Δ =>
    simp only [Context.fill_hole]
    have hA := hilbertEquiv_form_add X Δ (NestedSequent.singleton A)
    have hB := hilbertEquiv_form_add X Δ (NestedSequent.singleton B)
    have hsA := hilbertEquiv_form_singleton_add X A 0
    have hsB := hilbertEquiv_form_singleton_add X B 0
    simp only [add_zero] at hsA hsB
    have hmid : HilbertProves X
        ((Δ.form.or (A.or (0 : NestedSequent Atm).form)).imp
          (Δ.form.or (B.or (0 : NestedSequent Atm).form))) :=
      HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form)
        (HilbertProves.or_mono h (HilbertProves.imp_refl X _))
    exact HilbertProves.imp_trans hA.1
      (HilbertProves.imp_trans
        (HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form) hsA.1)
        (HilbertProves.imp_trans hmid
          (HilbertProves.imp_trans
            (HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form) hsB.2)
            hB.2)))
  | box Δ C ih =>
    simp only [Context.fill_box]
    have hA := hilbertEquiv_form_add_box X Δ (C.fill (NestedSequent.singleton A))
    have hB := hilbertEquiv_form_add_box X Δ (C.fill (NestedSequent.singleton B))
    exact HilbertProves.imp_trans hA.1
      (HilbertProves.imp_trans
        (HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form) (HilbertProves.box_mono ih))
        hB.2)

/-- Conjunction distribution across a nested sequent context for the `∧` rule soundness step:
if `K + 4^X ⊢ form(Γ { A })` and `K + 4^X ⊢ form(Γ { B })`, then
`K + 4^X ⊢ form(Γ { A ∧ B })`. -/
theorem hilbertProves_form_context_and {X : Set ℕ} (C : Context Atm) {A B : Formula Atm}
    (hA : HilbertProves X (C.fill (NestedSequent.singleton A)).form)
    (hB : HilbertProves X (C.fill (NestedSequent.singleton B)).form) :
    HilbertProves X (C.fill (NestedSequent.singleton (A.and B))).form := by
  have himp : ∀ C' : Context Atm,
      HilbertProves X
        (((C'.fill (NestedSequent.singleton A)).form.and
            (C'.fill (NestedSequent.singleton B)).form).imp
          (C'.fill (NestedSequent.singleton (A.and B))).form) := by
    intro C'
    induction C' with
    | hole Δ =>
      simp only [Context.fill_hole]
      have eA := hilbertEquiv_form_add X Δ (NestedSequent.singleton A)
      have eB := hilbertEquiv_form_add X Δ (NestedSequent.singleton B)
      have eAB := hilbertEquiv_form_add X Δ (NestedSequent.singleton (A.and B))
      have sA := hilbertEquiv_form_singleton_add X A 0
      have sB := hilbertEquiv_form_singleton_add X B 0
      have sAB := hilbertEquiv_form_singleton_add X (A.and B) 0
      simp only [add_zero] at sA sB sAB
      let fA := Δ.form.or (A.or (0 : NestedSequent Atm).form)
      let fB := Δ.form.or (B.or (0 : NestedSequent Atm).form)
      have h1 : HilbertProves X
          (((Δ + NestedSequent.singleton A).form.and
              (Δ + NestedSequent.singleton B).form).imp
            (fA.and fB)) := by
        have ht : HilbertProves X
            (((Δ + NestedSequent.singleton A).form.imp fA).imp
              (((Δ + NestedSequent.singleton B).form.imp fB).imp
                (((Δ + NestedSequent.singleton A).form.and
                    (Δ + NestedSequent.singleton B).form).imp
                  (fA.and fB)))) :=
          .taut fun v bBox ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_and]
            cases (Δ + NestedSequent.singleton A).form.propEval v bBox <;>
              cases fA.propEval v bBox <;>
              cases (Δ + NestedSequent.singleton B).form.propEval v bBox <;>
              cases fB.propEval v bBox <;> rfl
        exact .mp (.mp ht
          (HilbertProves.imp_trans eA.1
            (HilbertProves.or_mono (HilbertProves.imp_refl X _) sA.1)))
          (HilbertProves.imp_trans eB.1
            (HilbertProves.or_mono (HilbertProves.imp_refl X _) sB.1))
      have h2 : HilbertProves X
          ((fA.and fB).imp (Δ.form.or ((A.and B).or (0 : NestedSequent Atm).form))) :=
        .taut fun v bBox ↦ by
          simp only [fA, fB, Formula.propEval_imp, Formula.propEval_and, Formula.propEval_or]
          cases Δ.form.propEval v bBox <;> cases A.propEval v bBox <;>
            cases B.propEval v bBox <;> cases (0 : NestedSequent Atm).form.propEval v bBox <;> rfl
      exact HilbertProves.imp_trans h1
        (HilbertProves.imp_trans h2
          (HilbertProves.imp_trans
            (HilbertProves.or_mono (HilbertProves.imp_refl X _) sAB.2)
            eAB.2))
    | box Δ C' ih =>
      simp only [Context.fill_box]
      have eA := hilbertEquiv_form_add_box X Δ (C'.fill (NestedSequent.singleton A))
      have eB := hilbertEquiv_form_add_box X Δ (C'.fill (NestedSequent.singleton B))
      have eAB := hilbertEquiv_form_add_box X Δ (C'.fill (NestedSequent.singleton (A.and B)))
      let gA := Δ.form.or (C'.fill (NestedSequent.singleton A)).form.box
      let gB := Δ.form.or (C'.fill (NestedSequent.singleton B)).form.box
      have h1 : HilbertProves X
          (((Δ + NestedSequent.box (C'.fill (NestedSequent.singleton A))).form.and
              (Δ + NestedSequent.box (C'.fill (NestedSequent.singleton B))).form).imp
            (gA.and gB)) := by
        have ht : HilbertProves X
            (((Δ + NestedSequent.box (C'.fill (NestedSequent.singleton A))).form.imp gA).imp
              (((Δ + NestedSequent.box (C'.fill (NestedSequent.singleton B))).form.imp gB).imp
                (((Δ + NestedSequent.box (C'.fill (NestedSequent.singleton A))).form.and
                    (Δ + NestedSequent.box (C'.fill (NestedSequent.singleton B))).form).imp
                  (gA.and gB)))) :=
          .taut fun v bBox ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_and]
            cases (Δ + NestedSequent.box (C'.fill (NestedSequent.singleton A))).form.propEval
                v bBox <;>
              cases gA.propEval v bBox <;>
              cases (Δ + NestedSequent.box (C'.fill (NestedSequent.singleton B))).form.propEval
                v bBox <;>
              cases gB.propEval v bBox <;> rfl
        exact .mp (.mp ht eA.1) eB.1
      have h2 : HilbertProves X
          ((gA.and gB).imp
            (Δ.form.or ((C'.fill (NestedSequent.singleton A)).form.box.and
              (C'.fill (NestedSequent.singleton B)).form.box))) :=
        .taut fun v bBox ↦ by
          simp only [gA, gB, Formula.propEval_imp, Formula.propEval_and, Formula.propEval_or]
          cases Δ.form.propEval v bBox <;>
            cases (C'.fill (NestedSequent.singleton A)).form.box.propEval v bBox <;>
            cases (C'.fill (NestedSequent.singleton B)).form.box.propEval v bBox <;> rfl
      have h3 : HilbertProves X
          ((Δ.form.or ((C'.fill (NestedSequent.singleton A)).form.box.and
              (C'.fill (NestedSequent.singleton B)).form.box)).imp
            (Δ.form.or (C'.fill (NestedSequent.singleton (A.and B))).form.box)) :=
        HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form)
          (HilbertProves.imp_trans
            (HilbertProves.box_and_box_imp X _ _) (HilbertProves.box_mono ih))
      exact HilbertProves.imp_trans h1
        (HilbertProves.imp_trans h2 (HilbertProves.imp_trans h3 eAB.2))
  have ht : HilbertProves X
      ((C.fill (NestedSequent.singleton A)).form.imp
        ((C.fill (NestedSequent.singleton B)).form.imp
          ((C.fill (NestedSequent.singleton A)).form.and
            (C.fill (NestedSequent.singleton B)).form))) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases (C.fill (NestedSequent.singleton A)).form.propEval v bBox <;>
        cases (C.fill (NestedSequent.singleton B)).form.propEval v bBox <;> rfl
  exact .mp (himp C) (.mp (.mp ht hA) hB)

end FormSoundness

end HilbertCalculus

end

end Papers.arxiv_2406_09300
