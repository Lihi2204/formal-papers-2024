module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.Semantics

/-!
# Formal System $\mathsf{FOL\BOX}$, Soundness, Normal Form, and Specific Theses

This module formalizes the Hilbert-style deductive system $\mathsf{FOL\BOX}$ for first-order logic
with the "being a thesis" modal operator $\BOX$, proves the soundness (satisfaction) theorem with
respect to universal variable-domain structures $\mathfrak{U}\mathfrak{C}$, establishes the derived
$\mathsf{S5}$ and quantifier metatheorems including equivalences `1a`–`1d`, proves existence of an
equivalent conjunctive form of elementary disjunctions for every formula of
$\mathcal{L}(\forall, \BOX)$, and derives the specific theses highlighted in the paper.

## Main declarations

- `Papers.arxiv_2406_16133.ModalFOFormula.boxDepth`: modal nesting depth of a formula.
- `Papers.arxiv_2406_16133.IsThesis`: inductive predicate defining theses of $\mathsf{FOL\BOX}$.
- `Papers.arxiv_2406_16133.soundness`: soundness of $\mathsf{FOL\BOX}$ with respect to logical
  validity in $\mathfrak{U}\mathfrak{C}$.
- `Papers.arxiv_2406_16133.isThesis_1a`, `isThesis_1b`, `isThesis_1c`, `isThesis_1d`: key modal
  and quantifier interaction equivalences in $\mathsf{FOL\BOX}$.
- `Papers.arxiv_2406_16133.IsElemDisj`, `IsConjForm`, `exists_conjForm`: elementary disjunctions,
  conjunctive forms, and the conjunctive normal form equivalence theorem.
- `Papers.arxiv_2406_16133.isThesis_barcan`, `isThesis_converse_barcan`, and non-contingency
  theses for atomic equations and predicates.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v1`): Abstract (specific theses),
  Section 3 (`\label{formal system}`, axioms `K`, `T`, `5`, `\forall 1`, `\forall 2`, `ID`, `=`,
  `mix`, `!`, and rules `RG`, `MP`), and Section 4 (`\label{satisfation}`, elementary disjunction
  and conjunctive form definitions, `1c`).
  Verified under standard Lean axioms.

## Formalization Notes

- Axiom schema `(!)` (`\label{6}`, `main.tex` line 119) is stated without writing `if A is a
  □-free formula`, whereas lines 71, 127, 151, and 208 treat `(!)` as restricted to $\BOX$-free
  formulas `A`. Without `A.IsBoxFree`, `A := \BOX(x = x)` makes $\mathsf{FOL\BOX}$ inconsistent;
  `IsThesis.axBang` includes `A.IsBoxFree` (counterexample in `Papers/arxiv_2406_16133/Errata.lean`
  and `README.md#formalization-notes`).
- In the abstract (`main.tex` line 62), the thesis $\POS \exists x A(x) \to \POS A(y/x)$ for
  $\BOX$-free $A$ omits the non-capture freshness condition on $y$ (`y = x` or `y` not occurring
  $\forall\BOX$-free in `A`). Without it, $A := \neg(x_0 = x_1)$ with $x = x_0, y = x_1$ is a
  counterexample; `isThesis_dia_ex_imp_dia_substFree` adds `y = x ∨ ¬ A.hasFreeOcc y` (see
  `Papers/arxiv_2406_16133/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language

universe u v w₀ wb db

namespace ModalFOFormula

section DepthAndClosure

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Modal nesting depth of a formula in $\mathcal{L}(\forall, \BOX)$. -/
def boxDepth : ModalFOFormula L Var → ℕ
  | .rel _ _ => 0
  | .equal _ _ => 0
  | .neg A => A.boxDepth
  | .imp A B => max A.boxDepth B.boxDepth
  | .all _ A => A.boxDepth
  | .box A => A.boxDepth + 1

@[simp]
theorem boxDepth_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).boxDepth = 0 := by rfl

@[simp]
theorem boxDepth_equal (x y : Var) :
    (ModalFOFormula.equal x y : ModalFOFormula L Var).boxDepth = 0 := by rfl

@[simp]
theorem boxDepth_neg (A : ModalFOFormula L Var) : A.neg.boxDepth = A.boxDepth := by rfl

@[simp]
theorem boxDepth_imp (A B : ModalFOFormula L Var) :
    (A.imp B).boxDepth = max A.boxDepth B.boxDepth := by rfl

@[simp]
theorem boxDepth_all (x : Var) (A : ModalFOFormula L Var) :
    (A.all x).boxDepth = A.boxDepth := by rfl

@[simp]
theorem boxDepth_box (A : ModalFOFormula L Var) : A.box.boxDepth = A.boxDepth + 1 := by rfl

theorem boxDepth_eq_zero_iff {A : ModalFOFormula L Var} :
    A.boxDepth = 0 ↔ A.IsBoxFree := by
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg _ ih => exact ih
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ _ ih => exact ih
  | box _ => simp

/-- Iterated universal quantification $\forall x_1 \dots \forall x_k A$ over a list of variables. -/
def forallClose (xs : List Var) (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  xs.foldr ModalFOFormula.all A

@[simp]
theorem forallClose_nil (A : ModalFOFormula L Var) : A.forallClose [] = A := by rfl

@[simp]
theorem forallClose_cons (x : Var) (xs : List Var) (A : ModalFOFormula L Var) :
    A.forallClose (x :: xs) = (A.forallClose xs).all x := by rfl

@[simp]
theorem boxDepth_forallClose (xs : List Var) (A : ModalFOFormula L Var) :
    (A.forallClose xs).boxDepth = A.boxDepth := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp]
theorem isBoxFree_forallClose (xs : List Var) (A : ModalFOFormula L Var) :
    (A.forallClose xs).IsBoxFree ↔ A.IsBoxFree := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp]
theorem hasFreeOcc_forallClose (y : Var) (xs : List Var) (A : ModalFOFormula L Var) :
    (A.forallClose xs).hasFreeOcc y ↔ y ∉ xs ∧ A.hasFreeOcc y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [forallClose_cons, hasFreeOcc_all, ih, List.mem_cons, not_or]
    tauto

/-- Universal closure of all $\forall\BOX$-free variables of `A`. -/
noncomputable def universalClosure (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  A.forallClose A.freeVars.toList

theorem universalClosure_def (A : ModalFOFormula L Var) :
    A.universalClosure = A.forallClose A.freeVars.toList := by rfl

@[simp]
theorem boxDepth_universalClosure (A : ModalFOFormula L Var) :
    A.universalClosure.boxDepth = A.boxDepth :=
  boxDepth_forallClose _ A

@[simp]
theorem isBoxFree_universalClosure (A : ModalFOFormula L Var) :
    A.universalClosure.IsBoxFree ↔ A.IsBoxFree :=
  isBoxFree_forallClose _ A

@[simp]
theorem not_hasFreeOcc_universalClosure (x : Var) (A : ModalFOFormula L Var) :
    ¬ A.universalClosure.hasFreeOcc x := by
  rw [universalClosure_def, hasFreeOcc_forallClose]
  intro ⟨hnmem, hocc⟩
  exact hnmem (Finset.mem_toList.mpr ((mem_freeVars_iff x A).mpr hocc))

end DepthAndClosure

end ModalFOFormula

/-- Inductive Hilbert system $\mathsf{FOL\BOX}$ of theses for first-order logic with the modal
operator $\BOX$. -/
inductive IsThesis {L : FirstOrder.Language.{u, v}} {Var : Type w₀} :
    ModalFOFormula L Var → Prop where
  /-- Classical propositional tautology instantiations. -/
  | axTaut {A : ModalFOFormula L Var} : A.IsClassicalTaut → IsThesis A
  /-- Modal distribution schema `K`: $\BOX(A \to B) \to (\BOX A \to \BOX B)$. -/
  | axK (A B : ModalFOFormula L Var) : IsThesis (((A.imp B).box).imp (A.box.imp B.box))
  /-- Modal reflexivity schema `T`: $\BOX A \to A$. -/
  | axT (A : ModalFOFormula L Var) : IsThesis (A.box.imp A)
  /-- Modal negative introspection schema `5`: $\neg \BOX A \to \BOX \neg \BOX A$. -/
  | ax5 (A : ModalFOFormula L Var) : IsThesis (A.box.neg.imp A.box.neg.box)
  /-- Universal instantiation schema `∀1` under $\forall\BOX$-substitutability. -/
  | axAll1 {y x : Var} {A : ModalFOFormula L Var} :
      A.IsSubstitutable y x → IsThesis ((A.all x).imp (A.substFree y x))
  /-- Universal distribution schema `∀2` when `x` has no $\forall\BOX$-free occurrence in `A`. -/
  | axAll2 {x : Var} {A B : ModalFOFormula L Var} :
      ¬ A.hasFreeOcc x → IsThesis (((A.imp B).all x).imp (A.imp (B.all x)))
  /-- Identity reflexivity schema `ID`: $x = x$. -/
  | axId (x : Var) : IsThesis (.equal x x)
  /-- Identity replacement schema `=` for $\BOX$-free formulas. -/
  | axEq {x y : Var} {A A' : ModalFOFormula L Var} :
      A.IsBoxFree → ModalFOFormula.IsPartialFreeSubst x y A A' →
      IsThesis (((ModalFOFormula.equal x y).and A).imp A')
  /-- Modal-quantifier bridge schema `mix`: $\BOX A \to \forall x A$. -/
  | axMix (x : Var) (A : ModalFOFormula L Var) : IsThesis (A.box.imp (A.all x))
  /-- Non-thesis schema `!`: $\neg \BOX A$ for $\BOX$-free `A` outside $\mathsf{FOL}$. -/
  | axBang {A : ModalFOFormula L Var} :
      A.IsBoxFree → A ∉ FOL L Var → IsThesis A.box.neg
  /-- Modus ponens rule `MP`. -/
  | mp {A B : ModalFOFormula L Var} : IsThesis (A.imp B) → IsThesis A → IsThesis B
  /-- Modal necessitation rule `RG`. -/
  | rg {A : ModalFOFormula L Var} : IsThesis A → IsThesis A.box

section Soundness

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Every thesis of $\mathsf{FOL\BOX}$ is globally valid in every universal structure
$\mathcal{B} \in \mathfrak{U}\mathfrak{C}$ across arbitrary world and domain universes. -/
theorem IsThesis.validIn_of_isUniversal {B : VariableDomainStructure.{u, v, wb, db} L}
    (hU : B.IsUniversal Var) {A : ModalFOFormula L Var} (h : IsThesis A) : B.ValidIn A := by
  induction h with
  | axTaut ht =>
    intro v w
    exact VariableDomainStructure.satisfies_of_isClassicalTaut ht
  | axK φ ψ =>
    intro v w h1 h2 v' w'
    exact h1 v' w' (h2 v' w')
  | axT φ =>
    intro v w hbox
    exact hbox v w
  | ax5 φ =>
    intro v w hneg _ _
    exact hneg
  | axAll1 hsub =>
    intro v w hall
    exact (satisfies_substFree_iff v w _ _ hsub).mpr (hall (v _ w))
  | axAll2 hno =>
    intro v w hall hφ a
    exact hall a ((satisfies_update_of_not_hasFreeOcc v w a hno).mpr hφ)
  | axId x =>
    intro _ _
    rfl
  | axEq _ hsub =>
    intro v w hand
    rw [VariableDomainStructure.satisfies_and, VariableDomainStructure.satisfies_equal] at hand
    exact (satisfies_isPartialFreeSubst hand.1 hsub).mp hand.2
  | axMix x φ =>
    intro v w hbox a
    exact hbox (v.update x w a) w
  | axBang hbf hnfol =>
    intro v w hbox
    exact hnfol (hU.mem_FOL_of_validIn hbf hbox)
  | mp _ _ ih1 ih2 =>
    intro v w
    exact ih1 v w (ih2 v w)
  | rg _ ih =>
    intro _ _ v' w'
    exact ih v' w'

/-- Soundness (satisfaction) theorem: every thesis of $\mathsf{FOL\BOX}$ is logically valid. -/
theorem soundness {A : ModalFOFormula L Var} (h : IsThesis A) : LogicallyValid L Var A :=
  fun _ hU ↦ h.validIn_of_isUniversal hU

/-- Syntactic consistency of $\mathsf{FOL\BOX}$: the closed falsity formula is not a thesis. -/
theorem not_isThesis_botWith (x₀ : Var) :
    ¬ IsThesis (ModalFOFormula.botWith x₀ : ModalFOFormula L Var) := by
  intro hbot
  have : Nonempty Var := ⟨x₀⟩
  obtain ⟨B, hU⟩ := exists_universal_structure L Var
  have hv := soundness hbot B hU
  exact VariableDomainStructure.satisfies_botWith x₀
    (hv (B.valuation_nonempty Var).some B.worldsNonempty.some)

end Soundness

namespace IsThesis

section PropositionalAndModalCalculus

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

theorem imp_refl (A : ModalFOFormula L Var) : IsThesis (A.imp A) :=
  axTaut fun v ↦ by rw [ModalFOFormula.propEval_imp]; cases A.propEval v <;> rfl

theorem imp_wk (A B : ModalFOFormula L Var) : IsThesis (A.imp (B.imp A)) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp]
    cases A.propEval v <;> cases B.propEval v <;> rfl

theorem imp_trans {A B C : ModalFOFormula L Var}
    (h1 : IsThesis (A.imp B)) (h2 : IsThesis (B.imp C)) : IsThesis (A.imp C) := by
  have ht : IsThesis ((A.imp B).imp ((B.imp C).imp (A.imp C))) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp]
      cases A.propEval v <;> cases B.propEval v <;> cases C.propEval v <;> rfl
  exact (ht.mp h1).mp h2

theorem dni (A : ModalFOFormula L Var) : IsThesis (A.imp A.neg.neg) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
    cases A.propEval v <;> rfl

theorem dne (A : ModalFOFormula L Var) : IsThesis (A.neg.neg.imp A) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
    cases A.propEval v <;> rfl

theorem contrapose {A B : ModalFOFormula L Var} (h : IsThesis (A.imp B)) :
    IsThesis (B.neg.imp A.neg) := by
  have ht : IsThesis ((A.imp B).imp (B.neg.imp A.neg)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  exact ht.mp h

theorem of_neg_imp_neg {A B : ModalFOFormula L Var} (h : IsThesis (B.neg.imp A.neg)) :
    IsThesis (A.imp B) := by
  have ht : IsThesis ((B.neg.imp A.neg).imp (A.imp B)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  exact ht.mp h

theorem exfalso (A B : ModalFOFormula L Var) : IsThesis (A.imp (A.neg.imp B)) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg]
    cases A.propEval v <;> cases B.propEval v <;> rfl

theorem and_intro {A B : ModalFOFormula L Var} (hA : IsThesis A) (hB : IsThesis B) :
    IsThesis (A.and B) := by
  have ht : IsThesis (A.imp (B.imp (A.and B))) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  exact (ht.mp hA).mp hB

theorem and_left {A B : ModalFOFormula L Var} (h : IsThesis (A.and B)) : IsThesis A := by
  have ht : IsThesis ((A.and B).imp A) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  exact ht.mp h

theorem and_right {A B : ModalFOFormula L Var} (h : IsThesis (A.and B)) : IsThesis B := by
  have ht : IsThesis ((A.and B).imp B) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  exact ht.mp h

theorem imp_and {A B C : ModalFOFormula L Var}
    (h1 : IsThesis (A.imp B)) (h2 : IsThesis (A.imp C)) : IsThesis (A.imp (B.and C)) := by
  have ht : IsThesis ((A.imp B).imp ((A.imp C).imp (A.imp (B.and C)))) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> cases C.propEval v <;> rfl
  exact (ht.mp h1).mp h2

theorem or_inl (A B : ModalFOFormula L Var) : IsThesis (A.imp (A.or B)) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or]
    cases A.propEval v <;> cases B.propEval v <;> rfl

theorem or_inr (A B : ModalFOFormula L Var) : IsThesis (B.imp (A.or B)) :=
  axTaut fun v ↦ by
    rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or]
    cases A.propEval v <;> cases B.propEval v <;> rfl

theorem or_elim {A B C : ModalFOFormula L Var}
    (h1 : IsThesis (A.imp C)) (h2 : IsThesis (B.imp C)) : IsThesis ((A.or B).imp C) := by
  have ht : IsThesis ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C))) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or]
      cases A.propEval v <;> cases B.propEval v <;> cases C.propEval v <;> rfl
  exact (ht.mp h1).mp h2

theorem iff_intro {A B : ModalFOFormula L Var}
    (h1 : IsThesis (A.imp B)) (h2 : IsThesis (B.imp A)) : IsThesis (A.iff B) :=
  and_intro h1 h2

theorem iff_mp {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) : IsThesis (A.imp B) :=
  and_left h

theorem iff_mpr {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) : IsThesis (B.imp A) :=
  and_right h

theorem iff_refl (A : ModalFOFormula L Var) : IsThesis (A.iff A) :=
  iff_intro (imp_refl A) (imp_refl A)

theorem iff_symm {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) : IsThesis (B.iff A) :=
  iff_intro h.iff_mpr h.iff_mp

theorem iff_trans {A B C : ModalFOFormula L Var}
    (h1 : IsThesis (A.iff B)) (h2 : IsThesis (B.iff C)) : IsThesis (A.iff C) :=
  iff_intro (h1.iff_mp.imp_trans h2.iff_mp) (h2.iff_mpr.imp_trans h1.iff_mpr)

theorem neg_congr {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) :
    IsThesis (A.neg.iff B.neg) :=
  iff_intro (contrapose h.iff_mpr) (contrapose h.iff_mp)

theorem imp_congr {A₁ A₂ B₁ B₂ : ModalFOFormula L Var}
    (hA : IsThesis (A₁.iff A₂)) (hB : IsThesis (B₁.iff B₂)) :
    IsThesis ((A₁.imp B₁).iff (A₂.imp B₂)) := by
  have ht : ∀ {X₁ X₂ Y₁ Y₂ : ModalFOFormula L Var},
      IsThesis (X₂.imp X₁) → IsThesis (Y₁.imp Y₂) → IsThesis ((X₁.imp Y₁).imp (X₂.imp Y₂)) := by
    intro X₁ X₂ Y₁ Y₂ hX hY
    have h0 : IsThesis ((X₂.imp X₁).imp ((Y₁.imp Y₂).imp ((X₁.imp Y₁).imp (X₂.imp Y₂)))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp]
        cases X₁.propEval v <;> cases X₂.propEval v <;>
          cases Y₁.propEval v <;> cases Y₂.propEval v <;> rfl
    exact (h0.mp hX).mp hY
  exact iff_intro (ht hA.iff_mpr hB.iff_mp) (ht hA.iff_mp hB.iff_mpr)

theorem or_congr {A₁ A₂ B₁ B₂ : ModalFOFormula L Var}
    (hA : IsThesis (A₁.iff A₂)) (hB : IsThesis (B₁.iff B₂)) :
    IsThesis ((A₁.or B₁).iff (A₂.or B₂)) := by
  rw [ModalFOFormula.or_def, ModalFOFormula.or_def]
  exact imp_congr (neg_congr hA) hB

theorem and_congr {A₁ A₂ B₁ B₂ : ModalFOFormula L Var}
    (hA : IsThesis (A₁.iff A₂)) (hB : IsThesis (B₁.iff B₂)) :
    IsThesis ((A₁.and B₁).iff (A₂.and B₂)) := by
  rw [ModalFOFormula.and_def, ModalFOFormula.and_def]
  exact neg_congr (imp_congr hA (neg_congr hB))

/-- Monotonicity of $\BOX$ in $\mathsf{FOL\BOX}$. -/
theorem box_mono {A B : ModalFOFormula L Var} (h : IsThesis (A.imp B)) :
    IsThesis (A.box.imp B.box) :=
  (axK A B).mp (rg h)

theorem box_congr {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) :
    IsThesis (A.box.iff B.box) :=
  iff_intro (box_mono h.iff_mp) (box_mono h.iff_mpr)

theorem dia_mono {A B : ModalFOFormula L Var} (h : IsThesis (A.imp B)) :
    IsThesis (A.dia.imp B.dia) := by
  rw [ModalFOFormula.dia_def, ModalFOFormula.dia_def]
  exact contrapose (box_mono (contrapose h))

theorem dia_congr {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) :
    IsThesis (A.dia.iff B.dia) :=
  iff_intro (dia_mono h.iff_mp) (dia_mono h.iff_mpr)

/-- Positive introspection schema `4` ($\BOX A \to \BOX \BOX A$), derived from `K`, `T`, and `5`. -/
theorem box_4 (A : ModalFOFormula L Var) : IsThesis (A.box.imp A.box.box) := by
  have h1 : IsThesis (A.box.neg.box.neg.imp A.box) :=
    (contrapose (ax5 A)).imp_trans (dne A.box)
  have h2 : IsThesis (A.box.neg.box.neg.box.imp A.box.box) := box_mono h1
  have h3 : IsThesis (A.box.neg.box.neg.imp A.box.neg.box.neg.box) := ax5 A.box.neg
  have h4 : IsThesis (A.box.imp A.box.neg.box.neg) :=
    (dni A.box).imp_trans (contrapose (axT A.box.neg))
  exact h4.imp_trans (h3.imp_trans h2)

theorem box_idem_iff (A : ModalFOFormula L Var) : IsThesis (A.box.box.iff A.box) :=
  iff_intro (axT A.box) (box_4 A)

theorem dia_box_iff (A : ModalFOFormula L Var) : IsThesis (A.dia.box.iff A.dia) := by
  rw [ModalFOFormula.dia_def]
  exact iff_intro (axT A.neg.box.neg) (ax5 A.neg)

/-- Distribution of $\BOX$ over conjunction:
$\BOX(A \land B) \leftrightarrow (\BOX A \land \BOX B)$. -/
theorem box_and_iff (A B : ModalFOFormula L Var) :
    IsThesis ((A.and B).box.iff (A.box.and B.box)) := by
  have hl1 : IsThesis ((A.and B).imp A) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have hl2 : IsThesis ((A.and B).imp B) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have hcur : IsThesis (A.imp (B.imp (A.and B))) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have hr1 : IsThesis (A.box.imp (B.box.imp (A.and B).box)) :=
    (box_mono hcur).imp_trans (axK B (A.and B))
  have hr : IsThesis ((A.box.and B.box).imp (A.and B).box) := by
    have ht : IsThesis ((A.box.imp (B.box.imp (A.and B).box)).imp
        ((A.box.and B.box).imp (A.and B).box)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
        cases A.box.propEval v <;> cases B.box.propEval v <;>
          cases (A.and B).box.propEval v <;> rfl
    exact ht.mp hr1
  exact iff_intro (imp_and (box_mono hl1) (box_mono hl2)) hr

/-- Distribution of $\POS$ over disjunction:
$\POS(A \lor B) \leftrightarrow (\POS A \lor \POS B)$. -/
theorem dia_or_iff (A B : ModalFOFormula L Var) :
    IsThesis ((A.or B).dia.iff (A.dia.or B.dia)) := by
  rw [ModalFOFormula.dia_def, ModalFOFormula.dia_def, ModalFOFormula.dia_def]
  have hdm : IsThesis ((A.or B).neg.iff (A.neg.and B.neg)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_or,
        ModalFOFormula.propEval_and, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have h1 : IsThesis ((A.or B).neg.box.neg.iff (A.neg.box.and B.neg.box).neg) :=
    neg_congr ((box_congr hdm).iff_trans (box_and_iff A.neg B.neg))
  have h2 : IsThesis ((A.neg.box.and B.neg.box).neg.iff (A.neg.box.neg.or B.neg.box.neg)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_and,
        ModalFOFormula.propEval_or, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
      cases A.neg.box.propEval v <;> cases B.neg.box.propEval v <;> rfl
  exact h1.iff_trans h2

/-- Universal instantiation without renaming: $\forall x A \to A$. -/
theorem all_self (x : Var) (A : ModalFOFormula L Var) : IsThesis ((A.all x).imp A) := by
  have h := axAll1 (ModalFOFormula.isSubstitutable_self x A)
  rwa [ModalFOFormula.substFree_self x A] at h

/-- Universal generalization rule derived from `RG` and `mix`. -/
theorem all_gen (x : Var) {A : ModalFOFormula L Var} (h : IsThesis A) : IsThesis (A.all x) :=
  (axMix x A).mp (rg h)

/-- Monotonicity of $\forall x$ in $\mathsf{FOL\BOX}$. -/
theorem all_mono (x : Var) {A B : ModalFOFormula L Var} (h : IsThesis (A.imp B)) :
    IsThesis ((A.all x).imp (B.all x)) := by
  have h1 : IsThesis ((A.all x).imp B) := (all_self x A).imp_trans h
  have hno : ¬ (A.all x).hasFreeOcc x := fun ⟨hne, _⟩ ↦ hne rfl
  exact (axAll2 hno).mp (all_gen x h1)

theorem all_congr (x : Var) {A B : ModalFOFormula L Var} (h : IsThesis (A.iff B)) :
    IsThesis ((A.all x).iff (B.all x)) :=
  iff_intro (all_mono x h.iff_mp) (all_mono x h.iff_mpr)

/-- Distribution of $\forall x$ over conjunction. -/
theorem all_and_iff (x : Var) (A B : ModalFOFormula L Var) :
    IsThesis (((A.and B).all x).iff ((A.all x).and (B.all x))) := by
  have hl1 : IsThesis ((A.and B).imp A) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have hl2 : IsThesis ((A.and B).imp B) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases A.propEval v <;> cases B.propEval v <;> rfl
  have hr0 : IsThesis (((A.all x).and (B.all x)).imp (A.and B)) := by
    have ht : IsThesis (((A.all x).imp A).imp (((B.all x).imp B).imp
        (((A.all x).and (B.all x)).imp (A.and B)))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and,
          ModalFOFormula.propEval_and]
        cases (A.all x).propEval v <;> cases (B.all x).propEval v <;>
          cases A.propEval v <;> cases B.propEval v <;> rfl
    exact (ht.mp (all_self x A)).mp (all_self x B)
  have hno : ¬ ((A.all x).and (B.all x)).hasFreeOcc x := by
    rw [ModalFOFormula.and_def, ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_imp,
      ModalFOFormula.hasFreeOcc_neg]
    rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne rfl
  have hr : IsThesis (((A.all x).and (B.all x)).imp ((A.and B).all x)) :=
    (axAll2 hno).mp (all_gen x hr0)
  exact iff_intro (imp_and (all_mono x hl1) (all_mono x hl2)) hr

theorem forallClose_imp (xs : List Var) (A : ModalFOFormula L Var) :
    IsThesis ((A.forallClose xs).imp A) := by
  induction xs with
  | nil => exact imp_refl A
  | cons x xs ih => exact (all_self x (A.forallClose xs)).imp_trans ih

theorem box_imp_box_forallClose (xs : List Var) (A : ModalFOFormula L Var) :
    IsThesis (A.box.imp (A.forallClose xs).box) := by
  induction xs with
  | nil => exact imp_refl A.box
  | cons x xs ih =>
    have hstep : IsThesis ((A.forallClose xs).box.imp ((A.forallClose xs).all x).box) :=
      (box_4 (A.forallClose xs)).imp_trans (box_mono (axMix x (A.forallClose xs)))
    exact ih.imp_trans hstep

theorem universalClosure_imp (A : ModalFOFormula L Var) :
    IsThesis (A.universalClosure.imp A) :=
  forallClose_imp _ A

theorem box_imp_box_universalClosure (A : ModalFOFormula L Var) :
    IsThesis (A.box.imp A.universalClosure.box) :=
  box_imp_box_forallClose _ A

/-- Bound-variable renaming $\forall y (A(y/x)) \to \forall x A$ when `y` has no $\forall\BOX$-free
occurrence in `A` and is substitutable for `x` in `A`. -/
theorem all_substFree_imp_all {y x : Var} {A : ModalFOFormula L Var}
    (hy : ¬ A.hasFreeOcc y) (hsub : A.IsSubstitutable y x) :
    IsThesis (((A.substFree y x).all y).imp (A.all x)) := by
  by_cases hyx : y = x
  · subst hyx
    rw [ModalFOFormula.substFree_self]
    exact imp_refl (A.all y)
  · obtain ⟨hsubCancel, heqCancel⟩ := ModalFOFormula.substFree_cancel_of_not_hasFreeOcc hy hsub
    have h1 : IsThesis (((A.substFree y x).all y).imp A) := by
      have h0 := axAll1 hsubCancel
      rwa [heqCancel] at h0
    have hno : ¬ ((A.substFree y x).all y).hasFreeOcc x := by
      rw [ModalFOFormula.hasFreeOcc_all]
      exact fun ⟨_, hocc⟩ ↦ ModalFOFormula.not_hasFreeOcc_substFree_of_ne hyx A hocc
    exact (axAll2 hno).mp (all_gen x h1)

end PropositionalAndModalCalculus

end IsThesis

section SpecificEquivalencesAndNormalForm

open IsThesis

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Provable $\mathsf{S5}$ modal equivalence (`1a`):
$\BOX(A \lor \BOX B) \leftrightarrow (\BOX A \lor \BOX B)$. -/
theorem isThesis_1a (A B : ModalFOFormula L Var) :
    IsThesis (((A.or B.box).box).iff (A.box.or B.box)) := by
  have hr1 : IsThesis (A.box.imp (A.or B.box).box) := box_mono (or_inl A B.box)
  have hr2 : IsThesis (B.box.imp (A.or B.box).box) :=
    (box_4 B).imp_trans (box_mono (or_inr A B.box))
  have hr : IsThesis ((A.box.or B.box).imp (A.or B.box).box) := or_elim hr1 hr2
  have hcur : IsThesis ((A.or B.box).imp (B.box.neg.imp A)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.box.propEval v <;> rfl
  have hb : IsThesis ((A.or B.box).box.imp (B.box.neg.box.imp A.box)) :=
    (box_mono hcur).imp_trans (axK B.box.neg A)
  have hl : IsThesis ((A.or B.box).box.imp (A.box.or B.box)) := by
    have ht : IsThesis ((B.box.neg.imp B.box.neg.box).imp
        (((A.or B.box).box.imp (B.box.neg.box.imp A.box)).imp
          ((A.or B.box).box.imp (A.box.or B.box)))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_neg]
        cases (A.or B.box).box.propEval v <;> cases B.box.propEval v <;>
          cases B.box.neg.box.propEval v <;> cases A.box.propEval v <;> rfl
    exact (ht.mp (ax5 B)).mp hb
  exact iff_intro hl hr

/-- Variant of `1a` with $\POS B$ on the right:
$\BOX(A \lor \POS B) \leftrightarrow (\BOX A \lor \POS B)$. -/
theorem isThesis_1a_dia (A B : ModalFOFormula L Var) :
    IsThesis (((A.or B.dia).box).iff (A.box.or B.dia)) := by
  have h1 : IsThesis (((A.or B.dia).box).iff ((A.or B.dia.box).box)) :=
    box_congr (or_congr (iff_refl A) (dia_box_iff B).iff_symm)
  have h2 : IsThesis (((A.or B.dia.box).box).iff (A.box.or B.dia.box)) :=
    isThesis_1a A B.dia
  have h3 : IsThesis ((A.box.or B.dia.box).iff (A.box.or B.dia)) :=
    or_congr (iff_refl A.box) (dia_box_iff B)
  exact h1.iff_trans (h2.iff_trans h3)

/-- Provable modal-quantifier equivalence (`1b`):
$(\exists x \BOX A \leftrightarrow \forall x \BOX A) \land
(\forall x \BOX A \leftrightarrow \BOX A)$. -/
theorem isThesis_1b (x : Var) (A : ModalFOFormula L Var) :
    IsThesis ((((A.box.ex x).iff (A.box.all x)).and ((A.box.all x).iff A.box))) := by
  have hall_iff : IsThesis ((A.box.all x).iff A.box) :=
    iff_intro (all_self x A.box) ((box_4 A).imp_trans (axMix x A.box))
  have hex_imp : IsThesis ((A.box.ex x).imp A.box) := by
    rw [ModalFOFormula.ex_def]
    exact of_neg_imp_neg (((ax5 A).imp_trans (axMix x A.box.neg)).imp_trans
      (dni (A.box.neg.all x)))
  have imp_hex : IsThesis (A.box.imp (A.box.ex x)) := by
    rw [ModalFOFormula.ex_def]
    exact (dni A.box).imp_trans (contrapose (all_self x A.box.neg))
  have hex_iff : IsThesis ((A.box.ex x).iff A.box) := iff_intro hex_imp imp_hex
  exact and_intro (hex_iff.iff_trans hall_iff.iff_symm) hall_iff

/-- Provable consistency-quantifier equivalence (`1c`):
$(\exists x \POS A \leftrightarrow \forall x \POS A) \land
(\forall x \POS A \leftrightarrow \POS A)$. -/
theorem isThesis_1c (x : Var) (A : ModalFOFormula L Var) :
    IsThesis ((((A.dia.ex x).iff (A.dia.all x)).and ((A.dia.all x).iff A.dia))) := by
  have hall_iff : IsThesis ((A.dia.all x).iff A.dia) := by
    refine iff_intro (all_self x A.dia) ?_
    rw [ModalFOFormula.dia_def]
    exact (ax5 A.neg).imp_trans (axMix x A.neg.box.neg)
  have hex_imp : IsThesis ((A.dia.ex x).imp A.dia) := by
    rw [ModalFOFormula.ex_def, ModalFOFormula.dia_def]
    have hbox : IsThesis (A.neg.box.imp (A.neg.box.neg.neg.all x)) :=
      (box_4 A.neg).imp_trans ((box_mono (dni A.neg.box)).imp_trans (axMix x A.neg.box.neg.neg))
    have ht : IsThesis ((A.neg.box.imp (A.neg.box.neg.neg.all x)).imp
        ((A.neg.box.neg.neg.all x).neg.imp A.neg.box.neg)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
        cases A.neg.box.propEval v <;> cases (A.neg.box.neg.neg.all x).propEval v <;> rfl
    exact ht.mp hbox
  have imp_hex : IsThesis (A.dia.imp (A.dia.ex x)) := by
    rw [ModalFOFormula.ex_def]
    exact (dni A.dia).imp_trans (contrapose (all_self x A.dia.neg))
  have hex_iff : IsThesis ((A.dia.ex x).iff A.dia) := iff_intro hex_imp imp_hex
  exact and_intro (hex_iff.iff_trans hall_iff.iff_symm) hall_iff

/-- Provable quantifier-modality distribution equivalence (`1d`):
$\forall x (A \lor \BOX B) \leftrightarrow (\forall x A \lor \BOX B)$. -/
theorem isThesis_1d (x : Var) (A B : ModalFOFormula L Var) :
    IsThesis (((A.or B.box).all x).iff ((A.all x).or B.box)) := by
  have hr1 : IsThesis ((A.all x).imp ((A.or B.box).all x)) := all_mono x (or_inl A B.box)
  have hr2 : IsThesis (B.box.imp ((A.or B.box).all x)) :=
    ((and_right (isThesis_1b x B)).iff_mpr).imp_trans (all_mono x (or_inr A B.box))
  have hr : IsThesis (((A.all x).or B.box).imp ((A.or B.box).all x)) := or_elim hr1 hr2
  have hrew : IsThesis ((A.or B.box).imp (B.box.neg.imp A)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.box.propEval v <;> rfl
  have hno : ¬ B.box.neg.hasFreeOcc x := by simp
  have hl1 : IsThesis (((A.or B.box).all x).imp (B.box.neg.imp (A.all x))) :=
    (all_mono x hrew).imp_trans (axAll2 hno)
  have hback : IsThesis ((B.box.neg.imp (A.all x)).imp ((A.all x).or B.box)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
        ModalFOFormula.propEval_neg, ModalFOFormula.propEval_or]
      cases (A.all x).propEval v <;> cases B.box.propEval v <;> rfl
  exact iff_intro (hl1.imp_trans hback) hr

/-- Variant of `1d` with $\POS B$ on the right:
$\forall x (A \lor \POS B) \leftrightarrow (\forall x A \lor \POS B)$. -/
theorem isThesis_1d_dia (x : Var) (A B : ModalFOFormula L Var) :
    IsThesis (((A.or B.dia).all x).iff ((A.all x).or B.dia)) := by
  have h1 : IsThesis (((A.or B.dia).all x).iff ((A.or B.dia.box).all x)) :=
    all_congr x (or_congr (iff_refl A) (dia_box_iff B).iff_symm)
  have h2 : IsThesis (((A.or B.dia.box).all x).iff ((A.all x).or B.dia.box)) :=
    isThesis_1d x A B.dia
  have h3 : IsThesis (((A.all x).or B.dia.box).iff ((A.all x).or B.dia)) :=
    or_congr (iff_refl (A.all x)) (dia_box_iff B)
  exact h1.iff_trans (h2.iff_trans h3)

/-- Left-associated disjunction appending $\BOX C_1 \lor \dots \lor \BOX C_n$ to `base`. -/
def foldOrBoxes (base : ModalFOFormula L Var) :
    List (ModalFOFormula L Var) → ModalFOFormula L Var
  | [] => base
  | C :: Cs => foldOrBoxes (base.or C.box) Cs

@[simp]
theorem foldOrBoxes_nil (base : ModalFOFormula L Var) : foldOrBoxes base [] = base := by rfl

@[simp]
theorem foldOrBoxes_cons (base C : ModalFOFormula L Var) (Cs : List (ModalFOFormula L Var)) :
    foldOrBoxes base (C :: Cs) = foldOrBoxes (base.or C.box) Cs := by rfl

theorem foldOrBoxes_append (base : ModalFOFormula L Var)
    (Cs₁ Cs₂ : List (ModalFOFormula L Var)) :
    foldOrBoxes base (Cs₁ ++ Cs₂) = foldOrBoxes (foldOrBoxes base Cs₁) Cs₂ := by
  induction Cs₁ generalizing base with
  | nil => rfl
  | cons C Cs₁ ih => exact ih (base.or C.box)

/-- `IsElemDisj D` holds iff $D = A \lor \POS B \lor \BOX C_1 \lor \dots \lor \BOX C_n$ for
$\BOX$-free formulas $A, B, C_1, \dots, C_n$. -/
def IsElemDisj (D : ModalFOFormula L Var) : Prop :=
  ∃ (A B : ModalFOFormula L Var) (Cs : List (ModalFOFormula L Var)),
    A.IsBoxFree ∧ B.IsBoxFree ∧ (∀ C ∈ Cs, C.IsBoxFree) ∧ D = foldOrBoxes (A.or B.dia) Cs

theorem isElemDisj_def (D : ModalFOFormula L Var) :
    IsElemDisj D = ∃ (A B : ModalFOFormula L Var) (Cs : List (ModalFOFormula L Var)),
      A.IsBoxFree ∧ B.IsBoxFree ∧ (∀ C ∈ Cs, C.IsBoxFree) ∧
        D = foldOrBoxes (A.or B.dia) Cs := by rfl

/-- `IsConjForm F` holds iff `F` is a nonempty conjunction of elementary disjunctions. -/
inductive IsConjForm : ModalFOFormula L Var → Prop where
  /-- A single elementary disjunction is a conjunctive form. -/
  | single {D : ModalFOFormula L Var} : IsElemDisj D → IsConjForm D
  /-- Conjunction of an elementary disjunction with a conjunctive form. -/
  | and {D F : ModalFOFormula L Var} : IsElemDisj D → IsConjForm F → IsConjForm (D.and F)

private def atomSubformula : ModalFOFormula L Var → ModalFOFormula L Var
  | .rel R xs => .rel R xs
  | .equal x y => .equal x y
  | .neg A => atomSubformula A
  | .imp A _ => atomSubformula A
  | .all _ A => atomSubformula A
  | .box A => atomSubformula A

private lemma isBoxFree_atomSubformula (A : ModalFOFormula L Var) :
    (atomSubformula A).IsBoxFree := by
  induction A with
  | rel _ _ => trivial
  | equal _ _ => trivial
  | neg _ ih => exact ih
  | imp _ _ ih _ => exact ih
  | all _ _ ih => exact ih
  | box _ ih => exact ih

private def unsatBoxFree (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  (atomSubformula A).and (atomSubformula A).neg

private lemma isBoxFree_unsatBoxFree (A : ModalFOFormula L Var) :
    (unsatBoxFree A).IsBoxFree :=
  ⟨isBoxFree_atomSubformula A, isBoxFree_atomSubformula A⟩

private lemma isThesis_neg_unsatBoxFree (A : ModalFOFormula L Var) :
    IsThesis (unsatBoxFree A).neg :=
  axTaut fun v ↦ by
    change !((atomSubformula A).and (atomSubformula A).neg).propEval v = true
    rw [ModalFOFormula.propEval_and, ModalFOFormula.propEval_neg]
    cases (atomSubformula A).propEval v <;> rfl

private lemma isThesis_neg_dia_unsatBoxFree (A : ModalFOFormula L Var) :
    IsThesis (unsatBoxFree A).dia.neg := by
  rw [ModalFOFormula.dia_def]
  exact (dni (unsatBoxFree A).neg.box).mp (rg (isThesis_neg_unsatBoxFree A))

private lemma or_false_right_iff {X Y : ModalFOFormula L Var} (hY : IsThesis Y.neg) :
    IsThesis (X.iff (X.or Y)) := by
  have ht : IsThesis (Y.neg.imp ((X.or Y).imp X)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or]
      cases X.propEval v <;> cases Y.propEval v <;> rfl
  exact iff_intro (or_inl X Y) (ht.mp hY)

private lemma or_false_left_iff {X Y : ModalFOFormula L Var} (hX : IsThesis X.neg) :
    IsThesis (Y.iff (X.or Y)) := by
  have ht : IsThesis (X.neg.imp ((X.or Y).imp Y)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg,
        ModalFOFormula.propEval_imp, ModalFOFormula.propEval_or]
      cases X.propEval v <;> cases Y.propEval v <;> rfl
  exact iff_intro (or_inr X Y) (ht.mp hX)

private lemma elemDisj_of_isBoxFree {A : ModalFOFormula L Var} (hbf : A.IsBoxFree) :
    ∃ D : ModalFOFormula L Var, IsElemDisj D ∧ IsThesis (A.iff D) := by
  refine ⟨A.or (unsatBoxFree A).dia,
    ⟨A, unsatBoxFree A, [], hbf, isBoxFree_unsatBoxFree A, by simp, rfl⟩, ?_⟩
  exact or_false_right_iff (isThesis_neg_dia_unsatBoxFree A)

private lemma foldOrBoxes_congr {b₁ b₂ : ModalFOFormula L Var}
    (hb : IsThesis (b₁.iff b₂)) (Cs : List (ModalFOFormula L Var)) :
    IsThesis ((foldOrBoxes b₁ Cs).iff (foldOrBoxes b₂ Cs)) := by
  induction Cs generalizing b₁ b₂ with
  | nil => exact hb
  | cons C Cs ih => exact ih (or_congr hb (iff_refl C.box))

private lemma foldOrBoxes_or_comm (b X : ModalFOFormula L Var)
    (Cs : List (ModalFOFormula L Var)) :
    IsThesis (((foldOrBoxes b Cs).or X).iff (foldOrBoxes (b.or X) Cs)) := by
  induction Cs generalizing b with
  | nil => exact iff_refl (b.or X)
  | cons C Cs ih =>
    have hassoc : IsThesis ((((b.or C.box).or X)).iff (((b.or X).or C.box))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_or]
        cases b.propEval v <;> cases C.box.propEval v <;> cases X.propEval v <;> rfl
    exact (ih (b.or C.box)).iff_trans (foldOrBoxes_congr hassoc Cs)

private lemma or_foldOrBoxes (X b : ModalFOFormula L Var)
    (Cs : List (ModalFOFormula L Var)) :
    IsThesis ((X.or (foldOrBoxes b Cs)).iff (foldOrBoxes (X.or b) Cs)) := by
  induction Cs generalizing b with
  | nil => exact iff_refl (X.or b)
  | cons C Cs ih =>
    have hassoc : IsThesis ((X.or (b.or C.box)).iff ((X.or b).or C.box)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_or]
        cases X.propEval v <;> cases b.propEval v <;> cases C.box.propEval v <;> rfl
    exact (ih (b.or C.box)).iff_trans (foldOrBoxes_congr hassoc Cs)

private lemma elemDisj_or {D₁ D₂ : ModalFOFormula L Var}
    (h1 : IsElemDisj D₁) (h2 : IsElemDisj D₂) :
    ∃ D : ModalFOFormula L Var, IsElemDisj D ∧ IsThesis ((D₁.or D₂).iff D) := by
  rcases h1 with ⟨A₁, B₁, Cs₁, hA₁, hB₁, hCs₁, rfl⟩
  rcases h2 with ⟨A₂, B₂, Cs₂, hA₂, hB₂, hCs₂, rfl⟩
  refine ⟨foldOrBoxes ((A₁.or A₂).or (B₁.or B₂).dia) (Cs₂ ++ Cs₁),
    ⟨A₁.or A₂, B₁.or B₂, Cs₂ ++ Cs₁, ⟨hA₁, hA₂⟩, ⟨hB₁, hB₂⟩,
      fun C hC ↦ (List.mem_append.mp hC).elim (hCs₂ C) (hCs₁ C), rfl⟩, ?_⟩
  have hstep1 : IsThesis (((foldOrBoxes (A₁.or B₁.dia) Cs₁).or
      (foldOrBoxes (A₂.or B₂.dia) Cs₂)).iff
      (foldOrBoxes ((A₁.or B₁.dia).or (foldOrBoxes (A₂.or B₂.dia) Cs₂)) Cs₁)) :=
    foldOrBoxes_or_comm (A₁.or B₁.dia) (foldOrBoxes (A₂.or B₂.dia) Cs₂) Cs₁
  have hstep2 : IsThesis ((foldOrBoxes ((A₁.or B₁.dia).or (foldOrBoxes (A₂.or B₂.dia) Cs₂))
      Cs₁).iff (foldOrBoxes (foldOrBoxes ((A₁.or B₁.dia).or (A₂.or B₂.dia)) Cs₂) Cs₁)) :=
    foldOrBoxes_congr (or_foldOrBoxes (A₁.or B₁.dia) (A₂.or B₂.dia) Cs₂) Cs₁
  have hbase : IsThesis (((A₁.or B₁.dia).or (A₂.or B₂.dia)).iff
      ((A₁.or A₂).or (B₁.or B₂).dia)) := by
    have hperm : IsThesis (((A₁.or B₁.dia).or (A₂.or B₂.dia)).iff
        ((A₁.or A₂).or (B₁.dia.or B₂.dia))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or,
          ModalFOFormula.propEval_or]
        cases A₁.propEval v <;> cases B₁.dia.propEval v <;>
          cases A₂.propEval v <;> cases B₂.dia.propEval v <;> rfl
    exact hperm.iff_trans (or_congr (iff_refl (A₁.or A₂)) (dia_or_iff B₁ B₂).iff_symm)
  rw [foldOrBoxes_append]
  exact hstep1.iff_trans (hstep2.iff_trans (foldOrBoxes_congr (foldOrBoxes_congr hbase Cs₂) Cs₁))

private lemma conjForm_and {F₁ F₂ : ModalFOFormula L Var}
    (h1 : IsConjForm F₁) (h2 : IsConjForm F₂) :
    ∃ F : ModalFOFormula L Var, IsConjForm F ∧ IsThesis ((F₁.and F₂).iff F) := by
  induction h1 with
  | single hD => exact ⟨_, IsConjForm.and hD h2, iff_refl _⟩
  | @and D G hD _ ih =>
    obtain ⟨H, hH, heq⟩ := ih
    have hassoc : IsThesis (((D.and G).and F₂).iff (D.and (G.and F₂))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_and, ModalFOFormula.propEval_and,
          ModalFOFormula.propEval_and, ModalFOFormula.propEval_and]
        cases D.propEval v <;> cases G.propEval v <;> cases F₂.propEval v <;> rfl
    exact ⟨D.and H, IsConjForm.and hD hH, hassoc.iff_trans (and_congr (iff_refl D) heq)⟩

private lemma conjForm_or_elemDisj {D F : ModalFOFormula L Var}
    (hD : IsElemDisj D) (hF : IsConjForm F) :
    ∃ G : ModalFOFormula L Var, IsConjForm G ∧ IsThesis ((D.or F).iff G) := by
  induction hF with
  | single hE =>
    obtain ⟨H, hH, heq⟩ := elemDisj_or hD hE
    exact ⟨H, IsConjForm.single hH, heq⟩
  | @and E F₁ hE _ ih =>
    obtain ⟨D', hD', heq1⟩ := elemDisj_or hD hE
    obtain ⟨G', hG', heq2⟩ := ih
    have hdist : IsThesis ((D.or (E.and F₁)).iff ((D.or E).and (D.or F₁))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_and,
          ModalFOFormula.propEval_and, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or]
        cases D.propEval v <;> cases E.propEval v <;> cases F₁.propEval v <;> rfl
    exact ⟨D'.and G', IsConjForm.and hD' hG', hdist.iff_trans (and_congr heq1 heq2)⟩

private lemma conjForm_or {F₁ F₂ : ModalFOFormula L Var}
    (h1 : IsConjForm F₁) (h2 : IsConjForm F₂) :
    ∃ G : ModalFOFormula L Var, IsConjForm G ∧ IsThesis ((F₁.or F₂).iff G) := by
  induction h1 with
  | single hD => exact conjForm_or_elemDisj hD h2
  | @and D G₁ hD _ ih =>
    obtain ⟨H₁, hH₁, heq1⟩ := conjForm_or_elemDisj hD h2
    obtain ⟨H₂, hH₂, heq2⟩ := ih
    have hcomm1 : IsThesis (((D.and G₁).or F₂).iff ((D.or F₂).and (G₁.or F₂))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_and,
          ModalFOFormula.propEval_and, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or]
        cases D.propEval v <;> cases G₁.propEval v <;> cases F₂.propEval v <;> rfl
    obtain ⟨K, hK, heqK⟩ := conjForm_and hH₁ hH₂
    exact ⟨K, hK, hcomm1.iff_trans ((and_congr heq1 heq2).iff_trans heqK)⟩

private lemma elemDisj_of_box_isBoxFree {C : ModalFOFormula L Var} (hC : C.IsBoxFree) :
    ∃ D : ModalFOFormula L Var, IsElemDisj D ∧ IsThesis (C.box.iff D) := by
  let U := unsatBoxFree C
  have hU : U.IsBoxFree := isBoxFree_unsatBoxFree C
  have hnegBase : IsThesis (U.or U.dia).neg := by
    have ht : IsThesis (U.neg.imp (U.dia.neg.imp (U.or U.dia).neg)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg,
          ModalFOFormula.propEval_neg, ModalFOFormula.propEval_or]
        cases U.propEval v <;> cases U.dia.propEval v <;> rfl
    exact (ht.mp (isThesis_neg_unsatBoxFree C)).mp (isThesis_neg_dia_unsatBoxFree C)
  refine ⟨(U.or U.dia).or C.box, ⟨U, U, [C], hU, hU, by simp [hC], rfl⟩, ?_⟩
  exact or_false_left_iff hnegBase

private lemma elemDisj_of_dia_isBoxFree {B : ModalFOFormula L Var} (hB : B.IsBoxFree) :
    ∃ D : ModalFOFormula L Var, IsElemDisj D ∧ IsThesis (B.dia.iff D) := by
  let U := unsatBoxFree B
  refine ⟨U.or B.dia, ⟨U, B, [], isBoxFree_unsatBoxFree B, hB, by simp, rfl⟩, ?_⟩
  exact or_false_left_iff (isThesis_neg_unsatBoxFree B)

private lemma neg_foldOrBoxes {b : ModalFOFormula L Var} {Cs : List (ModalFOFormula L Var)}
    (hb : ∃ F₀ : ModalFOFormula L Var, IsConjForm F₀ ∧ IsThesis (b.neg.iff F₀))
    (hCs : ∀ C ∈ Cs, C.IsBoxFree) :
    ∃ F : ModalFOFormula L Var, IsConjForm F ∧ IsThesis ((foldOrBoxes b Cs).neg.iff F) := by
  induction Cs generalizing b with
  | nil => exact hb
  | cons C Cs ih =>
    obtain ⟨F₀, hF₀, heq₀⟩ := hb
    have hC : C.IsBoxFree := hCs C List.mem_cons_self
    obtain ⟨DC, hDC, heqC⟩ := elemDisj_of_dia_isBoxFree (B := C.neg) hC
    have hnegBox : IsThesis (C.box.neg.iff C.neg.dia) := by
      rw [ModalFOFormula.dia_def]
      exact neg_congr (box_congr (iff_intro (dni C) (dne C)))
    have hdm : IsThesis ((b.or C.box).neg.iff (C.box.neg.and b.neg)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_or,
          ModalFOFormula.propEval_and, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
        cases b.propEval v <;> cases C.box.propEval v <;> rfl
    have hbase' : ∃ F₁, IsConjForm F₁ ∧ IsThesis ((b.or C.box).neg.iff F₁) :=
      ⟨DC.and F₀, IsConjForm.and hDC hF₀,
        hdm.iff_trans (and_congr (hnegBox.iff_trans heqC) heq₀)⟩
    exact ih hbase' fun X hX ↦ hCs X (List.mem_cons_of_mem C hX)

private lemma elemDisj_neg {D : ModalFOFormula L Var} (hD : IsElemDisj D) :
    ∃ F : ModalFOFormula L Var, IsConjForm F ∧ IsThesis (D.neg.iff F) := by
  rcases hD with ⟨A, B, Cs, hA, hB, hCs, rfl⟩
  obtain ⟨DA, hDA, heqA⟩ := elemDisj_of_isBoxFree (A := A.neg) hA
  obtain ⟨DB, hDB, heqB⟩ := elemDisj_of_box_isBoxFree (C := B.neg) hB
  have hdm : IsThesis ((A.or B.dia).neg.iff (A.neg.and B.dia.neg)) :=
    axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_or,
        ModalFOFormula.propEval_and, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
      cases A.propEval v <;> cases B.dia.propEval v <;> rfl
  have hdiaNeg : IsThesis (B.dia.neg.iff B.neg.box) := by
    rw [ModalFOFormula.dia_def]
    exact iff_intro (dne B.neg.box) (dni B.neg.box)
  have hbase : ∃ F₀, IsConjForm F₀ ∧ IsThesis ((A.or B.dia).neg.iff F₀) :=
    ⟨DA.and DB, IsConjForm.and hDA (IsConjForm.single hDB),
      hdm.iff_trans (and_congr heqA (hdiaNeg.iff_trans heqB))⟩
  exact neg_foldOrBoxes hbase hCs

private lemma conjForm_neg {F : ModalFOFormula L Var} (hF : IsConjForm F) :
    ∃ G : ModalFOFormula L Var, IsConjForm G ∧ IsThesis (F.neg.iff G) := by
  induction hF with
  | single hD => exact elemDisj_neg hD
  | @and D F₁ hD _ ih =>
    obtain ⟨G₁, hG₁, heq1⟩ := elemDisj_neg hD
    obtain ⟨G₂, hG₂, heq2⟩ := ih
    obtain ⟨H, hH, heqH⟩ := conjForm_or hG₁ hG₂
    have hdm : IsThesis ((D.and F₁).neg.iff (D.neg.or F₁.neg)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_and,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
        cases D.propEval v <;> cases F₁.propEval v <;> rfl
    exact ⟨H, hH, hdm.iff_trans ((or_congr heq1 heq2).iff_trans heqH)⟩

private lemma box_foldOrBoxes (base : ModalFOFormula L Var)
    (Cs : List (ModalFOFormula L Var)) :
    IsThesis ((foldOrBoxes base Cs).box.iff (foldOrBoxes base.box Cs)) := by
  induction Cs generalizing base with
  | nil => exact iff_refl base.box
  | cons C Cs ih =>
    exact (ih (base.or C.box)).iff_trans (foldOrBoxes_congr (isThesis_1a base C) Cs)

private lemma elemDisj_box {D : ModalFOFormula L Var} (hD : IsElemDisj D) :
    ∃ E : ModalFOFormula L Var, IsElemDisj E ∧ IsThesis (D.box.iff E) := by
  rcases hD with ⟨A, B, Cs, hA, hB, hCs, rfl⟩
  let U := unsatBoxFree A
  have hU : U.IsBoxFree := isBoxFree_unsatBoxFree A
  refine ⟨foldOrBoxes (U.or B.dia) (A :: Cs),
    ⟨U, B, A :: Cs, hU, hB, fun C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ hA) (hCs C),
      rfl⟩, ?_⟩
  have h1 : IsThesis ((foldOrBoxes (A.or B.dia) Cs).box.iff (foldOrBoxes (A.or B.dia).box Cs)) :=
    box_foldOrBoxes (A.or B.dia) Cs
  have h2 : IsThesis ((A.or B.dia).box.iff ((U.or B.dia).or A.box)) := by
    have hcomm : IsThesis ((A.box.or B.dia).iff (B.dia.or A.box)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_or, ModalFOFormula.propEval_or]
        cases A.box.propEval v <;> cases B.dia.propEval v <;> rfl
    have hins : IsThesis (B.dia.iff (U.or B.dia)) :=
      or_false_left_iff (isThesis_neg_unsatBoxFree A)
    exact (isThesis_1a_dia A B).iff_trans (hcomm.iff_trans (or_congr hins (iff_refl A.box)))
  exact h1.iff_trans (foldOrBoxes_congr h2 Cs)

private lemma conjForm_box {F : ModalFOFormula L Var} (hF : IsConjForm F) :
    ∃ G : ModalFOFormula L Var, IsConjForm G ∧ IsThesis (F.box.iff G) := by
  induction hF with
  | single hD =>
    obtain ⟨E, hE, heq⟩ := elemDisj_box hD
    exact ⟨E, IsConjForm.single hE, heq⟩
  | @and D F₁ hD _ ih =>
    obtain ⟨E, hE, heq1⟩ := elemDisj_box hD
    obtain ⟨G₁, hG₁, heq2⟩ := ih
    exact ⟨E.and G₁, IsConjForm.and hE hG₁,
      (box_and_iff D F₁).iff_trans (and_congr heq1 heq2)⟩

private lemma all_foldOrBoxes (x : Var) (base : ModalFOFormula L Var)
    (Cs : List (ModalFOFormula L Var)) :
    IsThesis (((foldOrBoxes base Cs).all x).iff (foldOrBoxes (base.all x) Cs)) := by
  induction Cs generalizing base with
  | nil => exact iff_refl (base.all x)
  | cons C Cs ih =>
    exact (ih (base.or C.box)).iff_trans (foldOrBoxes_congr (isThesis_1d x base C) Cs)

private lemma elemDisj_all (x : Var) {D : ModalFOFormula L Var} (hD : IsElemDisj D) :
    ∃ E : ModalFOFormula L Var, IsElemDisj E ∧ IsThesis ((D.all x).iff E) := by
  rcases hD with ⟨A, B, Cs, hA, hB, hCs, rfl⟩
  refine ⟨foldOrBoxes ((A.all x).or B.dia) Cs,
    ⟨A.all x, B, Cs, hA, hB, hCs, rfl⟩, ?_⟩
  exact (all_foldOrBoxes x (A.or B.dia) Cs).iff_trans
    (foldOrBoxes_congr (isThesis_1d_dia x A B) Cs)

private lemma conjForm_all (x : Var) {F : ModalFOFormula L Var} (hF : IsConjForm F) :
    ∃ G : ModalFOFormula L Var, IsConjForm G ∧ IsThesis ((F.all x).iff G) := by
  induction hF with
  | single hD =>
    obtain ⟨E, hE, heq⟩ := elemDisj_all x hD
    exact ⟨E, IsConjForm.single hE, heq⟩
  | @and D F₁ hD _ ih =>
    obtain ⟨E, hE, heq1⟩ := elemDisj_all x hD
    obtain ⟨G₁, hG₁, heq2⟩ := ih
    exact ⟨E.and G₁, IsConjForm.and hE hG₁,
      (all_and_iff x D F₁).iff_trans (and_congr heq1 heq2)⟩

/-- Every formula $A \in \mathcal{L}(\forall, \BOX)$ is provably equivalent in $\mathsf{FOL\BOX}$
to a conjunctive form of elementary disjunctions. -/
theorem exists_conjForm (A : ModalFOFormula L Var) :
    ∃ F : ModalFOFormula L Var, IsConjForm F ∧ IsThesis (A.iff F) := by
  induction A with
  | rel R xs =>
    obtain ⟨D, hD, heq⟩ := elemDisj_of_isBoxFree (ModalFOFormula.isBoxFree_rel R xs)
    exact ⟨D, IsConjForm.single hD, heq⟩
  | equal x y =>
    obtain ⟨D, hD, heq⟩ := elemDisj_of_isBoxFree (ModalFOFormula.isBoxFree_equal x y)
    exact ⟨D, IsConjForm.single hD, heq⟩
  | neg A ih =>
    obtain ⟨F, hF, heq⟩ := ih
    obtain ⟨G, hG, heqG⟩ := conjForm_neg hF
    exact ⟨G, hG, (neg_congr heq).iff_trans heqG⟩
  | imp A B ihA ihB =>
    obtain ⟨FA, hFA, heqA⟩ := ihA
    obtain ⟨FB, hFB, heqB⟩ := ihB
    obtain ⟨NFA, hNFA, heqNA⟩ := conjForm_neg hFA
    obtain ⟨G, hG, heqG⟩ := conjForm_or hNFA hFB
    have himpOr : IsThesis ((A.imp B).iff (A.neg.or B)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_iff, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_or, ModalFOFormula.propEval_neg]
        cases A.propEval v <;> cases B.propEval v <;> rfl
    exact ⟨G, hG, himpOr.iff_trans
      ((or_congr ((neg_congr heqA).iff_trans heqNA) heqB).iff_trans heqG)⟩
  | all x A ih =>
    obtain ⟨F, hF, heq⟩ := ih
    obtain ⟨G, hG, heqG⟩ := conjForm_all x hF
    exact ⟨G, hG, (all_congr x heq).iff_trans heqG⟩
  | box A ih =>
    obtain ⟨F, hF, heq⟩ := ih
    obtain ⟨G, hG, heqG⟩ := conjForm_box hF
    exact ⟨G, hG, (box_congr heq).iff_trans heqG⟩

end SpecificEquivalencesAndNormalForm

section SpecificTheses

open IsThesis

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Barcan formula in $\mathsf{FOL\BOX}$: $\forall x \BOX A \to \BOX \forall x A$. -/
theorem isThesis_barcan (x : Var) (A : ModalFOFormula L Var) :
    IsThesis ((A.box.all x).imp (A.all x).box) :=
  (all_self x A.box).imp_trans ((box_4 A).imp_trans (box_mono (axMix x A)))

/-- Converse Barcan formula in $\mathsf{FOL\BOX}$: $\BOX \forall x A \to \forall x \BOX A$. -/
theorem isThesis_converse_barcan (x : Var) (A : ModalFOFormula L Var) :
    IsThesis ((A.all x).box.imp (A.box.all x)) :=
  (box_mono (all_self x A)).imp_trans ((box_4 A).imp_trans (axMix x A.box))

/-- Distinct variables are not provably equal as a thesis: $\neg \BOX (x = y)$ for $x \neq y$. -/
theorem isThesis_neg_box_equal_of_ne {x y : Var} (hxy : x ≠ y) :
    IsThesis ((ModalFOFormula.equal x y : ModalFOFormula L Var).box.neg) := by
  refine axBang (ModalFOFormula.isBoxFree_equal (L := L) x y) fun hfol ↦ ?_
  classical
  let M := ULift.{max u v w₀, 0} Bool
  let : L.Structure M := Inhabited.trivialStructure L
  have hv := validIn_of_mem_FOL hfol (VariableDomainStructure.ofStructure L M)
  let val : (VariableDomainStructure.ofStructure L M).Valuation Var :=
    fun z _ ↦ if z = x then ULift.up true else ULift.up false
  have heq : val x PUnit.unit = val y PUnit.unit := hv val PUnit.unit
  simp only [val, ↓reduceIte, hxy.symm] at heq
  exact Bool.noConfusion (congrArg ULift.down heq)

/-- Negated equality is never a thesis: $\neg \BOX \neg (x = y)$. -/
theorem isThesis_neg_box_neg_equal (x y : Var) :
    IsThesis ((ModalFOFormula.equal x y : ModalFOFormula L Var).neg.box.neg) := by
  refine axBang (ModalFOFormula.isBoxFree_equal (L := L) x y) fun hfol ↦ ?_
  let M := PUnit.{max u v w₀ + 1}
  let : L.Structure M := Inhabited.trivialStructure L
  have hv := validIn_of_mem_FOL hfol (VariableDomainStructure.ofStructure L M)
  exact hv (fun _ _ ↦ PUnit.unit) PUnit.unit rfl

/-- Atomic predicate formulas are never theses: $\neg \BOX P(x_1, \dots, x_n)$. -/
theorem isThesis_neg_box_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    IsThesis ((ModalFOFormula.rel R xs).box.neg) := by
  refine axBang (ModalFOFormula.isBoxFree_rel R xs) fun hfol ↦ ?_
  let M := PUnit.{max u v w₀ + 1}
  let sFalse : L.Structure M :=
    { funMap := fun _ _ ↦ PUnit.unit
      RelMap := fun _ _ ↦ False }
  let B : VariableDomainStructure.{u, v, 0, max u v w₀} L :=
    @VariableDomainStructure.ofStructure L M ⟨PUnit.unit⟩ sFalse
  have hv := validIn_of_mem_FOL hfol B
  exact hv (fun _ _ ↦ PUnit.unit) PUnit.unit

/-- Negated atomic predicate formulas are never theses: $\neg \BOX \neg P(x_1, \dots, x_n)$. -/
theorem isThesis_neg_box_neg_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    IsThesis ((ModalFOFormula.rel R xs).neg.box.neg) := by
  refine axBang (ModalFOFormula.isBoxFree_rel R xs) fun hfol ↦ ?_
  let M := PUnit.{max u v w₀ + 1}
  let sTrue : L.Structure M :=
    { funMap := fun _ _ ↦ PUnit.unit
      RelMap := fun _ _ ↦ True }
  let B : VariableDomainStructure.{u, v, 0, max u v w₀} L :=
    @VariableDomainStructure.ofStructure L M ⟨PUnit.unit⟩ sTrue
  have hv := validIn_of_mem_FOL hfol B
  exact hv (fun _ _ ↦ PUnit.unit) PUnit.unit trivial

/-- Specific thesis $\forall x \BOX A \to \BOX A(y/x)$ under $\forall\BOX$-substitutability. -/
theorem isThesis_all_box_imp_box_substFree {y x : Var} {A : ModalFOFormula L Var}
    (hsub : A.IsSubstitutable y x) :
    IsThesis ((A.box.all x).imp (A.substFree y x).box) :=
  (isThesis_barcan x A).imp_trans (box_mono (axAll1 hsub))

/-- Specific thesis $\POS \exists x A \to \POS A(y/x)$ when `y` is substitutable for `x` in `A`
and either `y = x` or `y` does not occur $\forall\BOX$-free in `A`. -/
theorem isThesis_dia_ex_imp_dia_substFree {y x : Var} {A : ModalFOFormula L Var}
    (hy : y = x ∨ ¬ A.hasFreeOcc y) (hsub : A.IsSubstitutable y x) :
    IsThesis (((A.ex x).dia).imp (A.substFree y x).dia) := by
  rw [ModalFOFormula.dia_def, ModalFOFormula.dia_def, ModalFOFormula.ex_def]
  refine contrapose ?_
  rcases hy with rfl | hyFree
  · rw [ModalFOFormula.substFree_self]
    exact (box_4 A.neg).imp_trans
      ((box_mono (axMix y A.neg)).imp_trans (box_mono (dni (A.neg.all y))))
  · have hstep1 : IsThesis ((A.substFree y x).neg.box.imp
        (((A.neg.substFree y x).all y).box)) := by
      rw [← ModalFOFormula.substFree_neg]
      exact (box_4 (A.substFree y x).neg).imp_trans (box_mono (axMix y (A.substFree y x).neg))
    have hstep2 : IsThesis (((A.neg.substFree y x).all y).imp (A.neg.all x)) :=
      all_substFree_imp_all (A := A.neg) hyFree hsub
    exact hstep1.imp_trans ((box_mono hstep2).imp_trans (box_mono (dni (A.neg.all x))))

end SpecificTheses

end Papers.arxiv_2406_16133
