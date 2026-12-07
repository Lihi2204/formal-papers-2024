module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ModalDuality
public import Papers.arxiv_2401_13597.ModalCompleteness

import Mathlib.Tactic.Push

/-!
# Incompleteness for Euclidean `K5` and Unsoundness vs. Completeness of `S5`

Formalization under standard Lean axioms of Section 7 of Eckhardt and Pym,
*Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`): Euclidean modal
counterrelations refuting axiom `5` (`◇φ → □◇φ`) in `systemK5`, plus
the exact collapse analysis for `systemS5` (`KT5`) showing that every `systemS5`-modal relation
coincides semantically with `totalConsistentModalRel`, making `systemS5` *complete* for Hilbert
provability (including axiom `5`) while *unsound* with respect to `S5` Kripke validity on `◇p`.

## Main declarations

- `Papers.arxiv_2401_13597.euclideanCounterRel`,
  `Papers.arxiv_2401_13597.isGammaModalRelation_systemK5_euclideanCounterRel`,
  `Papers.arxiv_2401_13597.not_modalBESEntails_axiomFive_systemK5`,
  `Papers.arxiv_2401_13597.not_modalBESValid_axiomFive_systemK5`,
  `Papers.arxiv_2401_13597.not_diaBESValid_axiomFive_systemK5`,
  `Papers.arxiv_2401_13597.exists_modalTheorem_not_modalBESValid_systemK5`: Euclidean
  counterrelations refuting axiom `5` and proving `K5` base-extension incompleteness.
- `Papers.arxiv_2401_13597.modalValidAt_congr_of_isConsistent`,
  `Papers.arxiv_2401_13597.IsGammaModalRelation.rel_of_isConsistent_of_axT_axFive`,
  `Papers.arxiv_2401_13597.IsGammaModalRelation.modalValidAt_iff_totalConsistent_of_systemS5`,
  `Papers.arxiv_2401_13597.modalBESValid_axiomFive_systemS5`,
  `Papers.arxiv_2401_13597.modalTheorem_systemS5_modalBESValid`,
  `Papers.arxiv_2401_13597.modalBESValid_systemS5_diamond_var`,
  `Papers.arxiv_2401_13597.not_kripkeValid_systemS5_diamond_var`,
  `Papers.arxiv_2401_13597.exists_modalBESValid_not_kripkeValid_systemS5`: `S5` collapse to
  `totalConsistentModalRel`, proving `S5` completeness and `S5` unsoundness on `◇p`.

## Source correspondence

- `modalPTS.tex` (`\label{sec:Euclidean}`,
  lines 1161–1203): `euclideanCounterRel`, `not_modalBESEntails_axiomFive_systemK5`,
  `not_modalBESValid_axiomFive_systemK5`, `exists_modalTheorem_not_modalBESValid_systemK5`, and
  the `systemS5` collapse and unsoundness analysis clarifying line 1166.

## Formalization Notes

`Lemma 15` (`\label{lem:Euclidean}`, lines 1170–1173) holds as stated (witnessed by `K5` in
`exists_modalTheorem_not_modalBESValid_systemK5_nat`). However, the prose claim at line 1166 that
the semantics *"is incomplete for any euclidean modal logic"* (preventing it from reaching `S5`)
does not hold for `S5` itself: reflexive + Euclidean + downward-closure conditions force every
`systemS5`-modal relation to agree with `totalConsistentModalRel` on consistent bases, validating
axiom `5` and all `S5` Hilbert theorems (`modalTheorem_systemS5_modalBESValid`), while instead
violating **soundness** (`◇p` is `ModalBESValid systemS5` over `[Nontrivial At]` yet fails in
1-world `S5` Kripke models). See `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2401_13597

/-! ### Incompleteness for Euclidean `K5` (`lem:Euclidean`) -/

/-- Euclidean modal counterrelation built from `B₀ := maxBase ∅`, `C₀ := {BaseRule.ofAxiom p}`,
`D₀ := maxBase {q}`, `E₀ := maxBase {p}`, and `F₀ := maxBase {p, q}`. -/
def euclideanCounterRel {At : Type u} (p q : At) (X Y : Base At) : Prop :=
  let B₀ : Base At := maxBase ∅
  let C₀ : Base At := {BaseRule.ofAxiom p}
  let D₀ : Base At := maxBase {q}
  let E₀ : Base At := maxBase {p}
  let F₀ : Base At := maxBase {p, q}
  (IsInconsistent X ∧ IsInconsistent Y) ∨ (IsConsistent X ∧ IsConsistent Y ∧
    (((X ⊆ B₀ ∨ X ⊆ F₀ ∨ X ⊆ D₀) ∧ (Y = C₀ ∨ Y = D₀)) ∨ (X ⊆ E₀ ∧ Y = D₀)))

/-- Pointwise characterization of `euclideanCounterRel p q`. -/
@[simp, grind =]
theorem euclideanCounterRel_apply {At : Type u} (p q : At) (X Y : Base At) :
    euclideanCounterRel p q X Y ↔ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧
        (((X ⊆ maxBase ∅ ∨ X ⊆ maxBase {p, q} ∨ X ⊆ maxBase {q}) ∧
          (Y = {BaseRule.ofAxiom p} ∨ Y = maxBase {q})) ∨ (X ⊆ maxBase {p} ∧ Y = maxBase {q}))) :=
  Iff.rfl

private lemma isConsistent_singleton_ofAxiom {At : Type u} {p q : At} (hpq : p ≠ q) :
    IsConsistent ({BaseRule.ofAxiom p} : Base At) :=
  isConsistent_iff.mpr ⟨q, by simp [hpq.symm]⟩

private lemma singleton_ofAxiom_subset_maxBase {At : Type u} {p : At} {T : Set At} (hp : p ∈ T) :
    ({BaseRule.ofAxiom p} : Base At) ⊆ maxBase T := fun _ hr ↦ by
  rw [Set.mem_singleton_iff.mp hr, mem_maxBase_iff]; exact fun _ ↦ hp

/-- For any distinct atoms `p ≠ q`, `euclideanCounterRel p q` is a `systemK5`-modal relation. -/
theorem isGammaModalRelation_systemK5_euclideanCounterRel {At : Type u} {p q : At} (hpq : p ≠ q) :
    IsGammaModalRelation systemK5 (euclideanCounterRel p q) := by
  refine ⟨isModalRelation_of_consistentPart (fun B _ hB _ hP ↦ ?_) (fun _ _ D _ _ hP hDB ↦ ?_),
    isGammaFrame_systemK5.mpr ?_⟩
  · rcases hP with ⟨hBB | hBF | hBD, hY⟩ | ⟨hBE, rfl⟩
    · exact ⟨_, hBB, isMaxConsistent_maxBase_empty p, Or.inl ⟨Or.inl Set.Subset.rfl, hY⟩⟩
    · by_cases hF : ({p, q} : Set At) = Set.univ
      · obtain ⟨M, hBM, hMmax⟩ := hB.exists_isMaxConsistent_superset
        have hMF : M ⊆ maxBase {p, q} := fun _ _ ↦ by
          rw [hF, mem_maxBase_iff]; exact fun _ ↦ trivial
        exact ⟨M, hBM, hMmax, Or.inl ⟨Or.inr (Or.inl hMF), hY⟩⟩
      · exact ⟨_, hBF, isMaxConsistent_maxBase hF, Or.inl ⟨Or.inr (Or.inl Set.Subset.rfl), hY⟩⟩
    · exact ⟨_, hBD, isMaxConsistent_maxBase_singleton hpq,
        Or.inl ⟨Or.inr (Or.inr Set.Subset.rfl), hY⟩⟩
    · exact ⟨_, hBE, isMaxConsistent_maxBase_singleton hpq.symm, Or.inr ⟨Set.Subset.rfl, rfl⟩⟩
  · rcases hP with ⟨hBB | hBF | hBD, hY⟩ | ⟨hBE, rfl⟩
    · exact Or.inl ⟨Or.inl (hDB.trans hBB), hY⟩
    · exact Or.inl ⟨Or.inr (Or.inl (hDB.trans hBF)), hY⟩
    · exact Or.inl ⟨Or.inr (Or.inr (hDB.trans hBD)), hY⟩
    · exact Or.inr ⟨hDB.trans hBE, rfl⟩
  · rintro X Y Z (⟨hX, hY⟩ | ⟨hX, hY, hXY⟩) (⟨hX', hZ⟩ | ⟨hX', hZ, hXZ⟩)
    · exact Or.inl ⟨hY, hZ⟩
    · exact False.elim (hX' hX)
    · exact False.elim (hX hX')
    · refine Or.inr ⟨hY, hZ, Or.inl ⟨?_, ?_⟩⟩
      · rcases hXY with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl (singleton_ofAxiom_subset_maxBase (Set.mem_insert p {q})))
        · exact Or.inr (Or.inr Set.Subset.rfl)
        · exact Or.inr (Or.inr Set.Subset.rfl)
      · rcases hXZ with ⟨_, hZeq⟩ | ⟨_, rfl⟩
        · exact hZeq
        · exact Or.inr rfl

/-- Under `euclideanCounterRel p q`, `DiaValidAt` validates `◇p` at `B₀ = maxBase ∅`. -/
theorem diaValidAt_euclideanCounterRel_dia {At : Type u} {p q : At} (hpq : p ≠ q) :
    DiaValidAt (euclideanCounterRel p q) (maxBase ∅) (DiaModalFormula.var p).dia :=
  let hB₀ := isMaxConsistent_maxBase_empty p
  (hB₀.diaValidAt_dia_iff (isGammaModalRelation_systemK5_euclideanCounterRel hpq).1 (.var p)).mpr
    ⟨{BaseRule.ofAxiom p}, Or.inr ⟨hB₀.isConsistent, isConsistent_singleton_ofAxiom hpq,
      Or.inl ⟨Or.inl Set.Subset.rfl, Or.inl rfl⟩⟩, by simp⟩

/-- Under `euclideanCounterRel p q`, `ModalValidAt` validates `◇p` at `B₀ = maxBase ∅`. -/
theorem modalValidAt_euclideanCounterRel_diamond {At : Type u} {p q : At} (hpq : p ≠ q) :
    ModalValidAt (euclideanCounterRel p q) (maxBase ∅) (UnimodalFormula.var p).diamond := by
  have hneg := (diaValidAt_euclideanCounterRel_dia hpq).dia_imp_neg_box_neg
    (isGammaModalRelation_systemK5_euclideanCounterRel hpq).1
  rw [← diaValidAt_toDiaModal_iff]; simpa [UnimodalFormula.diamond_def] using hneg

private lemma euclideanCounterRel_maxBase_singleton_eq {At : Type u} {p q : At} (hpq : p ≠ q)
    (h3 : ∃ r : At, r ≠ p ∧ r ≠ q) {Y : Base At}
    (hrel : euclideanCounterRel p q (maxBase {p}) Y) : Y = maxBase {q} := by
  obtain ⟨r, hrp, hrq⟩ := h3
  rcases hrel with ⟨hins, _⟩ | ⟨_, _, ⟨hsub, _⟩ | ⟨_, rfl⟩⟩
  · exact False.elim ((isMaxConsistent_maxBase_singleton hpq.symm).isConsistent hins)
  · exfalso
    rcases hsub with hB | hF | hD
    · exact mem_maxBase_iff.mp
        (hB (mem_maxBase_iff (r := BaseRule.ofAxiom p).mpr fun _ ↦ Set.mem_singleton p)) (by simp)
    · have hmemE : BaseRule.ofSingle q r ∈ maxBase ({p} : Set At) :=
        mem_maxBase_iff.mpr fun hsub ↦ False.elim (hpq.symm (hsub (by simp)))
      have hconc := mem_maxBase_iff.mp (hF hmemE) (by simp)
      simp only [BaseRule.conclusion_ofSingle, Set.mem_insert_iff, Set.mem_singleton_iff] at hconc
      rcases hconc with rfl | hrq'
      · exact hrp rfl
      · exact hrq hrq'
    · exact hpq (mem_maxBase_iff.mp
        (hD (mem_maxBase_iff (r := BaseRule.ofAxiom p).mpr fun _ ↦ Set.mem_singleton p)) (by simp))
  · rfl

/-- Given `r ∉ {p, q}`, `euclideanCounterRel p q` refutes `□◇p` at `B₀` under `ModalValidAt`. -/
theorem not_modalValidAt_euclideanCounterRel_diamond_box {At : Type u} {p q : At} (hpq : p ≠ q)
    (h3 : ∃ r : At, r ≠ p ∧ r ≠ q) :
    ¬ ModalValidAt (euclideanCounterRel p q) (maxBase ∅) (UnimodalFormula.var p).diamond.box := by
  have hB₀ := isMaxConsistent_maxBase_empty p
  have hE₀ := isMaxConsistent_maxBase_singleton hpq.symm
  have hD₀ := isMaxConsistent_maxBase_singleton hpq
  have hℜ := (isGammaModalRelation_systemK5_euclideanCounterRel hpq).1
  intro hbox
  have hC := hbox (maxBase ∅) {BaseRule.ofAxiom p} Set.Subset.rfl
    (Or.inr ⟨hB₀.isConsistent, isConsistent_singleton_ofAxiom hpq,
      Or.inl ⟨Or.inl Set.Subset.rfl, Or.inl rfl⟩⟩)
  obtain ⟨Y, hEY, hnotY⟩ := (hE₀.modalValidAt_diamond_iff hℜ (.var p)).mp
    (hC.mono (singleton_ofAxiom_subset_maxBase (Set.mem_singleton p)))
  obtain rfl := euclideanCounterRel_maxBase_singleton_eq hpq h3 hEY
  refine hnotY ?_
  rw [hD₀.modalValidAt_neg_iff hℜ, modalValidAt_var, baseClosure_maxBase]
  exact hpq

/-- Given `r ∉ {p, q}`, `euclideanCounterRel p q` refutes `□◇p` at `B₀` under `DiaValidAt`. -/
theorem not_diaValidAt_euclideanCounterRel_dia_box {At : Type u} {p q : At} (hpq : p ≠ q)
    (h3 : ∃ r : At, r ≠ p ∧ r ≠ q) :
    ¬ DiaValidAt (euclideanCounterRel p q) (maxBase ∅) (DiaModalFormula.var p).dia.box := by
  have hB₀ := isMaxConsistent_maxBase_empty p
  have hE₀ := isMaxConsistent_maxBase_singleton hpq.symm
  have hℜ := (isGammaModalRelation_systemK5_euclideanCounterRel hpq).1
  intro hbox
  rw [diaValidAt_box] at hbox
  have hC := hbox (maxBase ∅) {BaseRule.ofAxiom p} Set.Subset.rfl
    (Or.inr ⟨hB₀.isConsistent, isConsistent_singleton_ofAxiom hpq,
      Or.inl ⟨Or.inl Set.Subset.rfl, Or.inl rfl⟩⟩)
  obtain ⟨Y, hEY, hpY⟩ := (hE₀.diaValidAt_dia_iff hℜ (.var p)).mp
    (hC.mono (singleton_ofAxiom_subset_maxBase (Set.mem_singleton p)))
  obtain rfl := euclideanCounterRel_maxBase_singleton_eq hpq h3 hEY
  simp only [diaValidAt_var, baseClosure_maxBase, Set.mem_singleton_iff] at hpY; exact hpq hpY

private def euclideanNontrivialRel {At : Type u} (p : At) (X Y : Base At) : Prop :=
  (IsInconsistent X ∧ IsInconsistent Y) ∨ (IsConsistent X ∧ IsConsistent Y ∧
    (X ⊆ maxBase ∅ ∨ X ⊆ maxBase {p}) ∧ (Y = {BaseRule.ofAxiom p} ∨ Y = ∅))

private lemma isGammaModalRelation_systemK5_euclideanNontrivialRel {At : Type u} {p q : At}
    (hpq : p ≠ q) : IsGammaModalRelation systemK5 (euclideanNontrivialRel p) := by
  refine ⟨isModalRelation_of_consistentPart (fun B _ _ _ ⟨hsub, hY⟩ ↦ ?_)
      (fun _ _ D _ _ ⟨hsub, hY⟩ hDB ↦ ⟨hsub.imp (hDB.trans ·) (hDB.trans ·), hY⟩),
    isGammaFrame_systemK5.mpr ?_⟩
  · rcases hsub with hBB | hBP
    · exact ⟨_, hBB, isMaxConsistent_maxBase_empty p, Or.inl Set.Subset.rfl, hY⟩
    · exact ⟨_, hBP, isMaxConsistent_maxBase_singleton hpq.symm, Or.inr Set.Subset.rfl, hY⟩
  · rintro X Y Z (⟨hX, hY⟩ | ⟨hX, hY, _, hYeq⟩) (⟨hX', hZ⟩ | ⟨hX', hZ, _, hZeq⟩)
    · exact Or.inl ⟨hY, hZ⟩
    · exact False.elim (hX' hX)
    · exact False.elim (hX hX')
    · refine Or.inr ⟨hY, hZ, ?_, hZeq⟩
      rcases hYeq with rfl | rfl
      · exact Or.inr (singleton_ofAxiom_subset_maxBase (Set.mem_singleton p))
      · exact Or.inl (Set.empty_subset _)

private lemma not_rel_maxBase_singleton_of_euclideanNontrivialRel {At : Type u} {p q : At}
    (hpq : p ≠ q) {Y : Base At} (hDY : euclideanNontrivialRel p (maxBase {q}) Y) : False := by
  rcases hDY with ⟨hins, _⟩ | ⟨_, _, hDB | hDE, _⟩
  · exact (isMaxConsistent_maxBase_singleton hpq).isConsistent hins
  · exact mem_maxBase_iff.mp
      (hDB (mem_maxBase_iff (r := BaseRule.ofAxiom q).mpr fun _ ↦ Set.mem_singleton q)) (by simp)
  · exact hpq.symm (mem_maxBase_iff.mp
      (hDE (mem_maxBase_iff (r := BaseRule.ofAxiom q).mpr fun _ ↦ Set.mem_singleton q)) (by simp))

/-- Axiom `5` is not `ModalBESValid` for `systemK5` over any nontrivial atom type. -/
theorem not_modalBESValid_axiomFive_systemK5 {At : Type u} [Nontrivial At] (p : At) :
    ¬ ModalBESValid systemK5
        ((UnimodalFormula.var p).diamond.imp (UnimodalFormula.var p).diamond.box) := by
  obtain ⟨q, hqp⟩ := exists_ne p; have hpq := hqp.symm
  have hB₀ := isMaxConsistent_maxBase_empty p; have hD₀ := isMaxConsistent_maxBase_singleton hpq
  have hK5 := isGammaModalRelation_systemK5_euclideanNontrivialRel hpq; have : Nonempty At := ⟨p⟩
  intro hvalid
  have hdia : ModalValidAt (euclideanNontrivialRel p) (maxBase ∅) (UnimodalFormula.var p).diamond :=
    hB₀.modalValidAt_diamond_of_rel hK5.1 (Or.inr ⟨hB₀.isConsistent,
      isConsistent_singleton_ofAxiom hpq, Or.inl Set.Subset.rfl, Or.inl rfl⟩) (by simp)
  have h0 : ModalValidAt (euclideanNontrivialRel p) ∅ (UnimodalFormula.var p).diamond :=
    ((hvalid (maxBase ∅) (euclideanNontrivialRel p) hK5) (maxBase ∅) Set.Subset.rfl hdia)
      (maxBase ∅) ∅ Set.Subset.rfl
      (Or.inr ⟨hB₀.isConsistent, isConsistent_empty, Or.inl Set.Subset.rfl, Or.inr rfl⟩)
  obtain ⟨Y, hDY, _⟩ :=
    (hD₀.modalValidAt_diamond_iff hK5.1 (.var p)).mp (h0.mono (Set.empty_subset _))
  exact not_rel_maxBase_singleton_of_euclideanNontrivialRel hpq hDY

/-- Axiom `5` is not globally `ModalBESEntails`-entailed in `systemK5` (`◇p ⊮^K5 □◇p`). -/
theorem not_modalBESEntails_axiomFive_systemK5 {At : Type u} [Nontrivial At] (p : At) :
    ¬ ModalBESEntails systemK5 {(UnimodalFormula.var p).diamond}
        (UnimodalFormula.var p).diamond.box := by
  rw [modalBESEntails_singleton_iff_modalBESValid_imp]; exact not_modalBESValid_axiomFive_systemK5 p

/-- Axiom `5` in primitive-diamond syntax is not `DiaBESValid` for `systemK5`. -/
theorem not_diaBESValid_axiomFive_systemK5 {At : Type u} [Nontrivial At] (p : At) :
    ¬ DiaBESValid systemK5 ((DiaModalFormula.var p).dia.imp (DiaModalFormula.var p).dia.box) := by
  obtain ⟨q, hqp⟩ := exists_ne p; have hpq := hqp.symm
  have hB₀ := isMaxConsistent_maxBase_empty p
  have hK5 := isGammaModalRelation_systemK5_euclideanNontrivialRel hpq; have : Nonempty At := ⟨p⟩
  intro hvalid
  rw [diaBESValid_iff] at hvalid
  have hdia : DiaValidAt (euclideanNontrivialRel p) (maxBase ∅) (DiaModalFormula.var p).dia :=
    (hB₀.diaValidAt_dia_iff hK5.1 (.var p)).mpr ⟨{BaseRule.ofAxiom p}, Or.inr ⟨hB₀.isConsistent,
      isConsistent_singleton_ofAxiom hpq, Or.inl Set.Subset.rfl, Or.inl rfl⟩, by simp⟩
  have h0 : DiaValidAt (euclideanNontrivialRel p) ∅ (DiaModalFormula.var p).dia := by
    have hbox := (diaValidAt_imp.mp (hvalid (maxBase ∅) (euclideanNontrivialRel p) hK5))
      (maxBase ∅) Set.Subset.rfl hdia
    exact (diaValidAt_box.mp hbox) (maxBase ∅) ∅ Set.Subset.rfl
      (Or.inr ⟨hB₀.isConsistent, isConsistent_empty, Or.inl Set.Subset.rfl, Or.inr rfl⟩)
  obtain ⟨Y, hDY, _⟩ := (diaValidAt_dia.mp h0) (maxBase {q}) (Set.empty_subset _)
  exact not_rel_maxBase_singleton_of_euclideanNontrivialRel hpq hDY

/-- Incompleteness of modal base-extension semantics for `K5`: axiom `5` is a `systemK5` Hilbert
theorem and Kripke-valid, yet fails to be `ModalBESValid`. -/
theorem exists_modalTheorem_not_modalBESValid_systemK5 {At : Type u} [Nontrivial At] :
    ∃ φ : UnimodalFormula At,
      ModalTheorem systemK5 φ ∧ KripkeValid systemK5 φ ∧ ¬ ModalBESValid systemK5 φ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty At)
  let φ : UnimodalFormula At :=
    (UnimodalFormula.var p).diamond.imp (UnimodalFormula.var p).diamond.box
  have hthm : ModalTheorem systemK5 φ := ModalTheorem.axFive_of_mem axFive_mem_systemK5 (.var p)
  exact ⟨φ, hthm, hthm.kripkeValidUniv, not_modalBESValid_axiomFive_systemK5 p⟩

/-- Concrete `At = ℕ` instantiation of `exists_modalTheorem_not_modalBESValid_systemK5` together
with the direct `euclideanCounterRel 0 1` refutation (using `r = 2`). -/
theorem exists_modalTheorem_not_modalBESValid_systemK5_nat :
    ModalTheorem systemK5
        ((UnimodalFormula.var (0 : ℕ)).diamond.imp (UnimodalFormula.var (0 : ℕ)).diamond.box) ∧
      KripkeValid systemK5
        ((UnimodalFormula.var (0 : ℕ)).diamond.imp (UnimodalFormula.var (0 : ℕ)).diamond.box) ∧
      ¬ ModalBESValid systemK5
        ((UnimodalFormula.var (0 : ℕ)).diamond.imp (UnimodalFormula.var (0 : ℕ)).diamond.box) ∧
      (ModalValidAt (euclideanCounterRel (0 : ℕ) 1) (maxBase ∅)
          (UnimodalFormula.var 0).diamond ∧
        ¬ ModalValidAt (euclideanCounterRel (0 : ℕ) 1) (maxBase ∅)
          (UnimodalFormula.var 0).diamond.box) :=
  let hthm : ModalTheorem systemK5 _ := ModalTheorem.axFive_of_mem axFive_mem_systemK5 (.var 0)
  let h01 : (0 : ℕ) ≠ 1 := by decide
  ⟨hthm, hthm.kripkeValidUniv, not_modalBESValid_axiomFive_systemK5 0,
    modalValidAt_euclideanCounterRel_diamond h01,
    not_modalValidAt_euclideanCounterRel_diamond_box h01 ⟨2, by decide, by decide⟩⟩

/-! ### `S5` Collapse to `totalConsistentModalRel`, Completeness, and Unsoundness -/

/-- Two modal relations that agree on all pairs of consistent bases satisfy the same formulas of
`UnimodalFormula At` at every base `B`. -/
theorem modalValidAt_congr_of_isConsistent {At : Type u} {ℜ₁ ℜ₂ : Base At → Base At → Prop}
    (hℜ₁ : IsModalRelation ℜ₁) (hℜ₂ : IsModalRelation ℜ₂)
    (heq : ∀ B C : Base At, IsConsistent B → IsConsistent C → (ℜ₁ B C ↔ ℜ₂ B C))
    (B : Base At) (φ : UnimodalFormula At) :
    ModalValidAt ℜ₁ B φ ↔ ModalValidAt ℜ₂ B φ := by
  induction φ generalizing B with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ihψ ihχ => simp only [modalValidAt_imp, ihψ, ihχ]
  | box ψ ih =>
    have hdir : ∀ {R₁ R₂ : Base At → Base At → Prop},
        IsModalRelation R₁ → IsModalRelation R₂ →
        (∀ X Y : Base At, IsConsistent X → IsConsistent Y → (R₁ X Y ↔ R₂ X Y)) →
        (∀ D : Base At, ModalValidAt R₁ D ψ ↔ ModalValidAt R₂ D ψ) →
        ModalValidAt R₁ B ψ.box → ModalValidAt R₂ B ψ.box := by
      intro R₁ R₂ hR₁ hR₂ hXY hψ hbox C D hBC hCD
      by_cases hC : IsConsistent C
      · have hD : IsConsistent D := hR₂.consistent_rel hC hCD
        exact (hψ D).mp (hbox C D hBC ((hXY C D hC hD).mpr hCD))
      · exact ModalValidAt.of_isInconsistent hR₂
          (hR₂.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hC) hCD) ψ
    exact ⟨hdir hℜ₁ hℜ₂ heq ih, hdir hℜ₂ hℜ₁ (fun X Y hX hY ↦ (heq X Y hX hY).symm)
      (fun D ↦ (ih D).symm)⟩

/-- Two modal relations that agree on all pairs of consistent bases satisfy the same formulas of
`DiaModalFormula At` at every base `B`. -/
theorem diaValidAt_congr_of_isConsistent {At : Type u} {ℜ₁ ℜ₂ : Base At → Base At → Prop}
    (hℜ₁ : IsModalRelation ℜ₁) (hℜ₂ : IsModalRelation ℜ₂)
    (heq : ∀ B C : Base At, IsConsistent B → IsConsistent C → (ℜ₁ B C ↔ ℜ₂ B C))
    (B : Base At) (φ : DiaModalFormula At) :
    DiaValidAt ℜ₁ B φ ↔ DiaValidAt ℜ₂ B φ := by
  induction φ generalizing B with
  | var _ => simp only [diaValidAt_var]
  | bot => simp only [diaValidAt_bot]
  | imp _ _ ihψ ihχ => simp only [diaValidAt_imp, ihψ, ihχ]
  | box ψ ih =>
    have hdir : ∀ {R₁ R₂ : Base At → Base At → Prop},
        IsModalRelation R₁ → IsModalRelation R₂ →
        (∀ X Y : Base At, IsConsistent X → IsConsistent Y → (R₁ X Y ↔ R₂ X Y)) →
        (∀ D : Base At, DiaValidAt R₁ D ψ ↔ DiaValidAt R₂ D ψ) →
        DiaValidAt R₁ B ψ.box → DiaValidAt R₂ B ψ.box := by
      intro R₁ R₂ hR₁ hR₂ hXY hψ hbox
      rw [diaValidAt_box] at hbox ⊢
      intro C D hBC hCD
      by_cases hC : IsConsistent C
      · have hD : IsConsistent D := hR₂.consistent_rel hC hCD
        exact (hψ D).mp (hbox C D hBC ((hXY C D hC hD).mpr hCD))
      · exact DiaValidAt.of_isInconsistent hR₂
          (hR₂.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hC) hCD) ψ
    exact ⟨hdir hℜ₁ hℜ₂ heq ih, hdir hℜ₂ hℜ₁ (fun X Y hX hY ↦ (heq X Y hX hY).symm)
      (fun D ↦ (ih D).symm)⟩
  | dia ψ ih =>
    have hdir : ∀ {R₁ R₂ : Base At → Base At → Prop},
        IsModalRelation R₁ → IsModalRelation R₂ →
        (∀ X Y : Base At, IsConsistent X → IsConsistent Y → (R₁ X Y ↔ R₂ X Y)) →
        (∀ D : Base At, DiaValidAt R₁ D ψ ↔ DiaValidAt R₂ D ψ) →
        DiaValidAt R₁ B ψ.dia → DiaValidAt R₂ B ψ.dia := by
      intro R₁ R₂ hR₁ hR₂ hXY hψ hdia
      rw [diaValidAt_dia] at hdia ⊢
      intro C hBC
      by_cases hC : IsConsistent C
      · obtain ⟨D, hCD, hDψ⟩ := hdia C hBC
        have hD : IsConsistent D := hR₁.consistent_rel hC hCD
        exact ⟨D, (hXY C D hC hD).mp hCD, (hψ D).mp hDψ⟩
      · obtain ⟨D, hCD, hDins⟩ :=
          hR₂.exists_inconsistent_of_isInconsistent (not_isConsistent_iff_isInconsistent.mp hC)
        exact ⟨D, hCD, DiaValidAt.of_isInconsistent hR₂ hDins ψ⟩
    exact ⟨hdir hℜ₁ hℜ₂ heq ih, hdir hℜ₂ hℜ₁ (fun X Y hX hY ↦ (heq X Y hX hY).symm)
      (fun D ↦ (ih D).symm)⟩

/-- Whenever `.axT ∈ γ` and `.axFive ∈ γ`, downward closure `(d)`, reflexivity `(T)`, and
Euclideanism `(5)` force every `γ`-modal relation `ℜ` to relate all consistent bases to each
other. -/
theorem IsGammaModalRelation.rel_of_isConsistent_of_axT_axFive {At : Type u} {γ : Set TableAxiom}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation γ ℜ) (hT : .axT ∈ γ)
    (hFive : .axFive ∈ γ) {B C : Base At} (hB : IsConsistent B) (hC : IsConsistent C) :
    ℜ B C := by
  have hrefl : ∀ X : Base At, ℜ X X := hℜ.isGammaFrame .axT hT
  have heuc : IsEuclideanRel ℜ := hℜ.isGammaFrame .axFive hFive
  have h0B : ℜ ∅ B := hℜ.isModalRelation.consistent_down hB (hrefl B) (Set.empty_subset B)
  have h0C : ℜ ∅ C := hℜ.isModalRelation.consistent_down hC (hrefl C) (Set.empty_subset C)
  exact heuc ∅ B C h0B h0C

/-- Every `systemS5`-modal relation agrees with `totalConsistentModalRel` on consistent pairs. -/
theorem IsGammaModalRelation.eq_totalConsistent_on_consistent_of_systemS5 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS5 ℜ) {B C : Base At}
    (hB : IsConsistent B) (hC : IsConsistent C) :
    ℜ B C ↔ totalConsistentModalRel B C :=
  ⟨fun _ ↦ Or.inl ⟨hB, hC⟩, fun _ ↦
    hℜ.rel_of_isConsistent_of_axT_axFive (Or.inr (Or.inl rfl)) axFive_mem_systemS5 hB hC⟩

/-- Every `systemS5`-modal relation induces the exact same `ModalValidAt` truth predicate as
`totalConsistentModalRel`. -/
theorem IsGammaModalRelation.modalValidAt_iff_totalConsistent_of_systemS5 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS5 ℜ) (B : Base At)
    (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ ↔ ModalValidAt totalConsistentModalRel B φ :=
  modalValidAt_congr_of_isConsistent hℜ.isModalRelation isModalRelation_totalConsistentModalRel
    (fun _ _ hB hC ↦ hℜ.eq_totalConsistent_on_consistent_of_systemS5 hB hC) B φ

/-- Every `systemS5`-modal relation induces the exact same `DiaValidAt` truth predicate as
`totalConsistentModalRel`. -/
theorem IsGammaModalRelation.diaValidAt_iff_totalConsistent_of_systemS5 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS5 ℜ) (B : Base At)
    (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ ↔ DiaValidAt totalConsistentModalRel B φ :=
  diaValidAt_congr_of_isConsistent hℜ.isModalRelation isModalRelation_totalConsistentModalRel
    (fun _ _ hB hC ↦ hℜ.eq_totalConsistent_on_consistent_of_systemS5 hB hC) B φ

private lemma modalValidAt_totalConsistent_box_iff {At : Type u} {B : Base At}
    (hB : IsConsistent B) (φ : UnimodalFormula At) :
    ModalValidAt totalConsistentModalRel B φ.box ↔
      ∀ D : Base At, IsConsistent D → ModalValidAt totalConsistentModalRel D φ := by
  refine ⟨fun h D hD ↦ h B D Set.Subset.rfl (Or.inl ⟨hB, hD⟩), fun h C D _ hCD ↦ ?_⟩
  rcases hCD with ⟨_, hD⟩ | ⟨_, hDins⟩
  · exact h D hD
  · exact ModalValidAt.of_isInconsistent isModalRelation_totalConsistentModalRel hDins φ

/-- Under `totalConsistentModalRel`, satisfaction of `◇φ` at any consistent base `B` is
independent of `B`. -/
theorem modalValidAt_totalConsistent_diamond_iff {At : Type u} {B : Base At}
    (hB : IsConsistent B) (φ : UnimodalFormula At) :
    ModalValidAt totalConsistentModalRel B φ.diamond ↔
      ¬ ∀ D : Base At, IsConsistent D → ModalValidAt totalConsistentModalRel D φ.neg := by
  rw [UnimodalFormula.diamond_def, modalValidAt_neg]
  refine ⟨fun h hneg ↦
      hB (h B Set.Subset.rfl ((modalValidAt_totalConsistent_box_iff hB _).mpr hneg)),
    fun hnot C hBC hbox ↦ ?_⟩
  by_contra hC
  exact hnot ((modalValidAt_totalConsistent_box_iff hC φ.neg).mp hbox)

/-- Axiom `5` (`◇φ → □◇φ`) IS globally valid in `ModalBESValid systemS5`. -/
theorem modalBESValid_axiomFive_systemS5 {At : Type u} (φ : UnimodalFormula At) :
    ModalBESValid systemS5 (φ.diamond.imp φ.diamond.box) := by
  intro B ℜ hℜ
  rw [hℜ.modalValidAt_iff_totalConsistent_of_systemS5, modalValidAt_imp]
  intro C _ hC D E hCD hDE
  by_cases hD : IsConsistent D
  · have hE : IsConsistent E := isModalRelation_totalConsistentModalRel.consistent_rel hD hDE
    exact (modalValidAt_totalConsistent_diamond_iff hE φ).mpr
      ((modalValidAt_totalConsistent_diamond_iff (hD.mono hCD) φ).mp hC)
  · exact ModalValidAt.of_isInconsistent isModalRelation_totalConsistentModalRel
      (isModalRelation_totalConsistentModalRel.isInconsistent_of_rel
        (not_isConsistent_iff_isInconsistent.mp hD) hDE) φ.diamond

/-- Axiom `5` in primitive-diamond syntax (`◇φ → □◇φ`) IS globally valid in
`DiaBESValid systemS5`. -/
theorem diaBESValid_axiomFive_systemS5 {At : Type u} (φ : DiaModalFormula At) :
    DiaBESValid systemS5 (φ.dia.imp φ.dia.box) := by
  rw [diaBESValid_iff]
  intro B ℜ hℜ
  rw [hℜ.diaValidAt_iff_totalConsistent_of_systemS5, diaValidAt_imp]
  intro C _ hC
  rw [diaValidAt_box]
  intro D E hCD hDE
  by_cases hD : IsConsistent D
  · have hCcons : IsConsistent C := hD.mono hCD
    obtain ⟨M, hCM, hMφ⟩ := (diaValidAt_dia.mp hC) C Set.Subset.rfl
    have hMcons : IsConsistent M :=
      isModalRelation_totalConsistentModalRel.consistent_rel hCcons hCM
    rw [diaValidAt_dia]
    intro F _
    by_cases hF : IsConsistent F
    · exact ⟨M, Or.inl ⟨hF, hMcons⟩, hMφ⟩
    · exact ⟨Set.univ, Or.inr ⟨not_isConsistent_iff_isInconsistent.mp hF, isInconsistent_univ⟩,
        DiaValidAt.of_isInconsistent isModalRelation_totalConsistentModalRel
          isInconsistent_univ φ⟩
  · exact DiaValidAt.of_isInconsistent isModalRelation_totalConsistentModalRel
      (isModalRelation_totalConsistentModalRel.isInconsistent_of_rel
        (not_isConsistent_iff_isInconsistent.mp hD) hDE) φ.dia

/-- Completeness of `systemS5` with respect to `ModalBESValid systemS5`: every `S5` Hilbert
theorem is valid in `S5` modal base-extension semantics. -/
theorem modalTheorem_systemS5_modalBESValid {At : Type u} {φ : UnimodalFormula At}
    (h : ModalTheorem systemS5 φ) : ModalBESValid systemS5 φ := by
  induction h with
  | ax1 α β => exact ClassicalHilbert.modalBESValid (.ax1 α β)
  | ax2 α β δ => exact ClassicalHilbert.modalBESValid (.ax2 α β δ)
  | ax3 α β => exact ClassicalHilbert.modalBESValid (.ax3 α β)
  | axK α β => exact modalBESValid_axiomK systemS5 α β
  | @modalAx ax χ hmem hinst =>
    cases ax with
    | axK =>
      rcases hinst with ⟨α, β, rfl⟩
      exact modalBESValid_axiomK systemS5 α β
    | axT =>
      rcases hinst with ⟨α, rfl⟩
      exact modalBESValid_axiomT (Or.inr (Or.inl rfl)) α
    | axFour =>
      rcases hinst with ⟨α, rfl⟩
      exact modalBESValid_axiomFour (Or.inr (Or.inr (Or.inl rfl))) α
    | axFive =>
      rcases hinst with ⟨α, rfl⟩
      exact modalBESValid_axiomFive_systemS5 α
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-- Over any nontrivial atom type, `◇p` is globally valid in `ModalBESValid systemS5`, because
every `S5`-modal relation relates every consistent base to `maxBase {p}`. -/
theorem modalBESValid_systemS5_diamond_var {At : Type u} [Nontrivial At] (p : At) :
    ModalBESValid systemS5 (UnimodalFormula.var p).diamond := by
  obtain ⟨q, hqp⟩ := exists_ne p
  have hMcons : IsConsistent (maxBase ({p} : Set At)) :=
    (isMaxConsistent_maxBase_singleton hqp).isConsistent
  intro B ℜ hℜ
  rw [hℜ.modalValidAt_iff_totalConsistent_of_systemS5, UnimodalFormula.diamond_def,
    modalValidAt_neg]
  intro C _ hbox
  rw [modalValidAt_bot_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent]
  intro hCcons
  have hneg : ModalValidAt totalConsistentModalRel (maxBase {p}) (UnimodalFormula.var p).neg :=
    hbox C (maxBase {p}) Set.Subset.rfl (Or.inl ⟨hCcons, hMcons⟩)
  refine hMcons (hneg (maxBase {p}) Set.Subset.rfl ?_)
  rw [modalValidAt_var, baseClosure_maxBase]
  exact Set.mem_singleton p

/-- Over any nontrivial atom type, `◇p` in primitive-diamond syntax is globally valid in
`DiaBESValid systemS5`. -/
theorem diaBESValid_systemS5_dia_var {At : Type u} [Nontrivial At] (p : At) :
    DiaBESValid systemS5 (DiaModalFormula.var p).dia := by
  obtain ⟨q, hqp⟩ := exists_ne p
  have hMcons : IsConsistent (maxBase ({p} : Set At)) :=
    (isMaxConsistent_maxBase_singleton hqp).isConsistent
  rw [diaBESValid_iff]
  intro B ℜ hℜ
  rw [hℜ.diaValidAt_iff_totalConsistent_of_systemS5, diaValidAt_dia]
  intro C _
  by_cases hC : IsConsistent C
  · refine ⟨maxBase {p}, Or.inl ⟨hC, hMcons⟩, ?_⟩
    rw [diaValidAt_var, baseClosure_maxBase]
    exact Set.mem_singleton p
  · exact ⟨Set.univ, Or.inr ⟨not_isConsistent_iff_isInconsistent.mp hC, isInconsistent_univ⟩,
      DiaValidAt.of_isInconsistent isModalRelation_totalConsistentModalRel
        isInconsistent_univ (.var p)⟩

/-- Over any atom type `At`, `◇p` is NOT Kripke-valid for `systemS5` (witnessed by the
single-world universal frame with empty valuation). -/
theorem not_kripkeValid_systemS5_diamond_var {At : Type u} (p : At) :
    ¬ KripkeValid systemS5 (UnimodalFormula.var p).diamond := by
  intro hvalid
  let M : KripkeModel At (ULift.{u} Unit) := ⟨⟨fun _ _ ↦ True⟩, fun _ ↦ ∅⟩
  have hS5 : IsGammaFrame systemS5 M.rel := isGammaFrame_systemS5.mpr
    ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
  have hsat := hvalid (ULift.{u} Unit) M hS5 ⟨()⟩
  simp [M, UnimodalFormula.diamond_def] at hsat

/-- Over any atom type `At`, `◇p` is NOT a Hilbert theorem of `systemS5`. -/
theorem not_modalTheorem_systemS5_diamond_var {At : Type u} (p : At) :
    ¬ ModalTheorem systemS5 (UnimodalFormula.var p).diamond :=
  fun h ↦ not_kripkeValid_systemS5_diamond_var p h.kripkeValidUniv

/-- Unsoundness of modal base-extension semantics for `systemS5`: over any nontrivial atom type,
`◇p` is `ModalBESValid systemS5` yet neither Kripke-valid nor a Hilbert theorem of `systemS5`. -/
theorem exists_modalBESValid_not_kripkeValid_systemS5 {At : Type u} [Nontrivial At] :
    ∃ φ : UnimodalFormula At,
      ModalBESValid systemS5 φ ∧ ¬ KripkeValid systemS5 φ ∧ ¬ ModalTheorem systemS5 φ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty At)
  exact ⟨(UnimodalFormula.var p).diamond, modalBESValid_systemS5_diamond_var p,
    not_kripkeValid_systemS5_diamond_var p, not_modalTheorem_systemS5_diamond_var p⟩

end Papers.arxiv_2401_13597
