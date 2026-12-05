module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Capacity.BasicProbAssignment
public import Papers.arxiv_2404_15461.ModalEquivalence

import Mathlib.Data.Fintype.Powerset

/-!
# Non-Additive Belief Non-Equivalence and Compatible Kripke Families

This module formalizes the non-equivalence of non-additive belief neighbourhood models and the
worked four-world examples from Section 6 of Nino Guallart, *Modal Semantics for Reasoning with
Probability and Uncertainty* (`arXiv:2404.15461v1`), under standard Lean axioms:

- **Non-equivalence of non-additive frames**: every non-additive `BeliefNbhdFrame` admits an
  atomic valuation and world with no $\mathcal{L}_{PR}$-modally equivalent pointed probabilistic
  Kripke model (`BeliefNbhdFrame.exists_val_not_pointedModalEquivKN_of_not_isAdditive`).
- **Worked round-trip additive example**: `example4Frame` and `example4Model` convert
  `example1Frame` and `example1Model` to additive belief neighbourhood structures, verify
  elementary sets, certainty core, complement additivity, and round-trip recovery.
- **Worked non-additive example and infinite compatible Kripke family**: `example5Frame` and
  `example5Model` fail $\mathcal{L}_{PR}$-modal equivalence with any pointed probabilistic Kripke
  model, yet admit an infinite continuum `example5CompatKripke` ($t \in [2/5, 7/10]$) of
  compatible probabilistic Kripke frames (`BeliefNbhdFrame.IsCompatibleKripke`).

## Main declarations

- `Papers.arxiv_2404_15461.BeliefNbhdFrame.not_pointedModalEquivKN_of_add_compl_ne_one`,
  `BeliefNbhdFrame.exists_val_not_pointedModalEquivKN_of_not_isAdditive`,
  `BeliefNbhdFrame.IsCompatibleKripke`: non-additive non-equivalence and Kripke compatibility.
- `Papers.arxiv_2404_15461.example4Frame`, `example4Model`,
  `toProbKripkeFrame_example4Frame`, `pointedModalEquivKN_example1Model_example4Model`:
  worked four-world round-trip additive example.
- `Papers.arxiv_2404_15461.example5Mass`, `example5Frame`, `example5Model`,
  `example5Model_not_pointedModalEquivKN`, `example5CompatKripke`,
  `isCompatibleKripke_example5CompatKripke`, `infinite_range_example5CompatKripke`:
  worked four-world non-additive example and infinite compatible Kripke family.

## Source correspondence

- `main.tex`, Section 6 `\label{sect3}` (lines 636–662):
  - Non-equivalence of non-additive frames (lines 636–643):
    `BeliefNbhdFrame.not_pointedModalEquivKN_of_add_compl_ne_one`,
    `BeliefNbhdFrame.exists_val_not_pointedModalEquivKN_of_not_isAdditive`.
  - `\label{example4}` (lines 644–652): `example4Frame`, `example4Model`,
    `isAdditive_example4Frame`, `example4Frame_core_zero`, `example4Frame_elementarySets_zero`,
    `example4Frame_b_add_compl_zero_two`, `toProbKripkeFrame_example4Frame`,
    `pointedModalEquivKN_example1Model_example4Model`, `example4Model_satisfies_probEq_p`.
  - `\label{example5}` & Kripke compatibility (lines 653–662):
    `BeliefNbhdFrame.IsCompatibleKripke`, `example5Mass`, `example5Frame`, `example5Model`,
    `example5Model_not_pointedModalEquivKN`, `example5CompatMatrix`, `example5CompatKripke`,
    `isCompatibleKripke_example5CompatKripke`, `example5CompatKripke_two_fifths`,
    `isCompatibleKripke_example5Frame_example1Frame`, `infinite_range_example5CompatKripke`,
    `beliefNbhdEntails_probGe_two_fifths_belGe_three_tenths`,
    `kripkeEntails_probGe_two_fifths_belGe_three_tenths`,
    `not_beliefNbhdEntails_belGe_three_tenths_probGe_two_fifths`,
    `not_kripkeEntails_belGe_three_tenths_probGe_two_fifths`.

## Formalization Notes

- In `\label{example5}` (line 658), the compatibility inequalities repeat $w_2$ for $w_3$ and swap
  $0.3$ and $0.4$; under $\mu(w_1, w_2) \ge 2/5$, $\mu(w_1, w_3) \ge 3/10$, and unit sum, the
  exact compatibility interval is $\mu(w_1, w_2) \in [2/5, 7/10]$.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe u w w'

/-! ### Private Finite-Sum and Mass Helpers -/

private lemma indicator_singleton_nonneg {α : Type*} (x : α) {c : ℝ} (hc : 0 ≤ c) (y : α) :
    0 ≤ Set.indicator {x} (fun _ ↦ c) y := by
  by_cases hy : y = x
  · subst hy; simp [hc]
  · simp [hy]

private lemma sum_indicator_singleton {α : Type*} [Fintype α] (x : α) (c : ℝ) :
    (∑ y : α, Set.indicator {x} (fun _ ↦ c) y) = c := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; exact Set.indicator_of_notMem hy _
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma indicator_singleton_empty {W : Type*} {S : Set W} (hS : S.Nonempty) (c : ℝ) :
    Set.indicator {S} (fun _ ↦ c) ∅ = 0 :=
  Set.indicator_of_notMem (fun h ↦ hS.ne_empty (Set.mem_singleton_iff.mp h).symm) _

private lemma sum_subset_indicator_singleton {W : Type*} [Fintype (Set W)] (S X : Set W)
    (c : ℝ) :
    (∑ B : Set W, Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S} (fun _ ↦ c)) B) =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c) S := by
  rw [Finset.sum_eq_single S]
  · by_cases hSX : S ⊆ X <;> simp [hSX]
  · intro B _ hBS
    by_cases hBX : B ⊆ X
    · rw [Set.indicator_of_mem hBX, Set.indicator_of_notMem hBS]
    · exact Set.indicator_of_notMem hBX _
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

private lemma sum_fin_four {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
    all_goals simp
  simp [huniv, add_assoc]

/-! ### Non-Equivalence of Non-Additive Belief Neighbourhood Frames -/

namespace BeliefNbhdFrame

/-- Whenever `F.b w (val p) + F.b w (val p)ᶜ ≠ 1` at world `w` for some atom `p : At`, no pointed
probabilistic Kripke model `(M', w')` over any world carrier `W'` is $\mathcal{L}_{PR}$-modally
equivalent to `(⟨F, val⟩, w)`, witnessed by the formula $B_{\ge 0} p$. -/
theorem not_pointedModalEquivKN_of_add_compl_ne_one {At : Type u} {W : Type w} {W' : Type w'}
    {F : BeliefNbhdFrame W} {val : At → Set W} {w : W} {p : At}
    (hne : F.b w (val p) + F.b w (val p)ᶜ ≠ 1)
    (M' : ProbKripkeModel At W') (w' : W') :
    ¬ ProbModalFormula.PointedModalEquivKN M' w' ⟨F, val⟩ w := by
  intro heq
  have hK : (ProbModalFormula.probGe 0 (.atom p)).KripkeSatisfies M' w' := by
    rw [ProbModalFormula.kripkeSatisfies_probGe, UnitRat.toReal_zero]
    exact M'.frame.prob_nonneg w' _
  have hN := (heq (.probGe 0 (.atom p))).mp hK
  rw [ProbModalFormula.nbhdSatisfies_probGe, ProbModalFormula.nbhdTruthSet_atom] at hN
  change _ ∧ F.b w (val p)ᶜ + F.b w (val p) = 1 at hN
  exact hne (by linarith [hN.2])

/-- Every non-additive belief neighbourhood frame `F` on `W` (over a nonempty atom set `At`) admits
an atomic valuation `val : At → Set W` and a world `w : W` such that `(⟨F, val⟩, w)` is not
$\mathcal{L}_{PR}$-modally equivalent to any pointed probabilistic Kripke model `(M', w')` on any
world carrier `W'`. -/
theorem exists_val_not_pointedModalEquivKN_of_not_isAdditive {At : Type u} [Nonempty At]
    {W : Type w} (F : BeliefNbhdFrame W) (hnot : ¬ F.IsAdditive) :
    ∃ (val : At → Set W) (w : W),
      ∀ (W' : Type w') (M' : ProbKripkeModel At W') (w' : W'),
        ¬ ProbModalFormula.PointedModalEquivKN M' w' ⟨F, val⟩ w := by
  rw [isAdditive_iff_forall_add_compl_eq_one] at hnot
  push Not at hnot
  obtain ⟨w, X, hne⟩ := hnot
  obtain ⟨p⟩ := ‹Nonempty At›
  refine ⟨fun _ ↦ X, w, fun W' M' w' ↦ ?_⟩
  exact not_pointedModalEquivKN_of_add_compl_ne_one (p := p) hne M' w'

/-- A probabilistic Kripke frame `K` on `W` is *compatible* with a belief neighbourhood frame `F`
on `W` if `F.b w X ≤ K.prob w X` for every world `w : W` and event `X : Set W`. -/
def IsCompatibleKripke {W : Type w} (F : BeliefNbhdFrame W) (K : ProbKripkeFrame W) : Prop :=
  ∀ (w : W) (X : Set W), F.b w X ≤ K.prob w X

/-- Definitional expansion of `BeliefNbhdFrame.IsCompatibleKripke`. -/
lemma isCompatibleKripke_def {W : Type w} (F : BeliefNbhdFrame W) (K : ProbKripkeFrame W) :
    F.IsCompatibleKripke K = ∀ (w : W) (X : Set W), F.b w X ≤ K.prob w X := rfl

@[simp, grind =] theorem isCompatibleKripke_iff {W : Type w} {F : BeliefNbhdFrame W}
    {K : ProbKripkeFrame W} :
    F.IsCompatibleKripke K ↔ ∀ (w : W) (X : Set W), F.b w X ≤ K.prob w X := Iff.rfl

/-- Compatibility lifts atomic lower-probability bounds: if `F.IsCompatibleKripke K` and
`⟨F, val⟩` satisfies $\underline{B}_{\ge \alpha} p$ at `w`, then `⟨K, val⟩` satisfies
$B_{\ge \alpha} p$ at `w`. -/
theorem IsCompatibleKripke.kripkeSatisfies_probGe_atom_of_nbhdSatisfies_belGe {At : Type u}
    {W : Type w} {F : BeliefNbhdFrame W} {K : ProbKripkeFrame W} (hFK : F.IsCompatibleKripke K)
    (val : At → Set W) (w : W) (α : UnitRat) (p : At)
    (hbel : (ProbModalFormula.belGe α (.atom p)).NbhdSatisfies ⟨F, val⟩ w) :
    (ProbModalFormula.probGe α (.atom p)).KripkeSatisfies ⟨K, val⟩ w := by
  rw [ProbModalFormula.nbhdSatisfies_belGe, ProbModalFormula.nbhdTruthSet_atom] at hbel
  rw [ProbModalFormula.kripkeSatisfies_probGe, ProbModalFormula.kripkeTruthSet_atom]
  exact hbel.trans (hFK w (val p))

end BeliefNbhdFrame

/-! ### Worked Four-World Round-Trip Additive Example (`example4Frame`, `example4Model`) -/

/-- Additive four-world belief neighbourhood frame on `Fin 4` converted from `example1Frame`. -/
noncomputable def example4Frame : BeliefNbhdFrame (Fin 4) := example1Frame.toBeliefNbhdFrame

/-- Definitional expansion of `example4Frame`. -/
lemma example4Frame_def : example4Frame = example1Frame.toBeliefNbhdFrame := rfl

/-- Additive four-world belief neighbourhood model on `Fin 4` converted from `example1Model p q`. -/
noncomputable def example4Model {At : Type u} [DecidableEq At] (p q : At) :
    BeliefNbhdModel At (Fin 4) := (example1Model p q).toBeliefNbhdModel

/-- Definitional expansion of `example4Model`. -/
lemma example4Model_def {At : Type u} [DecidableEq At] (p q : At) :
    example4Model p q = (example1Model p q).toBeliefNbhdModel := rfl

@[simp, grind =] theorem example4Model_frame {At : Type u} [DecidableEq At] (p q : At) :
    (example4Model p q).frame = example4Frame := rfl

@[simp, grind =] theorem example4Model_val {At : Type u} [DecidableEq At] (p q : At) :
    (example4Model p q).val = (example1Model p q).val := rfl

/-- `example4Frame` is an additive belief neighbourhood frame. -/
theorem isAdditive_example4Frame : example4Frame.IsAdditive :=
  example1Frame.isAdditive_toBeliefNbhdFrame

/-- The local certainty core of `example4Frame` at world `0` ($w_1$) is `{1, 2}`. -/
theorem example4Frame_core_zero :
    (example4Frame.nbhdGe 1).core 0 = ({1, 2} : Set (Fin 4)) :=
  (example1Frame.core_nbhdGe_one_toBeliefNbhdFrame 0).trans example1Frame_succ_zero

/-- The elementary sets of `example4Frame` at world `0` ($w_1$) are `{{1}, {2}}`. -/
theorem example4Frame_elementarySets_zero :
    example4Frame.elementarySets 0 = ({{1}, {2}} : Set (Set (Fin 4))) := by
  rw [example4Frame_def, example1Frame.elementarySets_toBeliefNbhdFrame 0, example1Frame_succ_zero,
    Set.image_insert_eq, Set.image_singleton]

private lemma example4Frame_b_zero_singleton_eq (j : Fin 4) :
    example4Frame.b 0 {j} = example1Matrix 0 j := by
  rw [example4Frame_def, ProbKripkeFrame.toBeliefNbhdFrame_b, ProbKripkeFrame.prob_singleton,
    example1Frame_μ]

@[simp] theorem example4Frame_b_zero_singleton_one : example4Frame.b 0 {1} = 2 / 5 := by
  rw [example4Frame_b_zero_singleton_eq, example1Matrix_def]; norm_num
@[simp] theorem example4Frame_b_zero_singleton_two : example4Frame.b 0 {2} = 3 / 5 := by
  rw [example4Frame_b_zero_singleton_eq, example1Matrix_def]; norm_num
@[simp] theorem example4Frame_b_zero_zero_two : example4Frame.b 0 {0, 2} = 3 / 5 := by
  rw [example4Frame_def, ProbKripkeFrame.toBeliefNbhdFrame_b, ProbKripkeFrame.prob_eq_sum_indicator,
    sum_fin_four, example1Frame_μ]
  simp only [Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff, example1Matrix_def]
  norm_num
@[simp] theorem example4Frame_b_zero_compl_zero_two : example4Frame.b 0 ({0, 2}ᶜ) = 2 / 5 := by
  rw [example4Frame_def, ProbKripkeFrame.toBeliefNbhdFrame_b, ProbKripkeFrame.prob_compl]
  change 1 - example4Frame.b 0 {0, 2} = 2 / 5
  rw [example4Frame_b_zero_zero_two]; norm_num

/-- Complement belief additivity `b(w_1, {w_1, w_3}) + b(w_1, {w_1, w_3}ᶜ) = 1` in
`example4Frame`. -/
theorem example4Frame_b_add_compl_zero_two :
    example4Frame.b 0 {0, 2} + example4Frame.b 0 ({0, 2}ᶜ) = 1 := by
  rw [example4Frame_b_zero_zero_two, example4Frame_b_zero_compl_zero_two]; norm_num

/-- Round-trip frame recovery: converting `example4Frame` back via `toProbKripkeFrame` recovers
`example1Frame`. -/
theorem toProbKripkeFrame_example4Frame :
    isAdditive_example4Frame.toProbKripkeFrame = example1Frame :=
  example1Frame.toProbKripkeFrame_toBeliefNbhdFrame

/-- Pointed $\mathcal{L}_{PR}$-modal equivalence between `example1Model p q` and
`example4Model p q` at every world `w : Fin 4`. -/
theorem pointedModalEquivKN_example1Model_example4Model {At : Type u} [DecidableEq At]
    (p q : At) (w : Fin 4) :
    ProbModalFormula.PointedModalEquivKN (example1Model p q) w (example4Model p q) w :=
  (example1Model p q).pointedModalEquivKN_toBeliefNbhdModel w

/-- At world `0` ($w_1$), `example4Model p q` satisfies $B_{= 3/5} p$ ($B_{= 0.6} p$). -/
theorem example4Model_satisfies_probEq_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probEq ⟨3 / 5, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      (example4Model p q) 0 := by
  rw [ProbModalFormula.nbhdSatisfies_probEq, ProbModalFormula.nbhdTruthSet_atom,
    example4Model_val, example1Model_val_left, example4Model_frame,
    example4Frame_b_zero_zero_two, example4Frame_b_zero_compl_zero_two, UnitRat.toReal_def]
  norm_num

/-! ### Worked Four-World Non-Additive Example and Compatible Kripke Continuum -/

/-- Shafer basic probability assignment on `Fin 4` for world `0` ($w_1$) assigning mass `2 / 5`
to `{1}`, `3 / 10` to `{2}`, `3 / 10` to `{1, 2}`, and `0` to all other subsets. -/
noncomputable def example5Mass (A : Set (Fin 4)) : ℝ :=
  Set.indicator {{1}} (fun _ ↦ 2 / 5) A +
    Set.indicator {{2}} (fun _ ↦ 3 / 10) A +
    Set.indicator {{1, 2}} (fun _ ↦ 3 / 10) A

/-- Definitional expansion of `example5Mass`. -/
lemma example5Mass_def (A : Set (Fin 4)) :
    example5Mass A =
      Set.indicator {{1}} (fun _ ↦ 2 / 5) A +
        Set.indicator {{2}} (fun _ ↦ 3 / 10) A +
        Set.indicator {{1, 2}} (fun _ ↦ 3 / 10) A := rfl

/-- `example5Mass` is a Shafer basic probability assignment on `Fin 4`. -/
theorem isBasicProbAssignment_example5Mass :
    MeasureTheory.IsBasicProbAssignment example5Mass := by
  classical
  cases nonempty_fintype (Set (Fin 4))
  rw [MeasureTheory.isBasicProbAssignment_iff]
  refine ⟨?_, fun A ↦ ?_, ?_⟩
  · rw [example5Mass_def]; repeat rw [indicator_singleton_empty (by simp)]
    norm_num
  · rw [example5Mass_def]
    exact add_nonneg (add_nonneg (indicator_singleton_nonneg _ (by norm_num) A)
      (indicator_singleton_nonneg _ (by norm_num) A))
      (indicator_singleton_nonneg _ (by norm_num) A)
  · rw [tsum_fintype]; simp only [example5Mass_def, Finset.sum_add_distrib, sum_indicator_singleton]
    norm_num

/-- Non-additive four-world belief neighbourhood frame on `Fin 4` modifying world `0` ($w_1$) of
`example4Frame` via `MeasureTheory.beliefOfMass example5Mass` while retaining `example4Frame.b w`
at `w ≠ 0`. -/
noncomputable def example5Frame : BeliefNbhdFrame (Fin 4) where
  b w := if w = 0 then MeasureTheory.beliefOfMass example5Mass else example4Frame.b w
  isBelief w := by
    split_ifs
    · exact isBasicProbAssignment_example5Mass.isBeliefFunction_beliefOfMass
    · exact example4Frame.isBelief w

/-- Definitional expansion of `example5Frame`. -/
lemma example5Frame_def :
    example5Frame.b =
      fun w ↦ if w = 0 then MeasureTheory.beliefOfMass example5Mass else example4Frame.b w := rfl

/-- Closed-form three-focal-set decomposition of `example5Frame.b 0 X`. -/
theorem example5Frame_b_zero_eq (X : Set (Fin 4)) :
    example5Frame.b 0 X =
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 2 / 5) {1} +
        Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 3 / 10) {2} +
        Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 3 / 10) {1, 2} := by
  classical
  cases nonempty_fintype (Set (Fin 4))
  change MeasureTheory.beliefOfMass example5Mass X = _
  rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
  have hsp : ∀ B : Set (Fin 4),
      Set.indicator {B : Set (Fin 4) | B ⊆ X} example5Mass B =
        Set.indicator {B | B ⊆ X} (Set.indicator {{1}} (fun _ ↦ 2 / 5)) B +
          Set.indicator {B | B ⊆ X} (Set.indicator {{2}} (fun _ ↦ 3 / 10)) B +
          Set.indicator {B | B ⊆ X} (Set.indicator {{1, 2}} (fun _ ↦ 3 / 10)) B := by
    intro B; by_cases hBX : B ⊆ X <;> simp [example5Mass_def, hBX]
  simp_rw [hsp, Finset.sum_add_distrib, sum_subset_indicator_singleton]

private lemma example5Frame_b_zero_eval (X : Set (Fin 4)) [DecidablePred (· ∈ X)] :
    example5Frame.b 0 X =
      (if (1 : Fin 4) ∈ X then (2 / 5 : ℝ) else 0) +
        (if (2 : Fin 4) ∈ X then 3 / 10 else 0) +
        (if (1 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X then 3 / 10 else 0) := by
  rw [example5Frame_b_zero_eq]
  have hp : ({1, 2} : Set (Fin 4)) ⊆ X ↔ (1 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X := by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h2 : (2 : Fin 4) ∈ X <;>
    simp [Set.singleton_subset_iff, hp, h1, h2]

/-- At world `w ≠ 0`, `example5Frame.b w` agrees with `example4Frame.b w`. -/
theorem example5Frame_b_of_ne_zero {w : Fin 4} (hw : w ≠ 0) (X : Set (Fin 4)) :
    example5Frame.b w X = example4Frame.b w X := by
  change (if w = 0 then MeasureTheory.beliefOfMass example5Mass else example4Frame.b w) X = _
  rw [ite_eq_right hw]

@[simp] theorem example5Frame_b_zero_singleton_one : example5Frame.b 0 {1} = 2 / 5 := by
  classical rw [example5Frame_b_zero_eval]; simp
@[simp] theorem example5Frame_b_zero_singleton_two : example5Frame.b 0 {2} = 3 / 10 := by
  classical rw [example5Frame_b_zero_eval]; simp
@[simp] theorem example5Frame_b_zero_one_two : example5Frame.b 0 {1, 2} = 1 := by
  classical rw [example5Frame_b_zero_eval]; simp; norm_num
@[simp] theorem example5Frame_b_zero_zero_two : example5Frame.b 0 {0, 2} = 3 / 10 := by
  classical rw [example5Frame_b_zero_eval]; simp
@[simp] theorem example5Frame_b_zero_compl_zero_two : example5Frame.b 0 ({0, 2}ᶜ) = 2 / 5 := by
  classical rw [example5Frame_b_zero_eval]; simp

/-- Strict superadditivity at world `0` in `example5Frame`:
`b 0 {1} + b 0 {2} = 7 / 10 < 1 = b 0 {1, 2}`. -/
theorem example5Frame_strict_superadditive :
    example5Frame.b 0 {1} + example5Frame.b 0 {2} < example5Frame.b 0 {1, 2} := by
  rw [example5Frame_b_zero_singleton_one, example5Frame_b_zero_singleton_two,
    example5Frame_b_zero_one_two]; norm_num

/-- `example5Frame` is not additive. -/
theorem not_isAdditive_example5Frame : ¬ example5Frame.IsAdditive := by
  intro hF
  have hadd := (BeliefNbhdFrame.isAdditive_iff.mp hF 0).map_sup_disjoint
    (by simp : Disjoint ({1} : Set (Fin 4)) {2})
  have hunion : ({1} : Set (Fin 4)) ⊔ {2} = {1, 2} := by ext x; simp [or_comm]
  change example5Frame.b 0 (({1} : Set (Fin 4)) ⊔ {2}) =
    example5Frame.b 0 {1} + example5Frame.b 0 {2} at hadd
  rw [hunion] at hadd; linarith [example5Frame_strict_superadditive]

/-- Non-additive four-world belief neighbourhood model on `Fin 4` pairing `example5Frame` with the
valuation `(example1Model p q).val`. -/
noncomputable def example5Model {At : Type u} [DecidableEq At] (p q : At) :
    BeliefNbhdModel At (Fin 4) := ⟨example5Frame, (example1Model p q).val⟩

lemma example5Model_def {At : Type u} [DecidableEq At] (p q : At) :
    example5Model p q = ⟨example5Frame, (example1Model p q).val⟩ := rfl
@[simp, grind =] theorem example5Model_frame {At : Type u} [DecidableEq At] (p q : At) :
    (example5Model p q).frame = example5Frame := rfl
@[simp, grind =] theorem example5Model_val {At : Type u} [DecidableEq At] (p q : At) :
    (example5Model p q).val = (example1Model p q).val := rfl

/-- At world `0` ($w_1$), `(example5Model p q, 0)` has no $\mathcal{L}_{PR}$-modally equivalent
pointed probabilistic Kripke model `(M', w')` over any world carrier `W'`. -/
theorem example5Model_not_pointedModalEquivKN {At : Type u} [DecidableEq At] (p q : At)
    (W' : Type w') (M' : ProbKripkeModel At W') (w' : W') :
    ¬ ProbModalFormula.PointedModalEquivKN M' w' (example5Model p q) 0 := by
  apply BeliefNbhdFrame.not_pointedModalEquivKN_of_add_compl_ne_one (p := p)
  rw [example1Model_val_left, example5Frame_b_zero_zero_two, example5Frame_b_zero_compl_zero_two]
  norm_num

/-- Transition matrix on `Fin 4` parameterized by `t : ℝ` at row `0` (`(0, t, 1 - t, 0)`) and
agreeing with `example1Matrix` on rows `1, 2, 3`. -/
noncomputable def example5CompatMatrix (t : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 then (if j = 1 then t else if j = 2 then 1 - t else 0) else example1Matrix i j

/-- Definitional expansion of `example5CompatMatrix`. -/
lemma example5CompatMatrix_def (t : ℝ) (i j : Fin 4) :
    example5CompatMatrix t i j =
      if i = 0 then (if j = 1 then t else if j = 2 then 1 - t else 0)
      else example1Matrix i j := rfl

/-- Every entry of `example5CompatMatrix t` is nonnegative when `t ∈ [2/5, 7/10]`. -/
theorem example5CompatMatrix_nonneg {t : ℝ} (ht : t ∈ Set.Icc (2 / 5 : ℝ) (7 / 10))
    (i j : Fin 4) : 0 ≤ example5CompatMatrix t i j := by
  rw [example5CompatMatrix_def]
  split_ifs
  · linarith [ht.1]
  · linarith [ht.2]
  · exact le_rfl
  · exact example1Matrix_nonneg i j

/-- Every row of `example5CompatMatrix t` sums to `1`. -/
theorem sum_example5CompatMatrix_eq_one (t : ℝ) (i : Fin 4) :
    ∑ j : Fin 4, example5CompatMatrix t i j = 1 := by
  by_cases hi : i = 0
  · subst hi; rw [sum_fin_four]; simp [example5CompatMatrix_def]
  · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_example1Matrix_eq_one i)
    rw [example5CompatMatrix_def, ite_eq_right hi]

/-- Continuum family of four-world probabilistic Kripke frames on `Fin 4` parameterized by
`t ∈ Set.Icc (2 / 5) (7 / 10)`, with `μ 0 1 = t`, `μ 0 2 = 1 - t`, and rows `1, 2, 3` equal to
`example1Matrix`. -/
noncomputable def example5CompatKripke (t : ℝ) (ht : t ∈ Set.Icc (2 / 5 : ℝ) (7 / 10)) :
    ProbKripkeFrame (Fin 4) :=
  ProbKripkeFrame.ofMatrix (example5CompatMatrix t) (example5CompatMatrix_nonneg ht)
    (sum_example5CompatMatrix_eq_one t)

/-- Definitional expansion of `example5CompatKripke`. -/
lemma example5CompatKripke_def (t : ℝ) (ht : t ∈ Set.Icc (2 / 5 : ℝ) (7 / 10)) :
    example5CompatKripke t ht =
      ProbKripkeFrame.ofMatrix (example5CompatMatrix t) (example5CompatMatrix_nonneg ht)
        (sum_example5CompatMatrix_eq_one t) := rfl

@[simp, grind =] theorem example5CompatKripke_μ (t : ℝ) (ht : t ∈ Set.Icc (2 / 5 : ℝ) (7 / 10)) :
    (example5CompatKripke t ht).μ = example5CompatMatrix t := rfl

/-- For every `t ∈ [2/5, 7/10]`, `example5CompatKripke t ht` is compatible with
`example5Frame`. -/
theorem isCompatibleKripke_example5CompatKripke (t : ℝ)
    (ht : t ∈ Set.Icc (2 / 5 : ℝ) (7 / 10)) :
    example5Frame.IsCompatibleKripke (example5CompatKripke t ht) := by
  rw [BeliefNbhdFrame.isCompatibleKripke_iff]
  intro w X
  by_cases hw : w = 0
  · subst hw; classical
    rw [example5Frame_b_zero_eval, ProbKripkeFrame.prob_eq_sum_indicator, sum_fin_four,
      example5CompatKripke_μ]
    by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h2 : (2 : Fin 4) ∈ X <;>
      simp only [Set.indicator_apply, example5CompatMatrix_def, h1, h2, and_self, and_false,
        false_and, ↓reduceIte] <;>
      norm_num <;> linarith [ht.1, ht.2]
  · rw [example5Frame_b_of_ne_zero hw, example4Frame_def, ProbKripkeFrame.toBeliefNbhdFrame_b,
      ProbKripkeFrame.prob_eq_sum_indicator, ProbKripkeFrame.prob_eq_sum_indicator]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hrow : example5CompatMatrix t w = example1Matrix w :=
      funext fun u ↦ by rw [example5CompatMatrix_def, ite_eq_right hw]
    rw [example1Frame_μ, example5CompatKripke_μ, hrow]

/-- At `t = 2 / 5` ($0.4$), `example5CompatKripke` coincides with `example1Frame`. -/
theorem example5CompatKripke_two_fifths :
    example5CompatKripke (2 / 5) (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) = example1Frame := by
  ext i j
  change example5CompatMatrix (2 / 5) i j = example1Matrix i j
  rw [example5CompatMatrix_def]
  split_ifs with hi hj1 hj2
  · subst hi hj1; rw [example1Matrix_def]; norm_num
  · subst hi hj2; rw [example1Matrix_def]; norm_num
  · subst hi
    rcases j with ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
    · rw [example1Matrix_def]; rfl
    · exact False.elim (hj1 rfl)
    · exact False.elim (hj2 rfl)
    · rw [example1Matrix_def]; rfl
  · rfl

/-- `example1Frame` is compatible with `example5Frame`. -/
theorem isCompatibleKripke_example5Frame_example1Frame :
    example5Frame.IsCompatibleKripke example1Frame := by
  rw [← example5CompatKripke_two_fifths]
  exact isCompatibleKripke_example5CompatKripke (2 / 5) (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)

/-- The family of probabilistic Kripke frames `{example5CompatKripke t.1 t.2 | t ∈ [2/5, 7/10]}`
compatible with `example5Frame` is infinite. -/
theorem infinite_range_example5CompatKripke :
    (Set.range (fun t : Set.Icc (2 / 5 : ℝ) (7 / 10) ↦ example5CompatKripke t.1 t.2)).Infinite := by
  let seq : ℕ → Set.Icc (2 / 5 : ℝ) (7 / 10) := fun n ↦
    ⟨2 / 5 + 1 / (5 * ((n : ℝ) + 1)), Set.mem_Icc.mpr (by
      have hge : (5 : ℝ) ≤ 5 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_nonneg : 0 ≤ 1 / (5 * ((n : ℝ) + 1)) := by positivity
      have hdiv_le : 1 / (5 * ((n : ℝ) + 1)) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) hge
      exact ⟨by linarith, by linarith⟩)⟩
  let g : ℕ → ProbKripkeFrame (Fin 4) := fun n ↦ example5CompatKripke (seq n).1 (seq n).2
  have hinj : Function.Injective g := by
    intro m n hmn
    have hμ : (g m).μ 0 1 = (g n).μ 0 1 := congrFun (congrFun (congrArg ProbKripkeFrame.μ hmn) 0) 1
    change example5CompatMatrix (seq m).1 0 1 = example5CompatMatrix (seq n).1 0 1 at hμ
    simpa [example5CompatMatrix_def, seq] using hμ
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨n, rfl⟩; exact ⟨seq n, rfl⟩)

/-- At world `0` ($w_1$), the compatible Kripke model `example1Model p q` satisfies
$B_{= 3/5} p$ ($B_{= 0.6} p$). -/
theorem example1Model_satisfies_probEq_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probEq ⟨3 / 5, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (example1Model p q) 0 :=
  (pointedModalEquivKN_example1Model_example4Model p q 0 _).mpr
    (example4Model_satisfies_probEq_p p q)

/-- At world `0` ($w_1$), the compatible Kripke model `example1Model p q` satisfies
$B_{\ge 2/5} p$ ($B_{\ge 0.4} p$). -/
theorem example1Model_satisfies_probGe_two_fifths_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (example1Model p q) 0 := by
  have h := example1Model_satisfies_probGe_p p q
  rw [ProbModalFormula.kripkeSatisfies_probGe, UnitRat.toReal_def] at h ⊢; linarith

/-- $B_{\ge 2/5} p$ logically entails $\underline{B}_{\ge 3/10} p$ in belief neighbourhood
semantics. -/
theorem beliefNbhdEntails_probGe_two_fifths_belGe_three_tenths.{u', v'} {At : Type u'} (p : At) :
    ProbModalFormula.BeliefNbhdEntails.{u', v'}
      (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p))
      (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)) := by
  intro W _ _ M w h
  have hge := (ProbModalFormula.nbhdSatisfies_probGe.mp h).1
  rw [ProbModalFormula.nbhdSatisfies_belGe]
  rw [UnitRat.toReal_def] at hge ⊢; linarith

/-- $B_{\ge 2/5} p$ logically entails $\underline{B}_{\ge 3/10} p$ in probabilistic Kripke
semantics. -/
theorem kripkeEntails_probGe_two_fifths_belGe_three_tenths.{u', v'} {At : Type u'} (p : At) :
    ProbModalFormula.KripkeEntails.{u', v'}
      (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p))
      (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)) :=
  (beliefNbhdEntails_probGe_two_fifths_belGe_three_tenths.{u', v'} p).kripkeEntails

/-- At world `0` ($w_1$), `example5Model p q` satisfies $\underline{B}_{\ge 3/10} p$. -/
theorem example5Model_satisfies_belGe_three_tenths_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      (example5Model p q) 0 := by
  rw [ProbModalFormula.nbhdSatisfies_belGe, ProbModalFormula.nbhdTruthSet_atom,
    example5Model_val, example1Model_val_left, example5Model_frame,
    example5Frame_b_zero_zero_two, UnitRat.toReal_def]
  norm_num

/-- At world `0` ($w_1$), `example5Model p q` does not satisfy $B_{\ge 2/5} p$. -/
theorem example5Model_not_satisfies_probGe_two_fifths_p {At : Type u} [DecidableEq At] (p q : At) :
    ¬ (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      (example5Model p q) 0 := by
  rw [ProbModalFormula.nbhdSatisfies_probGe, ProbModalFormula.nbhdTruthSet_atom,
    example5Model_val, example1Model_val_left, example5Model_frame,
    example5Frame_b_zero_zero_two, example5Frame_b_zero_compl_zero_two, UnitRat.toReal_def]
  norm_num

/-- $\underline{B}_{\ge 3/10} p$ does not logically entail $B_{\ge 2/5} p$ in belief neighbourhood
semantics. -/
theorem not_beliefNbhdEntails_belGe_three_tenths_probGe_two_fifths.{u', v'} {At : Type u'}
    (p : At) :
    ¬ ProbModalFormula.BeliefNbhdEntails.{u', v'}
      (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p))
      (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p)) := by
  classical
  intro hent
  let e : Fin 4 ≃ ULift.{v'} (Fin 4) := Equiv.ulift.symm
  have hsat : (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      ((example5Model p p).mapEquiv e) (e 0) := by
    rw [ProbModalFormula.nbhdSatisfies_mapEquiv_iff, e.symm_apply_apply]
    exact example5Model_satisfies_belGe_three_tenths_p p p
  have hge := hent (ULift.{v'} (Fin 4)) ((example5Model p p).mapEquiv e) (e 0) hsat
  rw [ProbModalFormula.nbhdSatisfies_mapEquiv_iff, e.symm_apply_apply] at hge
  exact example5Model_not_satisfies_probGe_two_fifths_p p p hge

/-- $\underline{B}_{\ge 3/10} p$ does not logically entail $B_{\ge 2/5} p$ even in probabilistic
Kripke semantics, witnessed at world `0` of `example5CompatKripke (7 / 10) _`. -/
theorem not_kripkeEntails_belGe_three_tenths_probGe_two_fifths.{u', v'} {At : Type u'} (p : At) :
    ¬ ProbModalFormula.KripkeEntails.{u', v'}
      (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p))
      (ProbModalFormula.probGe ⟨2 / 5, by norm_num, by norm_num⟩ (.atom p)) := by
  classical
  intro hent
  let K := example5CompatKripke (7 / 10) (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
  let M : ProbKripkeModel At (Fin 4) := ⟨K, (example1Model p p).val⟩
  have hprob : K.prob 0 ({0, 2} : Set (Fin 4)) = 3 / 10 := by
    rw [ProbKripkeFrame.prob_eq_sum_indicator, sum_fin_four]
    change Set.indicator ({0, 2} : Set (Fin 4)) (example5CompatMatrix (7 / 10) 0) 0 +
      Set.indicator ({0, 2} : Set (Fin 4)) (example5CompatMatrix (7 / 10) 0) 1 +
      Set.indicator ({0, 2} : Set (Fin 4)) (example5CompatMatrix (7 / 10) 0) 2 +
      Set.indicator ({0, 2} : Set (Fin 4)) (example5CompatMatrix (7 / 10) 0) 3 = 3 / 10
    simp only [Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
      example5CompatMatrix_def]
    norm_num
  have hbel : (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      M 0 := by
    rw [ProbModalFormula.kripkeSatisfies_belGe, ProbModalFormula.kripkeTruthSet_atom]
    change _ ≤ K.bel 0 ((example1Model p p).val p)
    rw [ProbKripkeFrame.bel_eq_prob, example1Model_val_left, hprob, UnitRat.toReal_def]
    norm_num
  let e : Fin 4 ≃ ULift.{v'} (Fin 4) := Equiv.ulift.symm
  have hsat : (ProbModalFormula.belGe ⟨3 / 10, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (M.mapEquiv e) (e 0) := by
    rw [ProbModalFormula.kripkeSatisfies_mapEquiv_iff, e.symm_apply_apply]
    exact hbel
  have hge := hent (ULift.{v'} (Fin 4)) (M.mapEquiv e) (e 0) hsat
  rw [ProbModalFormula.kripkeSatisfies_mapEquiv_iff, e.symm_apply_apply] at hge
  rw [ProbModalFormula.kripkeSatisfies_probGe, ProbModalFormula.kripkeTruthSet_atom] at hge
  change _ ≤ K.prob 0 ((example1Model p p).val p) at hge
  rw [example1Model_val_left, hprob, UnitRat.toReal_def] at hge
  norm_num at hge

end Papers.arxiv_2404_15461
