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
public import Papers.arxiv_2404_15461.BeliefFrame

import Mathlib.Data.Fintype.Powerset

/-!
# Belief Neighbourhood Semantics of $\mathcal{L}_{PR}$

This module formalizes the formula semantics of belief neighbourhood models from Section 4.2 of
Nino Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty*
(`arXiv:2404.15461v1`), under standard Lean axioms:

- **Belief neighbourhood models and $\mathcal{L}_{PR}$ semantics**: `BeliefNbhdModel At W` (defined
  in `Papers.arxiv_2404_15461.Defs`) pairs a `BeliefNbhdFrame W` with an atomic valuation
  `val : At → Set W`. Recursive truth sets `ProbModalFormula.nbhdTruthSet`, satisfaction
  `ProbModalFormula.NbhdSatisfies`, and strict belief `ProbModalFormula.NbhdSatisfiesBelGt`
  interpret $\mathcal{L}_{PR}$, with $B_{\ge \alpha}\varphi$ requiring both
  $b(w, \llbracket \varphi \rrbracket) \ge \alpha$ and
  $b(w, \llbracket \varphi \rrbracket^c) + b(w, \llbracket \varphi \rrbracket) = 1$.
- **Logical consequence and equivalence**: universe-polymorphic
  `ProbModalFormula.BeliefNbhdEntails` and `ProbModalFormula.BeliefNbhdLogEquiv` validate
  $B_{\ge \alpha}\varphi \models_N \underline{B}_{\ge \alpha}\varphi$, separate the two for
  $\alpha < 1$, and equate them at $\alpha = 1$.
- **Worked four-world belief neighbourhood model**: `example2Model` evaluates $\underline{B}_{\ge
  7/10} p$ and $\underline{B}_{\ge 3/5} p$ on `BeliefNbhdFrame.example2Frame`.

## Main declarations

- `Papers.arxiv_2404_15461.BeliefNbhdModel.mapEquiv`, `ProbModalFormula.nbhdTruthSet`,
  `ProbModalFormula.NbhdSatisfies`, `ProbModalFormula.NbhdSatisfiesBelGt`,
  `ProbModalFormula.NbhdSatisfiesBelGt.nbhdSatisfies_belGt`,
  `ProbModalFormula.exists_nbhdSatisfies_belGt_not_nbhdSatisfiesBelGt`,
  `ProbModalFormula.nbhdSatisfies_probEq`: belief neighbourhood model transport and
  $\mathcal{L}_{PR}$ semantics.
- `Papers.arxiv_2404_15461.ProbModalFormula.BeliefNbhdEntails`,
  `ProbModalFormula.BeliefNbhdLogEquiv`, `ProbModalFormula.beliefNbhdEntails_probGe_belGe`,
  `ProbModalFormula.not_beliefNbhdEntails_belGe_probGe_of_lt_one`,
  `ProbModalFormula.beliefNbhdLogEquiv_probGe_one_belGe_one`: logical consequence, equivalence,
  probability/belief separation, and boundary collapse.
- `Papers.arxiv_2404_15461.example2Model`, `example2Model_satisfies_belGe_p`,
  `example2Frame_satisfies_belGe_two_three`: worked four-world model evaluation.

## Source correspondence

- `main.tex`, Section 3 (line 107) and Section 4.2 (lines 323–364,
  403–406):
  - Satisfaction clauses (lines 107, 323–354): `ProbModalFormula.nbhdTruthSet`,
    `ProbModalFormula.NbhdSatisfies`, `ProbModalFormula.NbhdSatisfiesBelGt`,
    `ProbModalFormula.nbhdSatisfiesBelGt_iff`, `ProbModalFormula.nbhdSatisfies_probEq`,
    `ProbModalFormula.NbhdSatisfiesBelGt.nbhdSatisfies_belGt`,
    `ProbModalFormula.exists_nbhdSatisfies_belGt_not_nbhdSatisfiesBelGt`.
  - `\label{def:leqNM}` & `\label{byp-N}` (lines 355–364):
    `ProbModalFormula.BeliefNbhdEntails`, `ProbModalFormula.BeliefNbhdLogEquiv`,
    `ProbModalFormula.beliefNbhdEntails_probGe_belGe`,
    `ProbModalFormula.not_beliefNbhdEntails_belGe_probGe_of_lt_one`,
    `ProbModalFormula.not_beliefNbhdLogEquiv_probGe_belGe_of_lt_one`,
    `ProbModalFormula.beliefNbhdLogEquiv_probGe_one_belGe_one`.
  - `\label{example2}` (lines 403–406): `example2Model`, `example2Model_satisfies_belGe_p`,
    `example2Frame_satisfies_belGe_two_three`.

## Formalization Notes

- Between Section 3 (line 107) and Section 4.2 (line 334), defining $\underline{B}_{> \alpha}
  \varphi := \neg \underline{B}_{\ge 1 - \alpha} \neg \varphi$ (plausibility $> \alpha$) diverges
  from semantic strict belief $b(w, \llbracket \varphi \rrbracket) > \alpha$ on non-additive belief
  frames (`ProbModalFormula.exists_nbhdSatisfies_belGt_not_nbhdSatisfiesBelGt`).
- In `\label{def:leqNM}` (lines 356–357), `$\models_K$` is printed where `$\models_N$` is intended.
- In Remark `\label{byp-N}` (lines 361–362), $\underline{B}_{\ge \alpha}\varphi \not\models_N
  B_{\ge \alpha}\varphi$ holds for $\alpha < 1$, whereas at $\alpha = 1$ both are logically
  equivalent (`ProbModalFormula.beliefNbhdLogEquiv_probGe_one_belGe_one`).
- In `\label{example2}` (line 403), `$\{w_3, w_4\}$` (belief $0.6$) is paired with `0.7` (the
  belief of $W \setminus \{w_2\}$ in Table 1); both evaluations are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe u w w₁ w₂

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

/-! ### Belief Neighbourhood Model Transport and $\mathcal{L}_{PR}$ Semantics -/

namespace BeliefNbhdModel

variable {At : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Transports a `BeliefNbhdModel` across an equivalence `e : W₁ ≃ W₂` of world carriers. -/
def mapEquiv (e : W₁ ≃ W₂) (M : BeliefNbhdModel At W₁) : BeliefNbhdModel At W₂ where
  frame := M.frame.mapEquiv e
  val p := e.symm ⁻¹' M.val p

/-- Definitional expansion of `BeliefNbhdModel.mapEquiv`. -/
lemma mapEquiv_def (e : W₁ ≃ W₂) (M : BeliefNbhdModel At W₁) :
    M.mapEquiv e = ⟨M.frame.mapEquiv e, fun p ↦ e.symm ⁻¹' M.val p⟩ := rfl

@[simp, grind =] theorem mapEquiv_frame (e : W₁ ≃ W₂) (M : BeliefNbhdModel At W₁) :
    (M.mapEquiv e).frame = M.frame.mapEquiv e := rfl

@[simp, grind =] theorem mapEquiv_val (e : W₁ ≃ W₂) (M : BeliefNbhdModel At W₁) (p : At) :
    (M.mapEquiv e).val p = e.symm ⁻¹' M.val p := rfl

end BeliefNbhdModel

namespace ProbModalFormula

section BeliefNbhdSemantics

variable {At : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- The truth set $\llbracket \varphi \rrbracket_M \subseteq W$ of worlds satisfying `φ` in a
belief neighbourhood model `M`. -/
noncomputable def nbhdTruthSet (M : BeliefNbhdModel At W) : ProbModalFormula At → Set W
  | .atom p => M.val p
  | .neg φ => (nbhdTruthSet M φ)ᶜ
  | .or φ ψ => nbhdTruthSet M φ ∪ nbhdTruthSet M ψ
  | .probGe α φ =>
      {w : W | nbhdTruthSet M φ ∈ (M.frame.nbhdGe 0).toLocal w ∧
        α.toReal ≤ M.frame.b w (nbhdTruthSet M φ) ∧
        M.frame.b w (nbhdTruthSet M φ)ᶜ + M.frame.b w (nbhdTruthSet M φ) = 1}
  | .belGe α φ =>
      {w : W | nbhdTruthSet M φ ∈ (M.frame.nbhdGe 0).toLocal w ∧
        α.toReal ≤ M.frame.b w (nbhdTruthSet M φ)}

/-- Structural match expansion of `ProbModalFormula.nbhdTruthSet`. -/
lemma nbhdTruthSet_def (M : BeliefNbhdModel At W) (φ : ProbModalFormula At) :
    φ.nbhdTruthSet M = match φ with
      | .atom p => M.val p
      | .neg ψ => (ψ.nbhdTruthSet M)ᶜ
      | .or ψ χ => ψ.nbhdTruthSet M ∪ χ.nbhdTruthSet M
      | .probGe α ψ =>
          {w : W | ψ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧
            α.toReal ≤ M.frame.b w (ψ.nbhdTruthSet M) ∧
            M.frame.b w (ψ.nbhdTruthSet M)ᶜ + M.frame.b w (ψ.nbhdTruthSet M) = 1}
      | .belGe α ψ =>
          {w : W | ψ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧
            α.toReal ≤ M.frame.b w (ψ.nbhdTruthSet M)} := by
  cases φ <;> rfl

/-- Pointed satisfaction relation $M, w \models_N \varphi$ in a belief neighbourhood model `M`. -/
def NbhdSatisfies (M : BeliefNbhdModel At W) (w : W) (φ : ProbModalFormula At) : Prop :=
  w ∈ φ.nbhdTruthSet M

/-- Definitional expansion of `ProbModalFormula.NbhdSatisfies`. -/
lemma nbhdSatisfies_def (M : BeliefNbhdModel At W) (w : W) (φ : ProbModalFormula At) :
    φ.NbhdSatisfies M w = (w ∈ φ.nbhdTruthSet M) := rfl

/-- Membership characterization of `ProbModalFormula.NbhdSatisfies`. -/
theorem nbhdSatisfies_iff {M : BeliefNbhdModel At W} {w : W} {φ : ProbModalFormula At} :
    φ.NbhdSatisfies M w ↔ w ∈ φ.nbhdTruthSet M := Iff.rfl

/-- Semantic strict-belief satisfaction $M, w \models_N \underline{B}_{> \alpha} \varphi$,
asserting $\llbracket \varphi \rrbracket_M \in N_{\geqslant 0}(w)$ and
$b(w, \llbracket \varphi \rrbracket_M) > \alpha$. -/
def NbhdSatisfiesBelGt (M : BeliefNbhdModel At W) (w : W) (α : UnitRat)
    (φ : ProbModalFormula At) : Prop :=
  φ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧ α.toReal < M.frame.b w (φ.nbhdTruthSet M)

/-- Definitional expansion of `ProbModalFormula.NbhdSatisfiesBelGt`. -/
lemma nbhdSatisfiesBelGt_def (M : BeliefNbhdModel At W) (w : W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    φ.NbhdSatisfiesBelGt M w α =
      (φ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧
        α.toReal < M.frame.b w (φ.nbhdTruthSet M)) := rfl

/-- Strict-belief satisfaction holds iff `φ.nbhdTruthSet M ∈ (M.frame.nbhdGt α.toReal).toLocal w`.
-/
@[simp, grind =] theorem nbhdSatisfiesBelGt_iff {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    φ.NbhdSatisfiesBelGt M w α ↔ φ.nbhdTruthSet M ∈ (M.frame.nbhdGt α.toReal).toLocal w := by
  rw [nbhdSatisfiesBelGt_def, M.frame.nbhdGe_zero_toLocal_eq_univ,
    BeliefNbhdFrame.mem_nbhdGt_toLocal_iff]
  exact and_iff_right (Set.mem_univ _)

@[simp, grind =] theorem nbhdTruthSet_atom (M : BeliefNbhdModel At W) (p : At) :
    (atom p).nbhdTruthSet M = M.val p := rfl
@[simp, grind =] theorem nbhdTruthSet_neg (M : BeliefNbhdModel At W) (φ : ProbModalFormula At) :
    φ.neg.nbhdTruthSet M = (φ.nbhdTruthSet M)ᶜ := rfl
@[simp, grind =] theorem nbhdTruthSet_or (M : BeliefNbhdModel At W) (φ ψ : ProbModalFormula At) :
    (φ.or ψ).nbhdTruthSet M = φ.nbhdTruthSet M ∪ ψ.nbhdTruthSet M := rfl

@[simp, grind =] theorem nbhdTruthSet_probGe (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probGe α φ).nbhdTruthSet M =
      {w : W | α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1} := by
  ext w; rw [nbhdTruthSet_def]
  simp only [M.frame.nbhdGe_zero_toLocal_eq_univ, Set.mem_univ, true_and, Set.mem_ofPred_eq]

@[simp, grind =] theorem nbhdTruthSet_belGe (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belGe α φ).nbhdTruthSet M = {w : W | α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)} := by
  ext w; rw [nbhdTruthSet_def]
  simp only [M.frame.nbhdGe_zero_toLocal_eq_univ, Set.mem_univ, true_and, Set.mem_ofPred_eq]

@[simp, grind =] theorem nbhdTruthSet_and (M : BeliefNbhdModel At W) (φ ψ : ProbModalFormula At) :
    (φ.and ψ).nbhdTruthSet M = φ.nbhdTruthSet M ∩ ψ.nbhdTruthSet M := by ext w; simp [and_def]
@[simp, grind =] theorem nbhdTruthSet_imp (M : BeliefNbhdModel At W) (φ ψ : ProbModalFormula At) :
    (φ.imp ψ).nbhdTruthSet M = (φ.nbhdTruthSet M)ᶜ ∪ ψ.nbhdTruthSet M := rfl
@[simp, grind =] theorem nbhdTruthSet_iff (M : BeliefNbhdModel At W) (φ ψ : ProbModalFormula At) :
    (φ.iff ψ).nbhdTruthSet M =
      ((φ.nbhdTruthSet M)ᶜ ∪ ψ.nbhdTruthSet M) ∩ ((ψ.nbhdTruthSet M)ᶜ ∪ φ.nbhdTruthSet M) := by
  simp [iff_def, imp_def]
@[simp, grind =] theorem nbhdTruthSet_top (M : BeliefNbhdModel At W) (p : At) :
    (top p).nbhdTruthSet M = Set.univ := by
  rw [top_def, nbhdTruthSet_or, nbhdTruthSet_neg]; exact Set.union_compl_self _
@[simp, grind =] theorem nbhdTruthSet_bot (M : BeliefNbhdModel At W) (p : At) :
    (bot p).nbhdTruthSet M = ∅ := by simp [bot_def]

@[simp, grind =] theorem nbhdTruthSet_probLe (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probLe α φ).nbhdTruthSet M =
      {w : W | M.frame.b w (φ.nbhdTruthSet M) ≤ α.toReal ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1} := by
  ext w
  simp only [probLe_def, nbhdTruthSet_probGe, nbhdTruthSet_neg, compl_compl, UnitRat.toReal_symm,
    Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem nbhdTruthSet_probEq (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probEq α φ).nbhdTruthSet M =
      {w : W | M.frame.b w (φ.nbhdTruthSet M) = α.toReal ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ = 1 - α.toReal} := by
  ext w
  simp only [probEq_def, nbhdTruthSet_and, nbhdTruthSet_probGe, nbhdTruthSet_probLe,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hge, hs⟩, ⟨hle, -⟩⟩; exact ⟨le_antisymm hle hge, by linarith⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨⟨h₁.ge, by linarith⟩, ⟨h₁.le, by linarith⟩⟩

/-- Literal `(M.frame.nbhdGe 0).toLocal` satisfaction clause for `probGe α φ`. -/
theorem nbhdSatisfies_probGe_iff_toLocal {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probGe α φ).NbhdSatisfies M w ↔
      φ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧
        α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1 := Iff.rfl

/-- Literal `(M.frame.nbhdGe 0).toLocal` satisfaction clause for `belGe α φ`. -/
theorem nbhdSatisfies_belGe_iff_toLocal {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGe α φ).NbhdSatisfies M w ↔
      φ.nbhdTruthSet M ∈ (M.frame.nbhdGe 0).toLocal w ∧
        α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) := Iff.rfl

/-- Threshold-neighbourhood characterization of `(belGe α φ).NbhdSatisfies M w`. -/
theorem nbhdSatisfies_belGe_iff_mem_nbhdGe {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGe α φ).NbhdSatisfies M w ↔ φ.nbhdTruthSet M ∈ (M.frame.nbhdGe α.toReal).toLocal w := by
  rw [nbhdSatisfies_iff, nbhdTruthSet_belGe, BeliefNbhdFrame.mem_nbhdGe_toLocal_iff]; rfl

@[simp, grind =] theorem nbhdSatisfies_atom {M : BeliefNbhdModel At W} {w : W} {p : At} :
    (atom p).NbhdSatisfies M w ↔ w ∈ M.val p := Iff.rfl
@[simp, grind =] theorem nbhdSatisfies_neg {M : BeliefNbhdModel At W} {w : W}
    {φ : ProbModalFormula At} : φ.neg.NbhdSatisfies M w ↔ ¬ φ.NbhdSatisfies M w := Iff.rfl
@[simp, grind =] theorem nbhdSatisfies_or {M : BeliefNbhdModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.or ψ).NbhdSatisfies M w ↔ φ.NbhdSatisfies M w ∨ ψ.NbhdSatisfies M w := Iff.rfl
@[simp, grind =] theorem nbhdSatisfies_probGe {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probGe α φ).NbhdSatisfies M w ↔
      α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1 := by
  simp [nbhdSatisfies_iff]
@[simp, grind =] theorem nbhdSatisfies_belGe {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGe α φ).NbhdSatisfies M w ↔ α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) := by
  simp [nbhdSatisfies_iff]
@[simp, grind =] theorem nbhdSatisfies_and {M : BeliefNbhdModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.and ψ).NbhdSatisfies M w ↔ φ.NbhdSatisfies M w ∧ ψ.NbhdSatisfies M w := by
  simp [nbhdSatisfies_iff]
@[simp, grind =] theorem nbhdSatisfies_imp {M : BeliefNbhdModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.imp ψ).NbhdSatisfies M w ↔ (φ.NbhdSatisfies M w → ψ.NbhdSatisfies M w) := by
  classical simp [imp_def, imp_iff_not_or]
@[simp, grind =] theorem nbhdSatisfies_iff_iff {M : BeliefNbhdModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.iff ψ).NbhdSatisfies M w ↔ (φ.NbhdSatisfies M w ↔ ψ.NbhdSatisfies M w) := by
  rw [iff_def, nbhdSatisfies_and, nbhdSatisfies_imp, nbhdSatisfies_imp,
    ← iff_iff_implies_and_implies]
@[simp] theorem nbhdSatisfies_top (M : BeliefNbhdModel At W) (w : W) (p : At) :
    (top p).NbhdSatisfies M w := by simp [nbhdSatisfies_iff]
@[simp] theorem nbhdSatisfies_bot (M : BeliefNbhdModel At W) (w : W) (p : At) :
    ¬ (bot p).NbhdSatisfies M w := by simp [nbhdSatisfies_iff]
@[simp, grind =] theorem nbhdSatisfies_probLe {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probLe α φ).NbhdSatisfies M w ↔
      M.frame.b w (φ.nbhdTruthSet M) ≤ α.toReal ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1 := by
  simp [nbhdSatisfies_iff]

/-- Exact probability satisfaction in belief neighbourhood models: $M, w \models_N B_{= \alpha}
\varphi$ iff $b(w, \llbracket \varphi \rrbracket_M) = \alpha$ and
$b(w, \llbracket \varphi \rrbracket_M^c) = 1 - \alpha$. -/
@[simp, grind =] theorem nbhdSatisfies_probEq {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probEq α φ).NbhdSatisfies M w ↔
      M.frame.b w (φ.nbhdTruthSet M) = α.toReal ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ = 1 - α.toReal := by simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdTruthSet_probLt (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probLt α φ).nbhdTruthSet M =
      {w : W | α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1}ᶜ := by
  ext w; simp [probLt_def]

@[simp, grind =] theorem nbhdTruthSet_probGt (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probGt α φ).nbhdTruthSet M =
      {w : W | 1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ ∧
        M.frame.b w (φ.nbhdTruthSet M) + M.frame.b w (φ.nbhdTruthSet M)ᶜ = 1}ᶜ := by
  ext w; simp [probGt_def]

@[simp, grind =] theorem nbhdTruthSet_belLe (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belLe α φ).nbhdTruthSet M =
      {w : W | 1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ} := by
  ext w; simp [belLe_def]

@[simp, grind =] theorem nbhdTruthSet_belEq (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belEq α φ).nbhdTruthSet M =
      {w : W | α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ} := by
  ext w; simp [belEq_def]

@[simp, grind =] theorem nbhdTruthSet_belLt (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belLt α φ).nbhdTruthSet M = {w : W | M.frame.b w (φ.nbhdTruthSet M) < α.toReal} := by
  ext w; simp [belLt_def]

@[simp, grind =] theorem nbhdTruthSet_belGt (M : BeliefNbhdModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belGt α φ).nbhdTruthSet M = {w : W | M.frame.b w (φ.nbhdTruthSet M)ᶜ < 1 - α.toReal} := by
  ext w
  simp only [belGt_def, nbhdTruthSet_neg, nbhdTruthSet_belGe, UnitRat.toReal_symm,
    Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

@[simp, grind =] theorem nbhdSatisfies_probLt {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probLt α φ).NbhdSatisfies M w ↔
      ¬ (α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        M.frame.b w (φ.nbhdTruthSet M)ᶜ + M.frame.b w (φ.nbhdTruthSet M) = 1) := by
  simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdSatisfies_probGt {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probGt α φ).NbhdSatisfies M w ↔
      ¬ (1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ ∧
        M.frame.b w (φ.nbhdTruthSet M) + M.frame.b w (φ.nbhdTruthSet M)ᶜ = 1) := by
  simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdSatisfies_belLe {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belLe α φ).NbhdSatisfies M w ↔ 1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ := by
  simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdSatisfies_belEq {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belEq α φ).NbhdSatisfies M w ↔
      α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M) ∧
        1 - α.toReal ≤ M.frame.b w (φ.nbhdTruthSet M)ᶜ := by
  simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdSatisfies_belLt {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belLt α φ).NbhdSatisfies M w ↔ M.frame.b w (φ.nbhdTruthSet M) < α.toReal := by
  simp [nbhdSatisfies_iff]

@[simp, grind =] theorem nbhdSatisfies_belGt {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGt α φ).NbhdSatisfies M w ↔ M.frame.b w (φ.nbhdTruthSet M)ᶜ < 1 - α.toReal := by
  simp [nbhdSatisfies_iff]

/-- Direct strict belief satisfaction `NbhdSatisfiesBelGt M w α φ` always entails the syntactic
abbreviation `(belGt α φ).NbhdSatisfies M w` (plausibility $> \alpha$). -/
theorem NbhdSatisfiesBelGt.nbhdSatisfies_belGt {M : BeliefNbhdModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} (h : φ.NbhdSatisfiesBelGt M w α) :
    (belGt α φ).NbhdSatisfies M w := by
  rw [nbhdSatisfiesBelGt_iff, BeliefNbhdFrame.mem_nbhdGt_toLocal_iff] at h
  rw [ProbModalFormula.nbhdSatisfies_belGt]
  linarith [M.frame.b_add_compl_le_one w (φ.nbhdTruthSet M)]

/-- On a non-additive belief neighbourhood model, the syntactic abbreviation
`belGt α φ := ¬ belGe (1 - α) (¬ φ)` (measuring plausibility `1 - b(w, ⟦φ⟧ᶜ) > α`) is strictly
weaker than direct strict belief `NbhdSatisfiesBelGt` (`b(w, ⟦φ⟧) > α`): for any atom `p : At`
and threshold `α < 1`, the vacuous belief frame on `Bool` witnesses `(belGt α (.atom p))` while
refuting `NbhdSatisfiesBelGt`. -/
theorem exists_nbhdSatisfies_belGt_not_nbhdSatisfiesBelGt (p : At) {α : UnitRat} (hα : α < 1) :
    ∃ (M : BeliefNbhdModel At Bool) (w : Bool),
      (belGt α (.atom p)).NbhdSatisfies M w ∧ ¬ (atom p).NbhdSatisfiesBelGt M w α := by
  let F : BeliefNbhdFrame Bool :=
    ⟨fun _ ↦ MeasureTheory.vacuousBelief Bool,
      fun _ ↦ MeasureTheory.isBeliefFunction_vacuousBelief⟩
  let M : BeliefNbhdModel At Bool := ⟨F, fun _ ↦ {true}⟩
  have hne1 : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  have hne2 : (({true} : Set Bool)ᶜ) ≠ Set.univ := fun h ↦ by
    have : true ∈ ({true} : Set Bool)ᶜ := h ▸ Set.mem_univ true
    simp at this
  refine ⟨M, true, ?_, ?_⟩
  · rw [nbhdSatisfies_belGt, nbhdTruthSet_atom]
    change MeasureTheory.vacuousBelief Bool ({true} : Set Bool)ᶜ < 1 - α.toReal
    rw [MeasureTheory.vacuousBelief_of_ne_univ hne2]
    have hlt : α.toReal < 1 := by simpa using UnitRat.toReal_lt_toReal.mpr hα
    linarith
  · rw [nbhdSatisfiesBelGt_iff, BeliefNbhdFrame.mem_nbhdGt_toLocal_iff, nbhdTruthSet_atom]
    change ¬ α.toReal < MeasureTheory.vacuousBelief Bool {true}
    rw [MeasureTheory.vacuousBelief_of_ne_univ hne1]
    linarith [α.toReal_nonneg]

/-- Belief neighbourhood truth sets commute with carrier equivalences `e : W₁ ≃ W₂` via preimage
along `e.symm`. -/
@[simp, grind =] theorem nbhdTruthSet_mapEquiv (e : W₁ ≃ W₂) (M : BeliefNbhdModel At W₁)
    (φ : ProbModalFormula At) :
    φ.nbhdTruthSet (M.mapEquiv e) = e.symm ⁻¹' φ.nbhdTruthSet M := by
  induction φ with
  | atom p => rfl
  | neg φ ih => simp [ih]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | probGe α φ ih =>
    ext w
    have hpre : e ⁻¹' (e.symm ⁻¹' φ.nbhdTruthSet M) = φ.nbhdTruthSet M := by ext u; simp
    have hpre_c : e ⁻¹' (e.symm ⁻¹' φ.nbhdTruthSet M)ᶜ = (φ.nbhdTruthSet M)ᶜ := by ext u; simp
    simp [ih, hpre, hpre_c]
  | belGe α φ ih =>
    ext w
    have hpre : e ⁻¹' (e.symm ⁻¹' φ.nbhdTruthSet M) = φ.nbhdTruthSet M := by ext u; simp
    simp [ih, hpre]

/-- Belief neighbourhood satisfaction in `M.mapEquiv e` at `w` coincides with satisfaction in `M`
at `e.symm w`. -/
@[simp, grind =] theorem nbhdSatisfies_mapEquiv_iff {e : W₁ ≃ W₂} {M : BeliefNbhdModel At W₁}
    {w : W₂} {φ : ProbModalFormula At} :
    φ.NbhdSatisfies (M.mapEquiv e) w ↔ φ.NbhdSatisfies M (e.symm w) := by
  simp [nbhdSatisfies_iff]

/-! ### Logical Consequence and Equivalence in Belief Neighbourhood Models -/

/-- Logical consequence $\varphi \models_N \psi$ over all finite nonempty belief neighbourhood
models in universe `v'`. -/
def BeliefNbhdEntails.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
    φ.NbhdSatisfies M w → ψ.NbhdSatisfies M w

/-- Definitional expansion of `ProbModalFormula.BeliefNbhdEntails`. -/
lemma beliefNbhdEntails_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    BeliefNbhdEntails.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
        φ.NbhdSatisfies M w → ψ.NbhdSatisfies M w) := rfl

/-- Unfolding characterization of `ProbModalFormula.BeliefNbhdEntails`. -/
theorem beliefNbhdEntails_iff.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At} :
    BeliefNbhdEntails.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
        φ.NbhdSatisfies M w → ψ.NbhdSatisfies M w := Iff.rfl

/-- Logical equivalence $\varphi \equiv_N \psi$ over all finite nonempty belief neighbourhood
models in universe `v'`. -/
def BeliefNbhdLogEquiv.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
    φ.NbhdSatisfies M w ↔ ψ.NbhdSatisfies M w

/-- Definitional expansion of `ProbModalFormula.BeliefNbhdLogEquiv`. -/
lemma beliefNbhdLogEquiv_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    BeliefNbhdLogEquiv.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
        φ.NbhdSatisfies M w ↔ ψ.NbhdSatisfies M w) := rfl

/-- Unfolding characterization of `ProbModalFormula.BeliefNbhdLogEquiv`. -/
theorem beliefNbhdLogEquiv_iff.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At} :
    BeliefNbhdLogEquiv.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (M : BeliefNbhdModel At W) (w : W),
        φ.NbhdSatisfies M w ↔ ψ.NbhdSatisfies M w := Iff.rfl

theorem BeliefNbhdEntails.refl.{u', v'} {At : Type u'} (φ : ProbModalFormula At) :
    BeliefNbhdEntails.{u', v'} φ φ :=
  fun _ _ _ _ _ h ↦ h

theorem BeliefNbhdEntails.trans.{u', v'} {At : Type u'} {φ ψ χ : ProbModalFormula At}
    (h₁ : BeliefNbhdEntails.{u', v'} φ ψ) (h₂ : BeliefNbhdEntails.{u', v'} ψ χ) :
    BeliefNbhdEntails.{u', v'} φ χ :=
  fun W _ _ M w hφ ↦ h₂ W M w (h₁ W M w hφ)

theorem BeliefNbhdLogEquiv.refl.{u', v'} {At : Type u'} (φ : ProbModalFormula At) :
    BeliefNbhdLogEquiv.{u', v'} φ φ :=
  fun _ _ _ _ _ ↦ Iff.rfl

theorem BeliefNbhdLogEquiv.symm.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At}
    (h : BeliefNbhdLogEquiv.{u', v'} φ ψ) : BeliefNbhdLogEquiv.{u', v'} ψ φ :=
  fun W _ _ M w ↦ (h W M w).symm

theorem BeliefNbhdLogEquiv.trans.{u', v'} {At : Type u'} {φ ψ χ : ProbModalFormula At}
    (h₁ : BeliefNbhdLogEquiv.{u', v'} φ ψ) (h₂ : BeliefNbhdLogEquiv.{u', v'} ψ χ) :
    BeliefNbhdLogEquiv.{u', v'} φ χ :=
  fun W _ _ M w ↦ (h₁ W M w).trans (h₂ W M w)

/-- Two formulas are logically equivalent in belief neighbourhood semantics iff each entails the
other. -/
theorem beliefNbhdLogEquiv_iff_beliefNbhdEntails.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    BeliefNbhdLogEquiv.{u', v'} φ ψ ↔
      BeliefNbhdEntails.{u', v'} φ ψ ∧ BeliefNbhdEntails.{u', v'} ψ φ :=
  ⟨fun h ↦ ⟨fun W _ _ M w ↦ (h W M w).mp, fun W _ _ M w ↦ (h W M w).mpr⟩,
    fun ⟨h₁, h₂⟩ W _ _ M w ↦ ⟨h₁ W M w, h₂ W M w⟩⟩

/-- Transfers `ProbModalFormula.BeliefNbhdEntails` from universe `v'` to any finite `W : Type w'`.
-/
theorem BeliefNbhdEntails.apply_any_univ.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (h : BeliefNbhdEntails.{u', v'} φ ψ)
    (M : BeliefNbhdModel At W) (w : W) (hφ : φ.NbhdSatisfies M w) :
    ψ.NbhdSatisfies M w := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let e' : W ≃ ULift.{v'} (Fin n) := e.trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{v'} (Fin n)) := ⟨e' w⟩
  simpa using h (ULift.{v'} (Fin n)) (M.mapEquiv e') (e' w) (by simpa using hφ)

/-- Transfers `ProbModalFormula.BeliefNbhdLogEquiv` pointwise to any finite `W : Type w'`. -/
theorem BeliefNbhdLogEquiv.apply_any_univ.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (h : BeliefNbhdLogEquiv.{u', v'} φ ψ)
    (M : BeliefNbhdModel At W) (w : W) :
    φ.NbhdSatisfies M w ↔ ψ.NbhdSatisfies M w :=
  let ⟨h₁, h₂⟩ := beliefNbhdLogEquiv_iff_beliefNbhdEntails.mp h
  ⟨h₁.apply_any_univ M w, h₂.apply_any_univ M w⟩

/-- In belief neighbourhood semantics, $B_{\ge \alpha} \varphi$ logically entails
$\underline{B}_{\ge \alpha} \varphi$ for every threshold `α : UnitRat` and formula `φ`. -/
theorem beliefNbhdEntails_probGe_belGe.{u', v'} {At : Type u'} (α : UnitRat)
    (φ : ProbModalFormula At) :
    BeliefNbhdEntails.{u', v'} (probGe α φ) (belGe α φ) :=
  fun _ _ _ _ _ h ↦ nbhdSatisfies_belGe.mpr (nbhdSatisfies_probGe.mp h).1

/-- For every atomic proposition `p : At` and rational threshold `α < 1`,
$\underline{B}_{\ge \alpha} p$ does not logically entail $B_{\ge \alpha} p$ in belief
neighbourhood semantics. -/
theorem not_beliefNbhdEntails_belGe_probGe_of_lt_one.{u', v'} {At : Type u'} (p : At)
    {α : UnitRat} (hα : α < 1) :
    ¬ BeliefNbhdEntails.{u', v'} (belGe α (.atom p)) (probGe α (.atom p)) := by
  classical
  let W₀ := ULift.{v'} Bool
  let t₀ : W₀ := ULift.up true
  let f₀ : W₀ := ULift.up false
  cases nonempty_fintype (Set W₀)
  intro hent
  have hα_lt : α.toReal < 1 := by simpa using UnitRat.toReal_lt_toReal.mpr hα
  let m : Set W₀ → ℝ := fun A ↦
    Set.indicator {{t₀}} (fun _ ↦ α.toReal) A +
      Set.indicator {Set.univ} (fun _ ↦ 1 - α.toReal) A
  have hm : MeasureTheory.IsBasicProbAssignment m := by
    rw [MeasureTheory.isBasicProbAssignment_iff]
    refine ⟨?_, fun A ↦ add_nonneg (indicator_singleton_nonneg _ α.toReal_nonneg A)
      (indicator_singleton_nonneg _ (by linarith [α.toReal_le_one]) A), ?_⟩
    · dsimp only [m]
      rw [indicator_singleton_empty (by simp), indicator_singleton_empty ⟨t₀, trivial⟩, add_zero]
    · rw [tsum_fintype]; simp only [m, Finset.sum_add_distrib, sum_indicator_singleton]; ring
  let F : BeliefNbhdFrame W₀ :=
    ⟨fun _ ↦ MeasureTheory.beliefOfMass m, fun _ ↦ hm.isBeliefFunction_beliefOfMass⟩
  let M : BeliefNbhdModel At W₀ := ⟨F, fun _ ↦ {t₀}⟩
  have hb : ∀ X : Set W₀, F.b t₀ X =
      Set.indicator {T : Set W₀ | T ⊆ X} (fun _ ↦ α.toReal) {t₀} +
        Set.indicator {T : Set W₀ | T ⊆ X} (fun _ ↦ 1 - α.toReal) Set.univ := by
    intro X; change MeasureTheory.beliefOfMass m X = _
    rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
    have hsp : ∀ B : Set W₀, Set.indicator {B : Set W₀ | B ⊆ X} m B =
        Set.indicator {B | B ⊆ X} (Set.indicator {{t₀}} (fun _ ↦ α.toReal)) B +
          Set.indicator {B | B ⊆ X} (Set.indicator {Set.univ} (fun _ ↦ 1 - α.toReal)) B := by
      intro B; by_cases hBX : B ⊆ X <;> simp [m, hBX]
    simp_rw [hsp, Finset.sum_add_distrib, sum_subset_indicator_singleton]
  have hn_univ_true : ¬ (Set.univ : Set W₀) ⊆ {t₀} := fun h ↦ by
    have := congrArg ULift.down (Set.mem_singleton_iff.mp (h (Set.mem_univ f₀)))
    simp [f₀, t₀] at this
  have hb_true : F.b t₀ {t₀} = α.toReal := by
    rw [hb, Set.indicator_of_mem (Set.Subset.refl _), Set.indicator_of_notMem hn_univ_true,
      add_zero]
  have hn_univ_compl : ¬ (Set.univ : Set W₀) ⊆ ({t₀} : Set W₀)ᶜ :=
    fun h ↦ h (Set.mem_univ t₀) (Set.mem_singleton t₀)
  have hb_compl : F.b t₀ ({t₀} : Set W₀)ᶜ = 0 := by
    rw [hb, Set.indicator_of_notMem (by simp), Set.indicator_of_notMem hn_univ_compl, add_zero]
  have hbel : (belGe α (.atom p)).NbhdSatisfies M t₀ :=
    nbhdSatisfies_belGe.mpr (by rw [nbhdTruthSet_atom]; exact hb_true.ge)
  have hprob := (nbhdSatisfies_probGe.mp (hent W₀ M t₀ hbel)).2
  rw [nbhdTruthSet_atom] at hprob
  change F.b t₀ ({t₀} : Set W₀)ᶜ + F.b t₀ {t₀} = 1 at hprob
  linarith

/-- For every atomic proposition `p : At` and rational threshold `α < 1`, $B_{\ge \alpha} p$ and
$\underline{B}_{\ge \alpha} p$ are not logically equivalent in belief neighbourhood semantics. -/
theorem not_beliefNbhdLogEquiv_probGe_belGe_of_lt_one.{u', v'} {At : Type u'} (p : At)
    {α : UnitRat} (hα : α < 1) :
    ¬ BeliefNbhdLogEquiv.{u', v'} (probGe α (.atom p)) (belGe α (.atom p)) :=
  fun heq ↦ not_beliefNbhdEntails_belGe_probGe_of_lt_one.{u', v'} p hα
    (beliefNbhdLogEquiv_iff_beliefNbhdEntails.mp heq).2

/-- At the certainty threshold `α = 1`, $B_{\ge 1} \varphi$ and $\underline{B}_{\ge 1} \varphi$
are logically equivalent in belief neighbourhood semantics for every formula `φ`. -/
theorem beliefNbhdLogEquiv_probGe_one_belGe_one.{u', v'} {At : Type u'}
    (φ : ProbModalFormula At) :
    BeliefNbhdLogEquiv.{u', v'} (probGe 1 φ) (belGe 1 φ) := by
  rw [beliefNbhdLogEquiv_iff_beliefNbhdEntails]
  refine ⟨beliefNbhdEntails_probGe_belGe.{u', v'} 1 φ, fun W _ _ M w hbel ↦ ?_⟩
  rw [nbhdSatisfies_belGe, UnitRat.toReal_one] at hbel
  have hb1 : M.frame.b w (φ.nbhdTruthSet M) = 1 :=
    le_antisymm (M.frame.b_le_one w (φ.nbhdTruthSet M)) hbel
  have hc0 : M.frame.b w (φ.nbhdTruthSet M)ᶜ = 0 :=
    (M.frame.isBelief w).compl_eq_zero_of_eq_one hb1
  rw [nbhdSatisfies_probGe, UnitRat.toReal_one, hb1, hc0, zero_add]
  exact ⟨le_rfl, rfl⟩

end BeliefNbhdSemantics

end ProbModalFormula

/-! ### Worked Four-World Belief Neighbourhood Model Evaluation -/

/-- Four-world belief neighbourhood model on `Fin 4` over `BeliefNbhdFrame.example2Frame`, sending
`p : At` to `({1}ᶜ : Set (Fin 4))` ($W \setminus \{w_2\}$) and all other atoms to `∅`. -/
noncomputable def example2Model {At : Type u} (p : At) : BeliefNbhdModel At (Fin 4) :=
  ⟨BeliefNbhdFrame.example2Frame, fun k ↦ {w : Fin 4 | k = p ∧ w ∈ ({1}ᶜ : Set (Fin 4))}⟩

lemma example2Model_def {At : Type u} (p : At) :
    example2Model p =
      ⟨BeliefNbhdFrame.example2Frame, fun k ↦ {w : Fin 4 | k = p ∧ w ∈ ({1}ᶜ : Set (Fin 4))}⟩ := rfl
@[simp, grind =] theorem example2Model_frame {At : Type u} (p : At) :
    (example2Model p).frame = BeliefNbhdFrame.example2Frame := rfl
@[simp, grind =] theorem example2Model_val_self {At : Type u} (p : At) :
    (example2Model p).val p = ({1}ᶜ : Set (Fin 4)) := by ext w; simp [example2Model_def]

/-- At world `0` ($w_1$), `example2Model p` satisfies $\underline{B}_{\ge 7/10} p$. -/
theorem example2Model_satisfies_belGe_p {At : Type u} (p : At) :
    (ProbModalFormula.belGe ⟨7 / 10, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      (example2Model p) 0 := by
  rw [ProbModalFormula.nbhdSatisfies_belGe, ProbModalFormula.nbhdTruthSet_atom,
    example2Model_val_self, example2Model_frame, BeliefNbhdFrame.example2Frame_b_compl_one,
    UnitRat.toReal_def]
  norm_num

/-- Under valuation `p ↦ {2, 3}` on `BeliefNbhdFrame.example2Frame`, world `0` satisfies
$\underline{B}_{\ge 3/5} p$. -/
theorem example2Frame_satisfies_belGe_two_three {At : Type u} (p : At) :
    (ProbModalFormula.belGe ⟨3 / 5, by norm_num, by norm_num⟩ (.atom p)).NbhdSatisfies
      ⟨BeliefNbhdFrame.example2Frame, fun _ ↦ ({2, 3} : Set (Fin 4))⟩ 0 := by
  rw [ProbModalFormula.nbhdSatisfies_belGe, ProbModalFormula.nbhdTruthSet_atom,
    BeliefNbhdFrame.example2Frame_b_two_three, UnitRat.toReal_def]
  norm_num

end Papers.arxiv_2404_15461
