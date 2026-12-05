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

public import Papers.arxiv_2404_15461.KripkeSemantics

/-!
# Kripke Consequence, Logical Equivalence, and Example 1 (`arXiv:2404.15461v1`)

This module formalizes probabilistic Kripke logical consequence, logical equivalence, event
congruence, operator equivalences, and the worked four-world Example 1 model from Sections 4.1–4.2
of Nino Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty*
(`arXiv:2404.15461v1`, `main.tex`, lines 166–244), under standard
Lean axioms:

- **Logical consequence and equivalence**: universe-polymorphic `ProbModalFormula.KripkeEntails`
  and `ProbModalFormula.KripkeLogEquiv` over finite nonempty probabilistic Kripke models, universe
  transfer (`ProbModalFormula.KripkeEntails.apply_any_univ`), congruence of $B_{\ge \alpha}$ under
  logical equivalence (`ProbModalFormula.KripkeLogEquiv.probGe_iff`), logical equivalence of
  $B_{\ge \alpha}\varphi$ and $\underline{B}_{\ge \alpha}\varphi$
  (`ProbModalFormula.kripkeLogEquiv_probGe_belGe`), and collapse of
  $B_{\ge \alpha}\varphi \land \neg B_{> \alpha}\varphi$ to $B_{= \alpha}\varphi$
  (`ProbModalFormula.kripkeLogEquiv_probGe_and_not_probGt_probEq`).
- **Four-world worked model (`Example 1`)**: `example1Matrix`, `example1Frame`, and
  `example1Model`, verifying non-symmetry of $\mu$ and $R$, $R(w_1) = \{w_2, w_3\}$,
  $M, w_1 \models_K B_{\ge 0.6} p$, $M, w_1 \models_K B_{= 1} B_{\ge 0.1} p$, and
  $M, w_1 \models_K B_{\ge 0.5} p \land \neg B_{= 0.5} p$.

## Main declarations

- `Papers.arxiv_2404_15461.ProbModalFormula.KripkeEntails`, `ProbModalFormula.KripkeLogEquiv`,
  `ProbModalFormula.KripkeEntails.apply_any_univ`,
  `ProbModalFormula.KripkeLogEquiv.kripkeTruthSet_eq`,
  `ProbModalFormula.KripkeLogEquiv.probGe_iff`,
  `ProbModalFormula.kripkeLogEquiv_probGe_belGe`,
  `ProbModalFormula.kripkeLogEquiv_probGe_and_not_probGt_probEq`: Kripke logical consequence,
  equivalence, event congruence, and operator equivalences.
- `Papers.arxiv_2404_15461.example1Matrix`, `example1Frame`, `example1Model`,
  `example1Frame_mu_not_symm`, `example1Frame_rel_asymm`, `example1Frame_succ_zero`,
  `example1Model_satisfies_probGe_p`, `example1Model_satisfies_probEq_one_probGe_p`,
  `example1Model_satisfies_probGe_one_probGe_p`, `example1Model_satisfies_probGe_half_p`,
  `not_example1Model_satisfies_probEq_half_p`: worked four-state probabilistic Kripke model.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{def:leqKM}`, Remark
  `\label{pr-bel-KM}`, lines 166–177): `ProbModalFormula.KripkeEntails`,
  `ProbModalFormula.KripkeLogEquiv`, `ProbModalFormula.KripkeEntails.apply_any_univ`,
  `ProbModalFormula.KripkeLogEquiv.kripkeTruthSet_eq`,
  `ProbModalFormula.KripkeLogEquiv.probGe_iff`, `ProbModalFormula.kripkeLogEquiv_probGe_belGe`.
- `main.tex`, Sections 4.1–4.2 (`\label{example1}`, lines 180–232,
  and Example 2, lines 239–244): `example1Matrix`, `example1Frame`, `example1Model`,
  `example1Frame_mu_not_symm`, `example1Frame_rel_asymm`, `example1Frame_succ_zero`,
  `example1Model_satisfies_probGe_p`, `example1Model_satisfies_probEq_one_probGe_p`,
  `example1Model_satisfies_probGe_one_probGe_p`, `example1Model_satisfies_probGe_half_p`,
  `not_example1Model_satisfies_probEq_half_p`,
  `ProbModalFormula.kripkeLogEquiv_probGe_and_not_probGt_probEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe u

/-! ### Logical Consequence and Logical Equivalence in Probabilistic Kripke Models -/

namespace ProbModalFormula

section KripkeLogic

/-- Logical consequence $\varphi \models_K \psi$ over all finite nonempty probabilistic Kripke
models in universe `v'`: every pointed finite nonempty probabilistic Kripke model satisfying `φ`
also satisfies `ψ`. -/
def KripkeEntails.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
    φ.KripkeSatisfies M w → ψ.KripkeSatisfies M w

/-- Definitional expansion of `ProbModalFormula.KripkeEntails`. -/
lemma kripkeEntails_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    KripkeEntails.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
        φ.KripkeSatisfies M w → ψ.KripkeSatisfies M w) := rfl

/-- Unfolding characterization of `ProbModalFormula.KripkeEntails`. -/
theorem kripkeEntails_iff.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At} :
    KripkeEntails.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
        φ.KripkeSatisfies M w → ψ.KripkeSatisfies M w := Iff.rfl

/-- Logical equivalence $\varphi \equiv_K \psi$ over all finite nonempty probabilistic Kripke
models in universe `v'`: `φ` and `ψ` have identical satisfaction at every pointed finite nonempty
probabilistic Kripke model. -/
def KripkeLogEquiv.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
    φ.KripkeSatisfies M w ↔ ψ.KripkeSatisfies M w

/-- Definitional expansion of `ProbModalFormula.KripkeLogEquiv`. -/
lemma kripkeLogEquiv_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    KripkeLogEquiv.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
        φ.KripkeSatisfies M w ↔ ψ.KripkeSatisfies M w) := rfl

/-- Unfolding characterization of `ProbModalFormula.KripkeLogEquiv`. -/
theorem kripkeLogEquiv_iff.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At} :
    KripkeLogEquiv.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (M : ProbKripkeModel At W) (w : W),
        φ.KripkeSatisfies M w ↔ ψ.KripkeSatisfies M w := Iff.rfl

/-- Reflexivity of `ProbModalFormula.KripkeEntails`. -/
theorem KripkeEntails.refl.{u', v'} {At : Type u'} (φ : ProbModalFormula At) :
    KripkeEntails.{u', v'} φ φ := by
  rw [kripkeEntails_iff]
  simp

/-- Transitivity of `ProbModalFormula.KripkeEntails`. -/
theorem KripkeEntails.trans.{u', v'} {At : Type u'} {φ ψ χ : ProbModalFormula At}
    (h₁ : KripkeEntails.{u', v'} φ ψ) (h₂ : KripkeEntails.{u', v'} ψ χ) :
    KripkeEntails.{u', v'} φ χ := by
  rw [kripkeEntails_iff]
  intro W hFin hNe M w hφ
  exact h₂ W M w (h₁ W M w hφ)

/-- Reflexivity of `ProbModalFormula.KripkeLogEquiv`. -/
theorem KripkeLogEquiv.refl.{u', v'} {At : Type u'} (φ : ProbModalFormula At) :
    KripkeLogEquiv.{u', v'} φ φ := by
  rw [kripkeLogEquiv_iff]
  simp

/-- Symmetry of `ProbModalFormula.KripkeLogEquiv`. -/
theorem KripkeLogEquiv.symm.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At}
    (h : KripkeLogEquiv.{u', v'} φ ψ) : KripkeLogEquiv.{u', v'} ψ φ := by
  rw [kripkeLogEquiv_iff]
  intro W hFin hNe M w
  exact (h W M w).symm

/-- Transitivity of `ProbModalFormula.KripkeLogEquiv`. -/
theorem KripkeLogEquiv.trans.{u', v'} {At : Type u'} {φ ψ χ : ProbModalFormula At}
    (h₁ : KripkeLogEquiv.{u', v'} φ ψ) (h₂ : KripkeLogEquiv.{u', v'} ψ χ) :
    KripkeLogEquiv.{u', v'} φ χ := by
  rw [kripkeLogEquiv_iff]
  intro W hFin hNe M w
  exact (h₁ W M w).trans (h₂ W M w)

/-- Two formulas are logically equivalent in finite nonempty probabilistic Kripke models if and
only if each logically entails the other. -/
theorem kripkeLogEquiv_iff_kripkeEntails.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At} :
    KripkeLogEquiv.{u', v'} φ ψ ↔
      KripkeEntails.{u', v'} φ ψ ∧ KripkeEntails.{u', v'} ψ φ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [kripkeEntails_iff]
    intro W hFin hNe M w hφ
    exact (h W M w).mp hφ
  · rw [kripkeEntails_iff]
    intro W hFin hNe M w hψ
    exact (h W M w).mpr hψ
  · rw [kripkeLogEquiv_iff]
    intro W hFin hNe M w
    exact ⟨h₁ W M w, h₂ W M w⟩

/-- Transfers `ProbModalFormula.KripkeEntails` from universe `v'` to any finite world carrier
`W : Type w'` in an arbitrary universe `w'`. -/
theorem KripkeEntails.apply_any_univ.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (h : KripkeEntails.{u', v'} φ ψ)
    (M : ProbKripkeModel At W) (w : W) (hφ : φ.KripkeSatisfies M w) :
    ψ.KripkeSatisfies M w := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let e' : W ≃ ULift.{v'} (Fin n) := e.trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{v'} (Fin n)) := ⟨e' w⟩
  have hsat : φ.KripkeSatisfies (M.mapEquiv e') (e' w) := by
    rw [kripkeSatisfies_mapEquiv_iff, e'.symm_apply_apply]
    exact hφ
  have hψ := h (ULift.{v'} (Fin n)) (M.mapEquiv e') (e' w) hsat
  rwa [kripkeSatisfies_mapEquiv_iff, e'.symm_apply_apply] at hψ

/-- Transfers `ProbModalFormula.KripkeLogEquiv` pointwise to any finite world carrier `W : Type w'`
in an arbitrary universe `w'`. -/
theorem KripkeLogEquiv.apply_any_univ.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (h : KripkeLogEquiv.{u', v'} φ ψ)
    (M : ProbKripkeModel At W) (w : W) :
    φ.KripkeSatisfies M w ↔ ψ.KripkeSatisfies M w := by
  obtain ⟨h₁, h₂⟩ := kripkeLogEquiv_iff_kripkeEntails.mp h
  exact ⟨h₁.apply_any_univ M w, h₂.apply_any_univ M w⟩

/-- Logically equivalent formulas have identical truth sets in every probabilistic Kripke model on
any finite world carrier `W : Type w'`. -/
theorem KripkeLogEquiv.kripkeTruthSet_eq.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (h : KripkeLogEquiv.{u', v'} φ ψ)
    (M : ProbKripkeModel At W) :
    φ.kripkeTruthSet M = ψ.kripkeTruthSet M := by
  ext w
  exact h.apply_any_univ M w

/-- Event congruence for $B_{\ge \alpha}$: if `φ` and `ψ` are logically equivalent in probabilistic
Kripke models, then $B_{\ge \alpha} \varphi$ and $B_{\ge \alpha} \psi$ have identical satisfaction
at every world of every finite probabilistic Kripke model. -/
theorem KripkeLogEquiv.probGe_iff.{u', v', w'} {At : Type u'} {W : Type w'} [Finite W]
    {φ ψ : ProbModalFormula At} (heq : KripkeLogEquiv.{u', v'} φ ψ)
    (M : ProbKripkeModel At W) (w : W) (α : UnitRat) :
    (ProbModalFormula.probGe α φ).KripkeSatisfies M w ↔
      (ProbModalFormula.probGe α ψ).KripkeSatisfies M w := by
  simp [heq.kripkeTruthSet_eq M]

/-- Event congruence at the level of `KripkeLogEquiv`: if `φ` and `ψ` are logically equivalent, so
are `probGe α φ` and `probGe α ψ`. -/
theorem KripkeLogEquiv.probGe.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At}
    (heq : KripkeLogEquiv.{u', v'} φ ψ) (α : UnitRat) :
    KripkeLogEquiv.{u', v'} (ProbModalFormula.probGe α φ) (ProbModalFormula.probGe α ψ) := by
  rw [kripkeLogEquiv_iff]
  intro W hFin hNe M w
  exact heq.probGe_iff M w α

/-- In probabilistic Kripke semantics, the probability operator $B_{\ge \alpha} \varphi$ and the
belief operator $\underline{B}_{\ge \alpha} \varphi$ are logically equivalent for every threshold
`α : UnitRat` and formula `φ`. -/
theorem kripkeLogEquiv_probGe_belGe.{u', v'} {At : Type u'} (α : UnitRat)
    (φ : ProbModalFormula At) :
    KripkeLogEquiv.{u', v'} (ProbModalFormula.probGe α φ) (ProbModalFormula.belGe α φ) := by
  rw [kripkeLogEquiv_iff]
  simp

/-- In probabilistic Kripke semantics, $B_{\ge \alpha} \varphi \land \neg B_{> \alpha} \varphi$
is logically equivalent to exact probability $B_{= \alpha} \varphi$. -/
theorem kripkeLogEquiv_probGe_and_not_probGt_probEq.{u', v'} {At : Type u'} (α : UnitRat)
    (φ : ProbModalFormula At) :
    KripkeLogEquiv.{u', v'} ((ProbModalFormula.probGe α φ).and (ProbModalFormula.probGt α φ).neg)
      (ProbModalFormula.probEq α φ) := by
  rw [kripkeLogEquiv_iff]
  intro W _ _ M w
  simp only [kripkeSatisfies_and, kripkeSatisfies_neg, kripkeSatisfies_probGe,
    kripkeSatisfies_probGt, kripkeSatisfies_probEq, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

end KripkeLogic

end ProbModalFormula

/-! ### Worked Four-World Probabilistic Kripke Model -/

/-- Transition probability matrix on `Fin 4` ($0 \mapsto w_1$, $1 \mapsto w_2$, $2 \mapsto w_3$,
$3 \mapsto w_4$) with rows $(0, 2/5, 3/5, 0)$, $(2/5, 0, 3/5, 0)$, $(0, 0, 1/10, 9/10)$, and
$(0, 0, 0, 1)$. -/
noncomputable def example1Matrix (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 1 => 2 / 5
  | 0, 2 => 3 / 5
  | 1, 0 => 2 / 5
  | 1, 2 => 3 / 5
  | 2, 2 => 1 / 10
  | 2, 3 => 9 / 10
  | 3, 3 => 1
  | _, _ => 0

/-- Definitional expansion of `example1Matrix`. -/
lemma example1Matrix_def (i j : Fin 4) :
    example1Matrix i j =
      match i.val, j.val with
      | 0, 1 => 2 / 5
      | 0, 2 => 3 / 5
      | 1, 0 => 2 / 5
      | 1, 2 => 3 / 5
      | 2, 2 => 1 / 10
      | 2, 3 => 9 / 10
      | 3, 3 => 1
      | _, _ => 0 := rfl

private lemma sum_fin_four {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
    all_goals simp
  simp [huniv, add_assoc]

/-- Every entry of `example1Matrix` is nonnegative. -/
theorem example1Matrix_nonneg (i j : Fin 4) : 0 ≤ example1Matrix i j := by
  rcases i with ⟨_ | _ | _ | _ | m, hm⟩ <;> try omega
  all_goals
    rcases j with ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
    all_goals norm_num [example1Matrix]

/-- Every row of `example1Matrix` sums to `1`. -/
theorem sum_example1Matrix_eq_one (i : Fin 4) : ∑ j : Fin 4, example1Matrix i j = 1 := by
  rw [sum_fin_four]
  rcases i with ⟨_ | _ | _ | _ | m, hm⟩ <;> try omega
  all_goals norm_num [example1Matrix]

/-- Four-world probabilistic Kripke frame on `Fin 4` induced by `example1Matrix`. -/
noncomputable def example1Frame : ProbKripkeFrame (Fin 4) :=
  ProbKripkeFrame.ofMatrix example1Matrix example1Matrix_nonneg sum_example1Matrix_eq_one

/-- Definitional expansion of `example1Frame`. -/
lemma example1Frame_def :
    example1Frame =
      ProbKripkeFrame.ofMatrix example1Matrix example1Matrix_nonneg sum_example1Matrix_eq_one :=
  rfl

@[simp, grind =]
theorem example1Frame_μ : example1Frame.μ = example1Matrix := rfl

/-- Four-world probabilistic Kripke model on `Fin 4` with atomic valuation $v(p) = \{w_1, w_3\} =
\{0, 2\}$ and $v(q) = \{w_1, w_2\} = \{0, 1\}$ (for $q \ne p$), mapping all other atoms to
$\emptyset$. -/
noncomputable def example1Model {At : Type u} [DecidableEq At] (p q : At) :
    ProbKripkeModel At (Fin 4) where
  frame := example1Frame
  val k := if k = p then {0, 2} else if k = q then {0, 1} else ∅

/-- Definitional expansion of `example1Model`. -/
lemma example1Model_def {At : Type u} [DecidableEq At] (p q : At) :
    example1Model p q =
      ⟨example1Frame, fun k ↦ if k = p then {0, 2} else if k = q then {0, 1} else ∅⟩ := rfl

@[simp, grind =]
theorem example1Model_frame {At : Type u} [DecidableEq At] (p q : At) :
    (example1Model p q).frame = example1Frame := rfl

@[simp, grind =]
theorem example1Model_val_left {At : Type u} [DecidableEq At] (p q : At) :
    (example1Model p q).val p = {0, 2} := by
  simp [example1Model_def]

/-- When `p ≠ q`, the valuation of atom `q` in `example1Model p q` is `{0, 1}`. -/
theorem example1Model_val_right {At : Type u} [DecidableEq At] {p q : At} (hpq : p ≠ q) :
    (example1Model p q).val q = {0, 1} := by
  simp [example1Model_def, hpq.symm]

/-- Transition weights in `example1Frame` are not symmetric: $\mu(w_1, w_3) = 3/5 \ne 0 =
\mu(w_3, w_1)$. -/
theorem example1Frame_mu_not_symm : example1Frame.μ 0 2 ≠ example1Frame.μ 2 0 := by
  norm_num [example1Matrix]

/-- Accessibility in `example1Frame` is not symmetric: $(w_1, w_3) \in R$ whereas
$(w_3, w_1) \notin R$. -/
theorem example1Frame_rel_asymm :
    (0, 2) ∈ example1Frame.rel ∧ (2, 0) ∉ example1Frame.rel := by
  norm_num [example1Matrix]

/-- The set of accessible successors $R(w_1)$ of world `0` ($w_1$) in `example1Frame` is
`{1, 2}` ($\{w_2, w_3\}$). -/
theorem example1Frame_succ_zero : example1Frame.rel.succ 0 = ({1, 2} : Set (Fin 4)) := by
  ext j
  rcases j with ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals simp [example1Matrix]

/-- At world `0` ($w_1$), `example1Model p q` satisfies $B_{\ge 3/5} p$ ($B_{\ge 0.6} p$). -/
theorem example1Model_satisfies_probGe_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probGe ⟨3 / 5, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (example1Model p q) 0 := by
  rw [ProbModalFormula.kripkeSatisfies_probGe, ProbModalFormula.kripkeTruthSet_atom,
    example1Model_val_left, example1Model_frame, ProbKripkeFrame.prob_eq_sum_indicator,
    sum_fin_four]
  norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, UnitRat.toReal_def, example1Matrix]

/-- At world `0` ($w_1$), `example1Model p q` satisfies $B_{\ge 1/2} p$ ($B_{\ge 0.5} p$). -/
theorem example1Model_satisfies_probGe_half_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probGe ⟨1 / 2, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (example1Model p q) 0 := by
  have h := example1Model_satisfies_probGe_p p q
  rw [ProbModalFormula.kripkeSatisfies_probGe, UnitRat.toReal_def] at h ⊢
  linarith

/-- At world `0` ($w_1$), `example1Model p q` does not satisfy $B_{= 1/2} p$ ($B_{= 0.5} p$). -/
theorem not_example1Model_satisfies_probEq_half_p {At : Type u} [DecidableEq At] (p q : At) :
    ¬ (ProbModalFormula.probEq ⟨1 / 2, by norm_num, by norm_num⟩ (.atom p)).KripkeSatisfies
      (example1Model p q) 0 := by
  rw [ProbModalFormula.kripkeSatisfies_probEq, ProbModalFormula.kripkeTruthSet_atom,
    example1Model_val_left, example1Model_frame, ProbKripkeFrame.prob_eq_sum_indicator,
    sum_fin_four]
  norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, UnitRat.toReal_def, example1Matrix]

/-- For `p ≠ q`, at world `0` ($w_1$), `example1Model p q` satisfies $B_{= 2/5} q$ ($B_{= 0.4} q$).
-/
theorem example1Model_satisfies_probEq_q {At : Type u} [DecidableEq At] {p q : At}
    (hpq : p ≠ q) :
    (ProbModalFormula.probEq ⟨2 / 5, by norm_num, by norm_num⟩ (.atom q)).KripkeSatisfies
      (example1Model p q) 0 := by
  rw [ProbModalFormula.kripkeSatisfies_probEq, ProbModalFormula.kripkeTruthSet_atom,
    example1Model_val_right hpq, example1Model_frame, ProbKripkeFrame.prob_eq_sum_indicator,
    sum_fin_four]
  norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, UnitRat.toReal_def, example1Matrix]

/-- In `example1Model p q`, the truth set of $B_{\ge 1/10} p$ ($B_{\ge 0.1} p$) is `{0, 1, 2}`
($\{w_1, w_2, w_3\}$). -/
theorem example1Model_kripkeTruthSet_probGe_one_tenth_p {At : Type u} [DecidableEq At]
    (p q : At) :
    (ProbModalFormula.probGe ⟨1 / 10, by norm_num, by norm_num⟩ (.atom p)).kripkeTruthSet
      (example1Model p q) = ({0, 1, 2} : Set (Fin 4)) := by
  ext i
  rw [ProbModalFormula.kripkeTruthSet_probGe, ProbModalFormula.kripkeTruthSet_atom,
    example1Model_val_left, example1Model_frame, Set.mem_ofPred_eq,
    ProbKripkeFrame.prob_eq_sum_indicator, sum_fin_four]
  rcases i with ⟨_ | _ | _ | _ | m, hm⟩ <;> try omega
  all_goals
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, UnitRat.toReal_def, example1Matrix]

/-- At world `0` ($w_1$), `example1Model p q` satisfies $B_{= 1} B_{\ge 1/10} p$
($B_1 B_{\ge 0.1} p$). -/
theorem example1Model_satisfies_probEq_one_probGe_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probEq 1
      (.probGe ⟨1 / 10, by norm_num, by norm_num⟩ (.atom p))).KripkeSatisfies
      (example1Model p q) 0 := by
  rw [ProbModalFormula.kripkeSatisfies_probEq, example1Model_kripkeTruthSet_probGe_one_tenth_p,
    example1Model_frame, ProbKripkeFrame.prob_eq_sum_indicator, sum_fin_four]
  norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, example1Matrix]

/-- At world `0` ($w_1$), `example1Model p q` satisfies $B_{\ge 1} B_{\ge 1/10} p$. -/
theorem example1Model_satisfies_probGe_one_probGe_p {At : Type u} [DecidableEq At] (p q : At) :
    (ProbModalFormula.probGe 1
      (.probGe ⟨1 / 10, by norm_num, by norm_num⟩ (.atom p))).KripkeSatisfies
      (example1Model p q) 0 := by
  rw [ProbModalFormula.kripkeSatisfies_probGe, example1Model_kripkeTruthSet_probGe_one_tenth_p,
    example1Model_frame, ProbKripkeFrame.prob_eq_sum_indicator, sum_fin_four]
  norm_num [Set.indicator_of_mem, Set.indicator_of_notMem, example1Matrix]

end Papers.arxiv_2404_15461
