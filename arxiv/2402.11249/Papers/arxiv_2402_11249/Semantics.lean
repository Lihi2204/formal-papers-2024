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

public import Papers.arxiv_2402_11249.Defs

/-!
# Semantics, Belnapian Characterization, Dual Valuations, and Contraposition

Section 2 results for $\mathbf{K}^\blacktriangle_\mathbf{FDE}$ (excluding definitions in
`Papers.«arxiv-2402.11249».Defs`): four-case Belnapian characterization of $\blacktriangle \varphi$,
absence of valid/non-falsifiable formulas via singleton and multi-world glut/gap models, Section 2
benchmark examples, dual valuations and contraposition, and a $(\mathbb{Z}, \le)$ non-vacuity
witness.

## Main declarations

- `ParaconsistentModal.TriFormula.evalBelnap_eq_t_iff`, `evalBelnap_eq_b_iff`,
  `evalBelnap_eq_n_iff`, `evalBelnap_eq_f_iff`, `evalBelnap_eq_iff`,
  `evalBelnap_tri_eq_t_iff`, `evalBelnap_tri_eq_b_iff`, `evalBelnap_tri_eq_n_iff`,
  `evalBelnap_tri_eq_f_iff`: Belnapian characterizations of formulas and $\blacktriangle \varphi$.
- `ParaconsistentModal.TriFormula.sat_and_fals_of_isSerial_univ`,
  `not_sat_and_not_fals_of_isSerial_empty`, `trivModelGlut_sat_fals`,
  `trivModelGap_not_sat_not_fals`, `trivModelGlutMulti_sat_fals`,
  `trivModelGapMulti_not_sat_not_fals`, `not_validFormulaOnFrame_of_isSerial`,
  `not_exists_validFormula`, `not_exists_nonFalsifiableFormula`: no valid or non-falsifiable
  formulas.
- `ParaconsistentModal.TriFormula.trueAndFalse_example`, `suspects_witnesses_example`,
  `belnapNetwork_example`, `bandn_triangle_example`: Section 2 benchmark models.
- `ParaconsistentModal.TriFormula.dualVal_atom_cases`, `sat_dual_iff`, `fals_dual_iff`,
  `dualvaluations_fourCases`, `validSequentOnFrame_iff_nonFals`,
  `validSequentOnFrame_contraposition_iff`, `validSequentOnFrame_contraposition`,
  `validSequent_contraposition_iff`, `validSequent_contraposition`: dual valuations and
  contraposition.
- `ParaconsistentModal.TriFormula.validSequent_tri_neg`, `validSequent_tri_and`,
  `nonvacuity_validSequent_int_le`: valid sequents and $(\mathbb{Z}, \le)$ non-vacuity witness.

## Source correspondence

- `main.tex` (`\label{sec:languageandsemantics}`, L248-253):
  `evalBelnap_tri_eq_t_iff`, `evalBelnap_tri_eq_b_iff`, `evalBelnap_tri_eq_n_iff`,
  `evalBelnap_tri_eq_f_iff`.
- `main.tex` (`\label{rem:notautologies}`,
  `\label{fig:Trivexample}`, L212-243): `trivModelGlut_sat_fals`, `trivModelGap_not_sat_not_fals`,
  `trivModelGlutMulti_sat_fals`, `trivModelGapMulti_not_sat_not_fals`,
  `not_exists_validFormula`, `not_exists_nonFalsifiableFormula`.
- `main.tex` (`\label{fig:trueandfalse}`, `\label{ex:witnesses}`,
  `\label{fig:suspects}`, `\label{ex:Belnapnetwork}`, `\label{fig:pencilsexample}`,
  `\label{fig:BandNfortriangle}`, L261-387): `trueAndFalse_example`,
  `suspects_witnesses_example`, `belnapNetwork_example`, `bandn_triangle_example`.
- `main.tex` (`\label{dualvaluationsdefinition}`,
  `\label{lemma:dualvaluations}`, `\label{theorem:AFDEcontraposition}`, L392-481):
  `dualVal_atom_cases`, `sat_dual_iff`, `fals_dual_iff`, `dualvaluations_fourCases`,
  `validSequentOnFrame_iff_nonFals`, `validSequentOnFrame_contraposition_iff`,
  `validSequentOnFrame_contraposition`, `validSequent_contraposition_iff`,
  `validSequent_contraposition`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

namespace ParaconsistentModal

namespace TriFormula

section BelnapianCharacterization

universe u w
variable {α : Type u} {W : Type w}

private theorem evalBelnap_cases_aux (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) (v : BelnapFour) :
    φ.evalBelnap R vPlus vMinus w = v ↔
      ((φ.Sat R vPlus vMinus w ↔ v.toBoolPair.1 = true) ∧
       (φ.Fals R vPlus vMinus w ↔ v.toBoolPair.2 = true)) := by
  have h1 := toBoolPair_evalBelnap_fst_iff R vPlus vMinus w φ
  have h2 := toBoolPair_evalBelnap_snd_iff R vPlus vMinus w φ
  constructor
  · rintro rfl; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨hs, hf⟩
    apply BelnapFour.equivBoolProd.injective
    ext <;> simp only [BelnapFour.equivBoolProd_apply] <;> rw [Bool.eq_iff_iff]
    exacts [h1.trans hs, h2.trans hf]

/-- `φ.evalBelnap R vPlus vMinus w = .t` iff `φ` is true and not-false at `w`. -/
@[grind =] theorem evalBelnap_eq_t_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) : φ.evalBelnap R vPlus vMinus w = .t ↔
      φ.Sat R vPlus vMinus w ∧ ¬ φ.Fals R vPlus vMinus w := by
  rw [evalBelnap_cases_aux]; simp

/-- `φ.evalBelnap R vPlus vMinus w = .b` iff `φ` is both true and false at `w`. -/
@[grind =] theorem evalBelnap_eq_b_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) : φ.evalBelnap R vPlus vMinus w = .b ↔
      φ.Sat R vPlus vMinus w ∧ φ.Fals R vPlus vMinus w := by
  rw [evalBelnap_cases_aux]; simp

/-- `φ.evalBelnap R vPlus vMinus w = .n` iff `φ` is neither true nor false at `w`. -/
@[grind =] theorem evalBelnap_eq_n_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) : φ.evalBelnap R vPlus vMinus w = .n ↔
      ¬ φ.Sat R vPlus vMinus w ∧ ¬ φ.Fals R vPlus vMinus w := by
  rw [evalBelnap_cases_aux]; simp

/-- `φ.evalBelnap R vPlus vMinus w = .f` iff `φ` is false and not-true at `w`. -/
@[grind =] theorem evalBelnap_eq_f_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) : φ.evalBelnap R vPlus vMinus w = .f ↔
      ¬ φ.Sat R vPlus vMinus w ∧ φ.Fals R vPlus vMinus w := by
  rw [evalBelnap_cases_aux]; simp

/-- Two worlds give `φ` the same Belnap value iff they agree on both truth and falsity support. -/
theorem evalBelnap_eq_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w₁ w₂ : W)
    (φ : TriFormula α) :
    φ.evalBelnap R vPlus vMinus w₁ = φ.evalBelnap R vPlus vMinus w₂ ↔
      (φ.Sat R vPlus vMinus w₁ ↔ φ.Sat R vPlus vMinus w₂) ∧
      (φ.Fals R vPlus vMinus w₁ ↔ φ.Fals R vPlus vMinus w₂) := by
  have h1 := toBoolPair_evalBelnap R vPlus vMinus w₁ φ
  have h2 := toBoolPair_evalBelnap R vPlus vMinus w₂ φ
  rw [← BelnapFour.equivBoolProd.injective.eq_iff, Prod.ext_iff]
  simp only [BelnapFour.equivBoolProd_apply]
  exact and_congr (Bool.eq_iff_iff.trans (iff_congr h1.1 h2.1))
    (Bool.eq_iff_iff.trans (iff_congr h1.2 h2.2))

private lemma exists_gap_of_not_sat_tri {R : SetRel W W} {sat fals : W → Prop} {w : W}
    (ht1 : ∀ ⦃w₁ w₂⦄, (w, w₁) ∈ R → (w, w₂) ∈ R → (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂))
    (hns : ¬ ((∀ ⦃w₁ w₂⦄, (w, w₁) ∈ R → (w, w₂) ∈ R →
        (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂)) ∧
      (∀ ⦃w₁⦄, (w, w₁) ∈ R → sat w₁ ∨ fals w₁))) :
    ∃ u, (w, u) ∈ R ∧ ¬ sat u ∧ ¬ fals u := by
  classical
  by_contra h
  push Not at h
  exact hns ⟨ht1, fun u hu ↦ by have := h u hu; tauto⟩

private lemma exists_diff_of_not_t1 {R : SetRel W W} {sat fals : W → Prop} {w : W}
    (ht1 : ¬ ∀ ⦃w₁ w₂⦄, (w, w₁) ∈ R → (w, w₂) ∈ R → (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂)) :
    ∃ u₁ u₂, (w, u₁) ∈ R ∧ (w, u₂) ∈ R ∧ ((sat u₁ ∧ ¬ sat u₂) ∨ (fals u₁ ∧ ¬ fals u₂)) := by
  classical
  by_contra h
  refine ht1 fun u₁ u₂ hu₁ hu₂ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra h2; exact h ⟨u₁, u₂, hu₁, hu₂, .inl ⟨h1, h2⟩⟩
  · by_contra h2; exact h ⟨u₁, u₂, hu₁, hu₂, .inr ⟨h1, h2⟩⟩

/-- $\blacktriangle \varphi$ is true and not-false at `w` iff $\varphi$ is either true and
not-false in all accessible states or false and not-true in all accessible states. -/
theorem evalBelnap_tri_eq_t_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    φ.tri.evalBelnap R vPlus vMinus w = .t ↔
      (∀ w', (w, w') ∈ R → φ.Sat R vPlus vMinus w' ∧ ¬ φ.Fals R vPlus vMinus w') ∨
      (∀ w', (w, w') ∈ R → ¬ φ.Sat R vPlus vMinus w' ∧ φ.Fals R vPlus vMinus w') := by
  rw [evalBelnap_eq_t_iff, sat_tri, fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  constructor
  · rintro ⟨⟨_, ht2⟩, hnf⟩
    push Not at hnf
    rcases hnf with ⟨hnf1, hnf2, hnf3⟩
    by_cases hsucc : ∃ w₀, (w, w₀) ∈ R
    · obtain ⟨w₀, hw₀⟩ := hsucc
      rcases ht2 hw₀ with hsat₀ | hfals₀
      · left; intro w' hw'; exact ⟨hnf1 w₀ w' hw₀ hw' hsat₀, hnf3 w₀ w' hw₀ hw' hsat₀⟩
      · right; intro w' hw'
        exact ⟨fun hsat' ↦ hnf3 w' w₀ hw' hw₀ hsat' hfals₀, hnf2 w₀ w' hw₀ hw' hfals₀⟩
    · left; intro w' hw'; exact absurd ⟨w', hw'⟩ hsucc
  · rintro (h | h)
    · refine ⟨⟨fun w₁ w₂ hw₁ hw₂ ↦ ⟨fun _ ↦ (h w₂ hw₂).1, fun hf₁ ↦ absurd hf₁ (h w₁ hw₁).2⟩,
        fun w₁ hw₁ ↦ .inl (h w₁ hw₁).1⟩, ?_⟩
      rintro (⟨w₁, w₂, hw₁, hw₂, _, hns⟩ | ⟨w₁, w₂, hw₁, _, hf, _⟩ | ⟨w₁, w₂, hw₁, hw₂, _, hf⟩)
      · exact hns (h w₂ hw₂).1
      · exact (h w₁ hw₁).2 hf
      · exact (h w₂ hw₂).2 hf
    · refine ⟨⟨fun w₁ w₂ hw₁ hw₂ ↦ ⟨fun hs₁ ↦ absurd hs₁ (h w₁ hw₁).1, fun _ ↦ (h w₂ hw₂).2⟩,
        fun w₁ hw₁ ↦ .inr (h w₁ hw₁).2⟩, ?_⟩
      rintro (⟨w₁, w₂, hw₁, _, hs, _⟩ | ⟨w₁, w₂, hw₁, hw₂, _, hnf⟩ | ⟨w₁, w₂, hw₁, _, hs, _⟩)
      · exact (h w₁ hw₁).1 hs
      · exact hnf (h w₂ hw₂).2
      · exact (h w₁ hw₁).1 hs

/-- $\blacktriangle \varphi$ is both true and false at `w` iff `w` has at least one accessible
state and $\varphi$ is both true and false in all accessible states. -/
theorem evalBelnap_tri_eq_b_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    φ.tri.evalBelnap R vPlus vMinus w = .b ↔
      (∃ w', (w, w') ∈ R) ∧
        ∀ w', (w, w') ∈ R → φ.Sat R vPlus vMinus w' ∧ φ.Fals R vPlus vMinus w' := by
  rw [evalBelnap_eq_b_iff, sat_tri, fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  constructor
  · rintro ⟨⟨ht1, _⟩, hf⟩
    rcases hf with ⟨w₁, w₂, hw₁, hw₂, hs₁, hns₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hf₁, hnf₂⟩ |
        ⟨w₁, w₂, hw₁, hw₂, hs₁, hf₂⟩
    · exact absurd ((ht1 hw₁ hw₂).1 hs₁) hns₂
    · exact absurd ((ht1 hw₁ hw₂).2 hf₁) hnf₂
    · refine ⟨⟨w₁, hw₁⟩, fun w' hw' ↦ ⟨(ht1 hw₁ hw').1 hs₁, (ht1 hw₂ hw').2 hf₂⟩⟩
  · rintro ⟨⟨w₀, hw₀⟩, h⟩
    exact ⟨⟨fun w₁ w₂ _ hw₂ ↦ ⟨fun _ ↦ (h w₂ hw₂).1, fun _ ↦ (h w₂ hw₂).2⟩,
      fun w₁ hw₁ ↦ .inl (h w₁ hw₁).1⟩, .inr (.inr ⟨w₀, w₀, hw₀, hw₀, h w₀ hw₀⟩)⟩

/-- $\blacktriangle \varphi$ is neither true nor false at `w` iff `w` has at least one
accessible state and $\varphi$ is neither true nor false in all accessible states. -/
theorem evalBelnap_tri_eq_n_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    φ.tri.evalBelnap R vPlus vMinus w = .n ↔
      (∃ w', (w, w') ∈ R) ∧
        ∀ w', (w, w') ∈ R → ¬ φ.Sat R vPlus vMinus w' ∧ ¬ φ.Fals R vPlus vMinus w' := by
  rw [evalBelnap_eq_n_iff, sat_tri, fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  constructor
  · rintro ⟨hns, hnf⟩
    push Not at hnf
    rcases hnf with ⟨hnf1, hnf2, _⟩
    obtain ⟨w₀, hw₀, hns₀, hnf₀⟩ := exists_gap_of_not_sat_tri
      (fun w₁ w₂ hw₁ hw₂ ↦ ⟨hnf1 w₁ w₂ hw₁ hw₂, hnf2 w₁ w₂ hw₁ hw₂⟩) hns
    refine ⟨⟨w₀, hw₀⟩, fun w' hw' ↦ ⟨fun hs' ↦ hns₀ (hnf1 w' w₀ hw' hw₀ hs'),
      fun hf' ↦ hnf₀ (hnf2 w' w₀ hw' hw₀ hf')⟩⟩
  · rintro ⟨⟨w₀, hw₀⟩, h⟩
    refine ⟨fun ⟨_, ht2⟩ ↦ ?_, ?_⟩
    · rcases ht2 hw₀ with hs | hf
      · exact (h w₀ hw₀).1 hs
      · exact (h w₀ hw₀).2 hf
    · rintro (⟨w₁, _, hw₁, _, hs, _⟩ | ⟨w₁, _, hw₁, _, hf, _⟩ | ⟨w₁, _, hw₁, _, hs, _⟩)
      · exact (h w₁ hw₁).1 hs
      · exact (h w₁ hw₁).2 hf
      · exact (h w₁ hw₁).1 hs

/-- $\blacktriangle \varphi$ is false and not-true at `w` iff `w` has two accessible states at
which $\varphi$ takes distinct Belnap truth values. -/
theorem evalBelnap_tri_eq_f_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W)
    (φ : TriFormula α) :
    φ.tri.evalBelnap R vPlus vMinus w = .f ↔
      ∃ w₁ w₂, (w, w₁) ∈ R ∧ (w, w₂) ∈ R ∧
        φ.evalBelnap R vPlus vMinus w₁ ≠ φ.evalBelnap R vPlus vMinus w₂ := by
  rw [evalBelnap_eq_f_iff, sat_tri, fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  constructor
  · rintro ⟨hns, hf⟩
    rcases hf with ⟨w₁, w₂, hw₁, hw₂, hs₁, hns₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hf₁, hnf₂⟩ |
        ⟨w₁, w₂, hw₁, hw₂, hs₁, hf₂⟩
    · exact ⟨w₁, w₂, hw₁, hw₂, fun heq ↦
        hns₂ (((evalBelnap_eq_iff R vPlus vMinus w₁ w₂ φ).mp heq).1.mp hs₁)⟩
    · exact ⟨w₁, w₂, hw₁, hw₂, fun heq ↦
        hnf₂ (((evalBelnap_eq_iff R vPlus vMinus w₁ w₂ φ).mp heq).2.mp hf₁)⟩
    · by_cases ht1 : ∀ ⦃u₁ u₂⦄, (w, u₁) ∈ R → (w, u₂) ∈ R →
          (φ.Sat R vPlus vMinus u₁ → φ.Sat R vPlus vMinus u₂) ∧
          (φ.Fals R vPlus vMinus u₁ → φ.Fals R vPlus vMinus u₂)
      · obtain ⟨u, hu, hnsu, _⟩ := exists_gap_of_not_sat_tri ht1 hns
        exact ⟨w₁, u, hw₁, hu, fun heq ↦
          hnsu (((evalBelnap_eq_iff R vPlus vMinus w₁ u φ).mp heq).1.mp hs₁)⟩
      · obtain ⟨u₁, u₂, hu₁, hu₂, ⟨hs₁', hns₂'⟩ | ⟨hf₁', hnf₂'⟩⟩ := exists_diff_of_not_t1 ht1
        · exact ⟨u₁, u₂, hu₁, hu₂, fun heq ↦
            hns₂' (((evalBelnap_eq_iff R vPlus vMinus u₁ u₂ φ).mp heq).1.mp hs₁')⟩
        · exact ⟨u₁, u₂, hu₁, hu₂, fun heq ↦
            hnf₂' (((evalBelnap_eq_iff R vPlus vMinus u₁ u₂ φ).mp heq).2.mp hf₁')⟩
  · rintro ⟨w₁, w₂, hw₁, hw₂, hne⟩
    have hnot : ¬ ((φ.Sat R vPlus vMinus w₁ ↔ φ.Sat R vPlus vMinus w₂) ∧
        (φ.Fals R vPlus vMinus w₁ ↔ φ.Fals R vPlus vMinus w₂)) :=
      mt (evalBelnap_eq_iff R vPlus vMinus w₁ w₂ φ).mpr hne
    classical
    have hcases : (φ.Sat R vPlus vMinus w₁ ∧ ¬ φ.Sat R vPlus vMinus w₂) ∨
        (φ.Sat R vPlus vMinus w₂ ∧ ¬ φ.Sat R vPlus vMinus w₁) ∨
        (φ.Fals R vPlus vMinus w₁ ∧ ¬ φ.Fals R vPlus vMinus w₂) ∨
        (φ.Fals R vPlus vMinus w₂ ∧ ¬ φ.Fals R vPlus vMinus w₁) := by tauto
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun ⟨ht1, _⟩ ↦ h2 ((ht1 hw₁ hw₂).1 h1), .inl ⟨w₁, w₂, hw₁, hw₂, h1, h2⟩⟩
    · exact ⟨fun ⟨ht1, _⟩ ↦ h2 ((ht1 hw₂ hw₁).1 h1), .inl ⟨w₂, w₁, hw₂, hw₁, h1, h2⟩⟩
    · exact ⟨fun ⟨ht1, _⟩ ↦ h2 ((ht1 hw₁ hw₂).2 h1), .inr (.inl ⟨w₁, w₂, hw₁, hw₂, h1, h2⟩)⟩
    · exact ⟨fun ⟨ht1, _⟩ ↦ h2 ((ht1 hw₂ hw₁).2 h1), .inr (.inl ⟨w₂, w₁, hw₂, hw₁, h1, h2⟩)⟩

end BelnapianCharacterization

section NoValidFormulas

universe u w
variable {α : Type u}

/-- On any serial frame, making every propositional variable both true and false everywhere makes
every formula $\varphi \in \mathcal{L}_\blacktriangle$ both true and false at every world. -/
theorem sat_and_fals_of_isSerial_univ {W : Type w} {R : SetRel W W} (hR : R.IsSerial)
    (φ : TriFormula α) (w : W) :
    φ.Sat R (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w ∧
      φ.Fals R (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w := by
  induction φ generalizing w with
  | var _ => simp
  | neg _ ih => simpa only [sat_neg, fals_neg] using (ih w).symm
  | and _ _ ih₁ ih₂ => exact ⟨⟨(ih₁ w).1, (ih₂ w).1⟩, .inl (ih₁ w).2⟩
  | or _ _ ih₁ ih₂ => exact ⟨.inl (ih₁ w).1, ⟨(ih₁ w).2, (ih₂ w).2⟩⟩
  | tri _ ih =>
    obtain ⟨w', hw'⟩ := hR w
    simp only [sat_tri, fals_tri, t1_iff, t2_iff, f3_iff]
    exact ⟨⟨fun _ u _ _ ↦ ⟨fun _ ↦ (ih u).1, fun _ ↦ (ih u).2⟩, fun u _ ↦ .inl (ih u).1⟩,
      .inr (.inr ⟨w', w', hw', hw', ih w'⟩)⟩

/-- On any serial frame, making every propositional variable neither true nor false everywhere
makes every formula $\varphi \in \mathcal{L}_\blacktriangle$ neither true nor false at every
world. -/
theorem not_sat_and_not_fals_of_isSerial_empty {W : Type w} {R : SetRel W W} (hR : R.IsSerial)
    (φ : TriFormula α) (w : W) :
    ¬ φ.Sat R (fun _ ↦ ∅) (fun _ ↦ ∅) w ∧
      ¬ φ.Fals R (fun _ ↦ ∅) (fun _ ↦ ∅) w := by
  induction φ generalizing w with
  | var _ => simp
  | neg _ ih => simpa only [sat_neg, fals_neg] using (ih w).symm
  | and _ _ ih₁ ih₂ => exact ⟨fun h ↦ (ih₁ w).1 h.1, fun h ↦ h.elim (ih₁ w).2 (ih₂ w).2⟩
  | or _ _ ih₁ ih₂ => exact ⟨fun h ↦ h.elim (ih₁ w).1 (ih₂ w).1, fun h ↦ (ih₁ w).2 h.1⟩
  | tri _ ih =>
    obtain ⟨w', hw'⟩ := hR w
    simp only [sat_tri, fals_tri, t2_iff, f1_iff, f2_iff, f3_iff]
    refine ⟨fun ⟨_, ht2⟩ ↦ (ht2 hw').elim (ih w').1 (ih w').2, ?_⟩
    rintro (⟨u, _, _, _, hs, _⟩ | ⟨u, _, _, _, hf, _⟩ | ⟨u, _, _, _, hs, _⟩)
    · exact (ih u).1 hs
    · exact (ih u).2 hf
    · exact (ih u).1 hs

/-- Singleton reflexive glut model (`fig:Trivexample`): every formula is both true and false. -/
theorem trivModelGlut_sat_fals (φ : TriFormula α) (w : ULift.{w} Unit) :
    φ.Sat {p | p.1 = p.2} (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w ∧
      φ.Fals {p | p.1 = p.2} (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w :=
  sat_and_fals_of_isSerial_univ (fun u ↦ ⟨u, rfl⟩) φ w

/-- Singleton reflexive gap model (`fig:Trivexample`): every formula is neither true nor false. -/
theorem trivModelGap_not_sat_not_fals (φ : TriFormula α) (w : ULift.{w} Unit) :
    ¬ φ.Sat {p | p.1 = p.2} (fun _ ↦ ∅) (fun _ ↦ ∅) w ∧
      ¬ φ.Fals {p | p.1 = p.2} (fun _ ↦ ∅) (fun _ ↦ ∅) w :=
  not_sat_and_not_fals_of_isSerial_empty (fun u ↦ ⟨u, rfl⟩) φ w

/-- Multi-world total glut model on `ULift Bool`: every formula is both true and false. -/
theorem trivModelGlutMulti_sat_fals (φ : TriFormula α) (w : ULift.{w} Bool) :
    φ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w ∧
      φ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) w :=
  sat_and_fals_of_isSerial_univ (fun u ↦ ⟨u, trivial⟩) φ w

/-- Multi-world total gap model on `ULift Bool`: every formula is neither true nor false. -/
theorem trivModelGapMulti_not_sat_not_fals (φ : TriFormula α) (w : ULift.{w} Bool) :
    ¬ φ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool)) (fun _ ↦ ∅) (fun _ ↦ ∅) w ∧
      ¬ φ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool)) (fun _ ↦ ∅) (fun _ ↦ ∅) w :=
  not_sat_and_not_fals_of_isSerial_empty (fun u ↦ ⟨u, trivial⟩) φ w

/-- No formula of $\mathcal{L}_\blacktriangle$ is valid on any nonempty serial frame. -/
theorem not_validFormulaOnFrame_of_isSerial {W : Type w} [Nonempty W] {R : SetRel W W}
    (hR : R.IsSerial) (φ : TriFormula α) : ¬ ValidFormulaOnFrame R φ := by
  intro h; obtain ⟨w⟩ := ‹Nonempty W›
  exact (not_sat_and_not_fals_of_isSerial_empty hR φ w).1 (h (fun _ ↦ ∅) (fun _ ↦ ∅) w)

/-- There are no valid formulas in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$. -/
theorem not_exists_validFormula (φ : TriFormula α) :
    ¬ ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W),
      φ.Sat R vPlus vMinus w := fun h ↦
  (trivModelGapMulti_not_sat_not_fals.{u, w} φ (ULift.up false)).1
    (h (ULift.{w} Bool) Set.univ (fun _ ↦ ∅) (fun _ ↦ ∅) (ULift.up false))

/-- There are no non-falsifiable formulas in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$. -/
theorem not_exists_nonFalsifiableFormula (φ : TriFormula α) :
    ¬ ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (vPlus vMinus : α → Set W) (w : W),
      ¬ φ.Fals R vPlus vMinus w := fun h ↦
  h (ULift.{w} Bool) Set.univ (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) (ULift.up false)
    (trivModelGlutMulti_sat_fals.{u, w} φ (ULift.up false)).2

end NoValidFormulas

section BenchmarkExamples

/-- Separating example (`fig:trueandfalse`): $p$ is true at every accessible world ($p^+$ at $w_0$,
$p^\pm$ at $w_1$), yet $\blacktriangle p$ evaluates to $\mathbf{f}$ (false and not-true) at
$w_0$. -/
theorem trueAndFalse_example :
    let R : SetRel (Fin 2) (Fin 2) := {q | q.1 = 0}
    let vPlus : Unit → Set (Fin 2) := fun _ ↦ Set.univ
    let vMinus : Unit → Set (Fin 2) := fun _ ↦ {1}
    let p : TriFormula Unit := .var ()
    p.evalBelnap R vPlus vMinus 0 = .t ∧
      p.evalBelnap R vPlus vMinus 1 = .b ∧
      (∀ w', (0, w') ∈ R → p.Sat R vPlus vMinus w') ∧
      p.tri.evalBelnap R vPlus vMinus 0 = .f := by
  intro R vPlus vMinus p
  have h0 : p.evalBelnap R vPlus vMinus 0 = .t :=
    (evalBelnap_eq_t_iff R vPlus vMinus 0 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have h1 : p.evalBelnap R vPlus vMinus 1 = .b :=
    (evalBelnap_eq_b_iff R vPlus vMinus 1 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  refine ⟨h0, h1, fun w' _ ↦ by simp [p, vPlus], ?_⟩
  exact (evalBelnap_tri_eq_f_iff R vPlus vMinus 0 p).mpr
    ⟨0, 1, by simp [R], by simp [R], by rw [h0, h1]; decide⟩

/-- Witness-testimony example (`ex:witnesses`, `fig:suspects`): $s$ is true in all accessible
states and $p$ is not-false in all accessible states, yet both $\blacktriangle p$ and
$\blacktriangle s$ evaluate to $\mathbf{f}$ at $w$. -/
theorem suspects_witnesses_example :
    let R : SetRel (Fin 3) (Fin 3) := {q | q.1 = 0 ∧ q.2 ≠ 0}
    let vPlus : Fin 2 → Set (Fin 3) := fun a ↦ if a = 0 then {1} else {1, 2}
    let vMinus : Fin 2 → Set (Fin 3) := fun a ↦ if a = 0 then ∅ else {2}
    let p : TriFormula (Fin 2) := .var 0
    let s : TriFormula (Fin 2) := .var 1
    p.evalBelnap R vPlus vMinus 0 = .n ∧ s.evalBelnap R vPlus vMinus 0 = .n ∧
      p.evalBelnap R vPlus vMinus 1 = .t ∧ s.evalBelnap R vPlus vMinus 1 = .t ∧
      p.evalBelnap R vPlus vMinus 2 = .n ∧ s.evalBelnap R vPlus vMinus 2 = .b ∧
      (∀ w', (0, w') ∈ R → s.Sat R vPlus vMinus w') ∧
      (∀ w', (0, w') ∈ R → ¬ p.Fals R vPlus vMinus w') ∧
      p.tri.evalBelnap R vPlus vMinus 0 = .f ∧ s.tri.evalBelnap R vPlus vMinus 0 = .f := by
  intro R vPlus vMinus p s
  have hp0 := (evalBelnap_eq_n_iff R vPlus vMinus 0 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hs0 := (evalBelnap_eq_n_iff R vPlus vMinus 0 s).mpr ⟨by simp [s, vPlus], by simp [s, vMinus]⟩
  have hp1 := (evalBelnap_eq_t_iff R vPlus vMinus 1 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hs1 := (evalBelnap_eq_t_iff R vPlus vMinus 1 s).mpr ⟨by simp [s, vPlus], by simp [s, vMinus]⟩
  have hp2 := (evalBelnap_eq_n_iff R vPlus vMinus 2 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hs2 := (evalBelnap_eq_b_iff R vPlus vMinus 2 s).mpr ⟨by simp [s, vPlus], by simp [s, vMinus]⟩
  refine ⟨hp0, hs0, hp1, hs1, hp2, hs2, fun w' hw' ↦ ?_, fun w' _ ↦ by simp [p, vMinus], ?_, ?_⟩
  · match w' with
    | ⟨0, _⟩ => exact absurd rfl hw'.2
    | ⟨1, _⟩ => simp [s, vPlus]
    | ⟨2, _⟩ => simp [s, vPlus]
    | ⟨_ + 3, h⟩ => omega
  · exact (evalBelnap_tri_eq_f_iff R vPlus vMinus 0 p).mpr
      ⟨1, 2, by simp [R], by simp [R], by rw [hp1, hp2]; decide⟩
  · exact (evalBelnap_tri_eq_f_iff R vPlus vMinus 0 s).mpr
      ⟨1, 2, by simp [R], by simp [R], by rw [hs1, hs2]; decide⟩

/-- Belnapian computer network example (`ex:Belnapnetwork`, `fig:pencilsexample`):
$\blacktriangle p$ and $\blacktriangle r$ are $\mathbf{f}$ at the central office $w_c$ when store
$w_s$ is accessible, and become $\mathbf{t}$ when $w_c$ cannot access $w_s$. -/
theorem belnapNetwork_example :
    let R : SetRel (Fin 3) (Fin 3) := {q | q.1 ≤ q.2}
    let R' : SetRel (Fin 3) (Fin 3) := {q | q.1 ≤ q.2 ∧ ¬ (q.1 = 0 ∧ q.2 = 2)}
    let vPlus : Fin 2 → Set (Fin 3) := fun _ ↦ {0, 1}
    let vMinus : Fin 2 → Set (Fin 3) := fun a ↦ if a = 0 then {2} else ∅
    let p : TriFormula (Fin 2) := .var 0
    let r : TriFormula (Fin 2) := .var 1
    p.evalBelnap R vPlus vMinus 0 = .t ∧ r.evalBelnap R vPlus vMinus 0 = .t ∧
      p.evalBelnap R vPlus vMinus 1 = .t ∧ r.evalBelnap R vPlus vMinus 1 = .t ∧
      p.evalBelnap R vPlus vMinus 2 = .f ∧ r.evalBelnap R vPlus vMinus 2 = .n ∧
      p.tri.evalBelnap R vPlus vMinus 0 = .f ∧ r.tri.evalBelnap R vPlus vMinus 0 = .f ∧
      p.tri.evalBelnap R' vPlus vMinus 0 = .t ∧ r.tri.evalBelnap R' vPlus vMinus 0 = .t := by
  intro R R' vPlus vMinus p r
  have hp0 := (evalBelnap_eq_t_iff R vPlus vMinus 0 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hr0 := (evalBelnap_eq_t_iff R vPlus vMinus 0 r).mpr ⟨by simp [r, vPlus], by simp [r, vMinus]⟩
  have hp1 := (evalBelnap_eq_t_iff R vPlus vMinus 1 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hr1 := (evalBelnap_eq_t_iff R vPlus vMinus 1 r).mpr ⟨by simp [r, vPlus], by simp [r, vMinus]⟩
  have hp2 := (evalBelnap_eq_f_iff R vPlus vMinus 2 p).mpr ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
  have hr2 := (evalBelnap_eq_n_iff R vPlus vMinus 2 r).mpr ⟨by simp [r, vPlus], by simp [r, vMinus]⟩
  refine ⟨hp0, hr0, hp1, hr1, hp2, hr2, ?_, ?_, ?_, ?_⟩
  · exact (evalBelnap_tri_eq_f_iff R vPlus vMinus 0 p).mpr
      ⟨0, 2, by simp [R], by simp [R], by rw [hp0, hp2]; decide⟩
  · exact (evalBelnap_tri_eq_f_iff R vPlus vMinus 0 r).mpr
      ⟨0, 2, by simp [R], by simp [R], by rw [hr0, hr2]; decide⟩
  · refine (evalBelnap_tri_eq_t_iff R' vPlus vMinus 0 p).mpr (.inl fun w' hw' ↦ ?_)
    match w' with
    | ⟨0, _⟩ => exact ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
    | ⟨1, _⟩ => exact ⟨by simp [p, vPlus], by simp [p, vMinus]⟩
    | ⟨2, _⟩ => simp [R'] at hw'
    | ⟨_ + 3, h⟩ => omega
  · refine (evalBelnap_tri_eq_t_iff R' vPlus vMinus 0 r).mpr (.inl fun w' hw' ↦ ?_)
    match w' with
    | ⟨0, _⟩ => exact ⟨by simp [r, vPlus], by simp [r, vMinus]⟩
    | ⟨1, _⟩ => exact ⟨by simp [r, vPlus], by simp [r, vMinus]⟩
    | ⟨2, _⟩ => simp [R'] at hw'
    | ⟨_ + 3, h⟩ => omega

/-- Glut and gap non-contingency example (`fig:BandNfortriangle`): when $p$ is $\mathbf{b}$
(respectively $\mathbf{n}$) in all accessible states of a nonempty neighborhood, $\blacktriangle p$
evaluates to $\mathbf{b}$ (respectively $\mathbf{n}$). -/
theorem bandn_triangle_example :
    let R : SetRel (Fin 2) (Fin 2) := {q | q.1 = 0}
    let p : TriFormula Unit := .var ()
    let vPlusB : Unit → Set (Fin 2) := fun _ ↦ Set.univ
    let vMinusB : Unit → Set (Fin 2) := fun _ ↦ Set.univ
    let vPlusN : Unit → Set (Fin 2) := fun _ ↦ ∅
    let vMinusN : Unit → Set (Fin 2) := fun _ ↦ ∅
    p.evalBelnap R vPlusB vMinusB 0 = .b ∧ p.evalBelnap R vPlusB vMinusB 1 = .b ∧
      p.tri.evalBelnap R vPlusB vMinusB 0 = .b ∧
      p.evalBelnap R vPlusN vMinusN 0 = .n ∧ p.evalBelnap R vPlusN vMinusN 1 = .n ∧
      p.tri.evalBelnap R vPlusN vMinusN 0 = .n := by
  intro R p vPlusB vMinusB vPlusN vMinusN
  refine ⟨
    (evalBelnap_eq_b_iff R vPlusB vMinusB 0 p).mpr ⟨by simp [p, vPlusB], by simp [p, vMinusB]⟩,
    (evalBelnap_eq_b_iff R vPlusB vMinusB 1 p).mpr ⟨by simp [p, vPlusB], by simp [p, vMinusB]⟩,
    (evalBelnap_tri_eq_b_iff R vPlusB vMinusB 0 p).mpr
      ⟨⟨0, by simp [R]⟩, fun _ _ ↦ ⟨by simp [p, vPlusB], by simp [p, vMinusB]⟩⟩,
    (evalBelnap_eq_n_iff R vPlusN vMinusN 0 p).mpr ⟨by simp [p, vPlusN], by simp [p, vMinusN]⟩,
    (evalBelnap_eq_n_iff R vPlusN vMinusN 1 p).mpr ⟨by simp [p, vPlusN], by simp [p, vMinusN]⟩,
    (evalBelnap_tri_eq_n_iff R vPlusN vMinusN 0 p).mpr
      ⟨⟨0, by simp [R]⟩, fun _ _ ↦ ⟨by simp [p, vPlusN], by simp [p, vMinusN]⟩⟩⟩

end BenchmarkExamples

section DualValuationsAndContraposition

universe u w
variable {α : Type u} {W : Type w}

/-- Four-case atomic membership characterizations of the dual valuations `dualPlus` and
`dualMinus`. -/
theorem dualVal_atom_cases (vPlus vMinus : α → Set W) (p : α) (w : W) :
    ((w ∈ vPlus p ∧ w ∉ vMinus p) ↔ (w ∈ dualPlus vMinus p ∧ w ∉ dualMinus vPlus p)) ∧
    ((w ∈ vPlus p ∧ w ∈ vMinus p) ↔ (w ∉ dualPlus vMinus p ∧ w ∉ dualMinus vPlus p)) ∧
    ((w ∉ vPlus p ∧ w ∉ vMinus p) ↔ (w ∈ dualPlus vMinus p ∧ w ∈ dualMinus vPlus p)) ∧
    ((w ∉ vPlus p ∧ w ∈ vMinus p) ↔ (w ∉ dualPlus vMinus p ∧ w ∈ dualMinus vPlus p)) := by
  simp only [mem_dualPlus_iff, mem_dualMinus_iff, not_not, and_comm, iff_self, and_self]

private theorem tri_dual_congr {R : SetRel W W} {sat fals : W → Prop} {w : W} :
    ((t1 R (fun x ↦ ¬ fals x) (fun x ↦ ¬ sat x) w ∧
        t2 R (fun x ↦ ¬ fals x) (fun x ↦ ¬ sat x) w) ↔
      ¬ (f1 R sat w ∨ f2 R fals w ∨ f3 R sat fals w)) ∧
    ((f1 R (fun x ↦ ¬ fals x) w ∨ f2 R (fun x ↦ ¬ sat x) w ∨
        f3 R (fun x ↦ ¬ fals x) (fun x ↦ ¬ sat x) w) ↔
      ¬ (t1 R sat fals w ∧ t2 R sat fals w)) := by
  simp only [t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
  classical
  constructor
  · constructor
    · rintro ⟨ht1, ht2⟩ (⟨w₁, w₂, hw₁, hw₂, hs₁, hns₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hf₁, hnf₂⟩ |
          ⟨w₁, w₂, hw₁, hw₂, hs₁, hf₂⟩)
      · exact hns₂ (not_imp_not.mp (ht1 hw₂ hw₁).2 hs₁)
      · exact hnf₂ (not_imp_not.mp (ht1 hw₂ hw₁).1 hf₁)
      · have hns₂ : ¬ sat w₂ := fun hs₂ ↦ (ht2 hw₂).elim (fun hnf₂ ↦ hnf₂ hf₂) (fun hns₂ ↦ hns₂ hs₂)
        exact hns₂ (not_imp_not.mp (ht1 hw₂ hw₁).2 hs₁)
    · intro hnf
      push Not at hnf
      rcases hnf with ⟨hnf1, hnf2, hnf3⟩
      refine ⟨fun w₁ w₂ hw₁ hw₂ ↦ ⟨mt (hnf2 w₂ w₁ hw₂ hw₁), mt (hnf1 w₂ w₁ hw₂ hw₁)⟩,
        fun w₁ hw₁ ↦ ?_⟩
      by_cases hf : fals w₁
      · exact .inr (fun hs ↦ hnf3 w₁ w₁ hw₁ hw₁ hs hf)
      · exact .inl hf
  · constructor
    · rintro (⟨w₁, w₂, hw₁, hw₂, hnf₁, hnnf₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hns₁, hnns₂⟩ |
          ⟨w₁, w₂, hw₁, hw₂, hnf₁, hns₂⟩) ⟨ht1, ht2⟩
      · exact hnf₁ ((ht1 hw₂ hw₁).2 (not_not.mp hnnf₂))
      · exact hns₁ ((ht1 hw₂ hw₁).1 (not_not.mp hnns₂))
      · rcases ht2 hw₁ with hs₁ | hf₁
        · exact hns₂ ((ht1 hw₁ hw₂).1 hs₁)
        · exact hnf₁ hf₁
    · intro hnt
      by_cases ht1 : ∀ ⦃w₁ w₂⦄, (w, w₁) ∈ R → (w, w₂) ∈ R →
          (sat w₁ → sat w₂) ∧ (fals w₁ → fals w₂)
      · obtain ⟨w₁, hw₁, hns₁, hnf₁⟩ := exists_gap_of_not_sat_tri ht1 hnt
        exact .inr (.inr ⟨w₁, w₁, hw₁, hw₁, hnf₁, hns₁⟩)
      · obtain ⟨w₁, w₂, hw₁, hw₂, ⟨hs₁, hns₂⟩ | ⟨hf₁, hnf₂⟩⟩ := exists_diff_of_not_t1 ht1
        · exact .inr (.inl ⟨w₂, w₁, hw₂, hw₁, hns₂, not_not.mpr hs₁⟩)
        · exact .inl ⟨w₂, w₁, hw₂, hw₁, hnf₂, not_not.mpr hf₁⟩

private theorem sat_fals_dual_iff (R : SetRel W W) (vPlus vMinus : α → Set W)
    (φ : TriFormula α) (w : W) :
    (φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ↔ ¬ φ.Fals R vPlus vMinus w) ∧
    (φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w ↔ ¬ φ.Sat R vPlus vMinus w) := by
  induction φ generalizing w with
  | var a => simp
  | neg _ ih => simp only [sat_neg, fals_neg]; exact ⟨(ih w).2, (ih w).1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [sat_and, fals_and]
    classical
    exact ⟨(and_congr (ih₁ w).1 (ih₂ w).1).trans not_or.symm,
      (or_congr (ih₁ w).2 (ih₂ w).2).trans not_and_or.symm⟩
  | or _ _ ih₁ ih₂ =>
    simp only [sat_or, fals_or]
    classical
    exact ⟨(or_congr (ih₁ w).1 (ih₂ w).1).trans not_and_or.symm,
      (and_congr (ih₁ w).2 (ih₂ w).2).trans not_or.symm⟩
  | tri ψ ih =>
    simp only [sat_tri, fals_tri]
    have ih1 : ∀ x, ψ.Sat R (dualPlus vMinus) (dualMinus vPlus) x ↔ ¬ ψ.Fals R vPlus vMinus x :=
      fun x ↦ (ih x).1
    have ih2 : ∀ x, ψ.Fals R (dualPlus vMinus) (dualMinus vPlus) x ↔ ¬ ψ.Sat R vPlus vMinus x :=
      fun x ↦ (ih x).2
    constructor
    · refine Iff.trans ?_ tri_dual_congr.1
      simp only [t1_iff, t2_iff, ih1, ih2]
    · refine Iff.trans ?_ tri_dual_congr.2
      simp only [f1_iff, f2_iff, f3_iff, ih1, ih2]

/-- Truth support of `φ` in the dual model equals non-falsity in the original model. -/
theorem sat_dual_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (φ : TriFormula α) (w : W) :
    φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ↔ ¬ φ.Fals R vPlus vMinus w :=
  (sat_fals_dual_iff R vPlus vMinus φ w).1

/-- Falsity support of `φ` in the dual model equals non-truth in the original model. -/
theorem fals_dual_iff (R : SetRel W W) (vPlus vMinus : α → Set W) (φ : TriFormula α) (w : W) :
    φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w ↔ ¬ φ.Sat R vPlus vMinus w :=
  (sat_fals_dual_iff R vPlus vMinus φ w).2

/-- Four-case dual-model transformation lemma (`lemma:dualvaluations`): dual valuations preserve
$\mathbf{t}$ and $\mathbf{f}$ while swapping $\mathbf{b}$ and $\mathbf{n}$ for every
$\varphi \in \mathcal{L}_\blacktriangle$. -/
theorem dualvaluations_fourCases (R : SetRel W W) (vPlus vMinus : α → Set W)
    (φ : TriFormula α) (w : W) :
    ((φ.Sat R vPlus vMinus w ∧ ¬ φ.Fals R vPlus vMinus w) →
      (φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ∧
        ¬ φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w)) ∧
    ((φ.Sat R vPlus vMinus w ∧ φ.Fals R vPlus vMinus w) →
      (¬ φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ∧
        ¬ φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w)) ∧
    ((¬ φ.Sat R vPlus vMinus w ∧ ¬ φ.Fals R vPlus vMinus w) →
      (φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ∧
        φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w)) ∧
    ((¬ φ.Sat R vPlus vMinus w ∧ φ.Fals R vPlus vMinus w) →
      (¬ φ.Sat R (dualPlus vMinus) (dualMinus vPlus) w ∧
        φ.Fals R (dualPlus vMinus) (dualMinus vPlus) w)) := by
  simp only [sat_dual_iff, fals_dual_iff, not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- Frame validity via truth preservation is equivalent to frame validity via non-falsity
preservation. -/
theorem validSequentOnFrame_iff_nonFals {R : SetRel W W} {φ χ : TriFormula α} :
    ValidSequentOnFrame R φ χ ↔
      ∀ (vPlus vMinus : α → Set W) (w : W),
        ¬ φ.Fals R vPlus vMinus w → ¬ χ.Fals R vPlus vMinus w := by
  rw [validSequentOnFrame_iff]
  constructor
  · intro h vPlus vMinus w hφ
    exact (sat_dual_iff R vPlus vMinus χ w).mp
      (h (dualPlus vMinus) (dualMinus vPlus) w ((sat_dual_iff R vPlus vMinus φ w).mpr hφ))
  · intro h vPlus vMinus w hφ
    classical
    have hnd := h (dualPlus vMinus) (dualMinus vPlus) w
      ((fals_dual_iff R vPlus vMinus φ w).not.mpr (not_not.mpr hφ))
    exact not_not.mp ((fals_dual_iff R vPlus vMinus χ w).not.mp hnd)

/-- Contraposition equivalence on a fixed frame: $\varphi \vdash \chi$ is valid on `R` iff
$\neg \chi \vdash \neg \varphi$ is valid on `R`. -/
theorem validSequentOnFrame_contraposition_iff {R : SetRel W W} {φ χ : TriFormula α} :
    ValidSequentOnFrame R φ χ ↔ ValidSequentOnFrame R χ.neg φ.neg := by
  rw [validSequentOnFrame_iff_nonFals, validSequentOnFrame_iff]
  simp only [sat_neg]
  exact forall₃_congr fun _ _ _ ↦ not_imp_not

/-- Contraposition rule on a fixed frame: if $\varphi \vdash \chi$ is valid on `R`, then
$\neg \chi \vdash \neg \varphi$ is valid on `R`. -/
theorem validSequentOnFrame_contraposition {R : SetRel W W} {φ χ : TriFormula α}
    (h : ValidSequentOnFrame R φ χ) : ValidSequentOnFrame R χ.neg φ.neg :=
  validSequentOnFrame_contraposition_iff.mp h

/-- General contraposition equivalence in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$:
$\varphi \vdash \chi$ is valid iff $\neg \chi \vdash \neg \varphi$ is valid. -/
theorem validSequent_contraposition_iff {φ χ : TriFormula α} :
    ValidSequent.{u, w} φ χ ↔ ValidSequent.{u, w} χ.neg φ.neg := by
  rw [validSequent_iff, validSequent_iff]
  exact forall₃_congr fun _ _ _ ↦ validSequentOnFrame_contraposition_iff

/-- General contraposition rule in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$: if
$\varphi \vdash \chi$ is valid, then $\neg \chi \vdash \neg \varphi$ is valid. -/
theorem validSequent_contraposition {φ χ : TriFormula α} (h : ValidSequent.{u, w} φ χ) :
    ValidSequent.{u, w} χ.neg φ.neg :=
  validSequent_contraposition_iff.mp h

end DualValuationsAndContraposition

section NonVacuityAndValidSequents

universe u w
variable {α : Type u}

/-- The sequent $\blacktriangle \varphi \vdash \blacktriangle \neg \varphi$ is valid in
$\mathbf{K}^\blacktriangle_\mathbf{FDE}$. -/
theorem validSequent_tri_neg (φ : TriFormula α) : ValidSequent.{u, w} φ.tri φ.neg.tri := by
  intro W _ R vPlus vMinus w h
  simp only [sat_tri, t1_iff, t2_iff, sat_neg, fals_neg] at h ⊢
  exact ⟨fun w₁ w₂ hw₁ hw₂ ↦ ⟨(h.1 hw₁ hw₂).2, (h.1 hw₁ hw₂).1⟩, fun _ hw₁ ↦ (h.2 hw₁).symm⟩

/-- Conjunction preserves non-contingency: $\blacktriangle \varphi \wedge \blacktriangle \psi \vdash
\blacktriangle (\varphi \wedge \psi)$ is valid in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$. -/
theorem validSequent_tri_and (φ ψ : TriFormula α) :
    ValidSequent.{u, w} (φ.tri.and ψ.tri) (φ.and ψ).tri := by
  intro W _ R vPlus vMinus w h
  simp only [sat_and, sat_tri, t1_iff, t2_iff, fals_and] at h ⊢
  refine ⟨fun w₁ w₂ hw₁ hw₂ ↦ ⟨fun ⟨hφ, hψ⟩ ↦ ⟨(h.1.1 hw₁ hw₂).1 hφ, (h.2.1 hw₁ hw₂).1 hψ⟩,
      fun hf ↦ hf.elim (fun hfφ ↦ .inl ((h.1.1 hw₁ hw₂).2 hfφ))
        (fun hfψ ↦ .inr ((h.2.1 hw₁ hw₂).2 hfψ))⟩,
    fun w₁ hw₁ ↦ ?_⟩
  rcases h.1.2 hw₁ with hsφ | hfφ
  · rcases h.2.2 hw₁ with hsψ | hfψ
    · exact .inl ⟨hsφ, hsψ⟩
    · exact .inr (.inr hfψ)
  · exact .inr (.inl hfφ)

/-- Intended-domain non-vacuity witness on the infinite non-partial-functional frame
$(\mathbb{Z}, \le)$: `ValidSequent`, non-falsity preservation, and contraposition hold jointly on
the concrete sequents $\blacktriangle p \vdash \blacktriangle \neg p$ and
$\blacktriangle p \wedge \blacktriangle q \vdash \blacktriangle (p \wedge q)$, with both
satisfiable and falsifiable antecedents and consequents, while invalid sequents such as
$\blacktriangle p \vdash p$ fail on the same frame. -/
theorem nonvacuity_validSequent_int_le :
    let R : SetRel ℤ ℤ := {q | q.1 ≤ q.2}
    let p : TriFormula ℕ := .var 0
    let q : TriFormula ℕ := .var 1
    let vPlusT : ℕ → Set ℤ := fun _ ↦ Set.univ
    let vMinusT : ℕ → Set ℤ := fun _ ↦ ∅
    let vPlusF : ℕ → Set ℤ := fun _ ↦ {z | z ≤ 0}
    let vMinusF : ℕ → Set ℤ := fun _ ↦ {z | 0 < z}
    let vPlusN : ℕ → Set ℤ := fun _ ↦ ∅
    let vMinusN : ℕ → Set ℤ := fun _ ↦ ∅
    Infinite ℤ ∧
      ¬ IsPartialFunctional R ∧
      ValidSequent.{0, 0} p.tri p.neg.tri ∧
      ValidSequent.{0, 0} p.neg.tri.neg p.tri.neg ∧
      ValidSequentOnFrame R p.tri p.neg.tri ∧
      (∀ (vPlus vMinus : ℕ → Set ℤ) (w : ℤ),
        ¬ p.tri.Fals R vPlus vMinus w → ¬ p.neg.tri.Fals R vPlus vMinus w) ∧
      ValidSequent.{0, 0} (p.tri.and q.tri) (p.and q).tri ∧
      ValidSequent.{0, 0} (p.and q).tri.neg (p.tri.and q.tri).neg ∧
      (p.tri.Sat R vPlusT vMinusT 0 ∧ p.neg.tri.Sat R vPlusT vMinusT 0) ∧
      (p.neg.tri.neg.Sat R vPlusF vMinusF 0 ∧ p.tri.neg.Sat R vPlusF vMinusF 0) ∧
      (¬ p.tri.Sat R vPlusF vMinusF 0 ∧ ¬ p.neg.tri.neg.Sat R vPlusN vMinusN 0) ∧
      ¬ ValidSequentOnFrame R p.tri p := by
  intro R p q vPlusT vMinusT vPlusF vMinusF vPlusN vMinusN
  have hv1 : ValidSequent.{0, 0} p.tri p.neg.tri := validSequent_tri_neg p
  have hv2 : ValidSequent.{0, 0} (p.tri.and q.tri) (p.and q).tri := validSequent_tri_and p q
  have hf1 : ValidSequentOnFrame R p.tri p.neg.tri := hv1 ℤ R
  have hsatT : p.tri.Sat R vPlusT vMinusT 0 := by
    simp only [sat_tri, t1_iff, t2_iff, p, sat_var, fals_var, vPlusT, vMinusT]
    exact ⟨fun _ _ _ _ ↦ ⟨fun _ ↦ trivial, False.elim⟩, fun _ _ ↦ .inl trivial⟩
  refine ⟨inferInstance, fun hpf ↦ ?_, hv1, validSequent_contraposition hv1, hf1,
    validSequentOnFrame_iff_nonFals.mp hf1, hv2, validSequent_contraposition hv2,
    ⟨hsatT, hf1 vPlusT vMinusT 0 hsatT⟩, ?_, ?_, ?_⟩
  · have h01 : (0 : ℤ) = 1 := hpf (show ((0 : ℤ), (0 : ℤ)) ∈ R by simp [R])
      (show ((0 : ℤ), (1 : ℤ)) ∈ R by simp [R])
    omega
  · have hf_neg : p.neg.tri.Fals R vPlusF vMinusF 0 := by
      simp only [fals_tri, f3_iff, p, sat_neg, fals_neg, fals_var, sat_var]
      exact .inr (.inr ⟨1, 0, by simp [R], by simp [R], by simp [vMinusF], by simp [vPlusF]⟩)
    have hf_orig : p.tri.Fals R vPlusF vMinusF 0 := by
      simp only [fals_tri, f3_iff, p, sat_var, fals_var]
      exact .inr (.inr ⟨0, 1, by simp [R], by simp [R], by simp [vPlusF], by simp [vMinusF]⟩)
    exact ⟨sat_neg.mpr hf_neg, sat_neg.mpr hf_orig⟩
  · constructor
    · intro hsat
      simp only [sat_tri, t1_iff, p, sat_var] at hsat
      have h01 := (hsat.1 (show ((0 : ℤ), (0 : ℤ)) ∈ R by simp [R])
        (show ((0 : ℤ), (1 : ℤ)) ∈ R by simp [R])).1 (by simp [vPlusF])
      simp [vPlusF] at h01
    · simp only [sat_neg, fals_tri, f1_iff, f2_iff, f3_iff, p, sat_neg, fals_neg, sat_var,
        fals_var, vPlusN, vMinusN]
      rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> exact h
  · intro h
    have h0 := h (fun _ ↦ ∅) (fun _ ↦ Set.univ) 0 (by
      simp only [sat_tri, t1_iff, t2_iff, p, sat_var, fals_var]
      exact ⟨fun _ _ _ _ ↦ ⟨False.elim, fun _ ↦ trivial⟩, fun _ _ ↦ .inr trivial⟩)
    simp [p] at h0

end NonVacuityAndValidSequents

end TriFormula

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
