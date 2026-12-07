module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Konstantinos
   Papafilippou, "Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic
   Logic", arXiv:2403.19525, https://arxiv.org/abs/2403.19525. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_19525.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Dedup

/-!
# Parametric Admissibility Relative to a Formula Set `Γ`

Formalization of parametric admissibility and preservativity relative to a set of formulas `Γ`
in intuitionistic propositional logic over a disjoint sum `Var ⊕ Par` of variables and parameters:

- Multi-conclusion and single-conclusion admissibility (`AdmissibleSet`, `Admissible`) for an
  arbitrary background theory `T`, specialized to intuitionistic `par`-extensions (`AdmissibleSetE`,
  `AdmissibleE`), together with the reduction of `E`-admissibility to pure intuitionistic
  admissibility on implications (`admissibleE_iff_admissible_imp` and its multi-conclusion version)
  for `E ∈ ℒ(par)`.
- `Γ`-admissibility (`GammaAdmissible`, `GammaAdmissibleSet`) as the intersection of
  `E`-admissibility over `E ∈ Γ^par`, preservativity (`Preserves`), the set of `Γ`-projective
  formulas (`projSet`), and antitonicity of both relations in `Γ`.
- The inclusion of `Γ`-admissibility into `projSet ∅ Γ`-preservativity
  (`preserves_projSet_of_gammaAdmissible`).
- Parameter substitutions (`IsParSubst`) and sets closed under `par`-substitutions
  (`IsClosedUnderParSubst`), including closure of the full language `Set.univ`.
- Characterization of `Γ`-admissibility and `projSet ∅ Γ`-preservativity for any formula `A ∈ Γ`
  when `Γ` is closed under `par`-substitutions and `Par` is infinite
  (`tfae_gammaAdmissible_of_isClosedUnderParSubst`), specializing to the full-language
  characterization (`tfae_univAdmissible`).

## Main declarations

- `AdmissibleSet`, `admissibleSet_def`, `admissibleSet_iff`,
  `admissibleSet_iff_isUnifier`, `AdmissibleSet.mono_right`,
  `Admissible`, `admissible_def`, `admissible_iff`, `admissible_iff_intProvable`,
  `Admissible.refl`, `Admissible.trans`, `admissibleSet_of_mem_of_admissible`,
  `admissible_of_intProvable_imp`: multi- and single-conclusion admissibility over a theory `T`.
- `AdmissibleSetE`, `admissibleSetE_def`, `admissibleSetE_iff`, `AdmissibleSetE.mono_right`,
  `admissibleSetE_iff_admissibleSet_imp`, `AdmissibleE`, `admissibleE_def`,
  `admissibleE_iff_admissibleSetE_singleton`, `admissibleE_iff`, `AdmissibleE.refl`,
  `AdmissibleE.trans`, `admissibleE_top_iff`, `admissibleE_iff_admissible_imp`,
  `admissibleE_of_intProvable_imp`: `E`-admissibility and reduction to implication admissibility.
- `GammaAdmissibleSet`, `gammaAdmissibleSet_def`, `gammaAdmissibleSet_iff`,
  `GammaAdmissibleSet.mono_right`, `GammaAdmissibleSet.anti`,
  `GammaAdmissible`, `gammaAdmissible_def`, `gammaAdmissible_iff_gammaAdmissibleSet_singleton`,
  `gammaAdmissible_iff`, `GammaAdmissible.refl`, `GammaAdmissible.trans`,
  `GammaAdmissible.anti`, `gammaAdmissible_of_intProvable_imp`: `Γ`-admissibility.
- `Preserves`, `preserves_def`, `preserves_iff`, `Preserves.refl`, `Preserves.trans`,
  `Preserves.anti`, `preserves_of_intProvable_imp`, `projSet`, `projSet_def`, `mem_projSet_iff`,
  `projSet_mono`, `parSubset_subset_projSet`: preservativity and `Γ`-projective formula sets.
- `preserves_projSet_of_gammaAdmissible`: `Γ`-admissibility implies `projSet ∅ Γ`-preservativity.
- `IsParSubst`, `isParSubst_def`, `isParSubst_iff`, `isParSubst_of_fun`,
  `isParametric_substApply_of_isParSubst`, `IsClosedUnderParSubst`, `isClosedUnderParSubst_def`,
  `isClosedUnderParSubst_iff`, `IsClosedUnderParSubst.mem_parSubset`,
  `isClosedUnderParSubst_univ`: `par`-substitutions and closure under `par`-substitutions.
- `exists_mem_projSet_imp_and_not_imp`, `intProvable_imp_of_preserves_projSet`,
  `tfae_gammaAdmissible_of_isClosedUnderParSubst`, `gammaAdmissible_iff_intProvable_imp`,
  `preserves_projSet_iff_intProvable_imp`, `tfae_univAdmissible`,
  `gammaAdmissible_univ_iff_intProvable_imp`, `preserves_projSet_univ_iff_intProvable_imp`:
  equivalence of provable implication, `Γ`-admissibility, and `projSet ∅ Γ`-preservativity.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`, Section 6 `aiml.tex:2554–2683`):
  - Multi-conclusion and single-conclusion admissibility, `E`-admissibility, and implication
    reduction observation: `AdmissibleSet`, `Admissible`, `AdmissibleSetE`, `AdmissibleE`,
    `admissibleE_iff_admissible_imp`, `admissibleSetE_iff_admissibleSet_imp`.
  - `Γ`-admissibility (single- and multi-conclusion, also referenced in Theorem 5):
    `GammaAdmissible`, `GammaAdmissibleSet`.
  - Preservativity, projective set, and antitonicity remark: `Preserves`, `projSet`,
    `GammaAdmissible.anti`, `GammaAdmissibleSet.anti`, `Preserves.anti`.
  - Lemma 11 (`aiml.tex:2599–2610`): `preserves_projSet_of_gammaAdmissible`.
  - `par`-substitutions and closure under `par`-substitutions: `IsParSubst`,
    `IsClosedUnderParSubst`, `isClosedUnderParSubst_univ`.
  - Lemma 12 (`aiml.tex:2617–2643`): `tfae_gammaAdmissible_of_isClosedUnderParSubst`,
    `gammaAdmissible_iff_intProvable_imp`, `preserves_projSet_iff_intProvable_imp`.
  - Corollary 4 (`aiml.tex:2649–2656`): `tfae_univAdmissible`,
    `gammaAdmissible_univ_iff_intProvable_imp`, `preserves_projSet_univ_iff_intProvable_imp`.
-/

public section

universe u

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Multi-Conclusion, Single-Conclusion, and `E`-Admissibility -/

section AdmissibilityRelations
variable {Var Par : Type u}

/-- Multi-conclusion admissibility `A ∣∼_T Δ` relative to a background theory `T`: every
parametric substitution `θ` unifying `A` over `T` unifies some formula `B ∈ Δ` over `T`. -/
@[expose] def AdmissibleSet (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Δ : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ θ : Var → IntFormula (Var ⊕ Par),
    IntProvable T (substApply θ A) → ∃ B ∈ Δ, IntProvable T (substApply θ B)

/-- Definitional unfolding of `AdmissibleSet`. -/
lemma admissibleSet_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Δ : Set (IntFormula (Var ⊕ Par))) :
    AdmissibleSet T A Δ =
      ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable T (substApply θ A) → ∃ B ∈ Δ, IntProvable T (substApply θ B) := rfl

/-- Characterization of `AdmissibleSet`. -/
@[simp, grind =] lemma admissibleSet_iff {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} {Δ : Set (IntFormula (Var ⊕ Par))} :
    AdmissibleSet T A Δ ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable T (substApply θ A) → ∃ B ∈ Δ, IntProvable T (substApply θ B) := Iff.rfl

/-- Characterization of `AdmissibleSet` in terms of `IsUnifier`. -/
theorem admissibleSet_iff_isUnifier {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} {Δ : Set (IntFormula (Var ⊕ Par))} :
    AdmissibleSet T A Δ ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par), IsUnifier T A θ → ∃ B ∈ Δ, IsUnifier T B θ := Iff.rfl

/-- Monotonicity of multi-conclusion admissibility in the conclusion set `Δ`. -/
theorem AdmissibleSet.mono_right {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)}
    {Δ₁ Δ₂ : Set (IntFormula (Var ⊕ Par))} (hsub : Δ₁ ⊆ Δ₂) (h : AdmissibleSet T A Δ₁) :
    AdmissibleSet T A Δ₂ := fun θ hA ↦
  let ⟨B, hB, hθB⟩ := h θ hA
  ⟨B, hsub hB, hθB⟩

/-- Single-conclusion admissibility `A ∣∼_T B` relative to a background theory `T`, defined as
`AdmissibleSet T A {B}`. -/
@[expose] def Admissible (T : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) : Prop :=
  AdmissibleSet T A {B}

/-- Definitional unfolding of `Admissible`. -/
lemma admissible_def (T : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) :
    Admissible T A B = AdmissibleSet T A {B} := rfl

/-- Characterization of `Admissible`: every unifier of `A` over `T` is a unifier of `B` over `T`. -/
@[simp, grind =] theorem admissible_iff {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    Admissible T A B ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par), IsUnifier T A θ → IsUnifier T B θ := by
  simp only [admissible_def, admissibleSet_iff_isUnifier, Set.mem_singleton_iff, exists_eq_left]

/-- Explicit provability characterization of `Admissible`. -/
theorem admissible_iff_intProvable {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    Admissible T A B ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable T (substApply θ A) → IntProvable T (substApply θ B) :=
  admissible_iff

/-- Reflexivity of `Admissible T`. -/
theorem Admissible.refl (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    Admissible T A A :=
  admissible_iff.mpr fun _ h ↦ h

/-- Transitivity of `Admissible T`. -/
theorem Admissible.trans {T : Set (IntFormula (Var ⊕ Par))} {A B C : IntFormula (Var ⊕ Par)}
    (h₁ : Admissible T A B) (h₂ : Admissible T B C) : Admissible T A C :=
  admissible_iff.mpr fun θ hA ↦ admissible_iff.mp h₂ θ (admissible_iff.mp h₁ θ hA)

/-- Single-conclusion admissibility into a member `B ∈ Δ` implies multi-conclusion admissibility
into `Δ`. -/
theorem admissibleSet_of_mem_of_admissible {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} {Δ : Set (IntFormula (Var ⊕ Par))}
    (hB : B ∈ Δ) (h : Admissible T A B) : AdmissibleSet T A Δ :=
  fun θ hA ↦ ⟨B, hB, admissible_iff_intProvable.mp h θ hA⟩

/-- Over any substitution-closed theory `T`, provable implication `T ⊢ A → B` implies
admissibility `Admissible T A B`. -/
theorem admissible_of_intProvable_imp {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)} (h : IntProvable T (A.imp B)) :
    Admissible T A B :=
  admissible_iff_intProvable.mpr fun θ hA ↦ .mp (by simpa only [substApply_imp] using hT θ h) hA

/-- Multi-conclusion `E`-admissibility `A ∣∼_E Δ`, defined as admissibility relative to the
intuitionistic extension `ipcExt E`. -/
@[expose]
def AdmissibleSetE (E A : IntFormula (Var ⊕ Par)) (Δ : Set (IntFormula (Var ⊕ Par))) : Prop :=
  AdmissibleSet (ipcExt E) A Δ

/-- Definitional unfolding of `AdmissibleSetE`. -/
lemma admissibleSetE_def (E A : IntFormula (Var ⊕ Par)) (Δ : Set (IntFormula (Var ⊕ Par))) :
    AdmissibleSetE E A Δ = AdmissibleSet (ipcExt E) A Δ := rfl

/-- Characterization of `AdmissibleSetE` in terms of pure intuitionistic implications from `E`. -/
@[simp, grind =] theorem admissibleSetE_iff {E A : IntFormula (Var ⊕ Par)}
    {Δ : Set (IntFormula (Var ⊕ Par))} :
    AdmissibleSetE E A Δ ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ A)) →
          ∃ B ∈ Δ, IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
  simp only [admissibleSetE_def, admissibleSet_iff, intProvable_ipcExt_iff]

/-- Monotonicity of `AdmissibleSetE` in the conclusion set `Δ`. -/
theorem AdmissibleSetE.mono_right {E A : IntFormula (Var ⊕ Par)}
    {Δ₁ Δ₂ : Set (IntFormula (Var ⊕ Par))} (hsub : Δ₁ ⊆ Δ₂) (h : AdmissibleSetE E A Δ₁) :
    AdmissibleSetE E A Δ₂ :=
  AdmissibleSet.mono_right hsub h

/-- For any parametric formula `E ∈ ℒ(par)`, multi-conclusion `E`-admissibility `A ∣∼_E Δ`
reduces to pure intuitionistic multi-conclusion admissibility of `E → A` into `{E → B | B ∈ Δ}`. -/
theorem admissibleSetE_iff_admissibleSet_imp {E A : IntFormula (Var ⊕ Par)}
    {Δ : Set (IntFormula (Var ⊕ Par))} (hE : IsParametric E) :
    AdmissibleSetE E A Δ ↔
      AdmissibleSet (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) ((fun B ↦ E.imp B) '' Δ) := by
  rw [admissibleSetE_iff, admissibleSet_iff]
  exact forall_congr' fun θ ↦ by
    simp only [substApply_imp, substApply_of_isParametric θ hE, Set.exists_mem_image]

/-- Single-conclusion `E`-admissibility `A ∣∼_E B`, defined as admissibility relative to the
intuitionistic extension `ipcExt E`. -/
@[expose] def AdmissibleE (E A B : IntFormula (Var ⊕ Par)) : Prop :=
  Admissible (ipcExt E) A B

/-- Definitional unfolding of `AdmissibleE`. -/
lemma admissibleE_def (E A B : IntFormula (Var ⊕ Par)) :
    AdmissibleE E A B = Admissible (ipcExt E) A B := rfl

/-- Single-conclusion `E`-admissibility coincides with singleton multi-conclusion
`E`-admissibility. -/
theorem admissibleE_iff_admissibleSetE_singleton {E A B : IntFormula (Var ⊕ Par)} :
    AdmissibleE E A B ↔ AdmissibleSetE E A {B} := Iff.rfl

/-- Characterization of `AdmissibleE` in terms of pure intuitionistic implications from `E`. -/
@[simp, grind =] theorem admissibleE_iff {E A B : IntFormula (Var ⊕ Par)} :
    AdmissibleE E A B ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ A)) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
  simp only [admissibleE_def, admissible_iff_intProvable, intProvable_ipcExt_iff]

/-- Reflexivity of `AdmissibleE E`. -/
theorem AdmissibleE.refl (E A : IntFormula (Var ⊕ Par)) : AdmissibleE E A A :=
  Admissible.refl (ipcExt E) A

/-- Transitivity of `AdmissibleE E`. -/
theorem AdmissibleE.trans {E A B C : IntFormula (Var ⊕ Par)}
    (h₁ : AdmissibleE E A B) (h₂ : AdmissibleE E B C) : AdmissibleE E A C :=
  Admissible.trans h₁ h₂

/-- `⊤`-admissibility coincides with pure intuitionistic admissibility `Admissible ∅`. -/
theorem admissibleE_top_iff {A B : IntFormula (Var ⊕ Par)} :
    AdmissibleE (.top : IntFormula (Var ⊕ Par)) A B ↔
      Admissible (∅ : Set (IntFormula (Var ⊕ Par))) A B := by
  have htop : ∀ φ : IntFormula (Var ⊕ Par),
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (IntFormula.top.imp φ) ↔
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) φ := fun φ ↦
    ⟨fun h ↦ .mp h .top, fun h ↦ .mp (.axI1 φ .top) h⟩
  rw [admissibleE_iff, admissible_iff_intProvable]
  exact forall_congr' fun θ ↦ imp_congr (htop _) (htop _)

/-- For any parametric formula `E ∈ ℒ(par)`, `E`-admissibility `A ∣∼_E B` is equivalent to pure
intuitionistic admissibility `(E → A) ∣∼ (E → B)`. -/
theorem admissibleE_iff_admissible_imp {E A B : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    AdmissibleE E A B ↔ Admissible (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) (E.imp B) := by
  rw [admissibleE_iff, admissible_iff_intProvable]
  exact forall_congr' fun θ ↦ by
    simp only [substApply_imp, substApply_of_isParametric θ hE]

/-- For any parametric formula `E ∈ ℒ(par)`, `∅ ⊢_IPC A → B` implies `AdmissibleE E A B`. -/
theorem admissibleE_of_intProvable_imp {E A B : IntFormula (Var ⊕ Par)} (hE : IsParametric E)
    (h : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B)) : AdmissibleE E A B :=
  admissible_of_intProvable_imp (isParamSubstClosed_ipcExt hE) (h.mono (Set.empty_subset _))

/-- Multi-conclusion `Γ`-admissibility `A ∣∼_Γ Δ`: `E`-admissibility of `A` into `Δ` for every
parametric formula `E ∈ Γ^par`. -/
@[expose] def GammaAdmissibleSet (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Δ : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ E ∈ parSubset Γ, AdmissibleSetE E A Δ

/-- Definitional unfolding of `GammaAdmissibleSet`. -/
lemma gammaAdmissibleSet_def (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Δ : Set (IntFormula (Var ⊕ Par))) :
    GammaAdmissibleSet Γ A Δ = ∀ E ∈ parSubset Γ, AdmissibleSetE E A Δ := rfl

/-- Explicit characterization of `GammaAdmissibleSet`. -/
@[simp, grind =] theorem gammaAdmissibleSet_iff {Γ : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} {Δ : Set (IntFormula (Var ⊕ Par))} :
    GammaAdmissibleSet Γ A Δ ↔
      ∀ E ∈ parSubset Γ, ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ A)) →
          ∃ B ∈ Δ, IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
  simp only [gammaAdmissibleSet_def, admissibleSetE_iff]

/-- Monotonicity of `GammaAdmissibleSet` in the conclusion set `Δ`. -/
theorem GammaAdmissibleSet.mono_right {Γ : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} {Δ₁ Δ₂ : Set (IntFormula (Var ⊕ Par))}
    (hsub : Δ₁ ⊆ Δ₂) (h : GammaAdmissibleSet Γ A Δ₁) : GammaAdmissibleSet Γ A Δ₂ :=
  fun E hE ↦ (h E hE).mono_right hsub

/-- Antitonicity of multi-conclusion `Γ`-admissibility in `Γ`: if `Γ ⊆ Δ` then
`GammaAdmissibleSet Δ A Δ' → GammaAdmissibleSet Γ A Δ'`. -/
theorem GammaAdmissibleSet.anti {Γ Δ Δ' : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} (hsub : Γ ⊆ Δ) (h : GammaAdmissibleSet Δ A Δ') :
    GammaAdmissibleSet Γ A Δ' :=
  fun E hE ↦ h E ⟨hsub hE.1, hE.2⟩

/-- Single-conclusion `Γ`-admissibility `A ∣∼_Γ B`: `E`-admissibility of `A` into `B` for every
parametric formula `E ∈ Γ^par`. -/
@[expose]
def GammaAdmissible (Γ : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) : Prop :=
  ∀ E ∈ parSubset Γ, AdmissibleE E A B

/-- Definitional unfolding of `GammaAdmissible`. -/
lemma gammaAdmissible_def (Γ : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) :
    GammaAdmissible Γ A B = ∀ E ∈ parSubset Γ, AdmissibleE E A B := rfl

/-- Single-conclusion `Γ`-admissibility coincides with singleton multi-conclusion
`Γ`-admissibility. -/
theorem gammaAdmissible_iff_gammaAdmissibleSet_singleton {Γ : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    GammaAdmissible Γ A B ↔ GammaAdmissibleSet Γ A {B} := Iff.rfl

/-- Explicit characterization of `GammaAdmissible`. -/
@[simp, grind =] theorem gammaAdmissible_iff {Γ : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    GammaAdmissible Γ A B ↔
      ∀ E ∈ parSubset Γ, ∀ θ : Var → IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ A)) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
  simp only [gammaAdmissible_def, admissibleE_iff]

/-- Reflexivity of `GammaAdmissible Γ`. -/
theorem GammaAdmissible.refl (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    GammaAdmissible Γ A A :=
  fun E _ ↦ AdmissibleE.refl E A

/-- Transitivity of `GammaAdmissible Γ`. -/
theorem GammaAdmissible.trans {Γ : Set (IntFormula (Var ⊕ Par))}
    {A B C : IntFormula (Var ⊕ Par)} (h₁ : GammaAdmissible Γ A B) (h₂ : GammaAdmissible Γ B C) :
    GammaAdmissible Γ A C :=
  fun E hE ↦ (h₁ E hE).trans (h₂ E hE)

/-- Antitonicity of `Γ`-admissibility in `Γ`: if `Γ ⊆ Δ` then
`GammaAdmissible Δ A B → GammaAdmissible Γ A B`. -/
theorem GammaAdmissible.anti {Γ Δ : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hsub : Γ ⊆ Δ) (h : GammaAdmissible Δ A B) : GammaAdmissible Γ A B :=
  fun E hE ↦ h E ⟨hsub hE.1, hE.2⟩

/-- Pure intuitionistic provability `∅ ⊢_IPC A → B` implies `Γ`-admissibility for every `Γ`. -/
theorem gammaAdmissible_of_intProvable_imp (Γ : Set (IntFormula (Var ⊕ Par)))
    {A B : IntFormula (Var ⊕ Par)}
    (h : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B)) :
    GammaAdmissible Γ A B :=
  fun _ hE ↦ admissibleE_of_intProvable_imp hE.2 h

end AdmissibilityRelations

/-! ### Preservativity and `Γ`-Projective Formula Sets -/

section PreservativityAndProjSet
variable {Var Par : Type u}

/-- Preservativity relation `A ▷_Γ B` relative to a set of formulas `Γ`: every `E ∈ Γ` with
`∅ ⊢_IPC E → A` also satisfies `∅ ⊢_IPC E → B`. -/
@[expose] def Preserves (Γ : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) : Prop :=
  ∀ E ∈ Γ,
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) →
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp B)

/-- Definitional unfolding of `Preserves`. -/
lemma preserves_def (Γ : Set (IntFormula (Var ⊕ Par))) (A B : IntFormula (Var ⊕ Par)) :
    Preserves Γ A B =
      ∀ E ∈ Γ,
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp B) := rfl

/-- Characterization of `Preserves`. -/
@[simp, grind =] lemma preserves_iff {Γ : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    Preserves Γ A B ↔
      ∀ E ∈ Γ,
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp B) := Iff.rfl

/-- Reflexivity of `Preserves Γ`. -/
theorem Preserves.refl (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    Preserves Γ A A :=
  fun _ _ h ↦ h

/-- Transitivity of `Preserves Γ`. -/
theorem Preserves.trans {Γ : Set (IntFormula (Var ⊕ Par))} {A B C : IntFormula (Var ⊕ Par)}
    (h₁ : Preserves Γ A B) (h₂ : Preserves Γ B C) : Preserves Γ A C :=
  fun E hE hEA ↦ h₂ E hE (h₁ E hE hEA)

/-- Antitonicity of preservativity in `Γ`: if `Γ ⊆ Δ` then `Preserves Δ A B → Preserves Γ A B`. -/
theorem Preserves.anti {Γ Δ : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hsub : Γ ⊆ Δ) (h : Preserves Δ A B) : Preserves Γ A B :=
  fun E hE hEA ↦ h E (hsub hE) hEA

/-- Pure intuitionistic provability `∅ ⊢_IPC A → B` implies `Preserves Γ A B` for every `Γ`. -/
theorem preserves_of_intProvable_imp (Γ : Set (IntFormula (Var ⊕ Par)))
    {A B : IntFormula (Var ⊕ Par)}
    (h : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B)) :
    Preserves Γ A B :=
  fun _ _ hEA ↦ hEA.imp_trans h

/-- The set `projSet T Γ` ($\widehat{\Gamma}$) of all `Γ`-projective formulas relative to `T`. -/
@[expose] def projSet (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par))) :
    Set (IntFormula (Var ⊕ Par)) :=
  {E | IsGammaProjective T Γ E}

/-- Definitional unfolding of `projSet`. -/
lemma projSet_def (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par))) :
    projSet T Γ = {E | IsGammaProjective T Γ E} := rfl

/-- Membership characterization for `projSet`. -/
@[simp, grind =] lemma mem_projSet_iff {T Γ : Set (IntFormula (Var ⊕ Par))}
    {E : IntFormula (Var ⊕ Par)} : E ∈ projSet T Γ ↔ IsGammaProjective T Γ E := Iff.rfl

/-- Monotonicity of `projSet T` in `Γ`. -/
theorem projSet_mono {T Γ Δ : Set (IntFormula (Var ⊕ Par))} (hsub : Γ ⊆ Δ) :
    projSet T Γ ⊆ projSet T Δ := fun _ ⟨F, hF, hproj⟩ ↦ ⟨F, ⟨hsub hF.1, hF.2⟩, hproj⟩

/-- Every parametric formula in `parSubset Γ` is trivially `Γ`-projective (via `substId`), so
`parSubset Γ ⊆ projSet T Γ`. -/
theorem parSubset_subset_projSet (T Γ : Set (IntFormula (Var ⊕ Par))) :
    parSubset Γ ⊆ projSet T Γ := fun E hE ↦
  ⟨E, hE, substId, IsAIdentity.id T E, by rw [isEFier_def, substApply_substId]; exact biimp_refl E⟩

/-- `Γ`-admissibility implies `projSet ∅ Γ`-preservativity: if `A ∣∼_Γ B`, then
`A ▷_{\widehat{Γ}} B` in intuitionistic propositional logic. -/
theorem preserves_projSet_of_gammaAdmissible {Γ : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (h : GammaAdmissible Γ A B) :
    Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Γ) A B := by
  intro E hE hEA
  rcases hE with ⟨F, hF, θ, hid, hef⟩
  have hθEA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((substApply θ E).imp (substApply θ A)) := by
    simpa only [substApply_imp] using isParamSubstClosed_empty θ hEA
  have hFθA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (F.imp (substApply θ A)) :=
    hef.and_elim_right.imp_trans hθEA
  have hFθB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (F.imp (substApply θ B)) :=
    admissibleE_iff.mp (h F hF) θ hFθA
  have hEF : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp F) :=
    IsProjectiveEFier.imp_target ⟨hid, hef⟩
  have hEθB : IntProvable (insert E (∅ : Set (IntFormula (Var ⊕ Par)))) (substApply θ B) :=
    IntProvable.insert_iff.mpr (hEF.imp_trans hFθB)
  exact IntProvable.insert_iff.mp (mp_of_biimp_left (hid.biimp_apply B) hEθB)

end PreservativityAndProjSet

/-! ### `par`-Substitutions and Closure Under `par`-Substitutions -/

section ParSubstitutions
variable {Var Par : Type u}

/-- A parametric substitution `θ` is a `par`-substitution if it sends every variable `x : Var`
to an atomic parameter `parAtom p`. -/
@[expose] def IsParSubst (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  ∀ x : Var, ∃ p : Par, θ x = parAtom p

/-- Definitional unfolding of `IsParSubst`. -/
lemma isParSubst_def (θ : Var → IntFormula (Var ⊕ Par)) :
    IsParSubst θ = ∀ x : Var, ∃ p : Par, θ x = parAtom p := rfl

/-- Characterization of `IsParSubst`. -/
@[simp, grind =] lemma isParSubst_iff {θ : Var → IntFormula (Var ⊕ Par)} :
    IsParSubst θ ↔ ∀ x : Var, ∃ p : Par, θ x = parAtom p := Iff.rfl

/-- Every map `f : Var → Par` induces a `par`-substitution `fun x ↦ parAtom (f x)`. -/
theorem isParSubst_of_fun (f : Var → Par) :
    IsParSubst (fun x ↦ (parAtom (f x) : IntFormula (Var ⊕ Par))) :=
  fun x ↦ ⟨f x, rfl⟩

/-- Applying any `par`-substitution to any formula yields a parametric formula in `ℒ(par)`. -/
theorem isParametric_substApply_of_isParSubst {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsParSubst θ) (A : IntFormula (Var ⊕ Par)) :
    IsParametric (substApply θ A) := by
  induction A with
  | var a =>
    cases a with
    | inl x =>
      rcases hθ x with ⟨p, hp⟩
      rw [substApply_def, IntFormula.bind_var, substLift_inl, hp]
      exact isParametric_parAtom p
    | inr p =>
      exact isParametric_parAtom p
  | bot => exact isParametric_bot
  | and _ _ ih₁ ih₂ => exact isParametric_and.mpr ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact isParametric_or.mpr ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact isParametric_imp.mpr ⟨ih₁, ih₂⟩

/-- A set of formulas `Γ` is closed under `par`-substitutions if `substApply θ A ∈ Γ` whenever
`A ∈ Γ` and `θ` is a `par`-substitution. -/
@[expose] def IsClosedUnderParSubst (Γ : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ θ : Var → IntFormula (Var ⊕ Par), IsParSubst θ → ∀ A ∈ Γ, substApply θ A ∈ Γ

/-- Definitional unfolding of `IsClosedUnderParSubst`. -/
lemma isClosedUnderParSubst_def (Γ : Set (IntFormula (Var ⊕ Par))) :
    IsClosedUnderParSubst Γ =
      ∀ θ : Var → IntFormula (Var ⊕ Par), IsParSubst θ → ∀ A ∈ Γ, substApply θ A ∈ Γ := rfl

/-- Characterization of `IsClosedUnderParSubst`. -/
@[simp, grind =] lemma isClosedUnderParSubst_iff {Γ : Set (IntFormula (Var ⊕ Par))} :
    IsClosedUnderParSubst Γ ↔
      ∀ θ : Var → IntFormula (Var ⊕ Par), IsParSubst θ → ∀ A ∈ Γ, substApply θ A ∈ Γ := Iff.rfl

/-- If `Γ` is closed under `par`-substitutions, then applying any `par`-substitution `θ` to any
`A ∈ Γ` lands in `parSubset Γ`. -/
theorem IsClosedUnderParSubst.mem_parSubset {Γ : Set (IntFormula (Var ⊕ Par))}
    (hΓ : IsClosedUnderParSubst Γ) {θ : Var → IntFormula (Var ⊕ Par)} (hθ : IsParSubst θ)
    {A : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ) : substApply θ A ∈ parSubset Γ :=
  ⟨hΓ θ hθ A hA, isParametric_substApply_of_isParSubst hθ A⟩

/-- The full propositional language `Set.univ` is closed under `par`-substitutions. -/
theorem isClosedUnderParSubst_univ :
    IsClosedUnderParSubst (Set.univ : Set (IntFormula (Var ⊕ Par))) :=
  fun _ _ _ _ ↦ Set.mem_univ _

end ParSubstitutions

/-! ### Characterization of `Γ`-Admissibility for `par`-Substitution-Closed `Γ` -/

section Characterization
variable {Var Par : Type u}

private lemma bind_eq_of_forall_eq {P Q : Type u} {σ τ : P → IntFormula Q} {φ : IntFormula P}
    (h : ∀ p ∈ φ.varSet, σ p = τ p) : φ.bind σ = φ.bind τ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [IntFormula.bind_and]
    rw [ih₁ (fun p hp ↦ h p (Set.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Set.mem_union_right _ hp))]
  | or _ _ ih₁ ih₂ =>
    simp only [IntFormula.bind_or]
    rw [ih₁ (fun p hp ↦ h p (Set.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Set.mem_union_right _ hp))]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntFormula.bind_imp]
    rw [ih₁ (fun p hp ↦ h p (Set.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Set.mem_union_right _ hp))]

private lemma bind_eq_self_of_forall_eq_var {P : Type u} {σ : P → IntFormula P} {φ : IntFormula P}
    (h : ∀ p ∈ φ.varSet, σ p = .var p) : φ.bind σ = φ := by
  rw [bind_eq_of_forall_eq (τ := IntFormula.var) h, IntFormula.bind_pure]

private lemma substApply_eq_of_forall_eq {θ₁ θ₂ : Var → IntFormula (Var ⊕ Par)}
    {φ : IntFormula (Var ⊕ Par)} (h : ∀ x : Var, Sum.inl x ∈ φ.varSet → θ₁ x = θ₂ x) :
    substApply θ₁ φ = substApply θ₂ φ := by
  refine bind_eq_of_forall_eq fun a ha ↦ ?_
  cases a with
  | inl x => exact h x ha
  | inr p => rfl

private lemma exists_fresh_par_map [Infinite Par] :
    ∀ (vs : List Var), vs.Nodup → ∀ used : Finset Par,
      ∃ f : Var → Par, (∀ x ∈ vs, f x ∉ used) ∧
        ∀ x ∈ vs, ∀ y ∈ vs, f x = f y → x = y
  | [], _, _ => by
    obtain ⟨p₀⟩ := (inferInstance : Nonempty Par)
    exact ⟨fun _ ↦ p₀, by simp, by simp⟩
  | x :: vs, hnd, used => by
    classical
    rw [List.nodup_cons] at hnd
    obtain ⟨hx, hnd'⟩ := hnd
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset used
    obtain ⟨f, hfresh, hinj⟩ := exists_fresh_par_map vs hnd' (insert p used)
    refine ⟨fun z ↦ if z = x then p else f z, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp only [↓reduceIte]
        exact hp
      · have hzx : z ≠ x := fun h ↦ hx (h ▸ hz')
        simp only [hzx, ↓reduceIte]
        exact fun hmem ↦ hfresh z hz' (Finset.mem_insert_of_mem hmem)
    · intro y hy z hz heq
      rcases List.mem_cons.mp hy with rfl | hy' <;>
        rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · have hzx : z ≠ y := fun h ↦ hx (h ▸ hz')
        simp only [↓reduceIte, hzx] at heq
        exact (hfresh z hz' (heq ▸ Finset.mem_insert_self p used)).elim
      · have hyx : y ≠ z := fun h ↦ hx (h ▸ hy')
        simp only [hyx, ↓reduceIte] at heq
        exact (hfresh y hy' (heq.symm ▸ Finset.mem_insert_self p used)).elim
      · have hyx : y ≠ x := fun h ↦ hx (h ▸ hy')
        have hzx : z ≠ x := fun h ↦ hx (h ▸ hz')
        simp only [hyx, hzx, ↓reduceIte] at heq
        exact hinj y hy' z hz' heq

/-- Separating `Γ`-projective witness: when `Par` is infinite, `Γ` is closed under
`par`-substitutions, `A ∈ Γ`, and `∅ ⊬_IPC A → B`, there exists a `Γ`-projective formula
`E ∈ projSet ∅ Γ` with `∅ ⊢_IPC E → A` and `∅ ⊬_IPC E → B`. -/
theorem exists_mem_projSet_imp_and_not_imp [Infinite Par]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : IsClosedUnderParSubst Γ)
    {A B : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ)
    (hnot : ¬ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B)) :
    ∃ E ∈ projSet (∅ : Set (IntFormula (Var ⊕ Par))) Γ,
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp A) ∧
        ¬ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp B) := by
  classical
  let getVar : Var ⊕ Par → Option Var
    | .inl x => some x
    | .inr _ => none
  let getPar : Var ⊕ Par → Option Par
    | .inl _ => none
    | .inr p => some p
  let vs : List Var := (A.varList.filterMap getVar).dedup
  let used : Finset Par := ((A.varList ++ B.varList).filterMap getPar).toFinset
  have hvs_mem : ∀ x : Var, Sum.inl x ∈ A.varSet → x ∈ vs := fun x hx ↦
    List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨.inl x, IntFormula.mem_varList_iff.mpr hx, rfl⟩)
  have hused_A : ∀ p : Par, Sum.inr p ∈ A.varSet → p ∈ used := fun p hp ↦
    List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨.inr p, List.mem_append_left B.varList (IntFormula.mem_varList_iff.mpr hp), rfl⟩)
  have hused_B : ∀ p : Par, Sum.inr p ∈ B.varSet → p ∈ used := fun p hp ↦
    List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨.inr p, List.mem_append_right A.varList (IntFormula.mem_varList_iff.mpr hp), rfl⟩)
  obtain ⟨f, hfresh, hinj⟩ := exists_fresh_par_map vs (List.nodup_dedup _) used
  let biimps : List (IntFormula (Var ⊕ Par)) :=
    vs.map fun x ↦ (varAtom x).biimp (parAtom (f x))
  let E : IntFormula (Var ⊕ Par) := A.and (bigAndList biimps)
  let θ : Var → IntFormula (Var ⊕ Par) := fun x ↦ if x ∈ vs then parAtom (f x) else varAtom x
  let θ' : Var → IntFormula (Var ⊕ Par) := fun x ↦ parAtom (f x)
  have hθ_eq : substApply θ A = substApply θ' A :=
    substApply_eq_of_forall_eq fun x hx ↦ by simp only [θ, θ', hvs_mem x hx, ↓reduceIte]
  have hθA_mem : substApply θ A ∈ parSubset Γ := by
    rw [hθ_eq]
    exact hΓ.mem_parSubset (isParSubst_of_fun f) hA
  have hE_proj : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) (substApply θ A) E := by
    refine ⟨θ, isAIdentity_iff_vars.mpr fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ vs
      · simp only [θ, hx, ↓reduceIte]
        have hE_hyp : IntProvable (insert E (∅ : Set (IntFormula (Var ⊕ Par)))) E :=
          .hyp (Set.mem_insert E ∅)
        have hbiimp : IntProvable (insert E (∅ : Set (IntFormula (Var ⊕ Par))))
            ((varAtom x).biimp (parAtom (f x))) :=
          (intProvable_bigAndList_iff biimps).mp hE_hyp.and_elim_right _
            (List.mem_map_of_mem hx)
        exact biimp_symm hbiimp
      · simp only [θ, hx, ↓reduceIte]
        exact biimp_refl (varAtom x)
    · have hbig : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
          (substApply θ (bigAndList biimps)) := by
        rw [substApply_bigAndList, intProvable_bigAndList_iff]
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
        rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
        simp only [substApply_biimp, substApply_varAtom, substApply_parAtom, θ, hx, ↓reduceIte]
        exact biimp_refl (parAtom (f x))
      rw [isEFier_def, substApply_and]
      exact biimp_of_imp_of_imp (.axC1 _ _)
        (IntProvable.imp_and_iff.mpr ⟨.imp_refl _, .mp (.axI1 _ _) hbig⟩)
  refine ⟨E, ⟨substApply θ A, hθA_mem, hE_proj⟩, .axC1 A (bigAndList biimps), fun hEB ↦ ?_⟩
  let σ : Var ⊕ Par → IntFormula (Var ⊕ Par)
    | .inl x => varAtom x
    | .inr p => if h : ∃ x ∈ vs, f x = p then varAtom h.choose else parAtom p
  have hσ_fix : ∀ {C : IntFormula (Var ⊕ Par)},
      (∀ p : Par, Sum.inr p ∈ C.varSet → p ∈ used) → C.bind σ = C := fun hused ↦ by
    refine bind_eq_self_of_forall_eq_var fun a ha ↦ ?_
    cases a with
    | inl x => rfl
    | inr p =>
      have hnex : ¬ ∃ x ∈ vs, f x = p := by
        rintro ⟨x, hx, rfl⟩
        exact hfresh x hx (hused (f x) ha)
      simp only [σ, hnex, ↓reduceDIte, parAtom_def]
  have hσA : A.bind σ = A := hσ_fix hused_A
  have hσB : B.bind σ = B := hσ_fix hused_B
  have hσbig : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((bigAndList biimps).bind σ) := by
    rw [bind_bigAndList, intProvable_bigAndList_iff]
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
    rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
    have hex : ∃ y ∈ vs, f y = f x := ⟨x, hx, rfl⟩
    have hch : hex.choose = x := hinj hex.choose hex.choose_spec.1 x hx hex.choose_spec.2
    simp only [IntFormula.bind_biimp, varAtom_def, parAtom_def, IntFormula.bind_var, σ, hex,
      ↓reduceDIte, hch]
    exact biimp_refl (varAtom x)
  have hσEB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((E.bind σ).imp (B.bind σ)) := by
    simpa only [Set.image_empty, IntFormula.bind_imp] using hEB.bind σ
  rw [hσB] at hσEB
  have hAEσ : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (E.bind σ)) := by
    change IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      (A.imp ((A.bind σ).and ((bigAndList biimps).bind σ)))
    rw [hσA]
    exact IntProvable.imp_and_iff.mpr ⟨.imp_refl A, .mp (.axI1 _ _) hσbig⟩
  exact hnot (hAEσ.imp_trans hσEB)

/-- When `Par` is infinite, `Γ` is closed under `par`-substitutions, and `A ∈ Γ`,
`projSet ∅ Γ`-preservativity `A ▷_{\widehat{Γ}} B` implies `∅ ⊢_IPC A → B`. -/
theorem intProvable_imp_of_preserves_projSet [Infinite Par]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : IsClosedUnderParSubst Γ)
    {A B : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ)
    (hpres : Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Γ) A B) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) := by
  by_contra hnot
  obtain ⟨E, hE, hEA, hEB⟩ := exists_mem_projSet_imp_and_not_imp hΓ hA hnot
  exact hEB (hpres E hE hEA)

/-- **Characterization of `Γ`-Admissibility for `par`-Substitution-Closed `Γ`**: when `Par` is
infinite, `Γ` is closed under `par`-substitutions, and `A ∈ Γ`, the following are equivalent:
(1) `∅ ⊢_IPC A → B`, (2) `GammaAdmissible Γ A B`, and (3) `Preserves (projSet ∅ Γ) A B`. -/
theorem tfae_gammaAdmissible_of_isClosedUnderParSubst [Infinite Par]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : IsClosedUnderParSubst Γ)
    {A : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ) (B : IntFormula (Var ⊕ Par)) :
    [IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B),
      GammaAdmissible Γ A B,
      Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Γ) A B].TFAE := by
  tfae_have 1 → 2 := gammaAdmissible_of_intProvable_imp Γ
  tfae_have 2 → 3 := preserves_projSet_of_gammaAdmissible
  tfae_have 3 → 1 := intProvable_imp_of_preserves_projSet hΓ hA
  tfae_finish

/-- When `Par` is infinite, `Γ` is closed under `par`-substitutions, and `A ∈ Γ`,
`GammaAdmissible Γ A B` holds iff `∅ ⊢_IPC A → B`. -/
theorem gammaAdmissible_iff_intProvable_imp [Infinite Par]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : IsClosedUnderParSubst Γ)
    {A : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ) (B : IntFormula (Var ⊕ Par)) :
    GammaAdmissible Γ A B ↔ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) :=
  (tfae_gammaAdmissible_of_isClosedUnderParSubst hΓ hA B).out 2 1

/-- When `Par` is infinite, `Γ` is closed under `par`-substitutions, and `A ∈ Γ`,
`Preserves (projSet ∅ Γ) A B` holds iff `∅ ⊢_IPC A → B`. -/
theorem preserves_projSet_iff_intProvable_imp [Infinite Par]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : IsClosedUnderParSubst Γ)
    {A : IntFormula (Var ⊕ Par)} (hA : A ∈ Γ) (B : IntFormula (Var ⊕ Par)) :
    Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Γ) A B ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) :=
  (tfae_gammaAdmissible_of_isClosedUnderParSubst hΓ hA B).out 3 1

/-- **Characterization of Full-Language Parametric Admissibility**: when `Par` is infinite, for
arbitrary formulas `A, B`, the following are equivalent: (1) `∅ ⊢_IPC A → B`,
(2) `GammaAdmissible Set.univ A B`, and (3) `Preserves (projSet ∅ Set.univ) A B`. -/
theorem tfae_univAdmissible [Infinite Par] (A B : IntFormula (Var ⊕ Par)) :
    [IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B),
      GammaAdmissible (Set.univ : Set (IntFormula (Var ⊕ Par))) A B,
      Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Set.univ) A B].TFAE :=
  tfae_gammaAdmissible_of_isClosedUnderParSubst isClosedUnderParSubst_univ (Set.mem_univ A) B

/-- When `Par` is infinite, full-language parametric admissibility `GammaAdmissible Set.univ A B`
coincides with intuitionistic provable implication `∅ ⊢_IPC A → B`. -/
theorem gammaAdmissible_univ_iff_intProvable_imp [Infinite Par] (A B : IntFormula (Var ⊕ Par)) :
    GammaAdmissible (Set.univ : Set (IntFormula (Var ⊕ Par))) A B ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) :=
  (tfae_univAdmissible A B).out 2 1

/-- When `Par` is infinite, preservativity over all `par`-projective formulas
`Preserves (projSet ∅ Set.univ) A B` coincides with `∅ ⊢_IPC A → B`. -/
theorem preserves_projSet_univ_iff_intProvable_imp [Infinite Par] (A B : IntFormula (Var ⊕ Par)) :
    Preserves (projSet (∅ : Set (IntFormula (Var ⊕ Par))) Set.univ) A B ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) :=
  (tfae_univAdmissible A B).out 3 1

end Characterization
end Papers.arxiv_2403_19525
