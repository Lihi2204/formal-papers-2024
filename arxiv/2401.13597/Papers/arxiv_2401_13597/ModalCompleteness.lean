module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v1),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ModalBES
public import Papers.arxiv_2401_13597.KripkeHilbert

/-!
# Modal Base-Extension Completeness and Appendix Hilbert Route

Formalization of completeness of the modal Hilbert systems `K`, `KT`, `K4`, and `S4` with respect
to modal base-extension semantics (`ModalTheorem.modalBESValid`) under standard Lean axioms,
together with the direct classical Hilbert soundness proof from the Appendix, following Section 5
and the Appendix of Eckhardt and Pym, *Base-extension Semantics for Modal Logic*
(`arXiv:2401.13597v1`).

## Main declarations

- `Papers.arxiv_2401_13597.modalEntailsAt_refl`,
  `Papers.arxiv_2401_13597.modalEntailsAt_weakening`,
  `Papers.arxiv_2401_13597.modalEntailsAt_cut`,
  `Papers.arxiv_2401_13597.modalEntailsAt_impElim`,
  `Papers.arxiv_2401_13597.modalEntailsAt_impIntro`,
  `Papers.arxiv_2401_13597.MinimalND.modalEntailsAt`: structural and minimal implicational rules
  for modal base-extension consequence, yielding soundness of minimal natural deduction.
- `Papers.arxiv_2401_13597.modalValidAt_doubleNegation_imp`,
  `Papers.arxiv_2401_13597.modalValidAt_doubleNegation`,
  `Papers.arxiv_2401_13597.modalEntailsAt_doubleNegation`,
  `Papers.arxiv_2401_13597.modalBESValid_doubleNegation`,
  `Papers.arxiv_2401_13597.modalBESEntails_doubleNegation`: Prawitz implication reduction and
  double-negation elimination in modal base-extension semantics.
- `Papers.arxiv_2401_13597.ClassicalND.modalEntailsAt`,
  `Papers.arxiv_2401_13597.ClassicalHilbert.modalEntailsAt`,
  `Papers.arxiv_2401_13597.ClassicalHilbert.modalBESValid`: soundness of classical natural
  deduction and classical Hilbert provability via `classicalHilbert_iff_classicalND`.
- `Papers.arxiv_2401_13597.ModalValidAt.mp`, `Papers.arxiv_2401_13597.ModalBESValid.nec`,
  `Papers.arxiv_2401_13597.modalEntailsAt_axiomK`,
  `Papers.arxiv_2401_13597.modalBESValid_axiomK`,
  `Papers.arxiv_2401_13597.modalEntailsAt_axiomT`,
  `Papers.arxiv_2401_13597.modalBESValid_axiomT`,
  `Papers.arxiv_2401_13597.modalEntailsAt_axiomFour`,
  `Papers.arxiv_2401_13597.modalBESValid_axiomFour`: admissibility of modus ponens,
  necessitation, and modal axioms `K`, `T`, and `4`.
- `Papers.arxiv_2401_13597.ModalTheorem.modalBESValid`,
  `Papers.arxiv_2401_13597.modalTheorem_systemK_modalBESValid`,
  `Papers.arxiv_2401_13597.modalTheorem_systemKT_modalBESValid`,
  `Papers.arxiv_2401_13597.modalTheorem_systemK4_modalBESValid`,
  `Papers.arxiv_2401_13597.modalTheorem_systemS4_modalBESValid`,
  `Papers.arxiv_2401_13597.modalBESValid_of_mem_supported`,
  `Papers.arxiv_2401_13597.modalBESValid_of_kripkeValid`: completeness of `K`, `KT`, `K4`, and
  `S4` (and arbitrary `axFive`-free normal systems) for modal base-extension validity.
- `Papers.arxiv_2401_13597.modalEntailsAt_ax1`, `Papers.arxiv_2401_13597.modalEntailsAt_ax2`,
  `Papers.arxiv_2401_13597.modalEntailsAt_ax3`,
  `Papers.arxiv_2401_13597.ClassicalHilbert.modalBESValid_direct`: direct Hilbert validity of
  the classical tautologies via maximally-consistent bases and
  `IsMaxConsistent.modalValidAt_or_neg`.

## Source correspondence

Corresponds to `modalPTS.tex` (`arXiv:2401.13597v1`):

- Section 5 (`\label{sec:Completeness}`, lines 752–912):
  - `\label{NDHilbert}` (lines 808–814): `ClassicalHilbert.modalEntailsAt`,
    `ClassicalHilbert.modalBESValid`.
  - `\label{MinimalLogic}` (lines 817–828): `modalEntailsAt_refl`,
    `modalEntailsAt_weakening`, `modalEntailsAt_cut`, `modalEntailsAt_impElim`,
    `modalEntailsAt_impIntro`, `MinimalND.modalEntailsAt`.
  - `\label{DoubleNegation}` (lines 838–862): `modalValidAt_doubleNegation_imp`,
    `modalValidAt_doubleNegation_var`, `modalValidAt_doubleNegation_bot`,
    `modalValidAt_doubleNegation_box`, `modalValidAt_doubleNegation`,
    `modalEntailsAt_doubleNegation`, `modalBESValid_doubleNegation`,
    `modalBESEntails_doubleNegation`, `ClassicalND.modalEntailsAt`.
  - `\label{Kmodalaxioms}` (lines 866–884): `ModalValidAt.mp`, `ModalBESValid.mp`,
    `ModalBESValid.nec`, `modalEntailsAt_axiomK`, `modalBESEntails_axiomK`,
    `modalBESValid_axiomK`.
  - `\label{OtherModalaxioms}` (lines 888–905): `modalEntailsAt_axiomT`,
    `modalBESEntails_axiomT`, `modalBESValid_axiomT`, `modalEntailsAt_axiomFour`,
    `modalBESEntails_axiomFour`, `modalBESValid_axiomFour`.
  - Completeness Theorem (lines 910–911 and `\label{Completeness}`, lines 752–760):
    `ModalTheorem.modalBESValid`, `modalTheorem_systemK_modalBESValid`,
    `modalTheorem_systemKT_modalBESValid`, `modalTheorem_systemK4_modalBESValid`,
    `modalTheorem_systemS4_modalBESValid`, `modalBESValid_of_mem_supported`,
    `modalBESValid_of_kripkeValid`.
- Appendix (`\label{Appendix}`, lines 1233–1294):
  - `\label{lem:modalaxioms}` (lines 1269–1287): `modalEntailsAt_ax1`,
    `modalEntailsAt_ax2`, `modalEntailsAt_ax3`, `modalBESEntails_ax1`, `modalBESEntails_ax2`,
    `modalBESEntails_ax3`, `modalBESValid_ax1`, `modalBESValid_ax2`, `modalBESValid_ax3`.
  - Direct Classical Hilbert Soundness (lines 1291–1293):
    `ClassicalHilbert.modalBESValid_direct`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2401_13597

variable {At : Type u}

/-! ### Minimal Logic Rules and Natural Deduction Soundness -/

/-- Reflexivity `(R)` of modal base-extension consequence: `{φ} ⊩ φ`. -/
theorem modalEntailsAt_refl (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ} φ :=
  fun _ _ h ↦ h φ (Set.mem_singleton φ)

/-- Structural weakening `(S)` of modal base-extension consequence under `Γ ⊆ Δ`. -/
theorem modalEntailsAt_weakening {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ Δ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} (hsub : Γ ⊆ Δ)
    (h : ModalEntailsAt ℜ B Γ φ) : ModalEntailsAt ℜ B Δ φ :=
  h.mono_set hsub

/-- Structural cut `(C)` for modal base-extension consequence. -/
theorem modalEntailsAt_cut {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At}
    (h₁ : ModalEntailsAt ℜ B Γ φ) (h₂ : ModalEntailsAt ℜ B (insert φ Γ) ψ) :
    ModalEntailsAt ℜ B Γ ψ :=
  fun C hBC hΓ ↦ h₂ C hBC (Set.forall_mem_insert.mpr ⟨h₁ C hBC hΓ, hΓ⟩)

/-- Implication elimination `(→E)` rule of modal base-extension consequence: `{φ → ψ, φ} ⊩ ψ`. -/
theorem modalEntailsAt_impElim (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ ψ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ.imp ψ, φ} ψ :=
  fun C _ h ↦
    (h (φ.imp ψ) (Set.mem_insert _ _)) C Set.Subset.rfl
      (h φ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Implication introduction `(→I)` rule of modal base-extension consequence. -/
theorem modalEntailsAt_impIntro {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At}
    (h : ModalEntailsAt ℜ B (insert φ Γ) ψ) : ModalEntailsAt ℜ B Γ (φ.imp ψ) :=
  fun _ hBC hΓ D hCD hDφ ↦
    h D (hBC.trans hCD)
      (Set.forall_mem_insert.mpr ⟨hDφ, fun χ hχ ↦ (hΓ χ hχ).mono hCD⟩)

/-- Derived modus ponens for modal base-extension consequence via `(S)`, `(C)`, and `(→E)`. -/
theorem modalEntailsAt_mp {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ : Set (UnimodalFormula At)} {φ ψ : UnimodalFormula At}
    (h₁ : ModalEntailsAt ℜ B Γ (φ.imp ψ)) (h₂ : ModalEntailsAt ℜ B Γ φ) :
    ModalEntailsAt ℜ B Γ ψ := by
  have hE : ModalEntailsAt ℜ B (insert φ (insert (φ.imp ψ) Γ)) ψ := by
    refine modalEntailsAt_weakening ?_ (modalEntailsAt_impElim ℜ B φ ψ)
    intro χ hχ
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hχ']
      exact Set.mem_insert _ _
  have hcut₁ : ModalEntailsAt ℜ B (insert (φ.imp ψ) Γ) ψ :=
    modalEntailsAt_cut (modalEntailsAt_weakening (Set.subset_insert _ _) h₂) hE
  exact modalEntailsAt_cut h₁ hcut₁

/-- Soundness of minimal natural deduction (`MinimalND`) with respect to `ModalEntailsAt` under an
arbitrary relation `ℜ`. -/
theorem MinimalND.modalEntailsAt {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At}
    (h : MinimalND Γ φ) {ℜ : Base At → Base At → Prop} {B : Base At} :
    ModalEntailsAt ℜ B Γ φ := by
  induction h with
  | hyp hmem =>
    exact modalEntailsAt_weakening (Set.singleton_subset_iff.mpr hmem)
      (modalEntailsAt_refl ℜ B _)
  | impIntro _ ih => exact modalEntailsAt_impIntro ih
  | impElim _ _ ih₁ ih₂ => exact modalEntailsAt_mp ih₁ ih₂

/-! ### Double-Negation Elimination and Classical Natural Deduction Soundness -/

private lemma minimalND_dne_imp (ψ χ : UnimodalFormula At) :
    MinimalND {χ.neg.neg.imp χ} ((ψ.imp χ).neg.neg.imp (ψ.imp χ)) := by
  apply MinimalND.impIntro
  apply MinimalND.impIntro
  let Γ₂ : Set (UnimodalFormula At) := insert ψ (insert (ψ.imp χ).neg.neg {χ.neg.neg.imp χ})
  have h1 : MinimalND Γ₂ (χ.neg.neg.imp χ) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine MinimalND.impElim h1 (MinimalND.impIntro ?_)
  let Γ₃ : Set (UnimodalFormula At) := insert χ.neg Γ₂
  have h2 : MinimalND Γ₃ (ψ.imp χ).neg.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  refine MinimalND.impElim h2 (MinimalND.impIntro ?_)
  let Γ₄ : Set (UnimodalFormula At) := insert (ψ.imp χ) Γ₃
  have hnχ : MinimalND Γ₄ χ.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have himp : MinimalND Γ₄ (ψ.imp χ) := .hyp (Set.mem_insert _ _)
  have hψ : MinimalND Γ₄ ψ :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact MinimalND.impElim hnχ (MinimalND.impElim himp hψ)

/-- Prawitz implication reduction: minimal logic reduces double-negation elimination for `ψ → χ`
to double-negation elimination for `χ`. -/
theorem modalValidAt_doubleNegation_imp {ℜ : Base At → Base At → Prop} {B : Base At}
    (ψ : UnimodalFormula At) {χ : UnimodalFormula At}
    (hχ : ModalValidAt ℜ B (χ.neg.neg.imp χ)) :
    ModalValidAt ℜ B ((ψ.imp χ).neg.neg.imp (ψ.imp χ)) := by
  have hent : ModalEntailsAt ℜ B {χ.neg.neg.imp χ} ((ψ.imp χ).neg.neg.imp (ψ.imp χ)) :=
    (minimalND_dne_imp ψ χ).modalEntailsAt
  exact (modalEntailsAt_singleton_iff.mp hent) B Set.Subset.rfl hχ

/-- Atomic case of double-negation elimination in modal base-extension semantics. -/
theorem modalValidAt_doubleNegation_var (ℜ : Base At → Base At → Prop) (B : Base At) (p : At) :
    ModalValidAt ℜ B ((UnimodalFormula.var p).neg.neg.imp (.var p)) := by
  rw [← propToModal_var p, ← propToModal_neg, ← propToModal_neg, ← propToModal_imp,
    modalValidAt_propToModal_iff]
  exact classicalValid_dne (.var p) B

/-- Falsum case of double-negation elimination in modal base-extension semantics. -/
theorem modalValidAt_doubleNegation_bot (ℜ : Base At → Base At → Prop) (B : Base At) :
    ModalValidAt ℜ B ((UnimodalFormula.bot : UnimodalFormula At).neg.neg.imp .bot) :=
  fun C _ hnn ↦ hnn C Set.Subset.rfl (fun _ _ hbot ↦ hbot)

/-- Necessity case of double-negation elimination under any modal relation `ℜ`, using upward
completion to a maximally-consistent base (`IsModalRelation.consistent_up`) and classical negation
behavior (`IsMaxConsistent.modalValidAt_neg_iff`). -/
theorem modalValidAt_doubleNegation_box {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ)
    (B : Base At) (ψ : UnimodalFormula At) :
    ModalValidAt ℜ B (ψ.box.neg.neg.imp ψ.box) := by
  intro C _ hnn D G hCD hDG
  by_cases hD : IsConsistent D
  · obtain ⟨D_star, hDD_star, hmax, hD_starG⟩ := hℜ.consistent_up hD hDG
    have hnn_star : ModalValidAt ℜ D_star ψ.box.neg.neg :=
      hnn.mono (hCD.trans hDD_star)
    rw [hmax.modalValidAt_neg_iff hℜ, hmax.modalValidAt_neg_iff hℜ, Classical.not_not]
      at hnn_star
    exact hnn_star D_star G Set.Subset.rfl hD_starG
  · have hDins : IsInconsistent D := not_isConsistent_iff_isInconsistent.mp hD
    exact (ModalValidAt.of_isInconsistent hℜ hDins ψ.box) D G Set.Subset.rfl hDG

/-- Double-negation elimination `¬¬φ → φ` holds at every base under any modal relation `ℜ`. -/
theorem modalValidAt_doubleNegation {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ)
    (B : Base At) (φ : UnimodalFormula At) : ModalValidAt ℜ B (φ.neg.neg.imp φ) := by
  induction φ generalizing B with
  | var p => exact modalValidAt_doubleNegation_var ℜ B p
  | bot => exact modalValidAt_doubleNegation_bot ℜ B
  | imp ψ χ _ ihχ => exact modalValidAt_doubleNegation_imp ψ (ihχ B)
  | box ψ _ => exact modalValidAt_doubleNegation_box hℜ B ψ

/-- Double-negation elimination `{¬¬φ} ⊩ φ` at any base under a modal relation `ℜ`. -/
theorem modalEntailsAt_doubleNegation {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ)
    (B : Base At) (φ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ.neg.neg} φ :=
  modalEntailsAt_singleton_iff.mpr (modalValidAt_doubleNegation hℜ B φ)

/-- Double-negation elimination holds at any base under any `γ`-modal relation `ℜ`. -/
theorem IsGammaModalRelation.modalValidAt_doubleNegation {γ : Set TableAxiom}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation γ ℜ) (B : Base At)
    (φ : UnimodalFormula At) : ModalValidAt ℜ B (φ.neg.neg.imp φ) :=
  Papers.arxiv_2401_13597.modalValidAt_doubleNegation hℜ.isModalRelation B φ

/-- Double-negation elimination holds globally in modal base-extension semantics for every `γ`. -/
theorem modalBESValid_doubleNegation (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalBESValid γ (φ.neg.neg.imp φ) :=
  fun B _ hℜ ↦ modalValidAt_doubleNegation hℜ.isModalRelation B φ

/-- Global double-negation consequence `{¬¬φ} ⊩^γ φ` for every `γ`. -/
theorem modalBESEntails_doubleNegation (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalBESEntails γ {φ.neg.neg} φ :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mpr (modalBESValid_doubleNegation γ φ)

/-- Soundness of classical natural deduction (`ClassicalND`) with respect to `ModalEntailsAt`
under any modal relation `ℜ`. -/
theorem ClassicalND.modalEntailsAt {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At}
    (h : ClassicalND Γ φ) {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ)
    {B : Base At} : ModalEntailsAt ℜ B Γ φ := by
  induction h with
  | hyp hmem =>
    exact modalEntailsAt_weakening (Set.singleton_subset_iff.mpr hmem)
      (modalEntailsAt_refl ℜ B _)
  | impIntro _ ih => exact modalEntailsAt_impIntro ih
  | impElim _ _ ih₁ ih₂ => exact modalEntailsAt_mp ih₁ ih₂
  | @botClassical Δ ψ _ ih =>
    have hnn : ModalEntailsAt ℜ B Δ ψ.neg.neg := modalEntailsAt_impIntro ih
    have hdne : ModalEntailsAt ℜ B (insert ψ.neg.neg Δ) ψ :=
      modalEntailsAt_weakening (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (modalEntailsAt_doubleNegation hℜ B ψ)
    exact modalEntailsAt_cut hnn hdne

/-- Soundness of classical Hilbert derivability (`ClassicalHilbert`) with respect to
`ModalEntailsAt`, obtained via `classicalHilbert_iff_classicalND`. -/
theorem ClassicalHilbert.modalEntailsAt {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At}
    (h : ClassicalHilbert Γ φ) {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ)
    {B : Base At} : ModalEntailsAt ℜ B Γ φ :=
  (classicalHilbert_iff_classicalND.mp h).modalEntailsAt hℜ

/-- Every theorem of `ClassicalHilbert ∅` is globally valid in modal base-extension semantics for
every `γ : Set TableAxiom`. -/
theorem ClassicalHilbert.modalBESValid {γ : Set TableAxiom} {φ : UnimodalFormula At}
    (h : ClassicalHilbert ∅ φ) : ModalBESValid γ φ :=
  fun _ _ hℜ ↦ modalEntailsAt_empty_iff.mp (h.modalEntailsAt hℜ.isModalRelation)

/-! ### Modal Axioms and Rules (`MP`, `NEC`, `K`, `T`, `4`) -/

/-- Modus ponens `(MP)` at a base `B` under any relation `ℜ`. -/
theorem ModalValidAt.mp {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ ψ : UnimodalFormula At} (h₁ : ModalValidAt ℜ B (φ.imp ψ))
    (h₂ : ModalValidAt ℜ B φ) : ModalValidAt ℜ B ψ :=
  h₁ B Set.Subset.rfl h₂

/-- Global modus ponens for modal base-extension validity `ModalBESValid γ`. -/
theorem ModalBESValid.mp {γ : Set TableAxiom} {φ ψ : UnimodalFormula At}
    (h₁ : ModalBESValid γ (φ.imp ψ)) (h₂ : ModalBESValid γ φ) : ModalBESValid γ ψ :=
  fun B ℜ hℜ ↦ (h₁ B ℜ hℜ).mp (h₂ B ℜ hℜ)

/-- Necessitation rule `(NEC)` for global modal base-extension validity `ModalBESValid γ`. -/
theorem ModalBESValid.nec {γ : Set TableAxiom} {φ : UnimodalFormula At}
    (h : ModalBESValid γ φ) : ModalBESValid γ φ.box :=
  fun _ ℜ hℜ _ D _ _ ↦ h D ℜ hℜ

/-- Distribution axiom `(K)` at any base `B`: `{□(φ → ψ)} ⊩ (□φ → □ψ)`. -/
theorem modalEntailsAt_axiomK (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ ψ : UnimodalFormula At) : ModalEntailsAt ℜ B {(φ.imp ψ).box} (φ.box.imp ψ.box) := by
  intro C _ hC D hCD hDφ E F hDE hEF
  have himp : ModalValidAt ℜ C (φ.imp ψ).box := hC _ (Set.mem_singleton _)
  exact (himp E F (hCD.trans hDE) hEF).mp (hDφ E F hDE hEF)

/-- Global distribution consequence `(K)` for every `γ : Set TableAxiom`. -/
theorem modalBESEntails_axiomK (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESEntails γ {(φ.imp ψ).box} (φ.box.imp ψ.box) :=
  fun B ℜ _ ↦ modalEntailsAt_axiomK ℜ B φ ψ

/-- Global validity of modal axiom `(K)` in `ModalBESValid γ` for every `γ : Set TableAxiom`. -/
theorem modalBESValid_axiomK (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESValid γ (((φ.imp ψ).box).imp (φ.box.imp ψ.box)) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_axiomK γ φ ψ)

/-- Reflexivity axiom `(T)` at any base `B` when `.axT ∈ γ` and `ℜ` is a `γ`-modal relation:
`{□φ} ⊩ φ`. -/
theorem modalEntailsAt_axiomT {γ : Set TableAxiom} (hT : .axT ∈ γ)
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation γ ℜ) (B : Base At)
    (φ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ.box} φ := by
  intro C _ hC
  have hbox : ModalValidAt ℜ C φ.box := hC _ (Set.mem_singleton _)
  exact hbox C C Set.Subset.rfl (hℜ.isGammaFrame .axT hT C)

/-- Global reflexivity consequence `(T)` whenever `.axT ∈ γ`. -/
theorem modalBESEntails_axiomT {γ : Set TableAxiom} (hT : .axT ∈ γ)
    (φ : UnimodalFormula At) : ModalBESEntails γ {φ.box} φ :=
  fun B _ hℜ ↦ modalEntailsAt_axiomT hT hℜ B φ

/-- Global validity of modal axiom `(T)` (`□φ → φ`) whenever `.axT ∈ γ`. -/
theorem modalBESValid_axiomT {γ : Set TableAxiom} (hT : .axT ∈ γ)
    (φ : UnimodalFormula At) : ModalBESValid γ (φ.box.imp φ) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_axiomT hT φ)

/-- Transitivity axiom `(4)` at any base `B` when `.axFour ∈ γ` and `ℜ` is a `γ`-modal relation:
`{□φ} ⊩ □□φ`. -/
theorem modalEntailsAt_axiomFour {γ : Set TableAxiom} (hFour : .axFour ∈ γ)
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation γ ℜ) (B : Base At)
    (φ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ.box} φ.box.box := by
  intro C _ hC D E hCD hDE F G hEF hFG
  have hbox : ModalValidAt ℜ C φ.box := hC _ (Set.mem_singleton _)
  by_cases hF : IsConsistent F
  · have hEG : ℜ E G := hℜ.isModalRelation.consistent_down hF hFG hEF
    have hDG : ℜ D G := hℜ.isGammaFrame .axFour hFour D E G hDE hEG
    exact hbox D G hCD hDG
  · have hGins : IsInconsistent G :=
      hℜ.isModalRelation.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hF) hFG
    exact ModalValidAt.of_isInconsistent hℜ.isModalRelation hGins φ

/-- Global transitivity consequence `(4)` whenever `.axFour ∈ γ`. -/
theorem modalBESEntails_axiomFour {γ : Set TableAxiom} (hFour : .axFour ∈ γ)
    (φ : UnimodalFormula At) : ModalBESEntails γ {φ.box} φ.box.box :=
  fun B _ hℜ ↦ modalEntailsAt_axiomFour hFour hℜ B φ

/-- Global validity of modal axiom `(4)` (`□φ → □□φ`) whenever `.axFour ∈ γ`. -/
theorem modalBESValid_axiomFour {γ : Set TableAxiom} (hFour : .axFour ∈ γ)
    (φ : UnimodalFormula At) : ModalBESValid γ (φ.box.imp φ.box.box) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_axiomFour hFour φ)

/-! ### Completeness of `K`, `KT`, `K4`, and `S4` -/

/-- Completeness of the modal Hilbert system `ModalTheorem γ` with respect to modal base-extension
validity `ModalBESValid γ` for every axiom set `γ` excluding `.axFive`. -/
theorem ModalTheorem.modalBESValid {γ : Set TableAxiom} {φ : UnimodalFormula At}
    (h : ModalTheorem γ φ) (hγ : ∀ ax ∈ γ, ax ≠ .axFive) : ModalBESValid γ φ := by
  induction h with
  | ax1 α β => exact ClassicalHilbert.modalBESValid (.ax1 α β)
  | ax2 α β δ => exact ClassicalHilbert.modalBESValid (.ax2 α β δ)
  | ax3 α β => exact ClassicalHilbert.modalBESValid (.ax3 α β)
  | axK α β => exact modalBESValid_axiomK γ α β
  | @modalAx ax χ hmem hinst =>
    cases ax with
    | axK =>
      rcases hinst with ⟨α, β, rfl⟩
      exact modalBESValid_axiomK γ α β
    | axT =>
      rcases hinst with ⟨α, rfl⟩
      exact modalBESValid_axiomT hmem α
    | axFour =>
      rcases hinst with ⟨α, rfl⟩
      exact modalBESValid_axiomFour hmem α
    | axFive => exact False.elim (hγ .axFive hmem rfl)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-- Completeness of `systemK` with respect to modal base-extension validity. -/
theorem modalTheorem_systemK_modalBESValid {φ : UnimodalFormula At}
    (h : ModalTheorem systemK φ) : ModalBESValid systemK φ :=
  h.modalBESValid fun ax hmem ↦ by
    rcases hmem with rfl
    simp

/-- Completeness of `systemKT` with respect to modal base-extension validity. -/
theorem modalTheorem_systemKT_modalBESValid {φ : UnimodalFormula At}
    (h : ModalTheorem systemKT φ) : ModalBESValid systemKT φ :=
  h.modalBESValid fun ax hmem ↦ by
    rcases hmem with rfl | rfl <;> simp

/-- Completeness of `systemK4` with respect to modal base-extension validity. -/
theorem modalTheorem_systemK4_modalBESValid {φ : UnimodalFormula At}
    (h : ModalTheorem systemK4 φ) : ModalBESValid systemK4 φ :=
  h.modalBESValid fun ax hmem ↦ by
    rcases hmem with rfl | rfl <;> simp

/-- Completeness of `systemS4` with respect to modal base-extension validity. -/
theorem modalTheorem_systemS4_modalBESValid {φ : UnimodalFormula At}
    (h : ModalTheorem systemS4 φ) : ModalBESValid systemS4 φ :=
  h.modalBESValid fun ax hmem ↦ by
    rcases hmem with rfl | rfl | rfl <;> simp

/-- Completeness of the four supported normal modal systems `K`, `KT`, `K4`, and `S4` with
respect to modal base-extension validity. -/
theorem modalBESValid_of_mem_supported {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (h : ModalTheorem γ φ) : ModalBESValid γ φ := by
  rcases hγ with rfl | rfl | rfl | rfl
  · exact modalTheorem_systemK_modalBESValid h
  · exact modalTheorem_systemKT_modalBESValid h
  · exact modalTheorem_systemK4_modalBESValid h
  · exact modalTheorem_systemS4_modalBESValid h

/-- Every formula valid in `γ`-Kripke models (when `.axFive ∉ γ`) is globally valid in modal
base-extension semantics for `γ`. -/
theorem modalBESValid_of_kripkeValid {γ : Set TableAxiom} (hγ : ∀ ax ∈ γ, ax ≠ .axFive)
    {φ : UnimodalFormula At} (h : KripkeValid γ φ) : ModalBESValid γ φ :=
  ((modalTheorem_iff_kripkeValid γ φ).mpr h).modalBESValid hγ

/-! ### Appendix Direct Classical Hilbert Soundness Route and Non-Vacuity -/

/-- Appendix classical Hilbert axiom `(1)` in modal base-extension consequence: `{φ} ⊩ ψ → φ`. -/
theorem modalEntailsAt_ax1 (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ ψ : UnimodalFormula At) : ModalEntailsAt ℜ B {φ} (ψ.imp φ) :=
  fun _ _ hC _ hCD _ ↦ (hC φ (Set.mem_singleton φ)).mono hCD

/-- Appendix classical Hilbert axiom `(2)` in modal base-extension consequence:
`{φ → (ψ → χ)} ⊩ (φ → ψ) → (φ → χ)`. -/
theorem modalEntailsAt_ax2 (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ ψ χ : UnimodalFormula At) :
    ModalEntailsAt ℜ B {φ.imp (ψ.imp χ)} ((φ.imp ψ).imp (φ.imp χ)) := by
  intro C _ hC D hCD hD E hDE hE
  have h1 : ModalValidAt ℜ E (φ.imp (ψ.imp χ)) :=
    (hC _ (Set.mem_singleton _)).mono (hCD.trans hDE)
  have h2 : ModalValidAt ℜ E (φ.imp ψ) := hD.mono hDE
  exact (h1.mp hE).mp (h2.mp hE)

/-- Appendix classical Hilbert axiom `(3)` in modal base-extension consequence under any modal
relation `ℜ`, proved via `IsModalRelation.exists_isMaxConsistent_superset_not_modalValidAt` and
`IsMaxConsistent.modalValidAt_or_neg`. -/
theorem modalEntailsAt_ax3 {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ) (B : Base At)
    (φ ψ : UnimodalFormula At) :
    ModalEntailsAt ℜ B {φ.neg.imp ψ.neg} (ψ.imp φ) := by
  intro C _ hC D hCD hDψ
  have hContra : ModalValidAt ℜ C (φ.neg.imp ψ.neg) := hC _ (Set.mem_singleton _)
  by_contra hnotφ
  obtain ⟨D_star, hDD_star, hmax, hnotφ_star⟩ :=
    hℜ.exists_isMaxConsistent_superset_not_modalValidAt hnotφ
  rcases hmax.modalValidAt_or_neg hℜ φ with hφ_star | hnegφ_star
  · exact hnotφ_star hφ_star
  · have hbot_star : ModalValidAt ℜ D_star .bot :=
      ((hContra.mono (hCD.trans hDD_star)).mp hnegφ_star).mp (hDψ.mono hDD_star)
    exact hmax.not_modalValidAt_bot ℜ hbot_star

/-- Global consequence form of classical Hilbert axiom `(1)`. -/
theorem modalBESEntails_ax1 (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESEntails γ {φ} (ψ.imp φ) :=
  fun B ℜ _ ↦ modalEntailsAt_ax1 ℜ B φ ψ

/-- Global consequence form of classical Hilbert axiom `(2)`. -/
theorem modalBESEntails_ax2 (γ : Set TableAxiom) (φ ψ χ : UnimodalFormula At) :
    ModalBESEntails γ {φ.imp (ψ.imp χ)} ((φ.imp ψ).imp (φ.imp χ)) :=
  fun B ℜ _ ↦ modalEntailsAt_ax2 ℜ B φ ψ χ

/-- Global consequence form of classical Hilbert axiom `(3)`. -/
theorem modalBESEntails_ax3 (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESEntails γ {φ.neg.imp ψ.neg} (ψ.imp φ) :=
  fun B _ hℜ ↦ modalEntailsAt_ax3 hℜ.isModalRelation B φ ψ

/-- Global validity of classical Hilbert axiom `(1)` in modal base-extension semantics. -/
theorem modalBESValid_ax1 (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESValid γ (φ.imp (ψ.imp φ)) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_ax1 γ φ ψ)

/-- Global validity of classical Hilbert axiom `(2)` in modal base-extension semantics. -/
theorem modalBESValid_ax2 (γ : Set TableAxiom) (φ ψ χ : UnimodalFormula At) :
    ModalBESValid γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_ax2 γ φ ψ χ)

/-- Global validity of classical Hilbert axiom `(3)` in modal base-extension semantics. -/
theorem modalBESValid_ax3 (γ : Set TableAxiom) (φ ψ : UnimodalFormula At) :
    ModalBESValid γ ((φ.neg.imp ψ.neg).imp (ψ.imp φ)) :=
  modalBESEntails_singleton_iff_modalBESValid_imp.mp (modalBESEntails_ax3 γ φ ψ)

/-- Direct proof of the Appendix classical Hilbert soundness lemma using `modalBESValid_ax1`,
`modalBESValid_ax2`, `modalBESValid_ax3`, and `ModalBESValid.mp` without routing through
natural deduction. -/
theorem ClassicalHilbert.modalBESValid_direct {γ : Set TableAxiom} {φ : UnimodalFormula At}
    (h : ClassicalHilbert ∅ φ) : ModalBESValid γ φ := by
  induction h with
  | hyp hmem => exact False.elim hmem
  | ax1 α β => exact modalBESValid_ax1 γ α β
  | ax2 α β δ => exact modalBESValid_ax2 γ α β δ
  | ax3 α β => exact modalBESValid_ax3 γ α β
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Non-vacuity check: the reflexivity schema `□φ → φ` is valid in modal base-extension
semantics for `systemS4` (with `totalConsistentModalRel` witnessing non-empty `S4`-relations). -/
theorem modalBESValid_systemS4_axiomT (φ : UnimodalFormula At) :
    ModalBESValid systemS4 (φ.box.imp φ) :=
  modalTheorem_systemS4_modalBESValid (.axT_of_mem (Or.inr (Or.inl rfl)) φ)

end Papers.arxiv_2401_13597
