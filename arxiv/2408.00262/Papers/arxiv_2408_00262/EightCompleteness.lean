module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, Ian Shillito, Ranald
   Clouston, "Semantical Analysis of Intuitionistic Modal Logics between CK and IK",
   arXiv:2408.00262 (v1), https://arxiv.org/abs/2408.00262v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00262.CanonicalCK
public import Papers.arxiv_2408_00262.Correspondence
public import Papers.arxiv_2408_00262.CanonicalExtensions

/-!
# Eight Strong Completeness Results Between $\mathsf{CK}$ and $\mathsf{IK}$

Formalization of the prime-theory canonical model and the eight soundness and strong completeness
theorems in Section VI (`\label{sec:eight}`, lines 1389–1415 and 1698–1784) of Jim de Groot,
Ian Shillito, and Ranald Clouston, *"Semantical Analysis of Intuitionistic Modal Logics between CK
and IK"*, `arXiv:2408.00262v1` (`LICS2025-revision.tex`). The
prime-theory canonical frame `theoryFrame Ax` and its truth and confluence lemmas are stated over
an arbitrary axiom set `Ax : Set (IntModalFormula P)` so that extensions with axioms outside
$\{\mathsf{N}_\Diamond, \mathsf{C}_\Diamond, \mathsf{I}_{\Diamond\Box}\}$ (such as
$\mathsf{N}_{\Diamond\Box}$) can reuse them directly. All declarations are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Case 1 ($\mathsf{WK}$ on the unpruned canonical segment frame)**:
  - `satisfiesNdCorr_canonicalSegmentFrame`: when `axNdFormula ∈ Ax`, `canonicalSegmentFrame Ax`
    satisfies `SatisfiesNdCorr`.
  - `wk_strong_completeness`, `wk_sound_and_strongly_complete`: soundness and strong completeness
    of $\mathsf{WK} = \mathsf{CK} \oplus \mathsf{N}_\Diamond$ over `SatisfiesNdCorr` frames.
- **Case 4 (Prime-theory canonical model $\mathfrak{M}_{th}$)**:
  - `theoryFrame`, `theoryValuation`: canonical $\mathsf{CK}$-frame $\mathfrak{X}_{th}$ and
    valuation $\mathfrak{M}_{th}$ whose worlds are prime theories `PrimeTheory Ax`.
  - `theoryFrame_satisfiesCdStrong`, `satisfiesCdSuff_theoryFrame`,
    `theoryFrame_satisfiesIdbWeak`, `satisfiesIdbSuff_theoryFrame`,
    `theoryFrame_satisfiesNdSuff`: verification of $(\mathrm{C}_\Diamond\text{-strong})$,
    $(\mathrm{I}_{\Diamond\Box}\text{-weak})$, $(\mathrm{C}_\Diamond\text{-suff})$,
    $(\mathrm{I}_{\Diamond\Box}\text{-suff})$, and $(\mathrm{N}_\Diamond\text{-suff})$ on
    `theoryFrame Ax`.
  - `theory_truth_lemma`, `validInConseq_theoryModel_iff`, `theory_strong_completeness`,
    `theory_sound_and_strongly_complete`: Truth Lemma and general completeness for
    $\mathfrak{M}_{th}$ when `axCdFormula p q ∈ Ax` and `axIdbFormula p q ∈ Ax` (`p ≠ q`).
- **Unified eight-logic completeness theorems and concrete specializations**:
  - `SatisfiesEightCompletenessCond`, `satisfiesEightCompletenessCond_iff_except`: frame-class
    predicate assigning $(\mathsf{A}\text{-suff})$ to each $\mathsf{A} \in \mathsf{Ax}$ except on
    $\{\mathsf{N}_\Diamond\}$ and $\{\mathsf{N}_\Diamond, \mathsf{C}_\Diamond\}$, where
    $(\mathrm{N}_\Diamond\text{-corr})$ replaces $(\mathrm{N}_\Diamond\text{-suff})$.
  - `strong_compl_for_Ax`, `strong_compl_for_Ax_ulift`: soundness and strong completeness of
    $\mathsf{CK} \oplus \mathsf{Ax}$ across all subsets
    $\mathsf{Ax} \subseteq \{\mathsf{N}_\Diamond, \mathsf{C}_\Diamond,
    \mathsf{I}_{\Diamond\Box}\}$.
  - `corr_strong_compl_for_Ax`, `corr_strong_compl_for_Ax_ulift`: soundness and strong
    completeness of $\mathsf{CK} \oplus \mathsf{Ax}$ with respect to exact correspondence frame
    conditions $(\mathsf{A}\text{-corr})$.
  - `ckCd_sound_and_strongly_complete_corr`, `ckCdNd_sound_and_strongly_complete_suff`,
    `ckCdNd_sound_and_strongly_complete_corr`, `ckIdbNd_sound_and_strongly_complete_suff`,
    `ckIdbNd_sound_and_strongly_complete_corr`, `ckCdIdb_sound_and_strongly_complete_suff`,
    `ckCdIdb_sound_and_strongly_complete_standard`, `ckCdIdb_sound_and_strongly_complete_corr`,
    `ik_sound_and_strongly_complete_suff`, `ik_sound_and_strongly_complete_standard`,
    `ik_sound_and_strongly_complete_corr`: explicit named completeness results for the concrete
    extensions between $\mathsf{CK}$ and $\mathsf{IK}$.

## Source correspondence

- Source file: `LICS2025-revision.tex` (`arXiv:2408.00262v1`).
- Section VI (`\label{sec:eight}`, lines 1389–1415 and 1698–1784):
  - Theorem `\label{thm:strong_compl_for_Ax}` (lines 1399–1406 and 1700–1758):
    `SatisfiesEightCompletenessCond`, `satisfiesEightCompletenessCond_iff_except`,
    `eight_strong_completeness`, `strong_compl_for_Ax`, `strong_compl_for_Ax_ulift`.
  - Case 1 (`\mathsf{WK}` canonical segment frame, lines 1720–1725):
    `satisfiesNdCorr_canonicalSegmentFrame`, `wk_strong_completeness`,
    `wk_sound_and_strongly_complete`.
  - Case 4 (prime-theory canonical frame $\mathfrak{X}_{th}$, lines 1742–1758):
    `theoryFrame`, `theoryValuation`, `theoryFrame_satisfiesCdStrong`,
    `theoryFrame_satisfiesIdbWeak`, `satisfiesCdSuff_theoryFrame`,
    `satisfiesIdbSuff_theoryFrame`, `theoryFrame_satisfiesNdSuff`, `theory_truth_lemma`,
    `validInConseq_theoryModel_iff`, `theory_strong_completeness`,
    `theory_sound_and_strongly_complete`.
  - Corollary `\label{cor:corr_strong_compl_for_Ax}` (lines 1762–1783):
    `corr_strong_compl_for_Ax`, `corr_strong_compl_for_Ax_ulift`, and concrete specializations for
    $\mathsf{CK} \oplus \mathsf{C}_\Diamond$,
    $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{C}_\Diamond$,
    $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$,
    $\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$, and $\mathsf{IK}$.
-/

public section

namespace Papers.arxiv_2408_00262

open PaperLib.IntuitionisticModal

universe u v w w₁ w₂

/-! ### Case 1: $\mathsf{WK}$ on the Canonical Segment Frame -/

section CaseOneWK
variable {P : Type u}

/-- When `axNdFormula ∈ Ax`, the unpruned canonical segment frame `canonicalSegmentFrame Ax`
satisfies `SatisfiesNdCorr`. -/
theorem satisfiesNdCorr_canonicalSegmentFrame {Ax : Set (IntModalFormula P)}
    (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    SatisfiesNdCorr (canonicalSegmentFrame Ax) := by
  rw [satisfiesNdCorr_iff]
  intro S hS
  by_contra hSne
  rw [canonicalSegmentFrame_expl, Segment.eq_expl_iff_bot_mem] at hSne
  have hax : IntModalFormula.axNdFormula ∈ S.head :=
    S.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNd))
  rw [IntModalFormula.axNdFormula_def] at hax
  have hdia_bot : (IntModalFormula.bot : IntModalFormula P).dia ∉ S.head :=
    fun hd ↦ hSne (S.head.mp_mem hax hd)
  obtain ⟨S', hhead, havoid⟩ := exists_segment_avoiding S.head hdia_bot
  have hle : (canonicalSegmentFrame Ax).le S S' := by
    rw [canonicalSegmentFrame_le, hhead]
  have hrel := hS S' hle
  rw [canonicalSegmentFrame_expl, canonicalSegmentFrame_rel, Segment.expl_head] at hrel
  exact havoid (PrimeTheory.topTheory Ax) hrel (bot_mem_topTheory Ax)

/-- Strong completeness of $\mathsf{WK} = \mathsf{CK} \oplus \mathsf{N}_\Diamond$ over frames
satisfying `SatisfiesNdCorr`. -/
theorem wk_strong_completeness {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesNdCorr F) Γ φ) :
    CKDerives ({IntModalFormula.axNdFormula} : Set (IntModalFormula P)) Γ φ :=
  general_strong_completeness
    (satisfiesNdCorr_canonicalSegmentFrame (Set.mem_singleton _)) hEnt

/-- **Soundness and Strong Completeness of $\mathsf{WK} = \mathsf{CK} \oplus
\mathsf{N}_\Diamond$** with respect to the class of frames satisfying `SatisfiesNdCorr`. -/
theorem wk_sound_and_strongly_complete {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula} : Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesNdCorr F) Γ φ := by
  refine general_sound_and_strongly_complete
    (satisfiesNdCorr_canonicalSegmentFrame (Set.mem_singleton _)) ?_
  intro _ F hF α hα
  rw [Set.mem_singleton_iff.mp hα]
  exact correspond_Nd.mpr hF

end CaseOneWK

/-! ### Case 4: Prime-Theory Canonical Model $\mathfrak{M}_{th}$ -/

section TheoryCanonicalModel
variable {P : Type u}

/-- Prime-theory canonical $\mathsf{CK}$-frame $\mathfrak{X}_{th}$ on `PrimeTheory Ax`, ordered by
set inclusion `Γ ⊆ Δ`, with exploding world `PrimeTheory.topTheory Ax` and modal accessibility
`Γ R Δ ↔ □⁻¹(Γ) ⊆ Δ ∧ ◇(Δ) ⊆ Γ`. -/
def theoryFrame (Ax : Set (IntModalFormula P)) : CKFrame (PrimeTheory Ax) where
  le Γ Δ := (Γ : Set (IntModalFormula P)) ⊆ Δ
  le_refl _ := Set.Subset.rfl
  le_trans h₁ h₂ := h₁.trans h₂
  expl := PrimeTheory.topTheory Ax
  eq_of_expl_le := fun {_} hle ↦
    PrimeTheory.eq_topTheory_iff_bot_mem.mpr (hle (bot_mem_topTheory Ax))
  rel Γ Δ := (∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ) ∧
    (∀ φ : IntModalFormula P, φ ∈ Δ → φ.dia ∈ Γ)
  rel_expl_iff := fun {Δ} ↦ by
    refine ⟨fun h ↦ PrimeTheory.eq_topTheory_iff_bot_mem.mpr
      (h.1 IntModalFormula.bot (PrimeTheory.mem_topTheory _)), ?_⟩
    rintro rfl
    exact ⟨fun _ _ ↦ PrimeTheory.mem_topTheory _, fun _ _ ↦ PrimeTheory.mem_topTheory _⟩

/-- Intuitionistic order on `theoryFrame Ax` is theory inclusion. -/
@[simp, grind =] theorem theoryFrame_le (Ax : Set (IntModalFormula P))
    (Γ Δ : PrimeTheory Ax) :
    (theoryFrame Ax).le Γ Δ ↔ (Γ : Set (IntModalFormula P)) ⊆ Δ := by rfl

/-- Exploding world of `theoryFrame Ax`. -/
@[simp, grind =] theorem theoryFrame_expl (Ax : Set (IntModalFormula P)) :
    (theoryFrame Ax).expl = PrimeTheory.topTheory Ax := by rfl

/-- Modal accessibility on `theoryFrame Ax`. -/
@[simp, grind =] theorem theoryFrame_rel (Ax : Set (IntModalFormula P))
    (Γ Δ : PrimeTheory Ax) :
    (theoryFrame Ax).rel Γ Δ ↔
      (∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ) ∧
        (∀ φ : IntModalFormula P, φ ∈ Δ → φ.dia ∈ Γ) := by rfl

/-- Modal accessibility `(theoryFrame Ax).rel Γ Δ` coincides with `Δ ∈ aTail Γ`. -/
theorem theoryFrame_rel_iff_mem_aTail {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax} :
    (theoryFrame Ax).rel Γ Δ ↔ Δ ∈ aTail Γ := by
  rw [theoryFrame_rel, mem_aTail_iff]

/-- Canonical valuation $V(p) = \{\Gamma \in \mathrm{PrimeTheory} \mid p \in \Gamma\}$ on
`theoryFrame Ax`, forming the model $\mathfrak{M}_{th}$. -/
def theoryValuation (Ax : Set (IntModalFormula P)) : CKValuation P (theoryFrame Ax) where
  val p := {Γ : PrimeTheory Ax | IntModalFormula.var p ∈ Γ}
  val_upper _ := fun {_ _} hle hp ↦ hle hp
  expl_mem _ := by simp [theoryFrame_expl]

/-- Underlying set assigned to `p` by `theoryValuation Ax`. -/
theorem theoryValuation_apply (Ax : Set (IntModalFormula P)) (p : P) :
    theoryValuation Ax p = {Γ : PrimeTheory Ax | IntModalFormula.var p ∈ Γ} := by rfl

/-- Membership characterization for `theoryValuation Ax`. -/
@[simp, grind =] theorem mem_theoryValuation_iff (Ax : Set (IntModalFormula P)) (p : P)
    (Γ : PrimeTheory Ax) :
    Γ ∈ theoryValuation Ax p ↔ IntModalFormula.var p ∈ Γ := by rfl

/-- When `axCdFormula p q ∈ Ax` (`p ≠ q`), `theoryFrame Ax` satisfies standard forward confluence
`CKFrame.SatisfiesCdStrong`. -/
theorem theoryFrame_satisfiesCdStrong {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) :
    (theoryFrame Ax).SatisfiesCdStrong := by
  rw [CKFrame.satisfiesCdStrong_iff]
  intro Γ Γ' Δ hle hrel
  rw [theoryFrame_le] at hle
  rw [theoryFrame_rel_iff_mem_aTail] at hrel
  obtain ⟨Δ', hΔ'A, hsub⟩ := exists_mem_aTail_superset hpq hCd hle hrel
  exact ⟨Δ', theoryFrame_rel_iff_mem_aTail.mpr hΔ'A, hsub⟩

/-- When `axCdFormula p q ∈ Ax` (`p ≠ q`), `theoryFrame Ax` satisfies `SatisfiesCdSuff`. -/
theorem satisfiesCdSuff_theoryFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) :
    SatisfiesCdSuff (theoryFrame Ax) :=
  satisfiesCdSuff_of_cdStrong (theoryFrame_satisfiesCdStrong hpq hCd)

/-- When `axIdbFormula p q ∈ Ax` (`p ≠ q`), `theoryFrame Ax` satisfies standard Fischer Servi
backward confluence `CKFrame.SatisfiesIdbWeak`. -/
theorem theoryFrame_satisfiesIdbWeak {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) :
    (theoryFrame Ax).SatisfiesIdbWeak := by
  rw [CKFrame.satisfiesIdbWeak_iff]
  intro Γ Δ Δ' hrel hle
  by_cases htop : Δ' = PrimeTheory.topTheory Ax
  · subst htop
    refine ⟨PrimeTheory.topTheory Ax, fun _ _ ↦ PrimeTheory.mem_topTheory _, ?_⟩
    rw [← theoryFrame_expl Ax]
    exact (theoryFrame Ax).rel_expl_self
  · have hbot : IntModalFormula.bot ∉ Δ' := mt PrimeTheory.eq_topTheory_iff_bot_mem.mpr htop
    rw [theoryFrame_rel] at hrel
    rw [theoryFrame_le] at hle
    have hbox : IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ' :=
      fun φ hφ ↦ hle (hrel.1 φ hφ)
    obtain ⟨Θ, hΓΘ, hΔ'A⟩ :=
      exists_primeTheory_superset_aTail_of_boxPreimage_subset hpq hIdb hbot hbox
    exact ⟨Θ, hΓΘ, theoryFrame_rel_iff_mem_aTail.mpr hΔ'A⟩

/-- When both `axCdFormula p q ∈ Ax` and `axIdbFormula p q ∈ Ax` (`p ≠ q`), `theoryFrame Ax`
satisfies `SatisfiesIdbSuff`. -/
theorem satisfiesIdbSuff_theoryFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) :
    SatisfiesIdbSuff (theoryFrame Ax) :=
  satisfiesIdbSuff_of_idbWeak_of_cdStrong
    (theoryFrame_satisfiesCdStrong hpq hCd) (theoryFrame_satisfiesIdbWeak hpq hIdb)

/-- When `axNdFormula ∈ Ax`, `theoryFrame Ax` satisfies `CKFrame.SatisfiesNdSuff`. -/
theorem theoryFrame_satisfiesNdSuff {Ax : Set (IntModalFormula P)}
    (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    (theoryFrame Ax).SatisfiesNdSuff := by
  rw [CKFrame.satisfiesNdSuff_iff]
  intro Γ hrel
  rw [theoryFrame_expl, theoryFrame_rel_iff_mem_aTail, topTheory_mem_aTail_iff] at hrel
  have hax : IntModalFormula.axNdFormula ∈ Γ :=
    Γ.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNd))
  rw [IntModalFormula.axNdFormula_def] at hax
  rw [theoryFrame_expl, PrimeTheory.eq_topTheory_iff_bot_mem]
  exact Γ.mp_mem hax hrel

/-- **Theory Truth Lemma**: when `axCdFormula p q ∈ Ax` and `axIdbFormula p q ∈ Ax` (`p ≠ q`), a
prime theory `Γ` forces `φ` in $\mathfrak{M}_{th}$ if and only if `φ ∈ Γ`. -/
theorem theory_truth_lemma {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax)
    (Γ : PrimeTheory Ax) (φ : IntModalFormula P) :
    IntModalFormula.CKForces (theoryFrame Ax) (theoryValuation Ax) Γ φ ↔ φ ∈ Γ := by
  induction φ generalizing Γ with
  | var r => simp
  | bot =>
    rw [IntModalFormula.ckForces_bot, theoryFrame_expl, PrimeTheory.eq_topTheory_iff_bot_mem]
  | and ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_and, ih₁ Γ, ih₂ Γ, PrimeTheory.and_mem_iff]
  | or ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_or, ih₁ Γ, ih₂ Γ, PrimeTheory.or_mem_iff]
  | imp ψ χ ih₁ ih₂ =>
    rw [IntModalFormula.ckForces_imp]
    refine ⟨fun h ↦ ?_, fun himp Γ' hle hψ ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Γ', hsub, hψ, hχ⟩ :=
        (PrimeTheory.not_imp_mem_iff_exists_primeTheory Γ ψ χ).mp hnot
      exact hχ ((ih₂ Γ').mp (h hsub ((ih₁ Γ').mpr hψ)))
    · rw [theoryFrame_le] at hle
      exact (ih₂ Γ').mpr (Γ'.mp_mem (hle himp) ((ih₁ Γ').mp hψ))
  | box ψ ih =>
    rw [IntModalFormula.ckForces_box]
    refine ⟨fun h ↦ ?_, fun hbox Γ' Δ hle hrel ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ₀, hsub, hψ⟩ :=
        lindenbaum_singleton (not_derives_boxPreimage_of_box_not_mem hnot)
      have hbotΔ₀ : IntModalFormula.bot ∉ Δ₀ := fun hb ↦
        hψ (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _)
      obtain ⟨Γ', hΓΓ', hΔ₀A⟩ :=
        exists_primeTheory_superset_aTail_of_boxPreimage_subset hpq hIdb hbotΔ₀ hsub
      exact hψ ((ih Δ₀).mp (h hΓΓ' (theoryFrame_rel_iff_mem_aTail.mpr hΔ₀A)))
    · rw [theoryFrame_le] at hle; rw [theoryFrame_rel] at hrel
      exact (ih Δ).mpr (hrel.1 ψ (hle hbox))
  | dia ψ ih =>
    rw [IntModalFormula.ckForces_dia]
    refine ⟨fun h ↦ ?_, fun hdia Γ' hle ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, hrel, hΔ⟩ := h ((theoryFrame Ax).le_refl Γ)
      rw [theoryFrame_rel] at hrel
      exact hnot (hrel.2 ψ ((ih Δ).mp hΔ))
    · rw [theoryFrame_le] at hle
      obtain ⟨Δ, hΔA, hψΔ⟩ := aTail_diamwitness hpq hCd Γ' (hle hdia)
      exact ⟨Δ, theoryFrame_rel_iff_mem_aTail.mpr hΔA, (ih Δ).mpr hψΔ⟩

/-- Consecution characterization in $\mathfrak{M}_{th}$ when `axCdFormula p q ∈ Ax` and
`axIdbFormula p q ∈ Ax` (`p ≠ q`). -/
theorem validInConseq_theoryModel_iff {Ax Γ : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) {φ : IntModalFormula P} :
    IntModalFormula.ValidInConseq (theoryFrame Ax) (theoryValuation Ax) Γ φ ↔
      CKDerives Ax Γ φ := by
  rw [IntModalFormula.validInConseq_iff]
  refine ⟨fun hval ↦ ?_, fun hder Δ hΓ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨Γ', hsub, hφ⟩ := lindenbaum_singleton hnot
    have hΓ'φ := hval Γ' fun ψ hψ ↦ (theory_truth_lemma hpq hCd hIdb Γ' ψ).mpr (hsub hψ)
    exact hφ ((theory_truth_lemma hpq hCd hIdb Γ' φ).mp hΓ'φ)
  · refine (theory_truth_lemma hpq hCd hIdb Δ φ).mpr (Δ.closed (hder.mono fun ψ hψ ↦ ?_))
    exact (theory_truth_lemma hpq hCd hIdb Δ ψ).mp (hΓ ψ hψ)

/-- Strong completeness via `theoryFrame Ax` for any frame class `FClass` containing it. -/
theorem theory_strong_completeness {Ax Γ : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (theoryFrame Ax))
    (hEnt : IntModalFormula.CKEntails.{u, u} FClass Γ φ) :
    CKDerives Ax Γ φ :=
  (validInConseq_theoryModel_iff hpq hCd hIdb).mp
    (hEnt (theoryFrame Ax) hCanon (theoryValuation Ax))

/-- Soundness and strong completeness via `theoryFrame Ax`. -/
theorem theory_sound_and_strongly_complete {Ax Γ : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (theoryFrame Ax))
    (hValid : ∀ {W : Type u} (F : CKFrame W),
      FClass F → IntModalFormula.ValidOnFrameAxioms F Ax) :
    CKDerives Ax Γ φ ↔ IntModalFormula.CKEntails.{u, u} FClass Γ φ :=
  ⟨ckAx_soundness hValid, theory_strong_completeness hpq hCd hIdb hCanon⟩

end TheoryCanonicalModel

/-! ### Eight Soundness and Strong Completeness Results -/

section EightLogics
variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Frame-condition assignment for $\mathsf{CK} \oplus \mathsf{Ax}$ across subsets
$\mathsf{Ax} \subseteq \{\mathsf{N}_\Diamond, \mathsf{C}_\Diamond, \mathsf{I}_{\Diamond\Box}\}$:
requires $(\mathsf{A}\text{-suff})$ for each $\mathsf{A} \in \mathsf{Ax}$, except when
$\mathsf{N}_\Diamond \in \mathsf{Ax}$ and $\mathsf{I}_{\Diamond\Box} \notin \mathsf{Ax}$ (i.e.,
$\mathsf{Ax} = \{\mathsf{N}_\Diamond\}$ or $\mathsf{Ax} = \{\mathsf{N}_\Diamond,
\mathsf{C}_\Diamond\}$), where $(\mathrm{N}_\Diamond\text{-corr})$ replaces
$(\mathrm{N}_\Diamond\text{-suff})$. -/
def SatisfiesEightCompletenessCond (p q : P) (Ax : Set (IntModalFormula P))
    (F : CKFrame W) : Prop :=
  ((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∉ Ax) →
      SatisfiesNdCorr F) ∧
    ((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∈ Ax) →
      F.SatisfiesNdSuff) ∧
    (IntModalFormula.axCdFormula p q ∈ Ax → SatisfiesCdSuff F) ∧
    (IntModalFormula.axIdbFormula p q ∈ Ax → SatisfiesIdbSuff F)

/-- Definitional expansion of `SatisfiesEightCompletenessCond`. -/
theorem satisfiesEightCompletenessCond_def (p q : P) (Ax : Set (IntModalFormula P))
    (F : CKFrame W) :
    SatisfiesEightCompletenessCond p q Ax F =
      (((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∉ Ax) →
          SatisfiesNdCorr F) ∧
        ((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∈ Ax) →
          F.SatisfiesNdSuff) ∧
        (IntModalFormula.axCdFormula p q ∈ Ax → SatisfiesCdSuff F) ∧
        (IntModalFormula.axIdbFormula p q ∈ Ax → SatisfiesIdbSuff F)) := by rfl

/-- Characterization of `SatisfiesEightCompletenessCond`. -/
@[grind =] theorem satisfiesEightCompletenessCond_iff {p q : P}
    {Ax : Set (IntModalFormula P)} {F : CKFrame W} :
    SatisfiesEightCompletenessCond p q Ax F ↔
      ((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∉ Ax) →
          SatisfiesNdCorr F) ∧
        ((IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∈ Ax) →
          F.SatisfiesNdSuff) ∧
        (IntModalFormula.axCdFormula p q ∈ Ax → SatisfiesCdSuff F) ∧
        (IntModalFormula.axIdbFormula p q ∈ Ax → SatisfiesIdbSuff F) := by rfl

/-- Equivalence invariance of `SatisfiesEightCompletenessCond`. -/
@[simp, grind =] theorem satisfiesEightCompletenessCond_mapEquiv_iff (p q : P)
    (Ax : Set (IntModalFormula P)) (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    SatisfiesEightCompletenessCond p q Ax (F.mapEquiv e) ↔
      SatisfiesEightCompletenessCond p q Ax F := by
  simp only [satisfiesEightCompletenessCond_def, satisfiesNdCorr_mapEquiv_iff,
    CKFrame.satisfiesNdSuff_mapEquiv_iff, satisfiesCdSuff_mapEquiv_iff,
    satisfiesIdbSuff_mapEquiv_iff]

/-- Universe-lifting invariance of `SatisfiesEightCompletenessCond`. -/
@[simp, grind =] theorem satisfiesEightCompletenessCond_ulift_iff (p q : P)
    (Ax : Set (IntModalFormula P)) (F : CKFrame W) :
    SatisfiesEightCompletenessCond p q Ax (CKFrame.ulift.{v} F) ↔
      SatisfiesEightCompletenessCond p q Ax F := by
  rw [CKFrame.ulift_eq_mapEquiv, satisfiesEightCompletenessCond_mapEquiv_iff]

/-- For every subset `Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}`, the condition
`SatisfiesEightCompletenessCond p q Ax F` is equivalent to requiring `(A-suff)` for all `A ∈ Ax`
except when `Ax = {axNdFormula}` or `Ax = {axNdFormula, axCdFormula p q}`, where `SatisfiesNdCorr`
replaces `CKFrame.SatisfiesNdSuff`. -/
theorem satisfiesEightCompletenessCond_iff_except {p q : P} {Ax : Set (IntModalFormula P)}
    {F : CKFrame W}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    SatisfiesEightCompletenessCond p q Ax F ↔
      (((Ax = {IntModalFormula.axNdFormula} ∨
          Ax = {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q}) ∧
          SatisfiesNdCorr F ∧
          ∀ A ∈ Ax, A ≠ IntModalFormula.axNdFormula → SatisfiesThreeAxiomSuff p q A F) ∨
        (Ax ≠ {IntModalFormula.axNdFormula} ∧
          Ax ≠ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q} ∧
          ∀ A ∈ Ax, SatisfiesThreeAxiomSuff p q A F)) := by
  classical
  have hexcept_iff :
      (IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∉ Ax) ↔
        (Ax = {IntModalFormula.axNdFormula} ∨
          Ax = {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q}) := by
    refine ⟨fun ⟨hNd, hnIdb⟩ ↦ ?_, ?_⟩
    · by_cases hCd : IntModalFormula.axCdFormula p q ∈ Ax
      · refine Or.inr (Set.Subset.antisymm (fun A hA ↦ ?_) ?_)
        · rcases hAx hA with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hnIdb hA)
        · rintro A (rfl | rfl) <;> assumption
      · refine Or.inl (Set.Subset.antisymm (fun A hA ↦ ?_) (Set.singleton_subset_iff.mpr hNd))
        rcases hAx hA with rfl | rfl | rfl
        · rfl
        · exact False.elim (hCd hA)
        · exact False.elim (hnIdb hA)
    · rintro (rfl | rfl)
      · exact ⟨Set.mem_singleton _, fun h ↦
          axNdFormula_ne_axIdbFormula p q (Set.mem_singleton_iff.mp h).symm⟩
      · refine ⟨Or.inl rfl, fun h ↦ ?_⟩
        rcases h with h₁ | h₂
        · exact axNdFormula_ne_axIdbFormula p q h₁.symm
        · exact axCdFormula_ne_axIdbFormula p q (Set.mem_singleton_iff.mp h₂).symm
  rw [satisfiesEightCompletenessCond_iff]
  by_cases hex : IntModalFormula.axNdFormula ∈ Ax ∧ IntModalFormula.axIdbFormula p q ∉ Ax
  · have hor := hexcept_iff.mp hex
    refine ⟨fun ⟨h₁, _, h₃, h₄⟩ ↦ Or.inl ⟨hor, h₁ hex, fun A hA hne ↦ ?_⟩, ?_⟩
    · rcases hAx hA with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact (satisfiesThreeAxiomSuff_axCd p q F).mpr (h₃ hA)
      · exact (satisfiesThreeAxiomSuff_axIdb p q F).mpr (h₄ hA)
    · rintro (⟨_, hcorr, hrest⟩ | ⟨hne₁, hne₂, _⟩)
      · refine ⟨fun _ ↦ hcorr, fun h ↦ False.elim (hex.2 h.2), fun hCd ↦ ?_,
          fun hIdb ↦ False.elim (hex.2 hIdb)⟩
        exact (satisfiesThreeAxiomSuff_axCd p q F).mp
          (hrest _ hCd (axNdFormula_ne_axCdFormula p q).symm)
      · exact False.elim (hor.elim hne₁ hne₂)
  · have hnor : ¬ (Ax = {IntModalFormula.axNdFormula} ∨
        Ax = {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q}) :=
      mt hexcept_iff.mpr hex
    rw [not_or] at hnor
    refine ⟨fun ⟨_, h₂, h₃, h₄⟩ ↦ Or.inr ⟨hnor.1, hnor.2, fun A hA ↦ ?_⟩, ?_⟩
    · rcases hAx hA with rfl | rfl | rfl
      · have hIdb : IntModalFormula.axIdbFormula p q ∈ Ax := by
          by_contra hnIdb; exact hex ⟨hA, hnIdb⟩
        exact (satisfiesThreeAxiomSuff_axNd p q F).mpr (h₂ ⟨hA, hIdb⟩)
      · exact (satisfiesThreeAxiomSuff_axCd p q F).mpr (h₃ hA)
      · exact (satisfiesThreeAxiomSuff_axIdb p q F).mpr (h₄ hA)
    · rintro (⟨hor, _⟩ | ⟨_, _, hall⟩)
      · exact False.elim (hor.elim hnor.1 hnor.2)
      · refine ⟨fun h ↦ False.elim (hex h),
          fun ⟨hNd, _⟩ ↦ (satisfiesThreeAxiomSuff_axNd p q F).mp (hall _ hNd),
          fun hCd ↦ (satisfiesThreeAxiomSuff_axCd p q F).mp (hall _ hCd),
          fun hIdb ↦ (satisfiesThreeAxiomSuff_axIdb p q F).mp (hall _ hIdb)⟩

/-- `SatisfiesEightCompletenessCond p q Ax F` implies `SatisfiesThreeAxiomCorr p q A F` for every
`A ∈ Ax`. -/
theorem satisfiesThreeAxiomCorr_of_eightCompletenessCond {p q : P}
    {Ax : Set (IntModalFormula P)} {F : CKFrame W}
    (hF : SatisfiesEightCompletenessCond p q Ax F) {A : IntModalFormula P} (hA : A ∈ Ax) :
    SatisfiesThreeAxiomCorr p q A F := by
  rw [satisfiesEightCompletenessCond_iff] at hF
  rw [satisfiesThreeAxiomCorr_def]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · subst hEq
    by_cases hIdb : IntModalFormula.axIdbFormula p q ∈ Ax
    · exact satisfiesNdCorr_of_ndSuff (hF.2.1 ⟨hA, hIdb⟩)
    · exact hF.1 ⟨hA, hIdb⟩
  · subst hEq; exact satisfiesCdCorr_of_cdSuff (hF.2.2.1 hA)
  · subst hEq; exact satisfiesIdbCorr_of_idbSuff (hF.2.2.2 hA)

/-- Any frame satisfying `SatisfiesEightCompletenessCond p q Ax F` validates all axioms in `Ax`
whenever `Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}`. -/
theorem validOnFrameAxioms_of_eightCompletenessCond {p q : P} {Ax : Set (IntModalFormula P)}
    {F : CKFrame W}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q})
    (hF : SatisfiesEightCompletenessCond p q Ax F) :
    IntModalFormula.ValidOnFrameAxioms F Ax := by
  rw [IntModalFormula.validOnFrameAxioms_iff]
  exact fun A hA ↦ validOnFrame_of_satisfiesThreeAxiomCorr (hAx hA)
    (satisfiesThreeAxiomCorr_of_eightCompletenessCond hF hA)

/-- Standalone strong completeness direction for `SatisfiesEightCompletenessCond`: for `p ≠ q`,
semantic consequence over `SatisfiesEightCompletenessCond p q Ax` implies `CKDerives Ax Γ φ` via
the four-way canonical model split on membership of `axCdFormula p q` and `axIdbFormula p q` in
`Ax`. -/
theorem eight_strong_completeness {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, u}
      (fun {_ : Type u} F ↦ SatisfiesEightCompletenessCond p q Ax F) Γ φ) :
    CKDerives Ax Γ φ := by
  by_cases hCd : IntModalFormula.axCdFormula p q ∈ Ax
  · by_cases hIdb : IntModalFormula.axIdbFormula p q ∈ Ax
    · refine theory_strong_completeness hpq hCd hIdb ?_ hEnt
      rw [satisfiesEightCompletenessCond_iff]
      exact ⟨fun h ↦ False.elim (h.2 hIdb),
        fun h ↦ theoryFrame_satisfiesNdSuff h.1,
        fun _ ↦ satisfiesCdSuff_theoryFrame hpq hCd,
        fun _ ↦ satisfiesIdbSuff_theoryFrame hpq hCd hIdb⟩
    · refine abSegment_strong_completeness hpq hCd ?_ hEnt
      rw [satisfiesEightCompletenessCond_iff]
      exact ⟨fun h ↦ satisfiesNdCorr_abSegmentFrame hpq hCd h.1,
        fun h ↦ False.elim (hIdb h.2),
        fun _ ↦ satisfiesCdSuff_abSegmentFrame hpq hCd,
        fun h ↦ False.elim (hIdb h)⟩
  · by_cases hIdb : IntModalFormula.axIdbFormula p q ∈ Ax
    · refine pSegment_strong_completeness ?_ hEnt
      rw [satisfiesEightCompletenessCond_iff]
      exact ⟨fun h ↦ False.elim (h.2 hIdb),
        fun h ↦ satisfiesNdSuff_pSegmentFrame h.1,
        fun h ↦ False.elim (hCd h),
        fun _ ↦ satisfiesIdbSuff_pSegmentFrame hpq hIdb⟩
    · refine general_strong_completeness ?_ hEnt
      rw [satisfiesEightCompletenessCond_iff]
      exact ⟨fun h ↦ satisfiesNdCorr_canonicalSegmentFrame h.1,
        fun h ↦ False.elim (hIdb h.2),
        fun h ↦ False.elim (hCd h),
        fun h ↦ False.elim (hIdb h)⟩

/-- **Eight Soundness and Strong Completeness Theorem**: for `p ≠ q` and any subset
`Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}`, `CKDerives Ax Γ φ` holds if and only if
`Γ` semantically entails `φ` over all frames in `Type u` satisfying
`SatisfiesEightCompletenessCond p q Ax`. -/
theorem strong_compl_for_Ax {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    CKDerives Ax Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesEightCompletenessCond p q Ax F) Γ φ :=
  ⟨ckAx_soundness (fun _ hF ↦ validOnFrameAxioms_of_eightCompletenessCond hAx hF),
   eight_strong_completeness hpq⟩

/-- Universe-lifted soundness and strong completeness for `SatisfiesEightCompletenessCond p q Ax`
across frames in `Type (max u w)`. -/
theorem strong_compl_for_Ax_ulift {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    CKDerives Ax Γ φ ↔
      IntModalFormula.CKEntails.{u, max u w}
        (fun {_ : Type (max u w)} F ↦ SatisfiesEightCompletenessCond p q Ax F) Γ φ := by
  refine ⟨ckAx_soundness (fun _ hF ↦ validOnFrameAxioms_of_eightCompletenessCond hAx hF),
    fun hEnt ↦ eight_strong_completeness hpq ?_⟩
  rw [IntModalFormula.ckEntails_iff]
  intro W₀ F hF V x hΓ
  have hU := hEnt (CKFrame.ulift.{w} F)
    ((satisfiesEightCompletenessCond_ulift_iff p q Ax F).mpr hF) V.ulift (ULift.up x)
  refine (IntModalFormula.ckForces_ulift F V (ULift.up x) φ).mp (hU fun ψ hψ ↦ ?_)
  exact (IntModalFormula.ckForces_ulift F V (ULift.up x) ψ).mpr (hΓ ψ hψ)

/-- **Correspondence Soundness and Strong Completeness Corollary**: for `p ≠ q` and any subset
`Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}`, `CKDerives Ax Γ φ` holds if and only if
`Γ` semantically entails `φ` over all frames in `Type u` satisfying `(A-corr)` for every
`A ∈ Ax`. -/
theorem corr_strong_compl_for_Ax {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    CKDerives Ax Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ ∀ A ∈ Ax, SatisfiesThreeAxiomCorr p q A F) Γ φ := by
  refine ⟨ckAx_soundness (fun F hF ↦ ?_), fun hEnt ↦ (strong_compl_for_Ax hpq hAx).mpr ?_⟩
  · rw [IntModalFormula.validOnFrameAxioms_iff]
    exact fun A hA ↦ validOnFrame_of_satisfiesThreeAxiomCorr (hAx hA) (hF A hA)
  · rw [IntModalFormula.ckEntails_iff]
    exact fun F hF ↦ hEnt F fun A hA ↦ satisfiesThreeAxiomCorr_of_eightCompletenessCond hF hA

/-- Universe-lifted correspondence soundness and strong completeness across frames in
`Type (max u w)`. -/
theorem corr_strong_compl_for_Ax_ulift {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    CKDerives Ax Γ φ ↔
      IntModalFormula.CKEntails.{u, max u w}
        (fun {_ : Type (max u w)} F ↦ ∀ A ∈ Ax, SatisfiesThreeAxiomCorr p q A F) Γ φ := by
  refine ⟨ckAx_soundness (fun F hF ↦ ?_), fun hEnt ↦ (corr_strong_compl_for_Ax hpq hAx).mpr ?_⟩
  · rw [IntModalFormula.validOnFrameAxioms_iff]
    exact fun A hA ↦ validOnFrame_of_satisfiesThreeAxiomCorr (hAx hA) (hF A hA)
  · rw [IntModalFormula.ckEntails_iff]
    intro W₀ F hF V x hΓ
    have hU := hEnt (CKFrame.ulift.{w} F)
      (fun A hA ↦ (satisfiesThreeAxiomCorr_ulift_iff p q A F).mpr (hF A hA))
      V.ulift (ULift.up x)
    refine (IntModalFormula.ckForces_ulift F V (ULift.up x) φ).mp (hU fun ψ hψ ↦ ?_)
    exact (IntModalFormula.ckForces_ulift F V (ULift.up x) ψ).mpr (hΓ ψ hψ)

/-! ### Explicit Completeness Specializations for Concrete Logics Between $\mathsf{CK}$ and
$\mathsf{IK}$ -/

/-- Soundness and strong completeness of $\mathsf{CK} \oplus \mathsf{C}_\Diamond$ with respect to
`SatisfiesCdCorr`. -/
theorem ckCd_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives {IntModalFormula.axCdFormula p q} Γ φ ↔
      IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesCdCorr F) Γ φ := by
  refine ⟨ckAx_soundness (fun F hF α hα ↦ ?_), fun hEnt ↦
    (ckCd_sound_and_strongly_complete_suff hpq).mpr
      (fun F hF ↦ hEnt F (satisfiesCdCorr_of_cdSuff hF))⟩
  rw [Set.mem_singleton_iff.mp hα]
  exact validOnFrame_axCdFormula_of_cdCorr hF p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{C}_\Diamond$ with respect to frames
satisfying `SatisfiesNdCorr` and `SatisfiesCdSuff`. -/
theorem ckCdNd_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesNdCorr F ∧ SatisfiesCdSuff F) Γ φ := by
  refine abSegment_sound_and_strongly_complete hpq (Or.inr (Set.mem_singleton _))
    ⟨satisfiesNdCorr_abSegmentFrame hpq (Or.inr (Set.mem_singleton _)) (Or.inl rfl),
      satisfiesCdSuff_abSegmentFrame hpq (Or.inr (Set.mem_singleton _))⟩ ?_
  rintro _ F ⟨hNd, hCd⟩ α (rfl | hα)
  · exact correspond_Nd.mpr hNd
  · rw [Set.mem_singleton_iff.mp hα]; exact sufficient_Cd hCd p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{C}_\Diamond$ with respect to frames
satisfying `SatisfiesNdCorr` and `SatisfiesCdCorr`. -/
theorem ckCdNd_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesNdCorr F ∧ SatisfiesCdCorr F) Γ φ := by
  refine ⟨ckAx_soundness (fun F ⟨hNd, hCd⟩ α hα ↦ ?_), fun hEnt ↦
    (ckCdNd_sound_and_strongly_complete_suff hpq).mpr
      (fun F ⟨hNd, hCd⟩ ↦ hEnt F ⟨hNd, satisfiesCdCorr_of_cdSuff hCd⟩)⟩
  rcases hα with rfl | hα
  · exact correspond_Nd.mpr hNd
  · rw [Set.mem_singleton_iff.mp hα]; exact validOnFrame_axCdFormula_of_cdCorr hCd p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ with respect to frames
satisfying `CKFrame.SatisfiesNdSuff` and `SatisfiesIdbSuff`. -/
theorem ckIdbNd_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ F.SatisfiesNdSuff ∧ SatisfiesIdbSuff F) Γ φ := by
  refine pSegment_sound_and_strongly_complete
    ⟨satisfiesNdSuff_pSegmentFrame (Or.inl rfl),
      satisfiesIdbSuff_pSegmentFrame hpq (Or.inr (Set.mem_singleton _))⟩ ?_
  rintro _ F ⟨hNd, hIdb⟩ α (rfl | hα)
  · exact sufficient_Nd hNd
  · rw [Set.mem_singleton_iff.mp hα]; exact sufficient_Idb hIdb p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ with respect to frames
satisfying `SatisfiesNdCorr` and `SatisfiesIdbCorr`. -/
theorem ckIdbNd_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesNdCorr F ∧ SatisfiesIdbCorr F) Γ φ := by
  refine ⟨ckAx_soundness (fun F ⟨hNd, hIdb⟩ α hα ↦ ?_), fun hEnt ↦
    (ckIdbNd_sound_and_strongly_complete_suff hpq).mpr
      (fun F ⟨hNd, hIdb⟩ ↦ hEnt F
        ⟨satisfiesNdCorr_of_ndSuff hNd, satisfiesIdbCorr_of_idbSuff hIdb⟩)⟩
  rcases hα with rfl | hα
  · exact correspond_Nd.mpr hNd
  · rw [Set.mem_singleton_iff.mp hα]; exact validOnFrame_axIdbFormula_of_idbCorr hIdb p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ with respect to frames
satisfying `SatisfiesCdSuff` and `SatisfiesIdbSuff`. -/
theorem ckCdIdb_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesCdSuff F ∧ SatisfiesIdbSuff F) Γ φ := by
  refine theory_sound_and_strongly_complete hpq (Or.inl rfl) (Or.inr (Set.mem_singleton _))
    ⟨satisfiesCdSuff_theoryFrame hpq (Or.inl rfl),
      satisfiesIdbSuff_theoryFrame hpq (Or.inl rfl) (Or.inr (Set.mem_singleton _))⟩ ?_
  rintro _ F ⟨hCd, hIdb⟩ α (rfl | hα)
  · exact sufficient_Cd hCd p q
  · rw [Set.mem_singleton_iff.mp hα]; exact sufficient_Idb hIdb p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ with respect to frames
satisfying standard confluence `CKFrame.SatisfiesCdStrong` and `CKFrame.SatisfiesIdbWeak`. -/
theorem ckCdIdb_sound_and_strongly_complete_standard {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ F.SatisfiesCdStrong ∧ F.SatisfiesIdbWeak) Γ φ := by
  refine theory_sound_and_strongly_complete hpq (Or.inl rfl) (Or.inr (Set.mem_singleton _))
    ⟨theoryFrame_satisfiesCdStrong hpq (Or.inl rfl),
      theoryFrame_satisfiesIdbWeak hpq (Or.inr (Set.mem_singleton _))⟩ ?_
  rintro _ F ⟨hCd, hIdb⟩ α (rfl | hα)
  · exact sufficient_Cd (satisfiesCdSuff_of_cdStrong hCd) p q
  · rw [Set.mem_singleton_iff.mp hα]
    exact sufficient_Idb (satisfiesIdbSuff_of_idbWeak_of_cdStrong hCd hIdb) p q

/-- Soundness and strong completeness of
$\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ with respect to frames
satisfying `SatisfiesCdCorr` and `SatisfiesIdbCorr`. -/
theorem ckCdIdb_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesCdCorr F ∧ SatisfiesIdbCorr F) Γ φ := by
  refine ⟨ckAx_soundness (fun F ⟨hCd, hIdb⟩ α hα ↦ ?_), fun hEnt ↦
    (ckCdIdb_sound_and_strongly_complete_suff hpq).mpr
      (fun F ⟨hCd, hIdb⟩ ↦ hEnt F
        ⟨satisfiesCdCorr_of_cdSuff hCd, satisfiesIdbCorr_of_idbSuff hIdb⟩)⟩
  rcases hα with rfl | hα
  · exact validOnFrame_axCdFormula_of_cdCorr hCd p q
  · rw [Set.mem_singleton_iff.mp hα]; exact validOnFrame_axIdbFormula_of_idbCorr hIdb p q

/-- **Soundness and Strong Completeness of $\mathsf{IK}$** with respect to frames satisfying
`CKFrame.SatisfiesNdSuff`, `SatisfiesCdSuff`, and `SatisfiesIdbSuff`. -/
theorem ik_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦
          F.SatisfiesNdSuff ∧ SatisfiesCdSuff F ∧ SatisfiesIdbSuff F) Γ φ := by
  have hNd : (IntModalFormula.axNdFormula : IntModalFormula P) ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) := Or.inl rfl
  have hCd : IntModalFormula.axCdFormula p q ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) := Or.inr (Or.inl rfl)
  have hIdb : IntModalFormula.axIdbFormula p q ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) :=
    Or.inr (Or.inr (Set.mem_singleton _))
  refine theory_sound_and_strongly_complete hpq hCd hIdb
    ⟨theoryFrame_satisfiesNdSuff hNd, satisfiesCdSuff_theoryFrame hpq hCd,
      satisfiesIdbSuff_theoryFrame hpq hCd hIdb⟩ ?_
  rintro _ F ⟨hFNd, hFCd, hFIdb⟩ α (rfl | rfl | hα)
  · exact sufficient_Nd hFNd
  · exact sufficient_Cd hFCd p q
  · rw [Set.mem_singleton_iff.mp hα]; exact sufficient_Idb hFIdb p q

/-- **Soundness and Strong Completeness of $\mathsf{IK}$** with respect to standard Fischer Servi
birelational frames (`CKFrame.SatisfiesNdSuff ∧ CKFrame.SatisfiesCdStrong ∧
CKFrame.SatisfiesIdbWeak`). -/
theorem ik_sound_and_strongly_complete_standard {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦
          F.SatisfiesNdSuff ∧ F.SatisfiesCdStrong ∧ F.SatisfiesIdbWeak) Γ φ := by
  have hNd : (IntModalFormula.axNdFormula : IntModalFormula P) ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) := Or.inl rfl
  have hCd : IntModalFormula.axCdFormula p q ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) := Or.inr (Or.inl rfl)
  have hIdb : IntModalFormula.axIdbFormula p q ∈
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) :=
    Or.inr (Or.inr (Set.mem_singleton _))
  refine theory_sound_and_strongly_complete hpq hCd hIdb
    ⟨theoryFrame_satisfiesNdSuff hNd, theoryFrame_satisfiesCdStrong hpq hCd,
      theoryFrame_satisfiesIdbWeak hpq hIdb⟩ ?_
  rintro _ F ⟨hFNd, hFCd, hFIdb⟩ α (rfl | rfl | hα)
  · exact sufficient_Nd hFNd
  · exact sufficient_Cd (satisfiesCdSuff_of_cdStrong hFCd) p q
  · rw [Set.mem_singleton_iff.mp hα]
    exact sufficient_Idb (satisfiesIdbSuff_of_idbWeak_of_cdStrong hFCd hFIdb) p q

/-- **Soundness and Strong Completeness of $\mathsf{IK}$** with respect to exact correspondence
frames (`SatisfiesNdCorr ∧ SatisfiesCdCorr ∧ SatisfiesIdbCorr`). -/
theorem ik_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦
          SatisfiesNdCorr F ∧ SatisfiesCdCorr F ∧ SatisfiesIdbCorr F) Γ φ := by
  refine ⟨ckAx_soundness (fun F ⟨hNd, hCd, hIdb⟩ α hα ↦ ?_), fun hEnt ↦
    (ik_sound_and_strongly_complete_suff hpq).mpr
      (fun F ⟨hNd, hCd, hIdb⟩ ↦ hEnt F
        ⟨satisfiesNdCorr_of_ndSuff hNd, satisfiesCdCorr_of_cdSuff hCd,
          satisfiesIdbCorr_of_idbSuff hIdb⟩)⟩
  rcases hα with rfl | rfl | hα
  · exact correspond_Nd.mpr hNd
  · exact validOnFrame_axCdFormula_of_cdCorr hCd p q
  · rw [Set.mem_singleton_iff.mp hα]; exact validOnFrame_axIdbFormula_of_idbCorr hIdb p q

end EightLogics

end Papers.arxiv_2408_00262
