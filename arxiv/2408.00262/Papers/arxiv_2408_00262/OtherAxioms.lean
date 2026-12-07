module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, Ian Shillito, Ranald
   Clouston, "Semantical Analysis of Intuitionistic Modal Logics between CK and IK",
   arXiv:2408.00262 (v3), https://arxiv.org/abs/2408.00262v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00262.EightCompleteness
public import Papers.arxiv_2408_00262.DiamondFree

/-!
# Extensions with Weak Normality and Weak Constant Domain Axioms

Formalization of Section VIII (`\label{sec:other}`, lines 1959–2310) of Jim de Groot, Ian
Shillito, and Ranald Clouston, *Semantical Analysis of Intuitionistic Modal Logics between CK and
IK*, `arXiv:2408.00262v3` (`LICS2025-revision.tex`). All
declarations and proofs hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Subsection VIII-A ($\mathsf{N}_{\Diamond\Box} : \Diamond\bot \to \Box\bot$)**:
  `SatisfiesNdbSuff`, `SatisfiesNdbCorr`, `satisfiesNdbCorr_of_ndbSuff`, `correspond_Ndb`,
  `sufficient_Ndb`, `ckDerives_insert_axNdb_iff_of_axNd`, `ckNdb_isConservativeOverCKBox`,
  `ckCdNdb_isConservativeOverCKBox`, `satisfiesNdbCorr_canonicalSegmentFrame`,
  `satisfiesNdbCorr_abSegmentFrame`, `satisfiesNdbSuff_pSegmentFrame`,
  `satisfiesNdbSuff_theoryFrame`, `strong_compl_for_Ndb_Ax`, `strong_compl_for_Ndb_Ax_suff`,
  `nnBoxImpBoxNn`, `ckNdIdb_derives_nnBoxImpBoxNn`, `FigAppNdb2World`, `figAppNdb2Frame`,
  `not_ckNdbCdIdb_derives_nnBoxImpBoxNn`, `not_ckNdbIdb_derives_nnBoxImpBoxNn`,
  `notBoxBotImpNnBoxImpBoxNn`, `ckNdbIdb_derives_notBoxBotImpNnBoxImpBoxNn`, `FigNdb1World`,
  `figNdb1Frame`, `not_ck_derives_notBoxBotImpNnBoxImpBoxNn`,
  `not_ckBoxDerives_notBoxBotImpNnBoxImpBoxNn`, dashed-arrow non-inclusions for Figure
  `\label{fig:Ndb}`, `figNdb_middle_question_mark_implies_others`, `OpenQuestion2Coincidence`,
  `OpenQuestion2FinAxiomatizableLeft`, `OpenQuestion2FinAxiomatizableRight`.
- **Subsection VIII-B
  ($\mathsf{wCD} : \Box(p \vee q) \to ((\Diamond p \to \Box q) \to \Box q)$)**:
  `ckIdb_derives_axWCDSchema`, `ckIdb_derives_axWCDFormula`,
  `ckDerives_insert_axWCD_iff_of_axIdb`, `ckWCD_isConservativeOverCKBox`,
  `ckCdWCD_isConservativeOverCKBox`, `fikAxiomSet`, `FIKCounterWorld`, `fikCounterFrame`,
  `not_fik_derives_nnBoxImpBoxNn`, `ckNdIdb_vs_fik_nnBoxImpBoxNn`, `axWCDbBoxFormula`,
  `ckNd_derives_dia_imp_not_box_neg`, `ckNdWCD_derives_axWCDb`, `not_ck_derives_axWCDb`,
  `not_ckBoxDerives_axWCDb`, dashed-arrow non-inclusions for Figure `\label{fig:wCD}`,
  `figWCD_middle_question_mark_implies_others`, `OpenQuestion3Coincidence`,
  `OpenQuestion3FinAxiomatizableLeft`, `OpenQuestion3FinAxiomatizableRight`.

## Source correspondence

- `LICS2025-revision.tex`, Section VIII (`\label{sec:other}`,
  lines 1959–2310):
  - Subsection VIII-A (`\label{ax:Ndb}`, lines 1968–2190).
  - Subsection VIII-B (`\label{subsec:wCD}`, lines 2193–2308).
-/

public section

namespace Papers.arxiv_2408_00262

open PaperLib.IntuitionisticModal

universe u v w w₁ w₂

/-! ### Subsection VIII-A: Weak Normality Axiom $\mathsf{N}_{\Diamond\Box}$ -/

section WeakNormalityCorrespondence
variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Sufficient frame condition $(\mathrm{N}_{\Diamond\Box}\text{-suff})$: any world modally
accessing `F.expl` modally accesses only `F.expl`. -/
def SatisfiesNdbSuff (F : CKFrame W) : Prop :=
  ∀ x y : W, F.rel x F.expl → F.rel x y → y = F.expl
/-- Definitional expansion of `SatisfiesNdbSuff`. -/
theorem satisfiesNdbSuff_def (F : CKFrame W) :
    SatisfiesNdbSuff F = (∀ x y : W, F.rel x F.expl → F.rel x y → y = F.expl) := by rfl
/-- First-order characterization of `SatisfiesNdbSuff`. -/
@[grind =] theorem satisfiesNdbSuff_iff {F : CKFrame W} :
    SatisfiesNdbSuff F ↔ ∀ x y : W, F.rel x F.expl → F.rel x y → y = F.expl := by rfl
/-- Equivalence invariance of `SatisfiesNdbSuff`. -/
@[simp, grind =] theorem satisfiesNdbSuff_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    SatisfiesNdbSuff (F.mapEquiv e) ↔ SatisfiesNdbSuff F := by
  rw [satisfiesNdbSuff_iff, satisfiesNdbSuff_iff]
  refine ⟨fun h x y hxe hxy ↦ e.injective ?_, fun h x y hxe hxy ↦ ?_⟩
  · simpa using h (e x) (e y) (by simpa using hxe) (by simpa using hxy)
  · rw [CKFrame.mapEquiv_expl, ← e.symm_apply_eq]
    exact h (e.symm x) (e.symm y) (by simpa using hxe) (by simpa using hxy)
/-- Universe-lifting invariance of `SatisfiesNdbSuff`. -/
@[simp, grind =] theorem satisfiesNdbSuff_ulift_iff (F : CKFrame W) :
    SatisfiesNdbSuff (CKFrame.ulift.{v} F) ↔ SatisfiesNdbSuff F := by
  rw [CKFrame.ulift_eq_mapEquiv, satisfiesNdbSuff_mapEquiv_iff]

/-- Exact frame correspondence condition $(\mathrm{N}_{\Diamond\Box}\text{-corr})$ for
$\Diamond\bot \to \Box\bot$: if every intuitionistic successor of `x` modally accesses `F.expl`,
then every intuitionistic-modal successor of `x` equals `F.expl`. -/
def SatisfiesNdbCorr (F : CKFrame W) : Prop :=
  ∀ x : W, (∀ y : W, F.le x y → F.rel y F.expl) →
    ∀ y z : W, F.le x y → F.rel y z → z = F.expl
/-- Definitional expansion of `SatisfiesNdbCorr`. -/
theorem satisfiesNdbCorr_def (F : CKFrame W) :
    SatisfiesNdbCorr F = (∀ x : W, (∀ y : W, F.le x y → F.rel y F.expl) →
      ∀ y z : W, F.le x y → F.rel y z → z = F.expl) := by rfl
/-- First-order characterization of `SatisfiesNdbCorr`. -/
@[grind =] theorem satisfiesNdbCorr_iff {F : CKFrame W} :
    SatisfiesNdbCorr F ↔ ∀ x : W, (∀ y : W, F.le x y → F.rel y F.expl) →
      ∀ y z : W, F.le x y → F.rel y z → z = F.expl := by rfl
/-- Equivalence invariance of `SatisfiesNdbCorr`. -/
@[simp, grind =] theorem satisfiesNdbCorr_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    SatisfiesNdbCorr (F.mapEquiv e) ↔ SatisfiesNdbCorr F := by
  rw [satisfiesNdbCorr_iff, satisfiesNdbCorr_iff]
  refine ⟨fun h x hx y z hxy hyz ↦ e.injective ?_, fun h x hx y z hxy hyz ↦ ?_⟩
  · have h' := h (e x) (fun u hxu ↦ by simpa using hx (e.symm u) (by simpa using hxu))
      (e y) (e z) (by simpa using hxy) (by simpa using hyz)
    simpa using h'
  · rw [CKFrame.mapEquiv_expl, ← e.symm_apply_eq]
    exact h (e.symm x) (fun u hxu ↦ by simpa using hx (e u) (by simpa using hxu))
      (e.symm y) (e.symm z) (by simpa using hxy) (by simpa using hyz)
/-- Universe-lifting invariance of `SatisfiesNdbCorr`. -/
@[simp, grind =] theorem satisfiesNdbCorr_ulift_iff (F : CKFrame W) :
    SatisfiesNdbCorr (CKFrame.ulift.{v} F) ↔ SatisfiesNdbCorr F := by
  rw [CKFrame.ulift_eq_mapEquiv, satisfiesNdbCorr_mapEquiv_iff]

/-- The sufficient condition `SatisfiesNdbSuff` implies `SatisfiesNdbCorr`. -/
theorem satisfiesNdbCorr_of_ndbSuff {F : CKFrame W} (h : SatisfiesNdbSuff F) :
    SatisfiesNdbCorr F := by
  rw [satisfiesNdbSuff_iff] at h; rw [satisfiesNdbCorr_iff]
  exact fun _ hx y z hxy hyz ↦ h y z (hx y hxy) hyz

/-- Exact correspondence for $\mathsf{N}_{\Diamond\Box}$: a `CKFrame` validates
`IntModalFormula.axNdbFormula` ($\Diamond\bot \to \Box\bot$) iff it satisfies
`SatisfiesNdbCorr`. -/
theorem correspond_Ndb {F : CKFrame W} :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axNdbFormula : IntModalFormula P) ↔
      SatisfiesNdbCorr F := by
  rw [IntModalFormula.validOnFrame_iff, satisfiesNdbCorr_iff]
  refine ⟨fun hval x hx y z hxy hyz ↦ ?_, fun hcorr V x y _ hdia u v hyu huv ↦ ?_⟩
  · let V : CKValuation P F := CKValuation.constUniv P F
    have hdia : IntModalFormula.CKForces F V x IntModalFormula.bot.dia := fun u hxu ↦
      ⟨F.expl, hx u hxu, (IntModalFormula.ckForces_bot F V F.expl).mpr rfl⟩
    have himp := hval V x
    rw [IntModalFormula.axNdbFormula_def, IntModalFormula.ckForces_imp] at himp
    have hbox := himp (F.le_refl x) hdia
    rw [IntModalFormula.ckForces_box] at hbox
    exact (IntModalFormula.ckForces_bot F V z).mp (hbox hxy hyz)
  · rw [IntModalFormula.ckForces_bot]
    exact hcorr y (fun s hys ↦ by
      obtain ⟨t, hst, hbot⟩ := hdia hys
      rw [IntModalFormula.ckForces_bot] at hbot
      exact hbot ▸ hst) u v hyu huv

/-- Sufficiency for $\mathsf{N}_{\Diamond\Box}$: every `CKFrame` satisfying `SatisfiesNdbSuff`
validates `IntModalFormula.axNdbFormula`. -/
theorem sufficient_Ndb {F : CKFrame W} (h : SatisfiesNdbSuff F) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axNdbFormula : IntModalFormula P) :=
  correspond_Ndb.mpr (satisfiesNdbCorr_of_ndbSuff h)

end WeakNormalityCorrespondence

/-! ### Redundancy over $\mathsf{N}_\Diamond$ and Conservativity over $\mathsf{CK}_{\Box}$ -/

section WeakNormalityConservativity
variable {P : Type u}

private theorem ckDerives_of_forall_derives_ax {Ax₁ Ax₂ Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} (hax : ∀ α ∈ Ax₁, CKDerives Ax₂ ∅ α)
    (h : CKDerives Ax₁ Γ φ) : CKDerives Ax₂ Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt hm =>
    rcases IntModalFormula.mem_substClosure_iff.mp hm with ⟨α, hα, σ, rfl⟩
    have hα' := (hax α hα).subst σ; rw [Set.image_empty] at hα'
    exact hα'.mono (Set.empty_subset _)
  | nec _ ih => exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _

/-- Adding `axNdbFormula` to an axiom set containing `axNdFormula` preserves derivability. -/
theorem ckDerives_insert_axNdb_iff_of_axNd {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    CKDerives (insert IntModalFormula.axNdbFormula Ax) Γ φ ↔ CKDerives Ax Γ φ := by
  refine ⟨ckDerives_of_forall_derives_ax fun α hα ↦ ?_,
    CKDerives.mono_ax (Set.subset_insert _ _)⟩
  rcases Set.mem_insert_iff.mp hα with rfl | hmem
  · exact CKDerives.axNdb_of_axNd hNd
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure Ax hmem)

/-- Union form of redundancy of `axNdbFormula` over `axNdFormula`. -/
theorem ckDerives_union_axNdb_iff_of_axNd {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    CKDerives (Ax ∪ {IntModalFormula.axNdbFormula}) Γ φ ↔ CKDerives Ax Γ φ := by
  rw [Set.union_comm, Set.singleton_union]; exact ckDerives_insert_axNdb_iff_of_axNd hNd

/-- Kojima's logic $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box}$ is conservative over
$\mathsf{CK}_{\Box}$. -/
theorem ckNdb_isConservativeOverCKBox :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axNdbFormula} : Set (IntModalFormula P)) := by
  refine isConservativeOverCKBox_of_forall_derives (fun α hα ↦ ?_) wk_isConservativeOverCKBox
  rw [Set.mem_singleton_iff.mp hα]; exact CKDerives.axNdb_of_axNd (Set.mem_singleton _)

/-- $\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{N}_{\Diamond\Box}$ is conservative
over $\mathsf{CK}_{\Box}$. -/
theorem ckCdNdb_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      {IntModalFormula.axCdFormula p q, IntModalFormula.axNdbFormula} := by
  refine isConservativeOverCKBox_of_forall_derives (fun α hα ↦ ?_)
    (ckCdNd_isConservativeOverCKBox p q)
  rcases hα with rfl | rfl
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure _ (Set.mem_insert _ _))
  · exact CKDerives.axNdb_of_axNd (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end WeakNormalityConservativity

/-! ### Four Soundness and Strong Completeness Results with $\mathsf{N}_{\Diamond\Box}$ -/

section WeakNormalityCompleteness
variable {P : Type u}

/-- When `axNdbFormula ∈ Ax`, `canonicalSegmentFrame Ax` satisfies `SatisfiesNdbCorr`. -/
theorem satisfiesNdbCorr_canonicalSegmentFrame {Ax : Set (IntModalFormula P)}
    (hNdb : IntModalFormula.axNdbFormula ∈ Ax) :
    SatisfiesNdbCorr (canonicalSegmentFrame Ax) := by
  rw [satisfiesNdbCorr_iff]; intro S hS S' T hle hrel
  have hdia_bot : (IntModalFormula.bot : IntModalFormula P).dia ∈ S.head := by
    by_contra hnot
    obtain ⟨S₀, hhead, havoid⟩ := exists_segment_avoiding S.head hnot
    have hrel₀ := hS S₀ (by rw [canonicalSegmentFrame_le, hhead])
    rw [canonicalSegmentFrame_expl, canonicalSegmentFrame_rel, Segment.expl_head] at hrel₀
    exact havoid (PrimeTheory.topTheory Ax) hrel₀ (bot_mem_topTheory Ax)
  have hax : IntModalFormula.axNdbFormula ∈ S.head :=
    S.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNdb))
  rw [IntModalFormula.axNdbFormula_def] at hax
  rw [canonicalSegmentFrame_le] at hle; rw [canonicalSegmentFrame_rel] at hrel
  rw [canonicalSegmentFrame_expl, Segment.eq_expl_iff_bot_mem]
  exact S'.box_mem (hle (S.head.mp_mem hax hdia_bot)) hrel

/-- When `axCdFormula p q ∈ Ax` (`p ≠ q`) and `axNdbFormula ∈ Ax`, `abSegmentFrame Ax` satisfies
`SatisfiesNdbCorr`. -/
theorem satisfiesNdbCorr_abSegmentFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (hNdb : IntModalFormula.axNdbFormula ∈ Ax) :
    SatisfiesNdbCorr (abSegmentFrame Ax) := by
  rw [satisfiesNdbCorr_iff]; intro S hS S' T hle hrel
  have hrel₀ := hS (ABSegment.ofASegment hpq hCd S.1.head)
    (by rw [abSegmentFrame_le, ABSegment.ofASegment_head])
  rw [abSegmentFrame_expl, abSegmentFrame_rel, ABSegment.ofASegment_tail,
    ABSegment.expl_val, Segment.expl_head, topTheory_mem_aTail_iff] at hrel₀
  have hax : IntModalFormula.axNdbFormula ∈ S.1.head :=
    S.1.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNdb))
  rw [IntModalFormula.axNdbFormula_def] at hax
  rw [abSegmentFrame_le] at hle; rw [abSegmentFrame_rel] at hrel
  rw [abSegmentFrame_expl, ABSegment.eq_expl_iff_bot_mem]
  exact S'.1.box_mem (hle (S.1.head.mp_mem hax hrel₀)) hrel

/-- When `axNdbFormula ∈ Ax`, `pSegmentFrame Ax` satisfies `SatisfiesNdbSuff`. -/
theorem satisfiesNdbSuff_pSegmentFrame {Ax : Set (IntModalFormula P)}
    (hNdb : IntModalFormula.axNdbFormula ∈ Ax) : SatisfiesNdbSuff (pSegmentFrame Ax) := by
  rw [satisfiesNdbSuff_iff]; intro S T hrelexpl hrel
  rw [pSegmentFrame_expl, pSegmentFrame_rel, PSegment.expl_val, Segment.expl_head,
    PSegment.topTheory_mem_tail_iff] at hrelexpl
  have hax : IntModalFormula.axNdbFormula ∈ S.1.head :=
    S.1.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNdb))
  rw [IntModalFormula.axNdbFormula_def] at hax
  rw [pSegmentFrame_rel] at hrel; rw [pSegmentFrame_expl, PSegment.eq_expl_iff_bot_mem]
  exact S.1.box_mem (S.1.head.mp_mem hax hrelexpl) hrel

/-- When `axNdbFormula ∈ Ax`, `theoryFrame Ax` satisfies `SatisfiesNdbSuff`. -/
theorem satisfiesNdbSuff_theoryFrame {Ax : Set (IntModalFormula P)}
    (hNdb : IntModalFormula.axNdbFormula ∈ Ax) : SatisfiesNdbSuff (theoryFrame Ax) := by
  rw [satisfiesNdbSuff_iff]; intro Γ Δ hrelexpl hrel
  rw [theoryFrame_expl, theoryFrame_rel_iff_mem_aTail, topTheory_mem_aTail_iff] at hrelexpl
  have hax : IntModalFormula.axNdbFormula ∈ Γ :=
    Γ.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNdb))
  rw [IntModalFormula.axNdbFormula_def] at hax
  rw [theoryFrame_rel] at hrel; rw [theoryFrame_expl, PrimeTheory.eq_topTheory_iff_bot_mem]
  exact hrel.1 IntModalFormula.bot (Γ.mp_mem hax hrelexpl)

private theorem subset_threeAxioms_of_subset_cdIdb {p q : P} {Ax : Set (IntModalFormula P)}
    (hAx : Ax ⊆ {IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q}) :
    Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q} := fun _ hA ↦ Set.mem_insert_of_mem _ (hAx hA)

/-- **Four-Logic Strong Completeness Theorem for $\mathsf{N}_{\Diamond\Box}$**: for `p ≠ q` and
any `Ax ⊆ {axCdFormula p q, axIdbFormula p q}`, $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box}
\oplus \mathsf{Ax}$ is sound and strongly complete wrt frames satisfying `SatisfiesNdbCorr` and
`SatisfiesThreeAxiomSuff p q A` for each `A ∈ Ax`. -/
theorem strong_compl_for_Ndb_Ax {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q}) :
    CKDerives (insert IntModalFormula.axNdbFormula Ax) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesNdbCorr F ∧ ∀ A ∈ Ax, SatisfiesThreeAxiomSuff p q A F)
        Γ φ := by
  let Ax' : Set (IntModalFormula P) := insert IntModalFormula.axNdbFormula Ax
  have hNdb : IntModalFormula.axNdbFormula ∈ Ax' := Set.mem_insert _ _
  refine ⟨ckAx_soundness fun F ⟨hNdbF, hAxF⟩ ↦ ?_, fun hEnt ↦ ?_⟩
  · rw [IntModalFormula.validOnFrameAxioms_iff]
    intro α hα; rcases Set.mem_insert_iff.mp hα with rfl | hmem
    · exact correspond_Ndb.mpr hNdbF
    · exact sufficient_three_axioms (subset_threeAxioms_of_subset_cdIdb hAx hmem) (hAxF α hmem)
  · by_cases hCd : IntModalFormula.axCdFormula p q ∈ Ax
    · have hCd' : IntModalFormula.axCdFormula p q ∈ Ax' := Set.mem_insert_of_mem _ hCd
      by_cases hIdb : IntModalFormula.axIdbFormula p q ∈ Ax
      · have hIdb' : IntModalFormula.axIdbFormula p q ∈ Ax' := Set.mem_insert_of_mem _ hIdb
        refine theory_strong_completeness hpq hCd' hIdb' ⟨satisfiesNdbCorr_of_ndbSuff
          (satisfiesNdbSuff_theoryFrame hNdb), fun A hA ↦ ?_⟩ hEnt
        rcases hAx hA with rfl | rfl
        · exact (satisfiesThreeAxiomSuff_axCd p q _).mpr (satisfiesCdSuff_theoryFrame hpq hCd')
        · exact (satisfiesThreeAxiomSuff_axIdb p q _).mpr
            (satisfiesIdbSuff_theoryFrame hpq hCd' hIdb')
      · refine abSegment_strong_completeness hpq hCd'
          ⟨satisfiesNdbCorr_abSegmentFrame hpq hCd' hNdb, fun A hA ↦ ?_⟩ hEnt
        rcases hAx hA with rfl | rfl
        · exact (satisfiesThreeAxiomSuff_axCd p q _).mpr (satisfiesCdSuff_abSegmentFrame hpq hCd')
        · exact False.elim (hIdb hA)
    · by_cases hIdb : IntModalFormula.axIdbFormula p q ∈ Ax
      · have hIdb' : IntModalFormula.axIdbFormula p q ∈ Ax' := Set.mem_insert_of_mem _ hIdb
        refine pSegment_strong_completeness ⟨satisfiesNdbCorr_of_ndbSuff
          (satisfiesNdbSuff_pSegmentFrame hNdb), fun A hA ↦ ?_⟩ hEnt
        rcases hAx hA with rfl | rfl
        · exact False.elim (hCd hA)
        · exact (satisfiesThreeAxiomSuff_axIdb p q _).mpr
            (satisfiesIdbSuff_pSegmentFrame hpq hIdb')
      · refine general_strong_completeness ⟨satisfiesNdbCorr_canonicalSegmentFrame hNdb,
          fun A hA ↦ ?_⟩ hEnt
        rcases hAx hA with rfl | rfl
        · exact False.elim (hCd hA)
        · exact False.elim (hIdb hA)

/-- **Stronger Completeness with $(\mathrm{N}_{\Diamond\Box}\text{-suff})$**: when
`axIdbFormula p q ∈ Ax` and `Ax ⊆ {axCdFormula p q, axIdbFormula p q}` (`p ≠ q`),
`SatisfiesNdbCorr` can be replaced by `SatisfiesNdbSuff`. -/
theorem strong_compl_for_Ndb_Ax_suff {p q : P} (hpq : p ≠ q) {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P}
    (hAx : Ax ⊆ {IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q})
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) :
    CKDerives (insert IntModalFormula.axNdbFormula Ax) Γ φ ↔
      IntModalFormula.CKEntails.{u, u}
        (fun {_ : Type u} F ↦ SatisfiesNdbSuff F ∧ ∀ A ∈ Ax, SatisfiesThreeAxiomSuff p q A F)
        Γ φ := by
  let Ax' : Set (IntModalFormula P) := insert IntModalFormula.axNdbFormula Ax
  have hNdb : IntModalFormula.axNdbFormula ∈ Ax' := Set.mem_insert _ _
  have hIdb' : IntModalFormula.axIdbFormula p q ∈ Ax' := Set.mem_insert_of_mem _ hIdb
  refine ⟨ckAx_soundness fun F ⟨hNdbF, hAxF⟩ ↦ ?_, fun hEnt ↦ ?_⟩
  · rw [IntModalFormula.validOnFrameAxioms_iff]
    intro α hα; rcases Set.mem_insert_iff.mp hα with rfl | hmem
    · exact sufficient_Ndb hNdbF
    · exact sufficient_three_axioms (subset_threeAxioms_of_subset_cdIdb hAx hmem) (hAxF α hmem)
  · by_cases hCd : IntModalFormula.axCdFormula p q ∈ Ax
    · have hCd' : IntModalFormula.axCdFormula p q ∈ Ax' := Set.mem_insert_of_mem _ hCd
      refine theory_strong_completeness hpq hCd' hIdb'
        ⟨satisfiesNdbSuff_theoryFrame hNdb, fun A hA ↦ ?_⟩ hEnt
      rcases hAx hA with rfl | rfl
      · exact (satisfiesThreeAxiomSuff_axCd p q _).mpr (satisfiesCdSuff_theoryFrame hpq hCd')
      · exact (satisfiesThreeAxiomSuff_axIdb p q _).mpr
          (satisfiesIdbSuff_theoryFrame hpq hCd' hIdb')
    · refine pSegment_strong_completeness
        ⟨satisfiesNdbSuff_pSegmentFrame hNdb, fun A hA ↦ ?_⟩ hEnt
      rcases hAx hA with rfl | rfl
      · exact False.elim (hCd hA)
      · exact (satisfiesThreeAxiomSuff_axIdb p q _).mpr (satisfiesIdbSuff_pSegmentFrame hpq hIdb')

end WeakNormalityCompleteness

/-! ### Separation Formulas and Countermodels for $\mathsf{N}_{\Diamond\Box}$ -/

section WeakNormalitySeparations
variable {P : Type u}

/-- Diamond-free formula `¬¬□p → □¬¬p` separating
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ from both
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ and $\mathsf{FIK}$. -/
def nnBoxImpBoxNn (p : P) : IntBoxFormula P :=
  (IntBoxFormula.var p).box.neg.neg.imp (IntBoxFormula.var p).neg.neg.box
/-- Definitional expansion of `nnBoxImpBoxNn`. -/
theorem nnBoxImpBoxNn_def (p : P) : nnBoxImpBoxNn p =
    (IntBoxFormula.var p).box.neg.neg.imp (IntBoxFormula.var p).neg.neg.box := by rfl
/-- Modal embedding of `nnBoxImpBoxNn p` as `¬¬□p → □¬¬p` in `IntModalFormula P`. -/
@[simp, grind =] theorem nnBoxImpBoxNn_toIntModalFormula (p : P) :
    (nnBoxImpBoxNn p).toIntModalFormula =
      (IntModalFormula.var p).box.neg.neg.imp (IntModalFormula.var p).neg.neg.box := by
  simp [nnBoxImpBoxNn_def, IntBoxFormula.neg_def, IntModalFormula.neg_def]

/-- For distinct `p₀ ≠ q₀` and any `p : P`, `¬¬□p → □¬¬p` is derivable in
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$. -/
theorem ckNdIdb_derives_nnBoxImpBoxNn {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p : P) :
    CKDerives {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p₀ q₀} ∅
      (nnBoxImpBoxNn p).toIntModalFormula := by
  let Ax : Set (IntModalFormula P) :=
    {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p₀ q₀}
  let vp : IntModalFormula P := .var p
  rw [nnBoxImpBoxNn_toIntModalFormula, ← CKDerives.insert_iff]
  have h₁ : CKDerives Ax ∅ (vp.box.imp (vp.neg.dia.imp IntModalFormula.bot.dia)) :=
    CKDerives.imp_trans (CKDerives.box_imp (CKDerives.neg_neg_intro vp))
      (.axKd vp.neg IntModalFormula.bot)
  have hnd : CKDerives Ax ∅ (IntModalFormula.bot.dia.imp IntModalFormula.bot) := by
    rw [← IntModalFormula.axNdFormula_def]
    exact .axExt (IntModalFormula.subset_substClosure Ax (Set.mem_insert _ _))
  let Γ₁ : Set (IntModalFormula P) := insert vp.box.neg.neg ∅
  let Γ₂ : Set (IntModalFormula P) := insert vp.neg.dia Γ₁
  let Γ₃ : Set (IntModalFormula P) := insert vp.box Γ₂
  have hneg : CKDerives Ax Γ₂ vp.box.neg := by
    rw [IntModalFormula.neg_def, ← CKDerives.insert_iff]
    exact .mp (hnd.mono (Set.empty_subset Γ₃))
      (.mp (.mp (h₁.mono (Set.empty_subset Γ₃)) (.hyp (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hnn : CKDerives Ax Γ₂ vp.box.neg.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hbot : CKDerives Ax Γ₂ IntModalFormula.bot := by
    rw [IntModalFormula.neg_def] at hnn; exact .mp hnn hneg
  have himp : CKDerives Ax Γ₁ (vp.neg.dia.imp IntModalFormula.bot.box) :=
    CKDerives.insert_iff.mp (CKDerives.efq IntModalFormula.bot.box hbot)
  have hidb : CKDerives Ax Γ₁
      ((vp.neg.dia.imp IntModalFormula.bot.box).imp (vp.neg.imp IntModalFormula.bot).box) := by
    rw [← IntModalFormula.axIdbSchema_def]
    exact .axExt (IntModalFormula.axIdbSchema_mem_substClosure hpq
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) vp.neg IntModalFormula.bot)
  have hres : CKDerives Ax Γ₁ (vp.neg.imp IntModalFormula.bot).box := .mp hidb himp
  rw [← IntModalFormula.neg_def vp.neg] at hres; exact hres

/-- Four-world carrier `{x, y, z, expl}` for the finite countermodel frame refuting
`¬¬□p → □¬¬p` over $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond
\oplus \mathsf{I}_{\Diamond\Box}$. -/
inductive FigAppNdb2World : Type
  /-- Base world with `x ≤ y` and `x R z`. -/ | x
  /-- Intuitionistic successor of `x` with `y R expl`. -/ | y
  /-- Modal successor of `x` with `z ≤ expl` and no modal successors. -/ | z
  /-- Designated exploding world with `expl R expl`. -/ | expl
  deriving DecidableEq
/-- Explicit `Fintype` instance on `FigAppNdb2World`. -/
instance instFintypeFigAppNdb2World : Fintype FigAppNdb2World where
  elems := {.x, .y, .z, .expl}
  complete := by rintro (_ | _ | _ | _) <;> simp
/-- `FigAppNdb2World` has exactly `4` worlds. -/
@[simp] theorem card_figAppNdb2World : Fintype.card FigAppNdb2World = 4 := by decide

/-- Four-world `CKFrame` on `FigAppNdb2World` with `x ≤ y`, `z ≤ expl`, `x R z`, `y R expl`,
and `expl R expl`. -/
def figAppNdb2Frame : CKFrame FigAppNdb2World where
  le a b := a = b ∨ (a = .x ∧ b = .y) ∨ (a = .z ∧ b = .expl)
  le_refl _ := Or.inl rfl
  le_trans {a b c} hab hbc := by
    rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;>
      rcases c with _ | _ | _ | _ <;> simp_all
  expl := .expl
  eq_of_expl_le {a} h := by rcases a with _ | _ | _ | _ <;> simp_all
  rel a b := (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .expl) ∨ (a = .expl ∧ b = .expl)
  rel_expl_iff {a} := by rcases a with _ | _ | _ | _ <;> simp
/-- Designated exploding world of `figAppNdb2Frame`. -/
@[simp] theorem figAppNdb2Frame_expl : figAppNdb2Frame.expl = .expl := by rfl
/-- Intuitionistic accessibility characterization on `figAppNdb2Frame`. -/
@[simp] theorem figAppNdb2Frame_le_iff (a b : FigAppNdb2World) :
    figAppNdb2Frame.le a b ↔ a = b ∨ (a = .x ∧ b = .y) ∨ (a = .z ∧ b = .expl) := by rfl
/-- Modal accessibility characterization on `figAppNdb2Frame`. -/
@[simp] theorem figAppNdb2Frame_rel_iff (a b : FigAppNdb2World) :
    figAppNdb2Frame.rel a b ↔
      (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .expl) ∨ (a = .expl ∧ b = .expl) := by rfl

/-- `figAppNdb2Frame` satisfies `SatisfiesNdbSuff`. -/
theorem figAppNdb2Frame_satisfiesNdbSuff : SatisfiesNdbSuff figAppNdb2Frame := by
  rw [satisfiesNdbSuff_iff]; rintro (_ | _ | _ | _) (_ | _ | _ | _) hxe hxy <;> simp_all
/-- `figAppNdb2Frame` satisfies `CKFrame.SatisfiesCdStrong`. -/
theorem figAppNdb2Frame_satisfiesCdStrong : figAppNdb2Frame.SatisfiesCdStrong := by
  rw [CKFrame.satisfiesCdStrong_iff]
  rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) hxy hxz <;> simp_all
/-- `figAppNdb2Frame` satisfies `CKFrame.SatisfiesIdbWeak`. -/
theorem figAppNdb2Frame_satisfiesIdbWeak : figAppNdb2Frame.SatisfiesIdbWeak := by
  rw [CKFrame.satisfiesIdbWeak_iff]
  rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) hxz hzu <;> simp_all
/-- `figAppNdb2Frame` satisfies `SatisfiesIdbSuff`. -/
theorem figAppNdb2Frame_satisfiesIdbSuff : SatisfiesIdbSuff figAppNdb2Frame :=
  satisfiesIdbSuff_of_idbWeak_of_cdStrong
    figAppNdb2Frame_satisfiesCdStrong figAppNdb2Frame_satisfiesIdbWeak

/-- `figAppNdb2Frame` validates `{axNdbFormula, axCdFormula p₀ q₀, axIdbFormula p₀ q₀}`. -/
theorem figAppNdb2Frame_validOnFrameAxioms_ndbCdIdb (p₀ q₀ : P) :
    IntModalFormula.ValidOnFrameAxioms figAppNdb2Frame
      ({IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p₀ q₀,
        IntModalFormula.axIdbFormula p₀ q₀} : Set (IntModalFormula P)) := by
  rw [IntModalFormula.validOnFrameAxioms_iff]
  rintro _ (rfl | rfl | rfl)
  · exact sufficient_Ndb figAppNdb2Frame_satisfiesNdbSuff
  · exact figAppNdb2Frame_satisfiesCdStrong.validOnFrame_axCdFormula p₀ q₀
  · exact figAppNdb2Frame_satisfiesIdbWeak.validOnFrame_axIdbFormula_of_cdStrong
      figAppNdb2Frame_satisfiesCdStrong p₀ q₀

/-- Valuation on `figAppNdb2Frame` assigning `{expl}` to every propositional variable. -/
def figAppNdb2Valuation (P : Type u) : CKValuation P figAppNdb2Frame where
  val _ := {.expl}
  val_upper _ {_ _} hle ha := by
    rw [Set.mem_singleton_iff] at ha ⊢; subst ha; exact figAppNdb2Frame.eq_of_expl_le hle
  expl_mem _ := rfl
/-- Membership characterization for `figAppNdb2Valuation`. -/
@[simp] theorem mem_figAppNdb2Valuation_iff (r : P) (a : FigAppNdb2World) :
    a ∈ figAppNdb2Valuation P r ↔ a = .expl := by rfl

/-- In `(figAppNdb2Frame, figAppNdb2Valuation P)`, world `x` refutes `¬¬□p → □¬¬p`. -/
theorem figAppNdb2Frame_not_forces_nnBoxImpBoxNn (p : P) :
    ¬ IntBoxFormula.CKForces figAppNdb2Frame (figAppNdb2Valuation P) .x (nnBoxImpBoxNn p) := by
  rw [nnBoxImpBoxNn_def, IntBoxFormula.ckForces_imp]; intro himp
  have hybox : IntBoxFormula.CKForces figAppNdb2Frame (figAppNdb2Valuation P) .y
      (IntBoxFormula.var p).box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _) (_ | _ | _ | _) hle hrel <;>
      simp only [figAppNdb2Frame_le_iff, figAppNdb2Frame_rel_iff, IntBoxFormula.ckForces_var,
        mem_figAppNdb2Valuation_iff, reduceCtorEq, and_false, or_self, or_false, false_or,
        and_true] at hle hrel ⊢
  have hnn : IntBoxFormula.CKForces figAppNdb2Frame (figAppNdb2Valuation P) .x
      (IntBoxFormula.var p).box.neg.neg := by
    rw [IntBoxFormula.ckForces_neg]
    rintro (_ | _ | _ | _) hxu huneg
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (by simp : figAppNdb2Frame.le .x .y) hybox) (by decide))
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (figAppNdb2Frame.le_refl .y) hybox) (by decide))
    · simp at hxu
    · rfl
  have hboxnn := himp (figAppNdb2Frame.le_refl .x) hnn
  rw [IntBoxFormula.ckForces_box] at hboxnn
  have hznn := hboxnn (figAppNdb2Frame.le_refl .x) (by simp : figAppNdb2Frame.rel .x .z)
  rw [IntBoxFormula.ckForces_neg] at hznn
  have hzneg : IntBoxFormula.CKForces figAppNdb2Frame (figAppNdb2Valuation P) .z
      (IntBoxFormula.var p).neg := by
    rw [IntBoxFormula.ckForces_neg]
    rintro (_ | _ | _ | _) hzu hup <;>
      simp only [figAppNdb2Frame_le_iff, IntBoxFormula.ckForces_var, mem_figAppNdb2Valuation_iff,
        figAppNdb2Frame_expl, reduceCtorEq, and_false, or_self, or_false, false_or,
        and_true] at hzu hup ⊢
  exact absurd (hznn (figAppNdb2Frame.le_refl .z) hzneg) (by decide)

/-- `¬¬□p → □¬¬p` is not derivable in
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$. -/
theorem not_ckNdbCdIdb_derives_nnBoxImpBoxNn (p₀ q₀ p : P) :
    ¬ CKDerives {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p₀ q₀,
      IntModalFormula.axIdbFormula p₀ q₀} ∅ (nnBoxImpBoxNn p).toIntModalFormula := fun hder ↦
  figAppNdb2Frame_not_forces_nnBoxImpBoxNn p <|
    (IntBoxFormula.ckForces_toIntModalFormula_iff _ _ _ _).mp <|
      CKDerives.ckForces_of_forall_ckForces
        (figAppNdb2Frame_validOnFrameAxioms_ndbCdIdb p₀ q₀) hder fun _ h ↦ h.elim

/-- `¬¬□p → □¬¬p` is not derivable in
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$. -/
theorem not_ckNdbIdb_derives_nnBoxImpBoxNn (p₀ q₀ p : P) :
    ¬ CKDerives {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p₀ q₀} ∅
      (nnBoxImpBoxNn p).toIntModalFormula := fun hder ↦
  not_ckNdbCdIdb_derives_nnBoxImpBoxNn p₀ q₀ p
    (hder.mono_ax fun α hα ↦ by rcases hα with rfl | rfl <;> simp)

/-- Diamond-free formula `¬□⊥ → (¬¬□p → □¬¬p)` separating
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$ from
$\mathsf{CK}$. -/
def notBoxBotImpNnBoxImpBoxNn (p : P) : IntBoxFormula P :=
  IntBoxFormula.bot.box.neg.imp (nnBoxImpBoxNn p)
/-- Definitional expansion of `notBoxBotImpNnBoxImpBoxNn`. -/
theorem notBoxBotImpNnBoxImpBoxNn_def (p : P) :
    notBoxBotImpNnBoxImpBoxNn p = IntBoxFormula.bot.box.neg.imp (nnBoxImpBoxNn p) := by rfl
/-- Modal embedding of `notBoxBotImpNnBoxImpBoxNn p`. -/
@[simp, grind =] theorem notBoxBotImpNnBoxImpBoxNn_toIntModalFormula (p : P) :
    (notBoxBotImpNnBoxImpBoxNn p).toIntModalFormula = IntModalFormula.bot.box.neg.imp
      ((IntModalFormula.var p).box.neg.neg.imp (IntModalFormula.var p).neg.neg.box) := by
  simp [notBoxBotImpNnBoxImpBoxNn_def, IntBoxFormula.neg_def, IntModalFormula.neg_def]

/-- For distinct `p₀ ≠ q₀` and any `p : P`, `¬□⊥ → (¬¬□p → □¬¬p)` is derivable in
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$. -/
theorem ckNdbIdb_derives_notBoxBotImpNnBoxImpBoxNn {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p : P) :
    CKDerives {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p₀ q₀} ∅
      (notBoxBotImpNnBoxImpBoxNn p).toIntModalFormula := by
  let Ax : Set (IntModalFormula P) :=
    {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p₀ q₀}
  let vp : IntModalFormula P := .var p
  rw [notBoxBotImpNnBoxImpBoxNn_toIntModalFormula, ← CKDerives.insert_iff, ← CKDerives.insert_iff]
  have h₁ : CKDerives Ax ∅ (vp.box.imp (vp.neg.dia.imp IntModalFormula.bot.dia)) :=
    CKDerives.imp_trans (CKDerives.box_imp (CKDerives.neg_neg_intro vp))
      (.axKd vp.neg IntModalFormula.bot)
  have hndb : CKDerives Ax ∅ (IntModalFormula.bot.dia.imp IntModalFormula.bot.box) := by
    rw [← IntModalFormula.axNdbFormula_def]
    exact .axExt (IntModalFormula.subset_substClosure Ax (Set.mem_insert _ _))
  let Γ₁ : Set (IntModalFormula P) :=
    insert vp.box.neg.neg (insert IntModalFormula.bot.box.neg ∅)
  let Γ₂ : Set (IntModalFormula P) := insert vp.neg.dia Γ₁
  let Γ₃ : Set (IntModalFormula P) := insert vp.box Γ₂
  have hneg : CKDerives Ax Γ₂ vp.box.neg := by
    rw [IntModalFormula.neg_def, ← CKDerives.insert_iff]
    have hdia_bot : CKDerives Ax Γ₃ IntModalFormula.bot.dia :=
      .mp (.mp (h₁.mono (Set.empty_subset Γ₃)) (.hyp (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hbox_bot : CKDerives Ax Γ₃ IntModalFormula.bot.box :=
      .mp (hndb.mono (Set.empty_subset Γ₃)) hdia_bot
    have hneg_bb : CKDerives Ax Γ₃ IntModalFormula.bot.box.neg :=
      .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    rw [IntModalFormula.neg_def] at hneg_bb; exact .mp hneg_bb hbox_bot
  have hnn : CKDerives Ax Γ₂ vp.box.neg.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hbot : CKDerives Ax Γ₂ IntModalFormula.bot := by
    rw [IntModalFormula.neg_def] at hnn; exact .mp hnn hneg
  have himp : CKDerives Ax Γ₁ (vp.neg.dia.imp IntModalFormula.bot.box) :=
    CKDerives.insert_iff.mp (CKDerives.efq IntModalFormula.bot.box hbot)
  have hidb : CKDerives Ax Γ₁
      ((vp.neg.dia.imp IntModalFormula.bot.box).imp (vp.neg.imp IntModalFormula.bot).box) := by
    rw [← IntModalFormula.axIdbSchema_def]
    exact .axExt (IntModalFormula.axIdbSchema_mem_substClosure hpq
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) vp.neg IntModalFormula.bot)
  have hres : CKDerives Ax Γ₁ (vp.neg.imp IntModalFormula.bot).box := .mp hidb himp
  rw [← IntModalFormula.neg_def vp.neg] at hres; exact hres

/-- Five-world carrier `{x, y, z, w, expl}` for the finite `CK`-countermodel frame refuting
`¬□⊥ → (¬¬□p → □¬¬p)` and $\mathsf{wCD}_{\Box}$. -/
inductive FigNdb1World : Type
  /-- Base world with `x ≤ y` and `x R z`. -/ | x
  /-- Intuitionistic successor of `x` with `y R w`. -/ | y
  /-- Modal successor of `x` with no outgoing transitions. -/ | z
  /-- Modal successor of `y` with no outgoing transitions. -/ | w
  /-- Designated exploding world with `expl R expl`. -/ | expl
  deriving DecidableEq
/-- Explicit `Fintype` instance on `FigNdb1World`. -/
instance instFintypeFigNdb1World : Fintype FigNdb1World where
  elems := {.x, .y, .z, .w, .expl}
  complete := by rintro (_ | _ | _ | _ | _) <;> simp
/-- `FigNdb1World` has `5` worlds. -/
@[simp] theorem card_figNdb1World : Fintype.card FigNdb1World = 5 := by decide

/-- Five-world `CKFrame` on `FigNdb1World` with `x ≤ y`, `x R z`, `y R w`, and `expl R expl`. -/
def figNdb1Frame : CKFrame FigNdb1World where
  le a b := a = b ∨ (a = .x ∧ b = .y)
  le_refl _ := Or.inl rfl
  le_trans {a b c} hab hbc := by
    rcases a with _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ <;>
      rcases c with _ | _ | _ | _ | _ <;> simp_all
  expl := .expl
  eq_of_expl_le {a} h := by rcases a with _ | _ | _ | _ | _ <;> simp_all
  rel a b := (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .w) ∨ (a = .expl ∧ b = .expl)
  rel_expl_iff {a} := by rcases a with _ | _ | _ | _ | _ <;> simp
/-- Designated exploding world of `figNdb1Frame`. -/
@[simp] theorem figNdb1Frame_expl : figNdb1Frame.expl = .expl := by rfl
/-- Intuitionistic accessibility on `figNdb1Frame`. -/
@[simp] theorem figNdb1Frame_le_iff (a b : FigNdb1World) :
    figNdb1Frame.le a b ↔ a = b ∨ (a = .x ∧ b = .y) := by rfl
/-- Modal accessibility on `figNdb1Frame`. -/
@[simp] theorem figNdb1Frame_rel_iff (a b : FigNdb1World) :
    figNdb1Frame.rel a b ↔
      (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .w) ∨ (a = .expl ∧ b = .expl) := by rfl

/-- Valuation on `figNdb1Frame` assigning `{w, expl}` to every propositional variable. -/
def figNdb1Valuation (P : Type u) : CKValuation P figNdb1Frame where
  val _ := {.w, .expl}
  val_upper _ {a b} hle ha := by
    rcases a with _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ <;> simp_all
  expl_mem _ := by simp
/-- Membership characterization for `figNdb1Valuation`. -/
@[simp] theorem mem_figNdb1Valuation_iff (r : P) (a : FigNdb1World) :
    a ∈ figNdb1Valuation P r ↔ a = .w ∨ a = .expl := by rfl

/-- In `(figNdb1Frame, figNdb1Valuation P)`, world `x` refutes `¬□⊥ → (¬¬□p → □¬¬p)`. -/
theorem figNdb1Frame_not_forces_notBoxBotImpNnBoxImpBoxNn (p : P) :
    ¬ IntBoxFormula.CKForces figNdb1Frame (figNdb1Valuation P) .x
        (notBoxBotImpNnBoxImpBoxNn p) := by
  rw [notBoxBotImpNnBoxImpBoxNn_def, nnBoxImpBoxNn_def, IntBoxFormula.ckForces_imp]; intro himp₁
  have hneg_bb : IntBoxFormula.CKForces figNdb1Frame (figNdb1Valuation P) .x
      IntBoxFormula.bot.box.neg := by
    rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _) hxu hbox
    · rw [IntBoxFormula.ckForces_box] at hbox
      have hz := hbox (figNdb1Frame.le_refl .x) (by simp : figNdb1Frame.rel .x .z)
      rw [IntBoxFormula.ckForces_bot, figNdb1Frame_expl] at hz; exact absurd hz (by decide)
    · rw [IntBoxFormula.ckForces_box] at hbox
      have hw := hbox (figNdb1Frame.le_refl .y) (by simp : figNdb1Frame.rel .y .w)
      rw [IntBoxFormula.ckForces_bot, figNdb1Frame_expl] at hw; exact absurd hw (by decide)
    · simp at hxu
    · simp at hxu
    · rfl
  have himp₂ := himp₁ (figNdb1Frame.le_refl .x) hneg_bb
  rw [IntBoxFormula.ckForces_imp] at himp₂
  have hybox : IntBoxFormula.CKForces figNdb1Frame (figNdb1Valuation P) .y
      (IntBoxFormula.var p).box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hle hrel <;>
      simp only [figNdb1Frame_le_iff, figNdb1Frame_rel_iff, IntBoxFormula.ckForces_var,
        mem_figNdb1Valuation_iff, reduceCtorEq, and_false, or_self, or_false, and_true,
        or_true] at hle hrel ⊢
  have hnn : IntBoxFormula.CKForces figNdb1Frame (figNdb1Valuation P) .x
      (IntBoxFormula.var p).box.neg.neg := by
    rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _) hxu huneg
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (by simp : figNdb1Frame.le .x .y) hybox) (by decide))
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (figNdb1Frame.le_refl .y) hybox) (by decide))
    · simp at hxu
    · simp at hxu
    · rfl
  have hboxnn := himp₂ (figNdb1Frame.le_refl .x) hnn
  rw [IntBoxFormula.ckForces_box] at hboxnn
  have hznn := hboxnn (figNdb1Frame.le_refl .x) (by simp : figNdb1Frame.rel .x .z)
  rw [IntBoxFormula.ckForces_neg] at hznn
  have hzneg : IntBoxFormula.CKForces figNdb1Frame (figNdb1Valuation P) .z
      (IntBoxFormula.var p).neg := by
    rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _) hzu hup <;>
      simp only [figNdb1Frame_le_iff, IntBoxFormula.ckForces_var, mem_figNdb1Valuation_iff,
        reduceCtorEq, and_false, or_self, or_false, and_true] at hzu hup ⊢
  exact absurd (hznn (figNdb1Frame.le_refl .z) hzneg) (by decide)

/-- `¬□⊥ → (¬¬□p → □¬¬p)` is not derivable in $\mathsf{CK}_{\Box}$. -/
theorem not_ckBoxDerives_notBoxBotImpNnBoxImpBoxNn (p : P) :
    ¬ CKBoxDerives ∅ (notBoxBotImpNnBoxImpBoxNn p) := fun hder ↦
  figNdb1Frame_not_forces_notBoxBotImpNnBoxImpBoxNn p
    (CKBoxDerives.sound hder figNdb1Frame (figNdb1Valuation P) .x fun _ h ↦ h.elim)

/-- `¬□⊥ → (¬¬□p → □¬¬p)` is not derivable in $\mathsf{CK}$. -/
theorem not_ck_derives_notBoxBotImpNnBoxImpBoxNn (p : P) :
    ¬ CKDerives ∅ ∅ (notBoxBotImpNnBoxImpBoxNn p).toIntModalFormula := fun hder ↦ by
  have hder' : CKDerives ∅ (IntBoxFormula.toIntModalFormula '' ∅)
      (notBoxBotImpNnBoxImpBoxNn p).toIntModalFormula := by simpa using hder
  exact not_ckBoxDerives_notBoxBotImpNnBoxImpBoxNn p
    (CKDerives.ckDerives_empty_toIntModalFormula_iff.mp hder')

end WeakNormalitySeparations

/-! ### Weak Normality Diamond-Free Non-Inclusions and Open Problems -/

section WeakNormalityDiagram

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$ is not contained
in that of $\mathsf{CK}$. -/
theorem not_ckNdbIdb_diamondFreeFragmentSub_ck {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p q} ∅ := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  exact not_ck_derives_notBoxBotImpNnBoxImpBoxNn p
    (hsub (notBoxBotImpNnBoxImpBoxNn p) (ckNdbIdb_derives_notBoxBotImpNnBoxImpBoxNn hpq p))

/-- Non-conservativity of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$ over
$\mathsf{CK}_{\Box}$ for `p ≠ q`. -/
theorem not_isConservativeOverCKBox_ckNdbIdb {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.IsConservativeOverCKBox
      {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty,
    IntModalFormula.sameDiamondFreeFragment_iff_sub_and_sub]
  exact fun h ↦ not_ckNdbIdb_diamondFreeFragmentSub_ck hpq h.1

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ is not contained in that
of $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$. -/
theorem not_ckNdIdb_diamondFreeFragmentSub_ckNdbIdb {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  exact not_ckNdbIdb_derives_nnBoxImpBoxNn p q p
    (hsub (nnBoxImpBoxNn p) (ckNdIdb_derives_nnBoxImpBoxNn hpq p))

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ is not contained in that
of $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$. -/
theorem not_ckNdIdb_diamondFreeFragmentSub_ckNdbCdIdb {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  exact not_ckNdbCdIdb_derives_nnBoxImpBoxNn p q p
    (hsub (nnBoxImpBoxNn p) (ckNdIdb_derives_nnBoxImpBoxNn hpq p))

/-- For `p ≠ q`, the diamond-free fragment of $\mathsf{IK}$ is not contained in that of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$. -/
theorem not_ik_diamondFreeFragmentSub_ckNdbCdIdb {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  have hik := (ckNdIdb_derives_nnBoxImpBoxNn hpq p).mono_ax
    (Ax₂ := {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q})
    fun α hα ↦ by rcases hα with rfl | rfl <;> simp
  exact not_ckNdbCdIdb_derives_nnBoxImpBoxNn p q p (hsub (nnBoxImpBoxNn p) hik)

/-- Diamond-free fragment inclusion $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus
\mathsf{I}_{\Diamond\Box} \subseteq_{\Box} \mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$. -/
theorem ckNdbIdb_diamondFreeFragmentSub_ckNdIdb {P : Type u} (p q : P) :
    IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]
  refine fun φ hder ↦ ckDerives_of_forall_derives_ax (fun α hα ↦ ?_) hder
  rcases hα with rfl | rfl
  · exact CKDerives.axNdb_of_axNd (Set.mem_insert _ _)
  · exact CKDerives.axExt
      (IntModalFormula.subset_substClosure _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Diamond-free fragment inclusion $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus
\mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box} \subseteq_{\Box} \mathsf{IK}$. -/
theorem ckNdbCdIdb_diamondFreeFragmentSub_ik {P : Type u} (p q : P) :
    IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]
  refine fun φ hder ↦ ckDerives_of_forall_derives_ax (fun α hα ↦ ?_) hder
  rcases hα with rfl | rfl | rfl
  · exact CKDerives.axNdb_of_axNd (Set.mem_insert _ _)
  · exact CKDerives.axExt
      (IntModalFormula.subset_substClosure _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Failure of the diamond-free inclusion $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus
\mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box} \subseteq_{\Box} \mathsf{CK} \oplus
\mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ implies failure of both
$\mathsf{IK} \subseteq_{\Box} \mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ and $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus
\mathsf{C}_\Diamond \oplus \mathsf{I}_{\Diamond\Box} \subseteq_{\Box} \mathsf{CK} \oplus
\mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$. -/
theorem figNdb_middle_question_mark_implies_others {P : Type u} (p q : P)
    (hmid : ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}) :
    (¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}) ∧
    (¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula p q}) := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty] at hmid
  refine ⟨fun htop ↦ hmid fun φ hφ ↦ ?_, fun hbot ↦ hmid fun φ hφ ↦ ?_⟩
  · exact (IntModalFormula.diamondFreeFragmentSub_iff_empty.mp htop) φ
      ((IntModalFormula.diamondFreeFragmentSub_iff_empty.mp
        (ckNdbCdIdb_diamondFreeFragmentSub_ik p q)) φ hφ)
  · exact (IntModalFormula.diamondFreeFragmentSub_iff_empty.mp
      (ckNdbIdb_diamondFreeFragmentSub_ckNdIdb p q)) φ
      ((IntModalFormula.diamondFreeFragmentSub_iff_empty.mp hbot) φ hφ)

/-- Open question asking whether the diamond-free fragments of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$ and
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ coincide over a countably infinite propositional variable alphabet. -/
def OpenQuestion2Coincidence : Prop :=
  IntModalFormula.SameDiamondFreeFragment
    ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
    {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
      IntModalFormula.axIdbFormula (0 : ℕ) 1}
/-- Definitional expansion of `OpenQuestion2Coincidence`. -/
theorem openQuestion2Coincidence_def :
    OpenQuestion2Coincidence = IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ))
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
        IntModalFormula.axIdbFormula (0 : ℕ) 1} := by rfl
/-- Characterization of `OpenQuestion2Coincidence`. -/
@[simp, grind =] theorem openQuestion2Coincidence_iff :
    OpenQuestion2Coincidence ↔ IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ))
      {IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
        IntModalFormula.axIdbFormula (0 : ℕ) 1} := by rfl

/-- Open question asking whether the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{I}_{\Diamond\Box}$ is finitely
axiomatizable over $\mathsf{CK}_{\Box}$ on a countably infinite propositional variable alphabet. -/
def OpenQuestion2FinAxiomatizableLeft : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment
    ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
/-- Definitional expansion of `OpenQuestion2FinAxiomatizableLeft`. -/
theorem openQuestion2FinAxiomatizableLeft_def :
    OpenQuestion2FinAxiomatizableLeft = IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ)) := by rfl
/-- Characterization of `OpenQuestion2FinAxiomatizableLeft`. -/
@[simp, grind =] theorem openQuestion2FinAxiomatizableLeft_iff :
    OpenQuestion2FinAxiomatizableLeft ↔ IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ)) := by rfl

/-- Open question asking whether the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box} \oplus \mathsf{C}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ is finitely axiomatizable over $\mathsf{CK}_{\Box}$ on a countably
infinite propositional variable alphabet. -/
def OpenQuestion2FinAxiomatizableRight : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment
    ({IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
      IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ))
/-- Definitional expansion of `OpenQuestion2FinAxiomatizableRight`. -/
theorem openQuestion2FinAxiomatizableRight_def :
    OpenQuestion2FinAxiomatizableRight = IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
        IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ)) := by rfl
/-- Characterization of `OpenQuestion2FinAxiomatizableRight`. -/
@[simp, grind =] theorem openQuestion2FinAxiomatizableRight_iff :
    OpenQuestion2FinAxiomatizableRight ↔ IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdbFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
        IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ)) := by rfl

/-- If `OpenQuestion2Coincidence` holds, then `OpenQuestion2FinAxiomatizableLeft` and
`OpenQuestion2FinAxiomatizableRight` are equivalent. -/
theorem openQuestion2FinAxiomatizable_iff_of_coincidence (h : OpenQuestion2Coincidence) :
    OpenQuestion2FinAxiomatizableLeft ↔ OpenQuestion2FinAxiomatizableRight := by
  rw [openQuestion2Coincidence_iff, IntModalFormula.sameDiamondFreeFragment_iff] at h
  rw [openQuestion2FinAxiomatizableLeft_iff, openQuestion2FinAxiomatizableRight_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff]
  exact exists_congr fun _ ↦ forall_congr' fun Γ ↦ forall_congr' fun φ ↦
    iff_congr (h Γ φ) Iff.rfl

end WeakNormalityDiagram

/-! ### Subsection VIII-B: Weak Constant Domain Axiom $\mathsf{wCD}$ -/

section WeakConstantDomainDerivability
variable {P : Type u}

/-- Over $\mathsf{CK}$, `axIdbFormula p q` (`p ≠ q`) derives every schema instance
`axWCDSchema φ ψ`
($\Box(\varphi \vee \psi) \to ((\Diamond\varphi \to \Box\psi) \to \Box\psi)$). -/
theorem ckIdb_derives_axWCDSchema {Ax Γ : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) (φ ψ : IntModalFormula P) :
    CKDerives Ax Γ (IntModalFormula.axWCDSchema φ ψ) := by
  rw [IntModalFormula.axWCDSchema_def, ← CKDerives.insert_iff, ← CKDerives.insert_iff]
  let Γ₁ : Set (IntModalFormula P) := insert (φ.dia.imp ψ.box) (insert (φ.or ψ).box Γ)
  have hidb : CKDerives Ax Γ₁ ((φ.dia.imp ψ.box).imp (φ.imp ψ).box) := by
    rw [← IntModalFormula.axIdbSchema_def]
    exact .axExt (IntModalFormula.axIdbSchema_mem_substClosure hpq hIdb φ ψ)
  have hbox_imp : CKDerives Ax Γ₁ (φ.imp ψ).box := .mp hidb (.hyp (Set.mem_insert _ _))
  have hbox_or : CKDerives Ax Γ₁ (φ.or ψ).box :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hprop : CKDerives Ax ∅ ((φ.or ψ).imp ((φ.imp ψ).imp ψ)) := by
    rw [← CKDerives.insert_iff, ← CKDerives.insert_iff]
    exact CKDerives.or_elim (.hyp (Set.mem_insert _ _)) (CKDerives.imp_self ψ)
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact .mp (.mp (.axKb (φ.imp ψ) ψ) (.mp (CKDerives.box_imp hprop) hbox_or)) hbox_imp

/-- Over $\mathsf{CK}$, `axIdbFormula p q` (`p ≠ q`) derives `axWCDFormula p q`. -/
theorem ckIdb_derives_axWCDFormula {Ax Γ : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) :
    CKDerives Ax Γ (IntModalFormula.axWCDFormula p q) := by
  rw [IntModalFormula.axWCDFormula_def, ← IntModalFormula.axWCDSchema_def]
  exact ckIdb_derives_axWCDSchema hpq hIdb (.var p) (.var q)

/-- Adding `axWCDFormula p q` to an axiom set containing `axIdbFormula p q` (`p ≠ q`) preserves
derivability. -/
theorem ckDerives_insert_axWCD_iff_of_axIdb {Ax Γ : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) {φ : IntModalFormula P} :
    CKDerives (insert (IntModalFormula.axWCDFormula p q) Ax) Γ φ ↔ CKDerives Ax Γ φ := by
  refine ⟨ckDerives_of_forall_derives_ax fun α hα ↦ ?_,
    CKDerives.mono_ax (Set.subset_insert _ _)⟩
  rcases Set.mem_insert_iff.mp hα with rfl | hmem
  · exact ckIdb_derives_axWCDFormula hpq hIdb
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure Ax hmem)

/-- For distinct `p ≠ q`, $\mathsf{CK} \oplus \mathsf{wCD}$ is conservative over
$\mathsf{CK}_{\Box}$. -/
theorem ckWCD_isConservativeOverCKBox {p q : P} (hpq : p ≠ q) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axWCDFormula p q} : Set (IntModalFormula P)) := by
  refine isConservativeOverCKBox_of_forall_derives (fun α hα ↦ ?_)
    (ckIdb_isConservativeOverCKBox p q)
  rw [Set.mem_singleton_iff.mp hα]; exact ckIdb_derives_axWCDFormula hpq (Set.mem_singleton _)

/-- For distinct `p ≠ q`, $\mathsf{CK} \oplus \mathsf{C}_\Diamond \oplus \mathsf{wCD}$ is
conservative over $\mathsf{CK}_{\Box}$. -/
theorem ckCdWCD_isConservativeOverCKBox {p q : P} (hpq : p ≠ q) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axCdFormula p q, IntModalFormula.axWCDFormula p q} :
        Set (IntModalFormula P)) := by
  refine isConservativeOverCKBox_of_forall_derives (fun α hα ↦ ?_)
    (ckCdIdb_isConservativeOverCKBox p q)
  rcases hα with rfl | rfl
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure _ (Set.mem_insert _ _))
  · exact ckIdb_derives_axWCDFormula hpq (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end WeakConstantDomainDerivability

/-! ### Separation of $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$
from $\mathsf{FIK}$ and of $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$ from
$\mathsf{CK}$ -/

section WeakConstantDomainSeparations
variable {P : Type u}

/-- Axiom set `{axNdFormula, axCdFormula p q, axWCDFormula p q}` of $\mathsf{FIK}$. -/
def fikAxiomSet (p q : P) : Set (IntModalFormula P) :=
  {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q, IntModalFormula.axWCDFormula p q}
/-- Definitional expansion of `fikAxiomSet`. -/
theorem fikAxiomSet_def (p q : P) : fikAxiomSet p q =
    {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axWCDFormula p q} := by rfl
/-- Membership characterization for `fikAxiomSet`. -/
@[simp, grind =] theorem mem_fikAxiomSet_iff {p q : P} {α : IntModalFormula P} :
    α ∈ fikAxiomSet p q ↔ α = IntModalFormula.axNdFormula ∨ α = IntModalFormula.axCdFormula p q ∨
      α = IntModalFormula.axWCDFormula p q := by rfl

/-- Six-world carrier `{x, y, z, w, s, expl}` for the $\mathsf{FIK}$-frame refuting
`¬¬□p → □¬¬p`. -/
inductive FIKCounterWorld : Type
  /-- Base world with `x ≤ y` and `x R z`. -/ | x
  /-- Intuitionistic successor of `x` with `y R w`. -/ | y
  /-- Modal successor of `x` with `z ≤ w` and `z ≤ s`. -/ | z
  /-- Modal successor of `y` and intuitionistic successor of `z`, where `p` holds. -/ | w
  /-- Intuitionistic successor of `z` where `p` fails (and hence `¬p` holds). -/ | s
  /-- Designated exploding world with `expl R expl`. -/ | expl
  deriving DecidableEq
/-- Explicit `Fintype` instance on `FIKCounterWorld`. -/
instance instFintypeFIKCounterWorld : Fintype FIKCounterWorld where
  elems := {.x, .y, .z, .w, .s, .expl}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> simp
/-- `FIKCounterWorld` has `6` worlds. -/
@[simp] theorem card_fikCounterWorld : Fintype.card FIKCounterWorld = 6 := by decide

private def fikCounterLe (a b : FIKCounterWorld) : Prop :=
  a = b ∨ (a = .x ∧ b = .y) ∨ (a = .z ∧ (b = .w ∨ b = .s))
private def fikCounterRel (a b : FIKCounterWorld) : Prop :=
  (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .w) ∨ (a = .expl ∧ b = .expl)

/-- Six-world `CKFrame` satisfying `SatisfiesNdSuff` and `SatisfiesCdStrong` (validating
$\mathsf{FIK}$), refuting `¬¬□p → □¬¬p` at `x`. -/
def fikCounterFrame : CKFrame FIKCounterWorld where
  le := fikCounterLe
  le_refl _ := Or.inl rfl
  le_trans {a b c} hab hbc := by
    rcases a with _ | _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ | _ <;>
      rcases c with _ | _ | _ | _ | _ | _ <;> simp_all [fikCounterLe]
  expl := .expl
  eq_of_expl_le {a} h := by rcases a with _ | _ | _ | _ | _ | _ <;> simp_all [fikCounterLe]
  rel := fikCounterRel
  rel_expl_iff {a} := by rcases a with _ | _ | _ | _ | _ | _ <;> simp [fikCounterRel]
/-- Designated exploding world of `fikCounterFrame`. -/
@[simp] theorem fikCounterFrame_expl : fikCounterFrame.expl = .expl := by rfl
/-- Intuitionistic accessibility on `fikCounterFrame`. -/
@[simp] theorem fikCounterFrame_le_iff (a b : FIKCounterWorld) :
    fikCounterFrame.le a b ↔ a = b ∨ (a = .x ∧ b = .y) ∨ (a = .z ∧ (b = .w ∨ b = .s)) := by rfl
/-- Modal accessibility on `fikCounterFrame`. -/
@[simp] theorem fikCounterFrame_rel_iff (a b : FIKCounterWorld) :
    fikCounterFrame.rel a b ↔
      (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .w) ∨ (a = .expl ∧ b = .expl) := by rfl

/-- `fikCounterFrame` satisfies `CKFrame.SatisfiesNdSuff`. -/
theorem fikCounterFrame_satisfiesNdSuff : fikCounterFrame.SatisfiesNdSuff := by
  rw [CKFrame.satisfiesNdSuff_iff]; rintro (_ | _ | _ | _ | _ | _) h <;> simp_all
/-- `fikCounterFrame` satisfies `CKFrame.SatisfiesCdStrong`. -/
theorem fikCounterFrame_satisfiesCdStrong : fikCounterFrame.SatisfiesCdStrong := by
  rw [CKFrame.satisfiesCdStrong_iff]
  rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) hxy hxz <;>
    simp_all
/-- `fikCounterFrame` validates every axiom of `fikAxiomSet p₀ q₀`. -/
theorem fikCounterFrame_validOnFrameAxioms_fik (p₀ q₀ : P) :
    IntModalFormula.ValidOnFrameAxioms fikCounterFrame (fikAxiomSet p₀ q₀) := by
  rw [IntModalFormula.validOnFrameAxioms_iff]
  intro α hα; rcases mem_fikAxiomSet_iff.mp hα with rfl | rfl | rfl
  · exact fikCounterFrame_satisfiesNdSuff.validOnFrame_axNdFormula
  · exact fikCounterFrame_satisfiesCdStrong.validOnFrame_axCdFormula p₀ q₀
  · exact fikCounterFrame_satisfiesCdStrong.validOnFrame_axWCDFormula p₀ q₀

/-- Valuation on `fikCounterFrame` assigning `{w, expl}` to every propositional variable. -/
def fikCounterValuation (P : Type u) : CKValuation P fikCounterFrame where
  val _ := {.w, .expl}
  val_upper _ {a b} hle ha := by
    rcases a with _ | _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ | _ <;> simp_all
  expl_mem _ := by simp
/-- Membership characterization for `fikCounterValuation`. -/
@[simp] theorem mem_fikCounterValuation_iff (r : P) (a : FIKCounterWorld) :
    a ∈ fikCounterValuation P r ↔ a = .w ∨ a = .expl := by rfl

/-- In `(fikCounterFrame, fikCounterValuation P)`, world `x` refutes `¬¬□p → □¬¬p`. -/
theorem fikCounterFrame_not_forces_nnBoxImpBoxNn (p : P) :
    ¬ IntBoxFormula.CKForces fikCounterFrame (fikCounterValuation P) .x (nnBoxImpBoxNn p) := by
  rw [nnBoxImpBoxNn_def, IntBoxFormula.ckForces_imp]; intro himp
  have hybox : IntBoxFormula.CKForces fikCounterFrame (fikCounterValuation P) .y
      (IntBoxFormula.var p).box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) hle hrel <;>
      simp only [fikCounterFrame_le_iff, fikCounterFrame_rel_iff, IntBoxFormula.ckForces_var,
        mem_fikCounterValuation_iff, reduceCtorEq, and_false, or_self, or_false, and_true,
        or_true] at hle hrel ⊢
  have hnn : IntBoxFormula.CKForces fikCounterFrame (fikCounterValuation P) .x
      (IntBoxFormula.var p).box.neg.neg := by
    rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _ | _) hxu huneg
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (by simp : fikCounterFrame.le .x .y) hybox) (by decide))
    · rw [IntBoxFormula.ckForces_neg] at huneg
      exact False.elim (absurd (huneg (fikCounterFrame.le_refl .y) hybox) (by decide))
    · simp at hxu
    · simp at hxu
    · simp at hxu
    · rfl
  have hboxnn := himp (fikCounterFrame.le_refl .x) hnn
  rw [IntBoxFormula.ckForces_box] at hboxnn
  have hznn := hboxnn (fikCounterFrame.le_refl .x) (by simp : fikCounterFrame.rel .x .z)
  rw [IntBoxFormula.ckForces_neg] at hznn
  have hsneg : IntBoxFormula.CKForces fikCounterFrame (fikCounterValuation P) .s
      (IntBoxFormula.var p).neg := by
    rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _ | _) hsu hup <;>
      simp only [fikCounterFrame_le_iff, IntBoxFormula.ckForces_var, mem_fikCounterValuation_iff,
        reduceCtorEq, and_false, or_self, or_false, false_or, and_true] at hsu hup ⊢
  exact absurd (hznn (by simp : fikCounterFrame.le .z .s) hsneg) (by decide)

/-- `¬¬□p → □¬¬p` is not derivable in $\mathsf{FIK}$. -/
theorem not_fik_derives_nnBoxImpBoxNn (p₀ q₀ p : P) :
    ¬ CKDerives (fikAxiomSet p₀ q₀) ∅ (nnBoxImpBoxNn p).toIntModalFormula := fun hder ↦
  fikCounterFrame_not_forces_nnBoxImpBoxNn p <|
    (IntBoxFormula.ckForces_toIntModalFormula_iff _ _ _ _).mp <|
      CKDerives.ckForces_of_forall_ckForces
        (fikCounterFrame_validOnFrameAxioms_fik p₀ q₀) hder fun _ h ↦ h.elim

/-- For `p₀ ≠ q₀` and any `p : P`, `¬¬□p → □¬¬p` is derivable in
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ but not in
$\mathsf{FIK}$. -/
theorem ckNdIdb_vs_fik_nnBoxImpBoxNn {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p : P) :
    CKDerives {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p₀ q₀} ∅
      (nnBoxImpBoxNn p).toIntModalFormula ∧
    ¬ CKDerives (fikAxiomSet p₀ q₀) ∅ (nnBoxImpBoxNn p).toIntModalFormula :=
  ⟨ckNdIdb_derives_nnBoxImpBoxNn hpq p, not_fik_derives_nnBoxImpBoxNn p₀ q₀ p⟩

/-- Diamond-free formula
$\mathsf{wCD}_\Box := \Box(p \vee q) \to ((\neg\Box\neg p \to \Box q) \to \Box q)$. -/
def axWCDbBoxFormula (p q : P) : IntBoxFormula P :=
  ((IntBoxFormula.var p).or (.var q)).box.imp
    ((((IntBoxFormula.var p).neg.box.neg).imp (IntBoxFormula.var q).box).imp
      (IntBoxFormula.var q).box)
/-- Definitional expansion of `axWCDbBoxFormula`. -/
theorem axWCDbBoxFormula_def (p q : P) : axWCDbBoxFormula p q =
    ((IntBoxFormula.var p).or (.var q)).box.imp
      ((((IntBoxFormula.var p).neg.box.neg).imp (IntBoxFormula.var q).box).imp
        (IntBoxFormula.var q).box) := by rfl
/-- Modal embedding of `axWCDbBoxFormula p q`. -/
@[simp, grind =] theorem axWCDbBoxFormula_toIntModalFormula (p q : P) :
    (axWCDbBoxFormula p q).toIntModalFormula =
      ((IntModalFormula.var p).or (.var q)).box.imp
        ((((IntModalFormula.var p).neg.box.neg).imp (IntModalFormula.var q).box).imp
          (IntModalFormula.var q).box) := by
  simp [axWCDbBoxFormula_def, IntBoxFormula.neg_def, IntModalFormula.neg_def]

/-- Over $\mathsf{CK} \oplus \mathsf{N}_\Diamond$, $\Diamond\varphi \to \neg\Box\neg\varphi$ is
derivable for every formula `φ`. -/
theorem ckNd_derives_dia_imp_not_box_neg {Ax Γ : Set (IntModalFormula P)}
    (hNd : IntModalFormula.axNdFormula ∈ Ax) (φ : IntModalFormula P) :
    CKDerives Ax Γ (φ.dia.imp φ.neg.box.neg) := by
  rw [IntModalFormula.neg_def, ← CKDerives.insert_iff, ← CKDerives.insert_iff]
  have hkd : CKDerives Ax (insert φ.neg.box (insert φ.dia Γ))
      (φ.neg.box.imp (φ.dia.imp IntModalFormula.bot.dia)) := by
    rw [IntModalFormula.neg_def]; exact .axKd φ IntModalFormula.bot
  have hdia_bot : CKDerives Ax (insert φ.neg.box (insert φ.dia Γ)) IntModalFormula.bot.dia :=
    .mp (.mp hkd (.hyp (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hnd : CKDerives Ax (insert φ.neg.box (insert φ.dia Γ))
      (IntModalFormula.bot.dia.imp IntModalFormula.bot) := by
    rw [← IntModalFormula.axNdFormula_def]
    exact .axExt (IntModalFormula.subset_substClosure Ax hNd)
  exact .mp hnd hdia_bot

/-- For distinct `p₀ ≠ q₀` and any `p, q : P`, $\mathsf{wCD}_\Box(p, q)$ is derivable in
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$. -/
theorem ckNdWCD_derives_axWCDb {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p q : P) :
    CKDerives {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p₀ q₀} ∅
      (axWCDbBoxFormula p q).toIntModalFormula := by
  let Ax : Set (IntModalFormula P) :=
    {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p₀ q₀}
  let vp : IntModalFormula P := .var p; let vq : IntModalFormula P := .var q
  rw [axWCDbBoxFormula_toIntModalFormula, ← CKDerives.insert_iff, ← CKDerives.insert_iff]
  let Γ₁ : Set (IntModalFormula P) := insert (vp.neg.box.neg.imp vq.box) (insert (vp.or vq).box ∅)
  have hwcd : CKDerives Ax Γ₁ ((vp.or vq).box.imp ((vp.dia.imp vq.box).imp vq.box)) := by
    rw [← IntModalFormula.axWCDSchema_def]
    exact .axExt (IntModalFormula.axWCDSchema_mem_substClosure hpq
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) vp vq)
  have hdia_to_boxq : CKDerives Ax Γ₁ (vp.dia.imp vq.box) :=
    CKDerives.imp_trans (ckNd_derives_dia_imp_not_box_neg (Set.mem_insert _ _) vp)
      (.hyp (Set.mem_insert _ _))
  exact .mp (.mp hwcd (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hdia_to_boxq

/-- Valuation on `figNdb1Frame` assigning `{z, expl}` to `p` and `{w, expl}` elsewhere. -/
noncomputable def figNdb1WCDbValuation (p : P) : CKValuation P figNdb1Frame := by
  classical
  exact {
    val := fun t ↦ if t = p then {.z, .expl} else {.w, .expl}
    val_upper := fun t {a b} hle ha ↦ by
      split_ifs at ha ⊢ <;>
        (rcases a with _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ <;> simp_all)
    expl_mem := fun t ↦ by split_ifs <;> simp }
/-- Membership characterization for `figNdb1WCDbValuation p` at `p`. -/
@[simp] theorem mem_figNdb1WCDbValuation_self (p : P) (a : FigNdb1World) :
    a ∈ figNdb1WCDbValuation p p ↔ a = .z ∨ a = .expl := by
  classical
  change a ∈ (if p = p then ({.z, .expl} : Set FigNdb1World) else {.w, .expl}) ↔ _; simp
/-- Membership characterization for `figNdb1WCDbValuation p` at `t ≠ p`. -/
theorem mem_figNdb1WCDbValuation_of_ne {p t : P} (h : t ≠ p) (a : FigNdb1World) :
    a ∈ figNdb1WCDbValuation p t ↔ a = .w ∨ a = .expl := by
  classical
  change a ∈ (if t = p then ({.z, .expl} : Set FigNdb1World) else {.w, .expl}) ↔ _; simp [h]

/-- For `p ≠ q`, world `x` in `(figNdb1Frame, figNdb1WCDbValuation p)` refutes
$\mathsf{wCD}_\Box(p, q)$. -/
theorem figNdb1Frame_not_forces_axWCDb {p q : P} (hpq : p ≠ q) :
    ¬ IntBoxFormula.CKForces figNdb1Frame (figNdb1WCDbValuation p) .x (axWCDbBoxFormula p q) := by
  rw [axWCDbBoxFormula_def, IntBoxFormula.ckForces_imp]; intro himp₁
  have hbox_or : IntBoxFormula.CKForces figNdb1Frame (figNdb1WCDbValuation p) .x
      ((IntBoxFormula.var p).or (.var q)).box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hle hrel <;>
      simp only [figNdb1Frame_le_iff, figNdb1Frame_rel_iff, IntBoxFormula.ckForces_or,
        IntBoxFormula.ckForces_var, mem_figNdb1WCDbValuation_self,
        mem_figNdb1WCDbValuation_of_ne hpq.symm, reduceCtorEq, and_false, or_self, or_false,
        and_true, or_true] at hle hrel ⊢
  have himp₂ := himp₁ (figNdb1Frame.le_refl .x) hbox_or
  rw [IntBoxFormula.ckForces_imp] at himp₂
  have hy_box_negp : IntBoxFormula.CKForces figNdb1Frame (figNdb1WCDbValuation p) .y
      (IntBoxFormula.var p).neg.box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hle hrel <;>
      first
      | (simp at hle; done) | (simp at hrel; done)
      | (rw [IntBoxFormula.ckForces_neg]; rintro (_ | _ | _ | _ | _) hwu hup <;>
          simp only [figNdb1Frame_le_iff, IntBoxFormula.ckForces_var, mem_figNdb1WCDbValuation_self,
            reduceCtorEq, and_false, or_self, or_false, and_true] at hwu hup ⊢)
  have hy_boxq : IntBoxFormula.CKForces figNdb1Frame (figNdb1WCDbValuation p) .y
      (IntBoxFormula.var q).box := by
    rw [IntBoxFormula.ckForces_box]
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hle hrel <;>
      simp only [figNdb1Frame_le_iff, figNdb1Frame_rel_iff, IntBoxFormula.ckForces_var,
        mem_figNdb1WCDbValuation_of_ne hpq.symm, reduceCtorEq, and_false, or_self, or_false,
        and_true, or_true] at hle hrel ⊢
  have hmid : IntBoxFormula.CKForces figNdb1Frame (figNdb1WCDbValuation p) .x
      (((IntBoxFormula.var p).neg.box.neg).imp (IntBoxFormula.var q).box) := by
    rw [IntBoxFormula.ckForces_imp]; rintro (_ | _ | _ | _ | _) hxu hneg
    · rw [IntBoxFormula.ckForces_neg] at hneg
      exact False.elim (absurd (hneg (by simp : figNdb1Frame.le .x .y) hy_box_negp) (by decide))
    · exact hy_boxq
    · simp at hxu
    · simp at hxu
    · exact forces_boxFormula_expl figNdb1Frame (figNdb1WCDbValuation p) _
  have hboxq := himp₂ (figNdb1Frame.le_refl .x) hmid
  rw [IntBoxFormula.ckForces_box] at hboxq
  have hzq := hboxq (figNdb1Frame.le_refl .x) (by simp : figNdb1Frame.rel .x .z)
  rw [IntBoxFormula.ckForces_var, mem_figNdb1WCDbValuation_of_ne hpq.symm] at hzq
  rcases hzq with h | h <;> exact absurd h (by decide)

/-- For distinct `p ≠ q`, $\mathsf{wCD}_\Box(p, q)$ is not derivable in $\mathsf{CK}_{\Box}$. -/
theorem not_ckBoxDerives_axWCDb {p q : P} (hpq : p ≠ q) :
    ¬ CKBoxDerives ∅ (axWCDbBoxFormula p q) := fun hder ↦
  figNdb1Frame_not_forces_axWCDb hpq
    (CKBoxDerives.sound hder figNdb1Frame (figNdb1WCDbValuation p) .x fun _ h ↦ h.elim)

/-- For distinct `p ≠ q`, $\mathsf{wCD}_\Box(p, q)$ is not derivable in $\mathsf{CK}$. -/
theorem not_ck_derives_axWCDb {p q : P} (hpq : p ≠ q) :
    ¬ CKDerives ∅ ∅ (axWCDbBoxFormula p q).toIntModalFormula := fun hder ↦ by
  have hder' : CKDerives ∅ (IntBoxFormula.toIntModalFormula '' ∅)
      (axWCDbBoxFormula p q).toIntModalFormula := by simpa using hder
  exact not_ckBoxDerives_axWCDb hpq (CKDerives.ckDerives_empty_toIntModalFormula_iff.mp hder')

end WeakConstantDomainSeparations

/-! ### Weak Constant-Domain Diamond-Free Non-Inclusions and Open Problems -/

section WeakConstantDomainDiagram

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$ is not contained in that of
$\mathsf{CK}$. -/
theorem not_ckNdWCD_diamondFreeFragmentSub_ck {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p q} ∅ := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  exact not_ck_derives_axWCDb hpq
    (hsub (axWCDbBoxFormula p q) (ckNdWCD_derives_axWCDb hpq p q))

/-- Non-conservativity of $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$ over
$\mathsf{CK}_{\Box}$ for `p ≠ q`. -/
theorem not_isConservativeOverCKBox_ckNdWCD {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.IsConservativeOverCKBox
      {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p q} := by
  rw [IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty,
    IntModalFormula.sameDiamondFreeFragment_iff_sub_and_sub]
  exact fun h ↦ not_ckNdWCD_diamondFreeFragmentSub_ck hpq h.1

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ is not contained in that
of $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$. -/
theorem not_ckNdIdb_diamondFreeFragmentSub_ckNdWCD {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  have hfik : CKDerives (fikAxiomSet p q) ∅ (nnBoxImpBoxNn p).toIntModalFormula :=
    (hsub (nnBoxImpBoxNn p) (ckNdIdb_derives_nnBoxImpBoxNn hpq p)).mono_ax fun α hα ↦ by
      rcases hα with rfl | rfl <;> simp
  exact not_fik_derives_nnBoxImpBoxNn p q p hfik

/-- For `p ≠ q`, the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ is not contained in that
of $\mathsf{FIK}$. -/
theorem not_ckNdIdb_diamondFreeFragmentSub_fik {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}
      (fikAxiomSet p q) := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  exact not_fik_derives_nnBoxImpBoxNn p q p
    (hsub (nnBoxImpBoxNn p) (ckNdIdb_derives_nnBoxImpBoxNn hpq p))

/-- For `p ≠ q`, the diamond-free fragment of $\mathsf{IK}$ is not contained in that of
$\mathsf{FIK}$. -/
theorem not_ik_diamondFreeFragmentSub_fik {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      (fikAxiomSet p q) := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]; intro hsub
  have hik := (ckNdIdb_derives_nnBoxImpBoxNn hpq p).mono_ax
    (Ax₂ := {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q})
    fun α hα ↦ by rcases hα with rfl | rfl <;> simp
  exact not_fik_derives_nnBoxImpBoxNn p q p (hsub (nnBoxImpBoxNn p) hik)

/-- Diamond-free fragment inclusion $\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus
\mathsf{wCD} \subseteq_{\Box} \mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ for `p ≠ q`. -/
theorem ckNdWCD_diamondFreeFragmentSub_ckNdIdb {P : Type u} {p q : P} (hpq : p ≠ q) :
    IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]
  refine fun φ hder ↦ ckDerives_of_forall_derives_ax (fun α hα ↦ ?_) hder
  rcases hα with rfl | rfl
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure _ (Set.mem_insert _ _))
  · exact ckIdb_derives_axWCDFormula hpq (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Diamond-free fragment inclusion $\mathsf{FIK} \subseteq_{\Box} \mathsf{IK}$ for `p ≠ q`. -/
theorem fik_diamondFreeFragmentSub_ik {P : Type u} {p q : P} (hpq : p ≠ q) :
    IntModalFormula.DiamondFreeFragmentSub (fikAxiomSet p q)
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty]
  refine fun φ hder ↦ ckDerives_of_forall_derives_ax (fun α hα ↦ ?_) hder
  rcases mem_fikAxiomSet_iff.mp hα with rfl | rfl | rfl
  · exact CKDerives.axExt (IntModalFormula.subset_substClosure _ (Set.mem_insert _ _))
  · exact CKDerives.axExt
      (IntModalFormula.subset_substClosure _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact ckIdb_derives_axWCDFormula hpq
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Failure of the diamond-free inclusion $\mathsf{FIK} \subseteq_{\Box} \mathsf{CK} \oplus
\mathsf{N}_\Diamond \oplus \mathsf{I}_{\Diamond\Box}$ implies failure of both
$\mathsf{IK} \subseteq_{\Box} \mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus
\mathsf{I}_{\Diamond\Box}$ and $\mathsf{FIK} \subseteq_{\Box} \mathsf{CK} \oplus
\mathsf{N}_\Diamond \oplus \mathsf{wCD}$. -/
theorem figWCD_middle_question_mark_implies_others {P : Type u} {p q : P} (hpq : p ≠ q)
    (hmid : ¬ IntModalFormula.DiamondFreeFragmentSub (fikAxiomSet p q)
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}) :
    (¬ IntModalFormula.DiamondFreeFragmentSub
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q}
      {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}) ∧
    (¬ IntModalFormula.DiamondFreeFragmentSub (fikAxiomSet p q)
      {IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula p q}) := by
  rw [IntModalFormula.diamondFreeFragmentSub_iff_empty] at hmid
  refine ⟨fun htop ↦ hmid fun φ hφ ↦ ?_, fun hbot ↦ hmid fun φ hφ ↦ ?_⟩
  · exact (IntModalFormula.diamondFreeFragmentSub_iff_empty.mp htop) φ
      ((IntModalFormula.diamondFreeFragmentSub_iff_empty.mp
        (fik_diamondFreeFragmentSub_ik hpq)) φ hφ)
  · exact (IntModalFormula.diamondFreeFragmentSub_iff_empty.mp
      (ckNdWCD_diamondFreeFragmentSub_ckNdIdb hpq)) φ
      ((IntModalFormula.diamondFreeFragmentSub_iff_empty.mp hbot) φ hφ)

/-- Open question asking whether the diamond-free fragments of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$ and $\mathsf{FIK}$ coincide over a
countably infinite propositional variable alphabet. -/
def OpenQuestion3Coincidence : Prop :=
  IntModalFormula.SameDiamondFreeFragment
    ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
    (fikAxiomSet (0 : ℕ) 1)
/-- Definitional expansion of `OpenQuestion3Coincidence`. -/
theorem openQuestion3Coincidence_def :
    OpenQuestion3Coincidence = IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ))
      (fikAxiomSet (0 : ℕ) 1) := by rfl
/-- Characterization of `OpenQuestion3Coincidence`. -/
@[simp, grind =] theorem openQuestion3Coincidence_iff :
    OpenQuestion3Coincidence ↔ IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ))
      (fikAxiomSet (0 : ℕ) 1) := by rfl

/-- Open question asking whether the diamond-free fragment of
$\mathsf{CK} \oplus \mathsf{N}_\Diamond \oplus \mathsf{wCD}$ is finitely axiomatizable over
$\mathsf{CK}_{\Box}$ on a countably infinite propositional variable alphabet. -/
def OpenQuestion3FinAxiomatizableLeft : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment
    ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
/-- Definitional expansion of `OpenQuestion3FinAxiomatizableLeft`. -/
theorem openQuestion3FinAxiomatizableLeft_def :
    OpenQuestion3FinAxiomatizableLeft = IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ)) := by rfl
/-- Characterization of `OpenQuestion3FinAxiomatizableLeft`. -/
@[simp, grind =] theorem openQuestion3FinAxiomatizableLeft_iff :
    OpenQuestion3FinAxiomatizableLeft ↔ IntModalFormula.HasFinAxiomatizableBoxFragment
      ({IntModalFormula.axNdFormula, IntModalFormula.axWCDFormula (0 : ℕ) 1} :
        Set (IntModalFormula ℕ)) := by rfl

/-- Open question asking whether the diamond-free fragment of $\mathsf{FIK}$ is finitely
axiomatizable over $\mathsf{CK}_{\Box}$ on a countably infinite propositional variable alphabet. -/
def OpenQuestion3FinAxiomatizableRight : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment (fikAxiomSet (0 : ℕ) 1)
/-- Definitional expansion of `OpenQuestion3FinAxiomatizableRight`. -/
theorem openQuestion3FinAxiomatizableRight_def :
    OpenQuestion3FinAxiomatizableRight =
      IntModalFormula.HasFinAxiomatizableBoxFragment (fikAxiomSet (0 : ℕ) 1) := by rfl
/-- Characterization of `OpenQuestion3FinAxiomatizableRight`. -/
@[simp, grind =] theorem openQuestion3FinAxiomatizableRight_iff :
    OpenQuestion3FinAxiomatizableRight ↔
      IntModalFormula.HasFinAxiomatizableBoxFragment (fikAxiomSet (0 : ℕ) 1) := by rfl

/-- If `OpenQuestion3Coincidence` holds, then `OpenQuestion3FinAxiomatizableLeft` and
`OpenQuestion3FinAxiomatizableRight` are equivalent. -/
theorem openQuestion3FinAxiomatizable_iff_of_coincidence (h : OpenQuestion3Coincidence) :
    OpenQuestion3FinAxiomatizableLeft ↔ OpenQuestion3FinAxiomatizableRight := by
  rw [openQuestion3Coincidence_iff, IntModalFormula.sameDiamondFreeFragment_iff] at h
  rw [openQuestion3FinAxiomatizableLeft_iff, openQuestion3FinAxiomatizableRight_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff]
  exact exists_congr fun _ ↦ forall_congr' fun Γ ↦ forall_congr' fun φ ↦
    iff_congr (h Γ φ) Iff.rfl

end WeakConstantDomainDiagram

end Papers.arxiv_2408_00262
