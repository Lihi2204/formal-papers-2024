module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Collapsing Constructive
   and Intuitionistic Modal Logics", arXiv:2408.16428 (v1), https://arxiv.org/abs/2408.16428v1.
   Original paper copyright (c) 2024 Leonardo Pacheco, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv_2408_16428/README.md.
-/

public import Papers.arxiv_2408_16428.Defs

/-!
# Preliminary Results, Confluence Equivalences, and Soundness for Constructive Modal Logics

Formalization of Sections 2 and 3.1 of Leonardo Pacheco,
*Collapsing Constructive and Intuitionistic Modal Logics* (`arXiv:2408.16428v1`,
`collapsing-c-and-i.tex`), together with logic separation witnesses
and model/frame counterexamples for literal printed reading variants.

## Main declarations

- `Arxiv240816428.ModalLogic.nAx_mem_ckbLogic`, `Arxiv240816428.ModalLogic.dpAx_mem_ckbLogic`:
  direct Hilbert derivations of `N` and `DP` in `ckbLogic`.
- `Arxiv240816428.CKFrame.ulift`, `Arxiv240816428.CKModel.ulift`,
  `Arxiv240816428.CKModel.satisfies_ulift_iff`: universe lifting for `CK`-frames and `CK`-models.
- `Arxiv240816428.CKModel.satisfies_dia_iff_of_isForwardConfluent`,
  `Arxiv240816428.CKModel.satisfies_dia_iff_exists_of_isForwardConfluent`,
  `Arxiv240816428.CKModel.satisfies_dia_iff_exists_of_isIKModel`,
  `Arxiv240816428.CKModel.satisfies_dia_iff_exists_of_isIKBModel`,
  `Arxiv240816428.CKModel.exists_fallible_ckbModel_satisfies_dia_not_exists_rel`: classical diamond
  characterization under forward confluence and sharpness at fallible worlds.
- `Arxiv240816428.CKModel.counterexampleSymmNotConfluent`,
  `Arxiv240816428.CKModel.counterexampleSymmNotConfluent_fallible_eq_empty`,
  `Arxiv240816428.CKModel.counterexampleSymmNotConfluent_symm`,
  `Arxiv240816428.CKModel.not_isForwardConfluent_counterexampleSymmNotConfluent`,
  `Arxiv240816428.CKModel.not_satisfies_bBoxAx_counterexampleSymmNotConfluent`,
  `Arxiv240816428.CKModel.exists_symm_ckModel_not_satisfies_bBoxAx`: 3-world symmetric
  non-confluent countermodel refuting `B_□`.
- `Arxiv240816428.CKFrame.isForwardConfluent_iff_isBackwardConfluent_of_symm`,
  `Arxiv240816428.CKModel.isForwardConfluent_iff_isBackwardConfluent_of_symm`,
  `Arxiv240816428.CKFrame.isCKBFrame_iff_symm_and_isForwardConfluent`,
  `Arxiv240816428.CKFrame.isCKBFrame_iff_symm_and_isBackwardConfluent`,
  `Arxiv240816428.CKModel.isCKBModel_iff_symm_and_isForwardConfluent`,
  `Arxiv240816428.CKModel.isCKBModel_iff_symm_and_isBackwardConfluent`: equivalence of forward and
  backward confluence for symmetric relations.
- `Arxiv240816428.CKModel.satisfies_nAx_of_fallible_rel_back`,
  `Arxiv240816428.CKModel.satisfies_dpAx_of_isForwardConfluent`,
  `Arxiv240816428.CKModel.satisfies_fsAx_of_isConfluent`,
  `Arxiv240816428.CKModel.satisfies_fsAx_of_isCKBModel`,
  `Arxiv240816428.CKModel.satisfies_dpAx_of_isCKBModel`,
  `Arxiv240816428.CKModel.satisfies_nAx_of_isCKBModel`,
  `Arxiv240816428.BimodalFormula.fsAx_ckbValid`, `Arxiv240816428.BimodalFormula.dpAx_ckbValid`,
  `Arxiv240816428.BimodalFormula.nAx_ckbValid`: de Groot–Shillito–Clouston semantic validation of
  `N`, `DP`, and `FS`.
- `Arxiv240816428.CKModel.satisfies_kBoxAx`, `Arxiv240816428.CKModel.satisfies_kDiaAx`,
  `Arxiv240816428.CKModel.satisfies_bBoxAx_of_isForwardConfluent_of_symm`,
  `Arxiv240816428.CKModel.satisfies_bDiaAx_of_symm`,
  `Arxiv240816428.CKModel.satisfies_of_mem_ckLogic`,
  `Arxiv240816428.CKModel.satisfies_of_mem_ikLogic`,
  `Arxiv240816428.CKModel.satisfies_of_mem_ckbLogic`,
  `Arxiv240816428.CKModel.satisfies_of_mem_ikbLogic`,
  `Arxiv240816428.BimodalFormula.ckValid_of_mem_ckLogic`,
  `Arxiv240816428.BimodalFormula.ikValid_of_mem_ikLogic`,
  `Arxiv240816428.BimodalFormula.ckbValid_of_mem_ckbLogic`,
  `Arxiv240816428.BimodalFormula.ikbValid_of_mem_ikbLogic`: soundness of `CK`, `IK`, `CKB`, and
  `IKB`.
- `Arxiv240816428.CKModel.exists_ckModel_not_satisfies_nAx`,
  `Arxiv240816428.ModalLogic.nAx_notMem_ckLogic`, `Arxiv240816428.ModalLogic.ckLogic_lt_ikLogic`,
  `Arxiv240816428.CKModel.exists_ikModel_not_satisfies_bBoxAx`,
  `Arxiv240816428.CKModel.exists_ikModel_not_satisfies_bBoxAx_top`,
  `Arxiv240816428.ModalLogic.bBoxAx_notMem_ikLogic`,
  `Arxiv240816428.ModalLogic.ikLogic_lt_ikbLogic`,
  `Arxiv240816428.CKModel.exists_nontrivial_ikbModel`: strict logic inclusions `CK < IK < IKB` and
  non-degenerate `IKB`-model inhabitation.
- `Arxiv240816428.CKModel.exists_ikbModel_not_satisfiesLiteralDia_dia_and_bBox`,
  `Arxiv240816428.CKModel.exists_ckbModel_not_satisfiesNoFallibleDia_bot_imp_dia_bot`,
  `Arxiv240816428.CKFrame.exists_symm_ikbFrame_isBackwardConfluent_not_isLiteralForwardConfluent`:
  counterexamples for literal printed prose variants.

## Source correspondence

- Theorem 3 (`\label{thm::ads}`, lines 148–158): `ModalLogic.nAx_mem_ckbLogic`,
  `ModalLogic.dpAx_mem_ckbLogic`.
- Proposition 6 (`\label{lem::classical-diamonds}`, lines 233–247):
  `CKModel.satisfies_dia_iff_of_isForwardConfluent`,
  `CKModel.satisfies_dia_iff_exists_of_isForwardConfluent`,
  `CKModel.exists_fallible_ckbModel_satisfies_dia_not_exists_rel`.
- Proposition 9 (`\label{prop::confluence-is-necessary-kb}`, lines 278–302) and Figure 2:
  `CKModel.counterexampleSymmNotConfluent`,
  `CKModel.counterexampleSymmNotConfluent_symm`,
  `CKModel.not_isForwardConfluent_counterexampleSymmNotConfluent`,
  `CKModel.not_satisfies_bBoxAx_counterexampleSymmNotConfluent`,
  `CKModel.exists_symm_ckModel_not_satisfies_bBoxAx`.
- Proposition 10 (`\label{prop::confluences-are-equivalent}`, lines 304–317):
  `CKFrame.isForwardConfluent_iff_isBackwardConfluent_of_symm`,
  `CKModel.isForwardConfluent_iff_isBackwardConfluent_of_symm`,
  `CKFrame.isCKBFrame_iff_symm_and_isForwardConfluent`,
  `CKFrame.isCKBFrame_iff_symm_and_isBackwardConfluent`.
- Theorem 11 (`\label{thm::dgsc}`, lines 320–327) and Corollary 12 (lines 328–336):
  `CKModel.satisfies_nAx_of_fallible_rel_back`, `CKModel.satisfies_dpAx_of_isForwardConfluent`,
  `CKModel.satisfies_fsAx_of_isConfluent`, `CKModel.satisfies_fsAx_of_isCKBModel`,
  `CKModel.satisfies_dpAx_of_isCKBModel`, `CKModel.satisfies_nAx_of_isCKBModel`,
  `BimodalFormula.fsAx_ckbValid`, `BimodalFormula.dpAx_ckbValid`, `BimodalFormula.nAx_ckbValid`.
- Lemma 14 (`\label{lem::soundness}`, lines 386–406): `CKModel.satisfies_kBoxAx`,
  `CKModel.satisfies_kDiaAx`, `CKModel.satisfies_bBoxAx_of_isForwardConfluent_of_symm`,
  `CKModel.satisfies_bDiaAx_of_symm`, `CKModel.satisfies_of_mem_ckLogic`,
  `CKModel.satisfies_of_mem_ikLogic`, `CKModel.satisfies_of_mem_ckbLogic`,
  `CKModel.satisfies_of_mem_ikbLogic`, `BimodalFormula.ckValid_of_mem_ckLogic`,
  `BimodalFormula.ikValid_of_mem_ikLogic`, `BimodalFormula.ckbValid_of_mem_ckbLogic`,
  `BimodalFormula.ikbValid_of_mem_ikbLogic`.

## Formalization Notes

1. **Proposition 6 (`\label{lem::classical-diamonds}`, line 236)**: Over general `CK`-models with
   fallible worlds `W^⊥`, `M, w ⊨ ◇φ` holds whenever `w ∈ W^⊥` even when `w` has no `R`-successor
   (`CKModel.exists_fallible_ckbModel_satisfies_dia_not_exists_rel`). The general equivalence is
   `M, w ⊨ ◇φ ↔ w ∈ W^⊥ ∨ ∃ v, w R v ∧ M, v ⊨ φ`, specializing to `∃ v, w R v ∧ M, v ⊨ φ`
   under `w ∉ W^⊥` or in `IK`/`IKB`-models.
2. **Proposition 9 proof (`\label{prop::confluence-is-necessary-kb}`, line 283)**: The printed
   proof writes `⪯ := W × W ∪ {(v, v')}` instead of `Id_W ∪ {(v, v')}` depicted in Figure 2;
   `CKModel.counterexampleSymmNotConfluent` uses `x = y ∨ (x = 1 ∧ y = 2)` matching Figure 2.
3. **Literal Section 2 prose clauses (`SatisfiesLiteralDia`, `SatisfiesNoFallibleDia`,
   `IsLiteralForwardConfluent`)**: Refuted as printed by
   `CKModel.exists_ikbModel_not_satisfiesLiteralDia_dia_and_bBox`,
   `CKModel.exists_ckbModel_not_satisfiesNoFallibleDia_bot_imp_dia_bot`, and
   `CKFrame.exists_symm_ikbFrame_isBackwardConfluent_not_isLiteralForwardConfluent`.
-/

@[expose] public section

universe u v w

namespace Arxiv240816428

/-! ### Direct Syntactic Derivations of `N` and `DP` in `CKB` (Theorem 3) -/

namespace ModalLogic
section ArisakaDasStrassburger
open BimodalFormula
variable {P : Type u}

/-- Direct Hilbert derivation of `N := ¬◇⊥` in `ckbLogic P`. -/
@[simp] theorem nAx_mem_ckbLogic : (nAx : BimodalFormula P) ∈ ckbLogic P := by
  have hbot : (bot : BimodalFormula P).imp bot.box ∈ ckbLogic P :=
    bot_imp_box_bot_mem ckLogic_le_ckbLogic
  have hdia : (bot : BimodalFormula P).dia.imp bot.box.dia ∈ ckbLogic P :=
    dia_imp_of_imp ckLogic_le_ckbLogic hbot
  have hbdia : (bot : BimodalFormula P).box.dia.imp bot ∈ ckbLogic P := by
    rw [← bDiaAx_def]
    exact bDiaAx_mem_ckbLogic bot
  rw [nAx_def, neg_def]
  exact imp_trans_mem ckLogic_le_ckbLogic hdia hbdia

/-- Direct Hilbert derivation of `DP := ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ` in `ckbLogic P`. -/
@[simp] theorem dpAx_mem_ckbLogic (φ ψ : BimodalFormula P) : dpAx φ ψ ∈ ckbLogic P := by
  let δ : BimodalFormula P := φ.dia.or ψ.dia
  have hφd : φ.dia.imp δ ∈ ckbLogic P :=
    mem_of_intTautologies ckLogic_le_ckbLogic (axD1_mem_intTautologies φ.dia ψ.dia)
  have hψd : ψ.dia.imp δ ∈ ckbLogic P :=
    mem_of_intTautologies ckLogic_le_ckbLogic (axD2_mem_intTautologies φ.dia ψ.dia)
  have hφb : φ.imp δ.box ∈ ckbLogic P := by
    have hbox : φ.dia.box.imp δ.box ∈ ckbLogic P := box_imp_of_imp ckLogic_le_ckbLogic hφd
    have hax : φ.imp φ.dia.box ∈ ckbLogic P := by
      rw [← bBoxAx_def]
      exact bBoxAx_mem_ckbLogic φ
    exact imp_trans_mem ckLogic_le_ckbLogic hax hbox
  have hψb : ψ.imp δ.box ∈ ckbLogic P := by
    have hbox : ψ.dia.box.imp δ.box ∈ ckbLogic P := box_imp_of_imp ckLogic_le_ckbLogic hψd
    have hax : ψ.imp ψ.dia.box ∈ ckbLogic P := by
      rw [← bBoxAx_def]
      exact bBoxAx_mem_ckbLogic ψ
    exact imp_trans_mem ckLogic_le_ckbLogic hax hbox
  have hor : (φ.or ψ).imp δ.box ∈ ckbLogic P :=
    (or_imp_mem_iff ckLogic_le_ckbLogic).mpr ⟨hφb, hψb⟩
  have hdia : (φ.or ψ).dia.imp δ.box.dia ∈ ckbLogic P :=
    dia_imp_of_imp ckLogic_le_ckbLogic hor
  have hbdia : δ.box.dia.imp δ ∈ ckbLogic P := by
    rw [← bDiaAx_def]
    exact bDiaAx_mem_ckbLogic δ
  rw [dpAx_def]
  exact imp_trans_mem ckLogic_le_ckbLogic hdia hbdia

end ArisakaDasStrassburger
end ModalLogic

/-! ### Universe Lifting for `CK`-Frames and `CK`-Models -/

namespace CKFrame
section ULift
variable {W : Type w}

/-- Lift a `CKFrame W` across `ULift.{v} W`, preserving all frame relations and properties. -/
def ulift (F : CKFrame W) : CKFrame (ULift.{v} W) where
  fallible := {w | w.down ∈ F.fallible}
  le w v := F.le w.down v.down
  rel w v := F.rel w.down v.down
  le_refl w := F.le_refl w.down
  le_trans h₁ h₂ := F.le_trans h₁ h₂
  fallible_le hw hwv := F.fallible_le hw hwv
  fallible_rel hw hwv := F.fallible_rel hw hwv

lemma ulift_def (F : CKFrame W) : F.ulift =
    ({ fallible := {w | w.down ∈ F.fallible},
       le := fun w v ↦ F.le w.down v.down,
       rel := fun w v ↦ F.rel w.down v.down,
       le_refl := fun w ↦ F.le_refl w.down,
       le_trans := fun h₁ h₂ ↦ F.le_trans h₁ h₂,
       fallible_le := fun hw hwv ↦ F.fallible_le hw hwv,
       fallible_rel := fun hw hwv ↦ F.fallible_rel hw hwv } : CKFrame (ULift.{v} W)) := rfl

@[simp, grind =] lemma mem_ulift_fallible_iff {F : CKFrame W} {w : ULift.{v} W} :
    w ∈ F.ulift.fallible ↔ w.down ∈ F.fallible := Iff.rfl

@[simp, grind =] lemma ulift_le_iff {F : CKFrame W} {w v : ULift.{v} W} :
    F.ulift.le w v ↔ F.le w.down v.down := Iff.rfl

@[simp, grind =] lemma ulift_rel_iff {F : CKFrame W} {w v : ULift.{v} W} :
    F.ulift.rel w v ↔ F.rel w.down v.down := Iff.rfl

@[simp, grind =] lemma ulift_fallible_eq_empty_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).fallible = ∅ ↔ F.fallible = ∅ := by
  constructor
  · intro h
    ext w
    have hmem : ULift.up.{v} w ∉ (F.ulift : CKFrame (ULift.{v} W)).fallible := by
      rw [h]
      exact Set.notMem_empty _
    exact ⟨fun hw ↦ False.elim (hmem hw), fun hw ↦ False.elim (Set.notMem_empty w hw)⟩
  · intro h
    ext w
    simp [h]

@[simp, grind =] lemma symm_ulift_iff {F : CKFrame W} :
    Std.Symm (F.ulift : CKFrame (ULift.{v} W)).rel ↔ Std.Symm F.rel := by
  refine ⟨fun h ↦ ⟨fun w v hwv ↦ ?_⟩, fun h ↦ ⟨fun w v hwv ↦ ?_⟩⟩
  · exact h.symm (ULift.up.{v} w) (ULift.up.{v} v) hwv
  · exact h.symm w.down v.down hwv

@[simp, grind =] lemma isForwardConfluent_ulift_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).IsForwardConfluent ↔ F.IsForwardConfluent := by
  rw [isForwardConfluent_iff, isForwardConfluent_iff]
  refine ⟨fun h w v w' hwv hww' ↦ ?_, fun h w v w' hwv hww' ↦ ?_⟩
  · rcases h (w := ULift.up w) (v := ULift.up v) (w' := ULift.up w') hwv hww' with ⟨v', hv, hr⟩
    exact ⟨v'.down, hv, hr⟩
  · rcases h hwv hww' with ⟨v', hv, hr⟩
    exact ⟨ULift.up v', hv, hr⟩

@[simp, grind =] lemma isBackwardConfluent_ulift_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).IsBackwardConfluent ↔ F.IsBackwardConfluent := by
  rw [isBackwardConfluent_iff, isBackwardConfluent_iff]
  refine ⟨fun h w v v' hwv hvv' ↦ ?_, fun h w v v' hwv hvv' ↦ ?_⟩
  · rcases h (w := ULift.up w) (v := ULift.up v) (v' := ULift.up v') hwv hvv' with ⟨w', hw, hr⟩
    exact ⟨w'.down, hw, hr⟩
  · rcases h hwv hvv' with ⟨w', hw, hr⟩
    exact ⟨ULift.up w', hw, hr⟩

@[simp, grind =] lemma isCKBFrame_ulift_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).IsCKBFrame ↔ F.IsCKBFrame := by
  rw [isCKBFrame_iff, isCKBFrame_iff, symm_ulift_iff, isForwardConfluent_ulift_iff,
    isBackwardConfluent_ulift_iff]

@[simp, grind =] lemma isIKFrame_ulift_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).IsIKFrame ↔ F.IsIKFrame := by
  rw [isIKFrame_iff, isIKFrame_iff, ulift_fallible_eq_empty_iff, isForwardConfluent_ulift_iff,
    isBackwardConfluent_ulift_iff]

@[simp, grind =] lemma isIKBFrame_ulift_iff {F : CKFrame W} :
    (F.ulift : CKFrame (ULift.{v} W)).IsIKBFrame ↔ F.IsIKBFrame := by
  rw [isIKBFrame_iff, isIKBFrame_iff, isIKFrame_ulift_iff, symm_ulift_iff]

end ULift
end CKFrame

namespace CKModel
section ULift
variable {P : Type u} {W : Type w}

/-- Lift a `CKModel P W` across `ULift.{v} W`, preserving satisfaction of all formulas. -/
def ulift (M : CKModel P W) : CKModel P (ULift.{v} W) where
  toCKFrame := M.toCKFrame.ulift
  val p := {w | w.down ∈ M.val p}
  val_mono hwv hw := M.val_mono hwv hw
  fallible_sub_val p _ hw := M.fallible_sub_val p hw

lemma ulift_def (M : CKModel P W) : M.ulift =
    ({ toCKFrame := M.toCKFrame.ulift,
       val := fun p ↦ {w | w.down ∈ M.val p},
       val_mono := fun hwv hw ↦ M.val_mono hwv hw,
       fallible_sub_val := fun p _ hw ↦ M.fallible_sub_val p hw } : CKModel P (ULift.{v} W)) := rfl

@[simp] lemma ulift_toCKFrame (M : CKModel P W) :
    (M.ulift : CKModel P (ULift.{v} W)).toCKFrame = M.toCKFrame.ulift := rfl

@[simp, grind =] lemma mem_ulift_val_iff {M : CKModel P W} {p : P} {w : ULift.{v} W} :
    w ∈ M.ulift.val p ↔ w.down ∈ M.val p := Iff.rfl

/-- Satisfaction of every bimodal formula is invariant under `CKModel.ulift`. -/
@[simp, grind =] theorem satisfies_ulift_iff (M : CKModel P W) (w : ULift.{v} W)
    (φ : BimodalFormula P) : M.ulift.Satisfies w φ ↔ M.Satisfies w.down φ := by
  induction φ generalizing w with
  | var p => simp
  | bot => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | or φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfies_imp, ulift_toCKFrame, CKFrame.ulift_le_iff]
    refine ⟨fun h z hz hφ ↦ (ih₂ (ULift.up z)).mp (h (ULift.up z) hz ((ih₁ (ULift.up z)).mpr hφ)),
      fun h z hz hφ ↦ (ih₂ z).mpr (h z.down hz ((ih₁ z).mp hφ))⟩
  | box φ ih =>
    simp only [satisfies_box, ulift_toCKFrame, CKFrame.ulift_le_iff, CKFrame.ulift_rel_iff]
    refine ⟨fun h z u hz hzu ↦ (ih (ULift.up u)).mp (h (ULift.up z) (ULift.up u) hz hzu),
      fun h z u hz hzu ↦ (ih u).mpr (h z.down u.down hz hzu)⟩
  | dia φ ih =>
    simp only [satisfies_dia, ulift_toCKFrame, CKFrame.ulift_le_iff,
      CKFrame.mem_ulift_fallible_iff, CKFrame.ulift_rel_iff]
    refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · rcases h (ULift.up z) hz with hfall | ⟨u, hzu, hu⟩
      · exact Or.inl hfall
      · exact Or.inr ⟨u.down, hzu, (ih u).mp hu⟩
    · rcases h z.down hz with hfall | ⟨u, hzu, hu⟩
      · exact Or.inl hfall
      · exact Or.inr ⟨ULift.up u, hzu, (ih (ULift.up u)).mpr hu⟩

/-- Literal `◇`-satisfaction is invariant under `CKModel.ulift`. -/
@[simp, grind =] theorem satisfiesLiteralDia_ulift_iff (M : CKModel P W) (w : ULift.{v} W)
    (φ : BimodalFormula P) :
    M.ulift.SatisfiesLiteralDia w φ ↔ M.SatisfiesLiteralDia w.down φ := by
  induction φ generalizing w with
  | var p => simp
  | bot => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | or φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfiesLiteralDia_imp, ulift_toCKFrame, CKFrame.ulift_le_iff]
    refine ⟨fun h z hz hφ ↦ (ih₂ (ULift.up z)).mp (h (ULift.up z) hz ((ih₁ (ULift.up z)).mpr hφ)),
      fun h z hz hφ ↦ (ih₂ z).mpr (h z.down hz ((ih₁ z).mp hφ))⟩
  | box φ ih =>
    simp only [satisfiesLiteralDia_box, ulift_toCKFrame, CKFrame.ulift_le_iff,
      CKFrame.ulift_rel_iff]
    refine ⟨fun h z u hz hzu ↦ (ih (ULift.up u)).mp (h (ULift.up z) (ULift.up u) hz hzu),
      fun h z u hz hzu ↦ (ih u).mpr (h z.down u.down hz hzu)⟩
  | dia φ ih =>
    simp only [satisfiesLiteralDia_dia, ulift_toCKFrame, CKFrame.ulift_rel_iff]
    refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
    · rcases h (ULift.up z) with ⟨u, hzu, hu⟩
      exact ⟨u.down, hzu, (ih u).mp hu⟩
    · rcases h z.down with ⟨u, hzu, hu⟩
      exact ⟨ULift.up u, hzu, (ih (ULift.up u)).mpr hu⟩

@[simp, grind =] lemma isCKBModel_ulift_iff {M : CKModel P W} :
    (M.ulift : CKModel P (ULift.{v} W)).IsCKBModel ↔ M.IsCKBModel := by
  rw [isCKBModel_def, isCKBModel_def, ulift_toCKFrame, CKFrame.isCKBFrame_ulift_iff]

@[simp, grind =] lemma isIKModel_ulift_iff {M : CKModel P W} :
    (M.ulift : CKModel P (ULift.{v} W)).IsIKModel ↔ M.IsIKModel := by
  rw [isIKModel_def, isIKModel_def, ulift_toCKFrame, CKFrame.isIKFrame_ulift_iff]

@[simp, grind =] lemma isIKBModel_ulift_iff {M : CKModel P W} :
    (M.ulift : CKModel P (ULift.{v} W)).IsIKBModel ↔ M.IsIKBModel := by
  rw [isIKBModel_def, isIKBModel_def, ulift_toCKFrame, CKFrame.isIKBFrame_ulift_iff]

end ULift
end CKModel

/-! ### Classical Diamonds Under Forward Confluence (Proposition 6) -/

namespace CKModel
section ClassicalDiamonds
variable {P : Type u} {W : Type w}

/-- Under forward confluence, `M, w ⊨ ◇φ` holds iff either `w` is fallible or some `R`-successor
satisfies `φ`. -/
theorem satisfies_dia_iff_of_isForwardConfluent {M : CKModel P W}
    (hfc : M.toCKFrame.IsForwardConfluent) (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.dia ↔ w ∈ M.fallible ∨ ∃ v : W, M.rel w v ∧ M.Satisfies v φ := by
  constructor
  · intro h
    exact (satisfies_dia M w φ).mp h w (M.le_refl w)
  · rintro (hw | ⟨v, hwv, hv⟩)
    · exact satisfies_of_mem_fallible hw φ.dia
    · rw [satisfies_dia]
      intro w' hww'
      rcases (CKFrame.isForwardConfluent_iff.mp hfc) hwv hww' with ⟨v', hvv', hw'v'⟩
      exact Or.inr ⟨v', hw'v', Satisfies.mono hvv' hv⟩

/-- Classical diamond characterization on non-fallible worlds of a forward-confluent `CK`-model:
when `w ∉ M.fallible`, `M, w ⊨ ◇φ` iff `∃ v, M.rel w v ∧ M.Satisfies v φ`. -/
theorem satisfies_dia_iff_exists_of_isForwardConfluent {M : CKModel P W}
    (hfc : M.toCKFrame.IsForwardConfluent) {w : W} (hnf : w ∉ M.fallible)
    (φ : BimodalFormula P) :
    M.Satisfies w φ.dia ↔ ∃ v : W, M.rel w v ∧ M.Satisfies v φ :=
  (satisfies_dia_iff_of_isForwardConfluent hfc w φ).trans (or_iff_right hnf)

/-- Classical diamond characterization throughout any `IK`-model (where `W^⊥ = ∅`). -/
theorem satisfies_dia_iff_exists_of_isIKModel {M : CKModel P W} (hIK : M.IsIKModel)
    (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.dia ↔ ∃ v : W, M.rel w v ∧ M.Satisfies v φ := by
  rw [isIKModel_iff] at hIK
  exact satisfies_dia_iff_exists_of_isForwardConfluent hIK.2.1
    (hIK.1 ▸ Set.notMem_empty w) φ

/-- Classical diamond characterization throughout any `IKB`-model (where `W^⊥ = ∅`). -/
theorem satisfies_dia_iff_exists_of_isIKBModel {M : CKModel P W} (hIKB : M.IsIKBModel)
    (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.dia ↔ ∃ v : W, M.rel w v ∧ M.Satisfies v φ :=
  satisfies_dia_iff_exists_of_isIKModel ((isIKBModel_iff.mp hIKB).1) w φ

private def fallibleUnitModel (P : Type u) : CKModel P (ULift.{u} PUnit) where
  fallible := Set.univ
  le := Eq
  rel _ _ := False
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  fallible_le hw _ := hw
  fallible_rel _ hrel := False.elim hrel
  val _ := Set.univ
  val_mono _ hw := hw
  fallible_sub_val _ _ _ := trivial

private lemma fallibleUnitModel_isCKBModel (P : Type u) : (fallibleUnitModel P).IsCKBModel := by
  rw [isCKBModel_iff, CKFrame.isForwardConfluent_iff, CKFrame.isBackwardConfluent_iff]
  exact ⟨⟨fun _ _ h ↦ h⟩, fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

/-- Sharpness witness for fallible diamonds: a 1-world fallible `CKB`-model with empty modal
relation `M.rel = fun _ _ ↦ False` satisfies `M, w ⊨ ◇φ` at its fallible world `w` despite
having no `R`-successor. -/
theorem exists_fallible_ckbModel_satisfies_dia_not_exists_rel (P : Type u)
    (φ : BimodalFormula P) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      M.IsCKBModel ∧ M.rel = (fun _ _ ↦ False) ∧ w ∈ M.fallible ∧ M.Satisfies w φ.dia ∧
        ¬ ∃ v : W, M.rel w v ∧ M.Satisfies v φ := by
  refine ⟨ULift.{u} PUnit, fallibleUnitModel P, ULift.up PUnit.unit,
    fallibleUnitModel_isCKBModel P, rfl, trivial, ?_, ?_⟩
  · exact satisfies_of_mem_fallible
      (by trivial : ULift.up PUnit.unit ∈ (fallibleUnitModel P).fallible) φ.dia
  · rintro ⟨_, hrel, _⟩
    exact hrel

end ClassicalDiamonds
end CKModel

/-! ### Confluence Necessity for `B_□` and Equivalence Under Symmetry -/

namespace CKModel
section NecessityOfConfluence
variable {P : Type u}

/-- Explicit 3-world symmetric non-confluent `CK`-model falsifying `B_□ := p → □◇p` at world
`0` (with intuitionistic relation `Id_W ∪ {(1, 2)}`). -/
def counterexampleSymmNotConfluent (P : Type u) : CKModel P (Fin 3) where
  fallible := ∅
  le x y := x = y ∨ (x = 1 ∧ y = 2)
  rel x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  le_refl x := Or.inl rfl
  le_trans {x y z} hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h
  fallible_le hw _ := hw
  fallible_rel hw _ := hw
  val _ := {0}
  val_mono {p x y} hxy hx := by
    change x = 0 at hx
    subst hx
    rcases hxy with rfl | ⟨h, _⟩
    · rfl
    · cases h
  fallible_sub_val _ := Set.empty_subset _

/-- The countermodel `counterexampleSymmNotConfluent P` has no fallible worlds. -/
@[simp] lemma counterexampleSymmNotConfluent_fallible_eq_empty (P : Type u) :
    (counterexampleSymmNotConfluent P).fallible = ∅ := rfl

lemma counterexampleSymmNotConfluent_le_iff (P : Type u) {x y : Fin 3} :
    (counterexampleSymmNotConfluent P).le x y ↔ x = y ∨ (x = 1 ∧ y = 2) := Iff.rfl

lemma counterexampleSymmNotConfluent_rel_iff (P : Type u) {x y : Fin 3} :
    (counterexampleSymmNotConfluent P).rel x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

lemma counterexampleSymmNotConfluent_val_iff (P : Type u) (p : P) {x : Fin 3} :
    x ∈ (counterexampleSymmNotConfluent P).val p ↔ x = 0 := Iff.rfl

/-- The modal relation of `counterexampleSymmNotConfluent P` is symmetric. -/
theorem counterexampleSymmNotConfluent_symm (P : Type u) :
    Std.Symm (counterexampleSymmNotConfluent P).rel := by
  refine ⟨fun x y h ↦ ?_⟩
  rw [counterexampleSymmNotConfluent_rel_iff] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- The modal relation of `counterexampleSymmNotConfluent P` is not forward confluent. -/
theorem not_isForwardConfluent_counterexampleSymmNotConfluent (P : Type u) :
    ¬ (counterexampleSymmNotConfluent P).toCKFrame.IsForwardConfluent := by
  intro hfc
  rw [CKFrame.isForwardConfluent_iff] at hfc
  have hrel : (counterexampleSymmNotConfluent P).rel 1 0 := by
    rw [counterexampleSymmNotConfluent_rel_iff]
    exact Or.inr ⟨rfl, rfl⟩
  have hle : (counterexampleSymmNotConfluent P).le 1 2 := by
    rw [counterexampleSymmNotConfluent_le_iff]
    exact Or.inr ⟨rfl, rfl⟩
  rcases hfc hrel hle with ⟨v', hv', hrel'⟩
  rw [counterexampleSymmNotConfluent_le_iff] at hv'
  rw [counterexampleSymmNotConfluent_rel_iff] at hrel'
  rcases hv' with rfl | ⟨h, _⟩
  · rcases hrel' with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · cases h

/-- Axiom `B_□ := p → □◇p` fails at world `0` in `counterexampleSymmNotConfluent P`. -/
theorem not_satisfies_bBoxAx_counterexampleSymmNotConfluent (p : P) :
    ¬ (counterexampleSymmNotConfluent P).Satisfies 0 (BimodalFormula.bBoxAx (.var p)) := by
  intro h
  rw [BimodalFormula.bBoxAx_def, satisfies_imp] at h
  have hp : (counterexampleSymmNotConfluent P).Satisfies 0 (BimodalFormula.var p) := by
    rw [satisfies_var, counterexampleSymmNotConfluent_val_iff]
  have hbox : (counterexampleSymmNotConfluent P).Satisfies 0 (BimodalFormula.var p).dia.box :=
    h 0 ((counterexampleSymmNotConfluent P).le_refl 0) hp
  rw [satisfies_box] at hbox
  have hrel01 : (counterexampleSymmNotConfluent P).rel 0 1 := by
    rw [counterexampleSymmNotConfluent_rel_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have hdia : (counterexampleSymmNotConfluent P).Satisfies 1 (BimodalFormula.var p).dia :=
    hbox 0 1 ((counterexampleSymmNotConfluent P).le_refl 0) hrel01
  rw [satisfies_dia] at hdia
  have hle12 : (counterexampleSymmNotConfluent P).le 1 2 := by
    rw [counterexampleSymmNotConfluent_le_iff]
    exact Or.inr ⟨rfl, rfl⟩
  rcases hdia 2 hle12 with hfall | ⟨u, hrel2u, _⟩
  · simp at hfall
  · rw [counterexampleSymmNotConfluent_rel_iff] at hrel2u
    rcases hrel2u with ⟨h2, _⟩ | ⟨h2, _⟩ <;> cases h2

/-- Existence of a symmetric `CK`-model and world falsifying `B_□ := p → □◇p`. -/
theorem exists_symm_ckModel_not_satisfies_bBoxAx (p : P) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      Std.Symm M.rel ∧ ¬ M.Satisfies w (BimodalFormula.bBoxAx (.var p)) := by
  refine ⟨ULift.{u} (Fin 3), (counterexampleSymmNotConfluent P).ulift, ULift.up 0, ?_, ?_⟩
  · change Std.Symm (counterexampleSymmNotConfluent P).toCKFrame.ulift.rel
    rw [CKFrame.symm_ulift_iff]
    exact counterexampleSymmNotConfluent_symm P
  · rw [satisfies_ulift_iff]
    exact not_satisfies_bBoxAx_counterexampleSymmNotConfluent p

end NecessityOfConfluence
end CKModel

namespace CKFrame
section ConfluenceEquivalence
variable {W : Type w}

/-- For a symmetric modal relation on a `CK`-frame, forward confluence is equivalent to backward
confluence. -/
theorem isForwardConfluent_iff_isBackwardConfluent_of_symm {F : CKFrame W}
    (hsymm : Std.Symm F.rel) : F.IsForwardConfluent ↔ F.IsBackwardConfluent := by
  rw [isForwardConfluent_iff, isBackwardConfluent_iff]
  constructor
  · intro hfc w v v' hwv hvv'
    rcases hfc (hsymm.symm w v hwv) hvv' with ⟨w', hww', hv'w'⟩
    exact ⟨w', hww', hsymm.symm v' w' hv'w'⟩
  · intro hbc w v w' hwv hww'
    rcases hbc (hsymm.symm w v hwv) hww' with ⟨v', hvv', hv'w'⟩
    exact ⟨v', hvv', hsymm.symm v' w' hv'w'⟩

/-- A `CK`-frame is a `CKB`-frame iff its modal relation is symmetric and forward confluent. -/
theorem isCKBFrame_iff_symm_and_isForwardConfluent {F : CKFrame W} :
    F.IsCKBFrame ↔ Std.Symm F.rel ∧ F.IsForwardConfluent := by
  rw [isCKBFrame_iff]
  exact ⟨fun ⟨hs, hfc, _⟩ ↦ ⟨hs, hfc⟩,
    fun ⟨hs, hfc⟩ ↦ ⟨hs, hfc, (isForwardConfluent_iff_isBackwardConfluent_of_symm hs).mp hfc⟩⟩

/-- A `CK`-frame is a `CKB`-frame iff its modal relation is symmetric and backward confluent. -/
theorem isCKBFrame_iff_symm_and_isBackwardConfluent {F : CKFrame W} :
    F.IsCKBFrame ↔ Std.Symm F.rel ∧ F.IsBackwardConfluent := by
  rw [isCKBFrame_iff]
  exact ⟨fun ⟨hs, _, hbc⟩ ↦ ⟨hs, hbc⟩,
    fun ⟨hs, hbc⟩ ↦ ⟨hs, (isForwardConfluent_iff_isBackwardConfluent_of_symm hs).mpr hbc, hbc⟩⟩

end ConfluenceEquivalence
end CKFrame

namespace CKModel
section ConfluenceEquivalence
variable {P : Type u} {W : Type w}

/-- For a symmetric modal relation on a `CK`-model, forward confluence is equivalent to backward
confluence. -/
theorem isForwardConfluent_iff_isBackwardConfluent_of_symm {M : CKModel P W}
    (hsymm : Std.Symm M.rel) :
    M.toCKFrame.IsForwardConfluent ↔ M.toCKFrame.IsBackwardConfluent :=
  CKFrame.isForwardConfluent_iff_isBackwardConfluent_of_symm hsymm

/-- A `CK`-model is a `CKB`-model iff its modal relation is symmetric and forward confluent. -/
theorem isCKBModel_iff_symm_and_isForwardConfluent {M : CKModel P W} :
    M.IsCKBModel ↔ Std.Symm M.rel ∧ M.toCKFrame.IsForwardConfluent := by
  rw [isCKBModel_def]
  exact CKFrame.isCKBFrame_iff_symm_and_isForwardConfluent

/-- A `CK`-model is a `CKB`-model iff its modal relation is symmetric and backward confluent. -/
theorem isCKBModel_iff_symm_and_isBackwardConfluent {M : CKModel P W} :
    M.IsCKBModel ↔ Std.Symm M.rel ∧ M.toCKFrame.IsBackwardConfluent := by
  rw [isCKBModel_def]
  exact CKFrame.isCKBFrame_iff_symm_and_isBackwardConfluent

end ConfluenceEquivalence
end CKModel

/-! ### Validation of `N`, `DP`, and `FS` -/

namespace CKModel
section DeGrootShillitoClouston
variable {P : Type u} {W : Type w}

/-- Backward fallibility closure `w R v → v ∈ W^⊥ → w ∈ W^⊥` validates `N := ¬◇⊥`. -/
theorem satisfies_nAx_of_fallible_rel_back {M : CKModel P W}
    (hback : ∀ w v : W, M.rel w v → v ∈ M.fallible → w ∈ M.fallible) (w : W) :
    M.Satisfies w BimodalFormula.nAx := by
  rw [BimodalFormula.nAx_def, satisfies_neg]
  intro v _ hdia
  rcases (satisfies_dia M v .bot).mp hdia v (M.le_refl v) with hfall | ⟨u, hvu, hu⟩
  · exact hfall
  · rw [satisfies_bot] at hu
    exact hback v u hvu hu

/-- Forward confluence validates `DP := ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
theorem satisfies_dpAx_of_isForwardConfluent {M : CKModel P W}
    (hfc : M.toCKFrame.IsForwardConfluent) (φ ψ : BimodalFormula P) (w : W) :
    M.Satisfies w (BimodalFormula.dpAx φ ψ) := by
  rw [BimodalFormula.dpAx_def, satisfies_imp]
  intro v _ hdia
  rcases (satisfies_dia_iff_of_isForwardConfluent hfc v (φ.or ψ)).mp hdia with
    hfall | ⟨u, hvu, hu⟩
  · exact satisfies_of_mem_fallible hfall (φ.dia.or ψ.dia)
  · rw [satisfies_or]
    rcases (satisfies_or M u φ ψ).mp hu with hφ | hψ
    · exact Or.inl ((satisfies_dia_iff_of_isForwardConfluent hfc v φ).mpr (Or.inr ⟨u, hvu, hφ⟩))
    · exact Or.inr ((satisfies_dia_iff_of_isForwardConfluent hfc v ψ).mpr (Or.inr ⟨u, hvu, hψ⟩))

/-- Forward and backward confluence validate `FS := (◇φ → □ψ) → □(φ → ψ)`. -/
theorem satisfies_fsAx_of_isConfluent {M : CKModel P W}
    (hfc : M.toCKFrame.IsForwardConfluent) (hbc : M.toCKFrame.IsBackwardConfluent)
    (φ ψ : BimodalFormula P) (w : W) :
    M.Satisfies w (BimodalFormula.fsAx φ ψ) := by
  rw [BimodalFormula.fsAx_def, satisfies_imp]
  intro v _ himp v' u hvv' hv'u u' huu' hu'
  rcases (CKFrame.isBackwardConfluent_iff.mp hbc) hv'u huu' with ⟨v'', hv'v'', hv''u'⟩
  have hdia : M.Satisfies v'' φ.dia :=
    (satisfies_dia_iff_of_isForwardConfluent hfc v'' φ).mpr (Or.inr ⟨u', hv''u', hu'⟩)
  have hbox : M.Satisfies v'' ψ.box :=
    himp v'' (M.le_trans hvv' hv'v'') hdia
  exact hbox v'' u' (M.le_refl v'') hv''u'

/-- Every `CKB`-model satisfies `FS := (◇φ → □ψ) → □(φ → ψ)`. -/
theorem satisfies_fsAx_of_isCKBModel {M : CKModel P W} (hM : M.IsCKBModel)
    (φ ψ : BimodalFormula P) (w : W) : M.Satisfies w (BimodalFormula.fsAx φ ψ) := by
  rw [isCKBModel_iff] at hM
  exact satisfies_fsAx_of_isConfluent hM.2.1 hM.2.2 φ ψ w

/-- Every `CKB`-model satisfies `DP := ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
theorem satisfies_dpAx_of_isCKBModel {M : CKModel P W} (hM : M.IsCKBModel)
    (φ ψ : BimodalFormula P) (w : W) : M.Satisfies w (BimodalFormula.dpAx φ ψ) := by
  rw [isCKBModel_iff] at hM
  exact satisfies_dpAx_of_isForwardConfluent hM.2.1 φ ψ w

/-- Every `CKB`-model satisfies `N := ¬◇⊥`. -/
theorem satisfies_nAx_of_isCKBModel {M : CKModel P W} (hM : M.IsCKBModel) (w : W) :
    M.Satisfies w BimodalFormula.nAx :=
  satisfies_nAx_of_fallible_rel_back (fun _ _ hrel hv ↦ M.fallible_rel hv (hM.rel_symm hrel)) w

end DeGrootShillitoClouston
end CKModel

namespace BimodalFormula
section CKBValidity
variable {P : Type u}

/-- Semantic validity `CKB ⊨ FS`. -/
theorem fsAx_ckbValid (φ ψ : BimodalFormula P) : CKBValid (fsAx φ ψ) := by
  rw [ckbValid_iff]
  exact fun _ _ hM w ↦ CKModel.satisfies_fsAx_of_isCKBModel hM φ ψ w

/-- Semantic validity `CKB ⊨ DP`. -/
theorem dpAx_ckbValid (φ ψ : BimodalFormula P) : CKBValid (dpAx φ ψ) := by
  rw [ckbValid_iff]
  exact fun _ _ hM w ↦ CKModel.satisfies_dpAx_of_isCKBModel hM φ ψ w

/-- Semantic validity `CKB ⊨ N`. -/
theorem nAx_ckbValid : CKBValid (nAx : BimodalFormula P) := by
  rw [ckbValid_iff]
  exact fun _ _ hM w ↦ CKModel.satisfies_nAx_of_isCKBModel hM w

end CKBValidity
end BimodalFormula

/-! ### Soundness of `CK`, `IK`, `CKB`, and `IKB` -/

namespace CKModel
section Soundness
variable {P : Type u} {W : Type w}

/-- Every `CK`-model satisfies `K_□ := □(φ → ψ) → (□φ → □ψ)`. -/
theorem satisfies_kBoxAx (M : CKModel P W) (φ ψ : BimodalFormula P) (w : W) :
    M.Satisfies w (BimodalFormula.kBoxAx φ ψ) := by
  rw [BimodalFormula.kBoxAx_def, satisfies_imp]
  intro v _ himp v' hvv' hφbox v'' u hv'v'' hv''u
  have himp_u : M.Satisfies u (φ.imp ψ) := himp v'' u (M.le_trans hvv' hv'v'') hv''u
  have hφ_u : M.Satisfies u φ := hφbox v'' u hv'v'' hv''u
  exact himp_u u (M.le_refl u) hφ_u

/-- Every `CK`-model satisfies `K_◇ := □(φ → ψ) → (◇φ → ◇ψ)`. -/
theorem satisfies_kDiaAx (M : CKModel P W) (φ ψ : BimodalFormula P) (w : W) :
    M.Satisfies w (BimodalFormula.kDiaAx φ ψ) := by
  rw [BimodalFormula.kDiaAx_def, satisfies_imp]
  intro v _ himp v' hvv' hφdia v'' hv'v''
  rcases (satisfies_dia M v' φ).mp hφdia v'' hv'v'' with hfall | ⟨u, hv''u, hφ_u⟩
  · exact Or.inl hfall
  · have himp_u : M.Satisfies u (φ.imp ψ) := himp v'' u (M.le_trans hvv' hv'v'') hv''u
    exact Or.inr ⟨u, hv''u, himp_u u (M.le_refl u) hφ_u⟩

/-- Any forward-confluent symmetric `CK`-model satisfies `B_□ := φ → □◇φ`. -/
theorem satisfies_bBoxAx_of_isForwardConfluent_of_symm {M : CKModel P W}
    (hfc : M.toCKFrame.IsForwardConfluent) (hsymm : Std.Symm M.rel)
    (φ : BimodalFormula P) (w : W) : M.Satisfies w (BimodalFormula.bBoxAx φ) := by
  rw [BimodalFormula.bBoxAx_def, satisfies_imp]
  intro v _ hv v' u hvv' hv'u u' huu'
  rcases (CKFrame.isForwardConfluent_iff.mp hfc) (hsymm.symm v' u hv'u) huu' with
    ⟨z, hv'z, hu'z⟩
  exact Or.inr ⟨z, hu'z, Satisfies.mono (M.le_trans hvv' hv'z) hv⟩

/-- Any symmetric `CK`-model satisfies `B_◇ := ◇□φ → φ`. -/
theorem satisfies_bDiaAx_of_symm {M : CKModel P W} (hsymm : Std.Symm M.rel)
    (φ : BimodalFormula P) (w : W) : M.Satisfies w (BimodalFormula.bDiaAx φ) := by
  rw [BimodalFormula.bDiaAx_def, satisfies_imp]
  intro v _ hdia
  rcases (satisfies_dia M v φ.box).mp hdia v (M.le_refl v) with hfall | ⟨u, hvu, hbox⟩
  · exact satisfies_of_mem_fallible hfall φ
  · exact hbox u v (M.le_refl u) (hsymm.symm v u hvu)

/-- Soundness for generated modal logics: if every generator in `S` holds throughout `M`, then
every theorem of `ModalLogic.generate S` holds throughout `M`. -/
theorem satisfies_of_mem_generate {M : CKModel P W} {S : Set (BimodalFormula P)}
    (hS : ∀ θ ∈ S, ∀ u : W, M.Satisfies u θ) {φ : BimodalFormula P}
    (hφ : φ ∈ ModalLogic.generate S) (w : W) : M.Satisfies w φ := by
  have hderiv : ModalDeriv S φ := ModalLogic.mem_generate_iff_modalDeriv.mp hφ
  clear hφ
  induction hderiv generalizing w with
  | ax hm => exact hS _ hm w
  | mp _ _ ihimp ihψ => exact ihimp w w (M.le_refl w) (ihψ w)
  | nec _ ih =>
    rw [satisfies_box]
    exact fun _ u _ _ ↦ ih u

/-- Soundness transfer for axiom extensions `Λ.addAxioms X`. -/
theorem satisfies_of_mem_addAxioms {M : CKModel P W} {Λ : ModalLogic P}
    {X : Set (BimodalFormula P)} (hΛ : ∀ θ ∈ Λ, ∀ u : W, M.Satisfies u θ)
    (hX : ∀ θ ∈ X, ∀ u : W, M.Satisfies u θ) {φ : BimodalFormula P}
    (hφ : φ ∈ Λ.addAxioms X) (w : W) : M.Satisfies w φ := by
  rw [ModalLogic.addAxioms_def] at hφ
  refine satisfies_of_mem_generate ?_ hφ w
  intro θ hθ u
  rcases hθ with hθΛ | hθX
  · exact hΛ θ hθΛ u
  · exact hX θ hθX u

/-- Soundness of `CK`: every theorem of `ckLogic P` holds at every world of every `CK`-model. -/
theorem satisfies_of_mem_ckLogic {M : CKModel P W} {φ : BimodalFormula P}
    (hφ : φ ∈ ModalLogic.ckLogic P) (w : W) : M.Satisfies w φ := by
  rw [ModalLogic.ckLogic_def] at hφ
  refine satisfies_of_mem_generate ?_ hφ w
  rintro θ ((hint | hkbox) | hkdia) u
  · exact satisfies_of_mem_intTautologies M hint u
  · rw [BimodalFormula.mem_kBoxSchema_iff] at hkbox
    rcases hkbox with ⟨a, b, rfl⟩
    exact satisfies_kBoxAx M a b u
  · rw [BimodalFormula.mem_kDiaSchema_iff] at hkdia
    rcases hkdia with ⟨a, b, rfl⟩
    exact satisfies_kDiaAx M a b u

/-- Soundness of `IK`: every theorem of `ikLogic P` holds at every world of every `IK`-model. -/
theorem satisfies_of_mem_ikLogic {M : CKModel P W} (hM : M.IsIKModel) {φ : BimodalFormula P}
    (hφ : φ ∈ ModalLogic.ikLogic P) (w : W) : M.Satisfies w φ := by
  rw [ModalLogic.ikLogic_def] at hφ
  rw [isIKModel_iff] at hM
  refine satisfies_of_mem_addAxioms (fun _ hθ ↦ satisfies_of_mem_ckLogic hθ) ?_ hφ w
  rintro θ ((hfs | hdp) | hn) u
  · rw [BimodalFormula.mem_fsSchema_iff] at hfs
    rcases hfs with ⟨a, b, rfl⟩
    exact satisfies_fsAx_of_isConfluent hM.2.1 hM.2.2 a b u
  · rw [BimodalFormula.mem_dpSchema_iff] at hdp
    rcases hdp with ⟨a, b, rfl⟩
    exact satisfies_dpAx_of_isForwardConfluent hM.2.1 a b u
  · rw [BimodalFormula.mem_nSchema_iff] at hn
    subst hn
    exact satisfies_nAx_of_fallible_rel_back
      (fun _ _ _ hv ↦ False.elim ((hM.1 ▸ Set.notMem_empty _) hv)) u

/-- Soundness of `CKB`: every theorem of `ckbLogic P` holds at every world of every `CKB`-model. -/
theorem satisfies_of_mem_ckbLogic {M : CKModel P W} (hM : M.IsCKBModel) {φ : BimodalFormula P}
    (hφ : φ ∈ ModalLogic.ckbLogic P) (w : W) : M.Satisfies w φ := by
  rw [ModalLogic.ckbLogic_def] at hφ
  rw [isCKBModel_iff] at hM
  refine satisfies_of_mem_addAxioms (fun _ hθ ↦ satisfies_of_mem_ckLogic hθ) ?_ hφ w
  rintro θ (hbox | hdia) u
  · rw [BimodalFormula.mem_bBoxSchema_iff] at hbox
    rcases hbox with ⟨a, rfl⟩
    exact satisfies_bBoxAx_of_isForwardConfluent_of_symm hM.2.1 hM.1 a u
  · rw [BimodalFormula.mem_bDiaSchema_iff] at hdia
    rcases hdia with ⟨a, rfl⟩
    exact satisfies_bDiaAx_of_symm hM.1 a u

/-- Soundness of `IKB`: every theorem of `ikbLogic P` holds at every world of every `IKB`-model. -/
theorem satisfies_of_mem_ikbLogic {M : CKModel P W} (hM : M.IsIKBModel) {φ : BimodalFormula P}
    (hφ : φ ∈ ModalLogic.ikbLogic P) (w : W) : M.Satisfies w φ := by
  rw [ModalLogic.ikbLogic_def] at hφ
  rw [isIKBModel_iff] at hM
  refine satisfies_of_mem_addAxioms (fun _ hθ ↦ satisfies_of_mem_ikLogic hM.1 hθ) ?_ hφ w
  rintro θ (hbox | hdia) u
  · rw [BimodalFormula.mem_bBoxSchema_iff] at hbox
    rcases hbox with ⟨a, rfl⟩
    exact satisfies_bBoxAx_of_isForwardConfluent_of_symm
      ((isIKModel_iff.mp hM.1).2.1) hM.2 a u
  · rw [BimodalFormula.mem_bDiaSchema_iff] at hdia
    rcases hdia with ⟨a, rfl⟩
    exact satisfies_bDiaAx_of_symm hM.2 a u

end Soundness
end CKModel

namespace BimodalFormula
section ValiditySoundness
variable {P : Type u}

/-- Semantic soundness of `CK`: every theorem of `ckLogic P` is `CK`-valid. -/
theorem ckValid_of_mem_ckLogic {φ : BimodalFormula P} (hφ : φ ∈ ModalLogic.ckLogic P) :
    CKValid φ := by
  rw [ckValid_iff]
  exact fun _ _ ↦ CKModel.satisfies_of_mem_ckLogic hφ

/-- Semantic soundness of `IK`: every theorem of `ikLogic P` is `IK`-valid. -/
theorem ikValid_of_mem_ikLogic {φ : BimodalFormula P} (hφ : φ ∈ ModalLogic.ikLogic P) :
    IKValid φ := by
  rw [ikValid_iff]
  exact fun _ _ hM ↦ CKModel.satisfies_of_mem_ikLogic hM hφ

/-- Semantic soundness of `CKB`: every theorem of `ckbLogic P` is `CKB`-valid. -/
theorem ckbValid_of_mem_ckbLogic {φ : BimodalFormula P} (hφ : φ ∈ ModalLogic.ckbLogic P) :
    CKBValid φ := by
  rw [ckbValid_iff]
  exact fun _ _ hM ↦ CKModel.satisfies_of_mem_ckbLogic hM hφ

/-- Semantic soundness of `IKB`: every theorem of `ikbLogic P` is `IKB`-valid. -/
theorem ikbValid_of_mem_ikbLogic {φ : BimodalFormula P} (hφ : φ ∈ ModalLogic.ikbLogic P) :
    IKBValid φ := by
  rw [ikbValid_iff]
  exact fun _ _ hM ↦ CKModel.satisfies_of_mem_ikbLogic hM hφ

end ValiditySoundness
end BimodalFormula

/-! ### Separation Witnesses (`CK < IK < IKB`), Non-Degeneracy, and Discrepancy Counterexamples -/

namespace CKModel
section SeparationAndCounterexamples

/-- Existence of a `CK`-model falsifying `N := ¬◇⊥`, separating `CK` from `IK`. -/
theorem exists_ckModel_not_satisfies_nAx (P : Type u) :
    ∃ (W : Type u) (M : CKModel P W) (w : W), ¬ M.Satisfies w BimodalFormula.nAx := by
  let M : CKModel P (Fin 2) :=
    { fallible := {1}
      le := Eq
      rel := fun _ y ↦ y = 1
      le_refl := fun _ ↦ rfl
      le_trans := fun h₁ h₂ ↦ h₁.trans h₂
      fallible_le := fun hx hxy ↦ hxy ▸ hx
      fallible_rel := fun _ hy ↦ hy
      val := fun _ ↦ {1}
      val_mono := fun hxy hx ↦ hxy ▸ hx
      fallible_sub_val := fun _ _ hx ↦ hx }
  refine ⟨ULift.{u} (Fin 2), M.ulift, ULift.up 0, ?_⟩
  rw [satisfies_ulift_iff]
  intro hn
  rw [BimodalFormula.nAx_def, satisfies_neg] at hn
  have hdia : M.Satisfies 0 (.bot : BimodalFormula P).dia := by
    rw [satisfies_dia]
    intro v hv
    subst hv
    refine Or.inr ⟨1, rfl, ?_⟩
    rw [satisfies_bot]
    rfl
  have hfall : (0 : Fin 2) ∈ M.fallible := hn 0 rfl hdia
  have h01 : (0 : Fin 2) = 1 := hfall
  cases h01

private def ikCounterexampleBBox (P : Type u) : CKModel P (Fin 2) where
  fallible := ∅
  le := Eq
  rel x y := x = 0 ∧ y = 1
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  fallible_le hw _ := hw
  fallible_rel hw _ := hw
  val _ := {0}
  val_mono hxy hx := hxy ▸ hx
  fallible_sub_val _ := Set.empty_subset _

private lemma ikCounterexampleBBox_isIKModel (P : Type u) :
    (ikCounterexampleBBox P).IsIKModel := by
  rw [isIKModel_iff, CKFrame.isForwardConfluent_iff, CKFrame.isBackwardConfluent_iff]
  refine ⟨rfl, fun w v w' hwv hww' ↦ ⟨v, rfl, ?_⟩, fun w v v' hwv hvv' ↦ ⟨w, rfl, ?_⟩⟩
  · change w = w' at hww'
    subst hww'
    exact hwv
  · change v = v' at hvv'
    subst hvv'
    exact hwv

private lemma ikCounterexampleBBox_not_satisfies_box_dia {P : Type u} (ψ : BimodalFormula P)
    (hψ : (ikCounterexampleBBox P).Satisfies 0 ψ) :
    ¬ (ikCounterexampleBBox P).Satisfies 0 (BimodalFormula.bBoxAx ψ) := by
  intro h
  rw [BimodalFormula.bBoxAx_def, satisfies_imp] at h
  have hbox : (ikCounterexampleBBox P).Satisfies 0 ψ.dia.box :=
    h 0 rfl hψ
  rw [satisfies_box] at hbox
  have hdia : (ikCounterexampleBBox P).Satisfies 1 ψ.dia :=
    hbox 0 1 rfl ⟨rfl, rfl⟩
  rw [satisfies_dia] at hdia
  rcases hdia 1 rfl with hfall | ⟨u, hrel, _⟩
  · exact hfall
  · exact absurd hrel.1 (by decide)

/-- Existence of an `IK`-model falsifying `B_□ := p → □◇p`, separating `IK` from `IKB`. -/
theorem exists_ikModel_not_satisfies_bBoxAx {P : Type u} (p : P) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      M.IsIKModel ∧ ¬ M.Satisfies w (BimodalFormula.bBoxAx (.var p)) := by
  refine ⟨ULift.{u} (Fin 2), (ikCounterexampleBBox P).ulift, ULift.up 0,
    isIKModel_ulift_iff.mpr (ikCounterexampleBBox_isIKModel P), ?_⟩
  rw [satisfies_ulift_iff]
  exact ikCounterexampleBBox_not_satisfies_box_dia (.var p) rfl

/-- Existence of an `IK`-model falsifying `B_□ := ⊤ → □◇⊤` without requiring `Nonempty P`. -/
theorem exists_ikModel_not_satisfies_bBoxAx_top (P : Type u) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      M.IsIKModel ∧ ¬ M.Satisfies w (BimodalFormula.bBoxAx .top) := by
  refine ⟨ULift.{u} (Fin 2), (ikCounterexampleBBox P).ulift, ULift.up 0,
    isIKModel_ulift_iff.mpr (ikCounterexampleBBox_isIKModel P), ?_⟩
  rw [satisfies_ulift_iff]
  exact ikCounterexampleBBox_not_satisfies_box_dia .top (satisfies_top _ _)

/-- Non-degenerate `Fin 2` `IKB`-model with non-identity intuitionistic order, non-empty modal
relation, and non-constant valuation. -/
theorem exists_nontrivial_ikbModel (P : Type u) :
    ∃ (W : Type u) (M : CKModel P W) (x y : W),
      M.IsIKBModel ∧ M.le x y ∧ x ≠ y ∧ M.rel x y ∧
        ∀ p : P, y ∈ M.val p ∧ x ∉ M.val p := by
  let M : CKModel P (Fin 2) :=
    { fallible := ∅
      le := fun x y ↦ x.val ≤ y.val
      rel := fun _ _ ↦ True
      le_refl := fun _ ↦ Nat.le_refl _
      le_trans := fun h₁ h₂ ↦ Nat.le_trans h₁ h₂
      fallible_le := fun hw _ ↦ hw
      fallible_rel := fun hw _ ↦ hw
      val := fun _ ↦ {1}
      val_mono := fun {p x y} hxy hx ↦ by
        change x = 1 at hx
        subst hx
        exact Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp y.isLt) hxy)
      fallible_sub_val := fun _ ↦ Set.empty_subset _ }
  have hIKB : M.IsIKBModel := by
    rw [isIKBModel_iff, isIKModel_iff, CKFrame.isForwardConfluent_iff,
      CKFrame.isBackwardConfluent_iff]
    exact ⟨⟨rfl, fun _ v _ _ _ ↦ ⟨v, Nat.le_refl _, trivial⟩,
      fun w _ _ _ _ ↦ ⟨w, Nat.le_refl _, trivial⟩⟩, ⟨fun _ _ _ ↦ trivial⟩⟩
  refine ⟨ULift.{u} (Fin 2), M.ulift, ULift.up 0, ULift.up 1, isIKBModel_ulift_iff.mpr hIKB,
    ?_, ?_, trivial, ?_⟩
  · change (0 : Nat) ≤ 1
    decide
  · intro h
    have h01 : (0 : Fin 2) = 1 := congrArg ULift.down h
    cases h01
  · intro p
    refine ⟨rfl, ?_⟩
    intro h0
    have h01 : (0 : Fin 2) = 1 := h0
    cases h01

/-- Discrepancy counterexample for `SatisfiesLiteralDia`: a 2-world `IKB`-model where `0 R 0`
and `0 ∈ V(p)`, yet both `◇p` and `B_□` fail under `SatisfiesLiteralDia`. -/
theorem exists_ikbModel_not_satisfiesLiteralDia_dia_and_bBox {P : Type u} (p : P) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      M.IsIKBModel ∧ M.rel w w ∧ M.SatisfiesLiteralDia w (.var p) ∧
        ¬ M.SatisfiesLiteralDia w (BimodalFormula.var p).dia ∧
        ¬ M.SatisfiesLiteralDia w (BimodalFormula.bBoxAx (.var p)) := by
  let M : CKModel P (Fin 2) :=
    { fallible := ∅
      le := Eq
      rel := fun x y ↦ x = 0 ∧ y = 0
      le_refl := fun _ ↦ rfl
      le_trans := fun h₁ h₂ ↦ h₁.trans h₂
      fallible_le := fun hw _ ↦ hw
      fallible_rel := fun hw _ ↦ hw
      val := fun _ ↦ {0}
      val_mono := fun hxy hx ↦ hxy ▸ hx
      fallible_sub_val := fun _ ↦ Set.empty_subset _ }
  have hIKB : M.IsIKBModel := by
    rw [isIKBModel_iff, isIKModel_iff, CKFrame.isForwardConfluent_iff,
      CKFrame.isBackwardConfluent_iff]
    refine ⟨⟨rfl, fun w v w' hwv hww' ↦ ⟨v, rfl, ?_⟩, fun w v v' hwv hvv' ↦ ⟨w, rfl, ?_⟩⟩,
      ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩⟩
    · change w = w' at hww'
      subst hww'
      exact hwv
    · change v = v' at hvv'
      subst hvv'
      exact hwv
  have hnotdia : ¬ M.SatisfiesLiteralDia 0 (BimodalFormula.var p).dia := by
    intro h
    rw [satisfiesLiteralDia_dia] at h
    rcases h 1 with ⟨_, hrel, _⟩
    exact absurd hrel.1 (by decide)
  have hnotbBox : ¬ M.SatisfiesLiteralDia 0 (BimodalFormula.bBoxAx (.var p)) := by
    intro h
    rw [BimodalFormula.bBoxAx_def, satisfiesLiteralDia_imp] at h
    have hbox : M.SatisfiesLiteralDia 0 (BimodalFormula.var p).dia.box := h 0 rfl rfl
    rw [satisfiesLiteralDia_box] at hbox
    exact hnotdia (hbox 0 0 rfl ⟨rfl, rfl⟩)
  refine ⟨ULift.{u} (Fin 2), M.ulift, ULift.up 0, isIKBModel_ulift_iff.mpr hIKB, ⟨rfl, rfl⟩, ?_,
    ?_, ?_⟩
  · rw [satisfiesLiteralDia_ulift_iff]
    rfl
  · rw [satisfiesLiteralDia_ulift_iff]
    exact hnotdia
  · rw [satisfiesLiteralDia_ulift_iff]
    exact hnotbBox

/-- Discrepancy counterexample for `SatisfiesNoFallibleDia`: a 1-world fallible `CKB`-model where
`⊥ → ◇⊥` fails under `SatisfiesNoFallibleDia` and unguarded
`M, w ⊨ ◇φ ↔ ∃ v, w R v ∧ M, v ⊨ φ` fails for every `φ`. -/
theorem exists_ckbModel_not_satisfiesNoFallibleDia_bot_imp_dia_bot (P : Type u) :
    ∃ (W : Type u) (M : CKModel P W) (w : W),
      M.IsCKBModel ∧ w ∈ M.fallible ∧
        ¬ M.SatisfiesNoFallibleDia w (BimodalFormula.bot.imp BimodalFormula.bot.dia) ∧
        ∀ φ : BimodalFormula P, ¬ (M.Satisfies w φ.dia ↔ ∃ v : W, M.rel w v ∧ M.Satisfies v φ) := by
  let w0 : ULift.{u} PUnit := ULift.up PUnit.unit
  refine ⟨ULift.{u} PUnit, fallibleUnitModel P, w0, fallibleUnitModel_isCKBModel P, trivial,
    ?_, ?_⟩
  · intro h
    rw [satisfiesNoFallibleDia_imp] at h
    have hdia : (fallibleUnitModel P).SatisfiesNoFallibleDia w0 BimodalFormula.bot.dia :=
      h w0 rfl trivial
    rw [satisfiesNoFallibleDia_dia] at hdia
    rcases hdia w0 rfl with ⟨_, hrel, _⟩
    exact hrel
  · intro φ hiff
    have hsat : (fallibleUnitModel P).Satisfies w0 φ.dia :=
      satisfies_of_mem_fallible (by trivial : w0 ∈ (fallibleUnitModel P).fallible) φ.dia
    rcases hiff.mp hsat with ⟨_, hrel, _⟩
    exact hrel

end SeparationAndCounterexamples
end CKModel

namespace ModalLogic
section StrictInclusions

/-- `N := ¬◇⊥` is not provable in `ckLogic P`. -/
theorem nAx_notMem_ckLogic (P : Type u) :
    (BimodalFormula.nAx : BimodalFormula P) ∉ ckLogic P := by
  intro hmem
  rcases CKModel.exists_ckModel_not_satisfies_nAx P with ⟨W, M, w, hnsat⟩
  exact hnsat (CKModel.satisfies_of_mem_ckLogic hmem w)

/-- Strict logic inclusion `ckLogic P < ikLogic P`. -/
theorem ckLogic_lt_ikLogic (P : Type u) : ckLogic P < ikLogic P :=
  lt_of_le_not_ge ckLogic_le_ikLogic fun hle ↦ nAx_notMem_ckLogic P (hle nAx_mem_ikLogic)

/-- `B_□ := p → □◇p` is not provable in `ikLogic P`. -/
theorem bBoxAx_notMem_ikLogic {P : Type u} (p : P) :
    BimodalFormula.bBoxAx (.var p) ∉ ikLogic P := by
  intro hmem
  rcases CKModel.exists_ikModel_not_satisfies_bBoxAx p with ⟨W, M, w, hIK, hnsat⟩
  exact hnsat (CKModel.satisfies_of_mem_ikLogic hIK hmem w)

/-- Strict logic inclusion `ikLogic P < ikbLogic P` (unconditional for any `P : Type u`). -/
theorem ikLogic_lt_ikbLogic (P : Type u) : ikLogic P < ikbLogic P := by
  refine lt_of_le_not_ge ikLogic_le_ikbLogic fun hle ↦ ?_
  rcases CKModel.exists_ikModel_not_satisfies_bBoxAx_top P with ⟨W, M, w, hIK, hnsat⟩
  exact hnsat (CKModel.satisfies_of_mem_ikLogic hIK (hle (bBoxAx_mem_ikbLogic .top)) w)

end StrictInclusions
end ModalLogic

namespace CKFrame
section LiteralConfluenceCounterexample

/-- Discrepancy counterexample for `IsLiteralForwardConfluent`: a 2-world symmetric `IKB`-frame
(`Bool` with `le = Eq` and `rel = (· ≠ ·)`) that is forward and backward confluent yet not
literally forward confluent (`v ⪯ w'`). -/
theorem exists_symm_ikbFrame_isBackwardConfluent_not_isLiteralForwardConfluent :
    ∃ (W : Type) (F : CKFrame W),
      F.IsIKBFrame ∧ Std.Symm F.rel ∧ F.IsBackwardConfluent ∧ F.IsForwardConfluent ∧
        ¬ F.IsLiteralForwardConfluent := by
  let F : CKFrame Bool :=
    { fallible := ∅
      le := Eq
      rel := fun x y ↦ x ≠ y
      le_refl := fun _ ↦ rfl
      le_trans := fun h₁ h₂ ↦ h₁.trans h₂
      fallible_le := fun hw _ ↦ hw
      fallible_rel := fun hw _ ↦ hw }
  have hsymm : Std.Symm F.rel := ⟨fun _ _ h ↦ h.symm⟩
  have hfc : F.IsForwardConfluent := by
    rw [isForwardConfluent_iff]
    intro w v w' hwv hww'
    change w = w' at hww'
    subst hww'
    exact ⟨v, rfl, hwv⟩
  have hbc : F.IsBackwardConfluent := by
    rw [isBackwardConfluent_iff]
    intro w v v' hwv hvv'
    change v = v' at hvv'
    subst hvv'
    exact ⟨w, rfl, hwv⟩
  have hIKB : F.IsIKBFrame := by
    rw [isIKBFrame_iff, isIKFrame_iff]
    exact ⟨⟨rfl, hfc, hbc⟩, hsymm⟩
  have hnot : ¬ F.IsLiteralForwardConfluent := by
    intro hlit
    rw [isLiteralForwardConfluent_iff] at hlit
    rcases hlit (w := false) (v := true) (w' := false) (by decide) rfl with ⟨_, htf, _⟩
    have hbool : true = false := htf
    cases hbool
  exact ⟨Bool, F, hIKB, hsymm, hbc, hfc, hnot⟩

end LiteralConfluenceCounterexample
end CKFrame

end Arxiv240816428

end
