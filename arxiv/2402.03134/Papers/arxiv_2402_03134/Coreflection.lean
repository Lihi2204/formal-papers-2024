module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, Martín Hötzel Escardó,
   Ayberk Tosun, "The Patch Topology in Univalent Foundations", arXiv:2402.03134,
   https://arxiv.org/abs/2402.03134, DOI: https://doi.org/10.1017/S0960129525000088. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03134.PatchStone

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Universal Property and Coreflection of the Patch Locale

Formalization of Section 8.2 of Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun,
*The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`), together with an
intended-domain joint non-vacuity witness on the Sierpiński 3-chain spectral frame and the Boolean
Stone frame.

Given a spectral map `f : SmallFrameHom A X` from a spectral `SmallJoinFrame` `A` to a Stone
`SmallJoinFrame` `X` (representing a spectral map of locales `X → A` in `Loc = Frmᵒᵖ`), we define
the induced lift `patchLiftFun f hf : PatchFrame A → X` and its right adjoint
`patchLiftRightAdjoint f hf : X → PatchFrame A` via `u ↦ f_* (v ⊔ f u)`, prove the adjunction
`patchLift_gc`, deduce preservation of small joins, top, and binary meets to package
`patchLiftHom f hf : SmallFrameHom (PatchFrame A) X`, establish its spectrality, commutativity
`(patchLiftHom f hf).comp closedNucleusHom = f`, and uniqueness, deduce the coreflection theorem
`patch_coreflection_existsUnique` and functoriality `patchMap` on spectral frames, and exhibit a
non-Stone spectral frame together with a nontrivial Stone frame witnessing joint non-vacuity.

## Main declarations

* `Papers.arxiv_2402_03134.clopenCompl`, `Papers.arxiv_2402_03134.isCompl_clopenCompl`,
  `Papers.arxiv_2402_03134.clopenCompl_eq_of_isCompl`,
  `Papers.arxiv_2402_03134.clopenCompl_sup_eq_inf_clopenCompl`,
  `Papers.arxiv_2402_03134.le_sup_iff_inf_clopenCompl_le`: Boolean complement API for small
  clopen opens in a `SmallJoinFrame`.
* `Papers.arxiv_2402_03134.patchLiftFun`, `Papers.arxiv_2402_03134.patchLiftRightAdjoint`,
  `Papers.arxiv_2402_03134.patchLift_gc`: the induced map on the patch frame, its right adjoint
  `v ↦ f_* ∘ closedNucleus v ∘ f`, and their Galois connection.
* `Papers.arxiv_2402_03134.patchLiftHom`, `Papers.arxiv_2402_03134.patchLiftHom_isSpectralMap`,
  `Papers.arxiv_2402_03134.patchLiftHom_comp_closedNucleusHom`,
  `Papers.arxiv_2402_03134.patchLiftHom_unique`,
  `Papers.arxiv_2402_03134.patch_coreflection_existsUnique`: universal property showing that
  `PatchFrame` exhibits Stone locales as a coreflective subcategory of spectral locales.
* `Papers.arxiv_2402_03134.patchMap`, `Papers.arxiv_2402_03134.patchMap_isSpectralMap`,
  `Papers.arxiv_2402_03134.patchMap_comp_closedNucleusHom`,
  `Papers.arxiv_2402_03134.patchMap_id`, `Papers.arxiv_2402_03134.patchMap_comp`: functorial
  action of `PatchFrame` on spectral frame homomorphisms.
* `Papers.arxiv_2402_03134.patch_coreflection_nonvacuous`: intended-domain joint non-vacuity
  witness on `ULift.{1, 0} (Fin 3)` (spectral, non-Stone) and `ULift.{1, 0} Bool` (nontrivial
  Stone).

## Source correspondence

* `patch-locale-full.tex`:
  * Lemma 8.9: `patchLiftFun`, `patchLiftRightAdjoint`, `patchLift_gc`.
  * Theorem 8.10: `patchLiftFun_top`, `patchLiftFun_inf`, `patchLiftFun_famSup`, `patchLiftHom`,
    `patchLiftHom_isSpectralMap`, `patchLiftHom_comp_closedNucleusHom`, `patchLiftHom_unique`,
    `patch_coreflection_existsUnique`, `patchMap`, `patchMap_comp_closedNucleusHom`, `patchMap_id`,
    `patchMap_comp`.
-/

public section

universe v₁ v₂ v₃ w

namespace Papers.arxiv_2402_03134

open PaperLib.Order
open scoped PaperLib

section ClopenComplement

variable {X : Type v₁} [SmallJoinFrame.{v₁, w} X]

/-- The unique Boolean complement of a small clopen open `c` in a `SmallJoinFrame`. -/
@[nolint defsWithUnderscore]
noncomputable def clopenCompl {c : X} (hc : IsSmallClopen c) : X :=
  Classical.choose (isSmallClopen_iff_exists_isCompl.mp hc)

/-- `clopenCompl hc` is a Boolean complement of `c`. -/
theorem isCompl_clopenCompl {c : X} (hc : IsSmallClopen c) : IsCompl c (clopenCompl hc) :=
  Classical.choose_spec (isSmallClopen_iff_exists_isCompl.mp hc)

/-- Meet of a clopen open with its complement is `⊥`. -/
@[simp]
theorem clopenCompl_inf {c : X} (hc : IsSmallClopen c) : c ⊓ clopenCompl hc = ⊥ :=
  disjoint_iff.mp (isCompl_clopenCompl hc).disjoint

/-- Join of a clopen open with its complement is `⊤`. -/
@[simp]
theorem clopenCompl_sup {c : X} (hc : IsSmallClopen c) : c ⊔ clopenCompl hc = ⊤ :=
  codisjoint_iff.mp (isCompl_clopenCompl hc).codisjoint

/-- Uniqueness of Boolean complements in a `SmallJoinFrame`: any complement `w` of a clopen open
`c` coincides with `clopenCompl hc`. -/
theorem clopenCompl_eq_of_isCompl {c w : X} (hc : IsSmallClopen c) (h : IsCompl c w) :
    clopenCompl hc = w :=
  eq_of_isCompl_of_isCompl (isCompl_clopenCompl hc) h

/-- The complement of `⊥` is `⊤`. -/
@[simp]
theorem clopenCompl_bot : clopenCompl (isSmallClopen_bot (L := X)) = ⊤ :=
  clopenCompl_eq_of_isCompl isSmallClopen_bot isCompl_bot_top

/-- De Morgan law for complements of clopen opens: the complement of a binary join of clopens is
the binary meet of their complements. -/
theorem clopenCompl_sup_eq_inf_clopenCompl {c₁ c₂ : X}
    (hc₁ : IsSmallClopen c₁) (hc₂ : IsSmallClopen c₂) :
    clopenCompl (hc₁.sup hc₂) = clopenCompl hc₁ ⊓ clopenCompl hc₂ := by
  refine clopenCompl_eq_of_isCompl (hc₁.sup hc₂) ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [SmallJoinFrame.inf_sup_right, ← inf_assoc, clopenCompl_inf hc₁, bot_inf_eq, bot_sup_eq,
      inf_left_comm, clopenCompl_inf hc₂, inf_bot_eq]
  · rw [SmallJoinFrame.sup_inf_left, sup_right_comm, clopenCompl_sup hc₁, top_sup_eq,
      sup_assoc, clopenCompl_sup hc₂, sup_top_eq, inf_top_eq]

/-- Residuation law for a complemented (clopen) element in a `SmallJoinFrame`:
`a ≤ v ⊔ c` if and only if `a ⊓ clopenCompl hc ≤ v`. -/
theorem le_sup_iff_inf_clopenCompl_le {c : X} (hc : IsSmallClopen c) (a v : X) :
    a ≤ v ⊔ c ↔ a ⊓ clopenCompl hc ≤ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a ⊓ clopenCompl hc
        ≤ (v ⊔ c) ⊓ clopenCompl hc := inf_le_inf_right (clopenCompl hc) h
      _ = (v ⊓ clopenCompl hc) ⊔ (c ⊓ clopenCompl hc) := SmallJoinFrame.inf_sup_right v c _
      _ = v ⊓ clopenCompl hc := by rw [clopenCompl_inf hc, sup_bot_eq]
      _ ≤ v := inf_le_left
  · calc a = a ⊓ ⊤ := (inf_top_eq a).symm
      _ = a ⊓ (c ⊔ clopenCompl hc) := by rw [clopenCompl_sup hc]
      _ = (a ⊓ c) ⊔ (a ⊓ clopenCompl hc) := SmallJoinFrame.inf_sup_left a c _
      _ ≤ c ⊔ v := sup_le_sup inf_le_right h
      _ = v ⊔ c := sup_comm c v

end ClopenComplement

section AdjointToInducedMap

variable {A : Type v₁} {X : Type v₂}
  [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
  [SmallJoinFrame.{v₂, w} X] [IsSmallStone.{v₂, w} X]

/-- The induced map `f̄* : PatchFrame A → X` associated with a spectral `SmallFrameHom`
`f : A → X` from a spectral frame `A` to a Stone frame `X`. -/
@[nolint defsWithUnderscore]
noncomputable def patchLiftFun
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (j : PatchFrame.{v₁, w} A) : X :=
  famSup (fun c : @Shrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens ↦
    let k := (@equivShrink.{w} (SmallCompactOpens.{v₁, w} A)
      IsSmallSpectral.small_compactOpens).symm c
    f (j k.1) ⊓
      clopenCompl (IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2)))

/-- Definitional formula for `patchLiftFun`. -/
lemma patchLiftFun_def
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (j : PatchFrame.{v₁, w} A) :
    patchLiftFun f hf j =
      famSup (fun c : @Shrink.{w} (SmallCompactOpens.{v₁, w} A)
          IsSmallSpectral.small_compactOpens ↦
        let k := (@equivShrink.{w} (SmallCompactOpens.{v₁, w} A)
          IsSmallSpectral.small_compactOpens).symm c
        f (j k.1) ⊓
          clopenCompl
            (IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2))) := by
  rw [patchLiftFun]

/-- `patchLiftFun f hf` is monotone. -/
theorem patchLiftFun_mono
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    Monotone (patchLiftFun f hf) := by
  intro j₁ j₂ hj
  rw [patchLiftFun_def, patchLiftFun_def]
  exact SmallJoinFrame.famSup_mono fun c ↦
    inf_le_inf_right _ (f.monotone (hj _))

omit [IsSmallStone.{v₂, w} X] in
/-- The candidate right adjoint `f̄_* : X → PatchFrame A` sending `v : X` to the Scott-continuous
nucleus `u ↦ f_* (v ⊔ f u)`. -/
@[nolint defsWithUnderscore]
noncomputable def patchLiftRightAdjoint
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (v : X) : PatchFrame.{v₁, w} A :=
  let B := (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis
  { toFun := fun u ↦ f.rightAdjoint B (v ⊔ f u)
    map_inf' := fun u₁ u₂ ↦ by
      rw [f.map_inf, SmallJoinFrame.sup_inf_left, f.rightAdjoint_inf B]
    le_apply' := fun u ↦ (f.le_rightAdjoint_iff B).mpr le_sup_right
    idempotent' := fun u ↦
      (f.gc B).monotone_u (sup_le le_sup_left (f.apply_rightAdjoint_le B (v ⊔ f u)))
    scottContinuous' := by
      have hperf : f.IsPerfect := (isPerfect_iff_isSpectralMap f).mpr hf
      have hradj : IsSmallScottContinuous.{v₂, v₁, w} (f.rightAdjoint B) :=
        isSmallScottContinuous_iff.mpr fun _ d hd ↦
          (SmallFrameHom.isPerfect_iff_of_basis B).mp hperf d hd
      have hfsc : IsSmallScottContinuous.{v₁, v₂, w} f :=
        isSmallScottContinuous_iff.mpr fun _ d _ ↦ f.map_famSup d
      exact hradj.comp ((closedNucleus_isSmallScottContinuous v).comp hfsc) }

omit [IsSmallStone.{v₂, w} X] in
/-- Evaluation formula for `patchLiftRightAdjoint`. -/
@[simp]
lemma patchLiftRightAdjoint_apply
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (v : X) (u : A) :
    patchLiftRightAdjoint f hf v u =
      f.rightAdjoint (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis (v ⊔ f u) := by
  rw [patchLiftRightAdjoint]
  rfl

/-- `patchLiftRightAdjoint f hf` is the right adjoint of `patchLiftFun f hf`. -/
theorem patchLift_gc
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    GaloisConnection (patchLiftFun f hf) (patchLiftRightAdjoint f hf) := by
  let B := (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis
  let e := @equivShrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens
  intro j v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ScottNucleus.le_iff_forall_compact]
    intro k
    rw [patchLiftRightAdjoint_apply, f.le_rightAdjoint_iff B]
    have hcl : IsSmallClopen (f k.1) :=
      IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2)
    refine (le_sup_iff_inf_clopenCompl_le hcl (f (j k.1)) v).mpr ?_
    have hle : f (j k.1) ⊓ clopenCompl hcl ≤ patchLiftFun f hf j := by
      rw [patchLiftFun_def]
      refine SmallJoinFrame.le_famSup_of_le _ (e k) ?_
      simp [e]
    exact hle.trans h
  · rw [patchLiftFun_def]
    refine SmallJoinFrame.famSup_le _ fun c ↦ ?_
    let k := e.symm c
    have hcl : IsSmallClopen (f k.1) :=
      IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2)
    have hjk : j k.1 ≤ f.rightAdjoint B (v ⊔ f k.1) := by
      simpa [patchLiftRightAdjoint_apply, B] using h k.1
    exact (le_sup_iff_inf_clopenCompl_le hcl (f (j k.1)) v).mp
      ((f.le_rightAdjoint_iff B).mp hjk)

end AdjointToInducedMap

section MainCoreflection

variable {A : Type v₁} {X : Type v₂}
  [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
  [SmallJoinFrame.{v₂, w} X] [IsSmallStone.{v₂, w} X]

/-- `patchLiftFun f hf` preserves the top nucleus `⊤`. -/
theorem patchLiftFun_top
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    patchLiftFun f hf ⊤ = ⊤ := by
  let e := @equivShrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens
  let k₀ : SmallCompactOpens.{v₁, w} A := ⟨⊥, isSmallCompact_bot⟩
  have hcl₀ : IsSmallClopen (f k₀.1) :=
    IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k₀.2)
  have hcompl₀ : clopenCompl hcl₀ = ⊤ := by
    refine clopenCompl_eq_of_isCompl hcl₀ ?_
    change IsCompl (f ⊥) ⊤
    rw [f.map_bot]
    exact isCompl_bot_top
  refine le_antisymm le_top ?_
  rw [patchLiftFun_def]
  refine SmallJoinFrame.le_famSup_of_le _ (e k₀) ?_
  simp only [e, Equiv.symm_apply_apply, ScottNucleus.top_apply, f.map_top, hcompl₀, inf_top_eq,
    le_rfl]

/-- `patchLiftFun f hf` preserves binary meets. -/
theorem patchLiftFun_inf
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (j₁ j₂ : PatchFrame.{v₁, w} A) :
    patchLiftFun f hf (j₁ ⊓ j₂) = patchLiftFun f hf j₁ ⊓ patchLiftFun f hf j₂ := by
  let e := @equivShrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens
  refine le_antisymm
    (le_inf (patchLiftFun_mono f hf inf_le_left) (patchLiftFun_mono f hf inf_le_right)) ?_
  rw [patchLiftFun_def f hf j₁, patchLiftFun_def f hf j₂, SmallJoinFrame.famSup_inf_eq]
  refine SmallJoinFrame.famSup_le _ fun c₁ ↦ ?_
  rw [SmallJoinFrame.inf_famSup_eq]
  refine SmallJoinFrame.famSup_le _ fun c₂ ↦ ?_
  let k₁ := e.symm c₁
  let k₂ := e.symm c₂
  let k₁₂ : SmallCompactOpens.{v₁, w} A := ⟨k₁.1 ⊔ k₂.1, k₁.2.sup k₂.2⟩
  have hcl₁ : IsSmallClopen (f k₁.1) :=
    IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k₁.2)
  have hcl₂ : IsSmallClopen (f k₂.1) :=
    IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k₂.2)
  have hcl₁₂ : IsSmallClopen (f k₁₂.1) :=
    IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k₁₂.2)
  have hdeMorgan : clopenCompl hcl₁ ⊓ clopenCompl hcl₂ = clopenCompl hcl₁₂ := by
    symm
    refine clopenCompl_eq_of_isCompl hcl₁₂ ?_
    change IsCompl (f (k₁.1 ⊔ k₂.1)) (clopenCompl hcl₁ ⊓ clopenCompl hcl₂)
    rw [f.map_sup, ← clopenCompl_sup_eq_inf_clopenCompl hcl₁ hcl₂]
    exact isCompl_clopenCompl (hcl₁.sup hcl₂)
  have hle :
      (f (j₁ k₁.1) ⊓ clopenCompl hcl₁) ⊓ (f (j₂ k₂.1) ⊓ clopenCompl hcl₂) ≤
        f ((j₁ ⊓ j₂) k₁₂.1) ⊓ clopenCompl hcl₁₂ := by
    calc (f (j₁ k₁.1) ⊓ clopenCompl hcl₁) ⊓ (f (j₂ k₂.1) ⊓ clopenCompl hcl₂)
        = (f (j₁ k₁.1) ⊓ f (j₂ k₂.1)) ⊓ (clopenCompl hcl₁ ⊓ clopenCompl hcl₂) :=
          inf_inf_inf_comm _ _ _ _
      _ = f (j₁ k₁.1 ⊓ j₂ k₂.1) ⊓ clopenCompl hcl₁₂ := by rw [f.map_inf, hdeMorgan]
      _ ≤ f (j₁ k₁₂.1 ⊓ j₂ k₁₂.1) ⊓ clopenCompl hcl₁₂ :=
          inf_le_inf_right _ (f.monotone (inf_le_inf (j₁.monotone le_sup_left)
            (j₂.monotone le_sup_right)))
      _ = f ((j₁ ⊓ j₂) k₁₂.1) ⊓ clopenCompl hcl₁₂ := rfl
  rw [patchLiftFun_def]
  refine hle.trans (SmallJoinFrame.le_famSup_of_le _ (e k₁₂) ?_)
  simp [e]

/-- `patchLiftFun f hf` preserves all `Type w`-indexed joins. -/
theorem patchLiftFun_famSup
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    {I : Type w} (g : I → PatchFrame.{v₁, w} A) :
    patchLiftFun f hf (famSup g) = famSup (fun i ↦ patchLiftFun f hf (g i)) :=
  SmallJoinFrame.map_famSup_of_galoisConnection (patchLift_gc f hf) g

/-- The unique lifted frame homomorphism `PatchFrame A → X` induced by a spectral map `f : A → X`
into a Stone frame `X`. -/
@[nolint defsWithUnderscore]
noncomputable def patchLiftHom
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    SmallFrameHom.{v₁, v₂, w} (PatchFrame.{v₁, w} A) X where
  toFun := patchLiftFun f hf
  map_top' := patchLiftFun_top f hf
  map_inf' := patchLiftFun_inf f hf
  map_famSup' := patchLiftFun_famSup f hf

/-- Evaluation formula for `patchLiftHom`. -/
@[simp]
lemma patchLiftHom_apply
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (j : PatchFrame.{v₁, w} A) :
    patchLiftHom f hf j = patchLiftFun f hf j := by
  rw [patchLiftHom]
  rfl

/-- The lifted frame homomorphism `patchLiftHom f hf` is spectral. -/
theorem patchLiftHom_isSpectralMap
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    IsSpectralMap.{v₁, v₂, w} (patchLiftHom f hf) :=
  isSpectralMap_of_stone (patchLiftHom f hf)

/-- Evaluation of `patchLiftHom f hf` on a closed nucleus recovers `f`. -/
theorem patchLiftHom_closedNucleus
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) (u : A) :
    patchLiftHom f hf (closedNucleus u) = f u := by
  let e := @equivShrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens
  rw [patchLiftHom_apply, patchLiftFun_def]
  have hterm :
      (fun c : @Shrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens ↦
        let k := e.symm c
        f (closedNucleus u k.1) ⊓
          clopenCompl
            (IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2))) =
      (fun c : @Shrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens ↦
        let k := e.symm c
        f u ⊓
          clopenCompl
            (IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2))) := by
    funext c
    dsimp only
    rw [closedNucleus_apply, f.map_sup, SmallJoinFrame.inf_sup_right, clopenCompl_inf, sup_bot_eq]
  rw [hterm, ← SmallJoinFrame.inf_famSup_eq]
  have hsup :
      famSup (fun c : @Shrink.{w} (SmallCompactOpens.{v₁, w} A)
          IsSmallSpectral.small_compactOpens ↦
        clopenCompl (IsSmallStone.isSmallCompact_iff_isSmallClopen.mp
          (isSpectralMap_iff.mp hf (e.symm c).2))) = ⊤ := by
    refine le_antisymm le_top ?_
    let k₀ : SmallCompactOpens.{v₁, w} A := ⟨⊥, isSmallCompact_bot⟩
    have hcl₀ : IsSmallClopen (f k₀.1) :=
      IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k₀.2)
    have hcompl₀ : clopenCompl hcl₀ = ⊤ := by
      refine clopenCompl_eq_of_isCompl hcl₀ ?_
      change IsCompl (f ⊥) ⊤
      rw [f.map_bot]
      exact isCompl_bot_top
    refine SmallJoinFrame.le_famSup_of_le _ (e k₀) ?_
    simp only [e, Equiv.symm_apply_apply, hcompl₀, le_rfl]
  rw [hsup, inf_top_eq]

/-- Commutativity of the coreflection triangle: `(patchLiftHom f hf).comp closedNucleusHom = f`. -/
theorem patchLiftHom_comp_closedNucleusHom
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    (patchLiftHom f hf).comp (closedNucleusHom (L := A)) = f := by
  ext u
  rw [SmallFrameHom.comp_apply, closedNucleusHom_apply]
  exact patchLiftHom_closedNucleus f hf u

/-- Uniqueness of the lifted frame homomorphism `PatchFrame A → X` making the coreflection
triangle commute. -/
theorem patchLiftHom_unique
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f)
    (g : SmallFrameHom.{v₁, v₂, w} (PatchFrame.{v₁, w} A) X)
    (hg : g.comp (closedNucleusHom (L := A)) = f) :
    g = patchLiftHom f hf := by
  let e := @equivShrink.{w} (SmallCompactOpens.{v₁, w} A) IsSmallSpectral.small_compactOpens
  ext j
  rw [patchLiftHom_apply, patchLiftFun_def]
  conv_lhs => rw [patchFrame_eq_famSup_compact j]
  rw [g.map_famSup]
  congr 1
  funext c
  let k := e.symm c
  rw [g.map_inf]
  have hclosed : ∀ u : A, g (closedNucleus u) = f u := fun u ↦ by
    have hu := DFunLike.congr_fun hg u
    simpa [SmallFrameHom.comp_apply, closedNucleusHom_apply] using hu
  have hcl : IsSmallClopen (f k.1) :=
    IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (isSpectralMap_iff.mp hf k.2)
  have hcompl : g (openScottNucleus k.1 k.2) = clopenCompl hcl := by
    symm
    refine clopenCompl_eq_of_isCompl hcl ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [← hclosed k.1, ← g.map_inf, closedNucleus_inf_openScottNucleus k.1 k.2, g.map_bot]
    · rw [← hclosed k.1, ← g.map_sup, closedNucleus_sup_openScottNucleus k.1 k.2, g.map_top]
  rw [hclosed (j k.1), hcompl]

/-- Universal property of the patch locale: for any spectral `SmallFrameHom` `f : A → X` from a
spectral frame `A` to a Stone frame `X`, there exists a unique spectral `SmallFrameHom`
`g : PatchFrame A → X` satisfying `g.comp closedNucleusHom = f`. -/
theorem patch_coreflection_existsUnique
    (f : SmallFrameHom.{v₁, v₂, w} A X) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    ∃! g : SmallFrameHom.{v₁, v₂, w} (PatchFrame.{v₁, w} A) X,
      IsSpectralMap.{v₁, v₂, w} g ∧ g.comp (closedNucleusHom (L := A)) = f :=
  ⟨patchLiftHom f hf,
   ⟨patchLiftHom_isSpectralMap f hf, patchLiftHom_comp_closedNucleusHom f hf⟩,
   fun g ⟨_, hg⟩ ↦ patchLiftHom_unique f hf g hg⟩

end MainCoreflection

section PatchFunctoriality

variable {A : Type v₁} {B : Type v₂} {C : Type v₃}
  [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
  [SmallJoinFrame.{v₂, w} B] [IsSmallSpectral.{v₂, w} B]
  [SmallJoinFrame.{v₃, w} C] [IsSmallSpectral.{v₃, w} C]

/-- Functorial action of `PatchFrame` on a spectral `SmallFrameHom` `f : A → B`. -/
@[nolint defsWithUnderscore]
noncomputable def patchMap
    (f : SmallFrameHom.{v₁, v₂, w} A B) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    SmallFrameHom.{v₁, v₂, w} (PatchFrame.{v₁, w} A) (PatchFrame.{v₂, w} B) :=
  patchLiftHom ((closedNucleusHom (L := B)).comp f)
    (isSpectralMap_iff.mpr fun _ hk ↦
      isSpectralMap_iff.mp closedNucleusHom_isSpectralMap (isSpectralMap_iff.mp hf hk))

/-- `patchMap f hf` is a spectral map between Stone frames. -/
theorem patchMap_isSpectralMap
    (f : SmallFrameHom.{v₁, v₂, w} A B) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    IsSpectralMap.{v₁, v₂, w} (patchMap f hf) :=
  isSpectralMap_of_stone (patchMap f hf)

/-- Naturality of the counit `closedNucleusHom` with respect to `patchMap`. -/
theorem patchMap_comp_closedNucleusHom
    (f : SmallFrameHom.{v₁, v₂, w} A B) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    (patchMap f hf).comp (closedNucleusHom (L := A)) =
      (closedNucleusHom (L := B)).comp f :=
  patchLiftHom_comp_closedNucleusHom _ _

/-- `patchMap` preserves the identity spectral frame homomorphism. -/
theorem patchMap_id :
    patchMap (SmallFrameHom.id A) (isSpectralMap_iff.mpr fun _ hk ↦ hk) =
      SmallFrameHom.id (PatchFrame.{v₁, w} A) := by
  symm
  refine patchLiftHom_unique _ _ (SmallFrameHom.id (PatchFrame.{v₁, w} A)) ?_
  rw [SmallFrameHom.id_comp, SmallFrameHom.comp_id]

/-- `patchMap` preserves composition of spectral frame homomorphisms. -/
theorem patchMap_comp
    (g : SmallFrameHom.{v₂, v₃, w} B C) (hg : IsSpectralMap.{v₂, v₃, w} g)
    (f : SmallFrameHom.{v₁, v₂, w} A B) (hf : IsSpectralMap.{v₁, v₂, w} f) :
    patchMap (g.comp f)
        (isSpectralMap_iff.mpr fun _ hk ↦
          isSpectralMap_iff.mp hg (isSpectralMap_iff.mp hf hk)) =
      (patchMap g hg).comp (patchMap f hf) := by
  symm
  refine patchLiftHom_unique _ _ ((patchMap g hg).comp (patchMap f hf)) ?_
  rw [SmallFrameHom.comp_assoc, patchMap_comp_closedNucleusHom f hf,
    ← SmallFrameHom.comp_assoc, patchMap_comp_closedNucleusHom g hg,
    SmallFrameHom.comp_assoc]

end PatchFunctoriality

section NonVacuityWitness

@[instance_reducible]
private noncomputable def instFin3SmallJoinFrame : SmallJoinFrame.{0, 0} (Fin 3) :=
  SmallJoinFrame.ofFrame.{0, 0} (Fin 3)

@[instance_reducible]
private noncomputable def instULiftFin3SmallJoinFrame :
    SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) :=
  @SmallJoinFrame.instULift (Fin 3) instFin3SmallJoinFrame

@[instance_reducible]
private noncomputable def instBoolSmallJoinFrame : SmallJoinFrame.{0, 0} Bool :=
  SmallJoinFrame.ofFrame.{0, 0} Bool

@[instance_reducible]
private noncomputable def instULiftBoolSmallJoinFrame : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) :=
  @SmallJoinFrame.instULift Bool instBoolSmallJoinFrame

private lemma uliftFin3_isSmallCompact (a : ULift.{1, 0} (Fin 3)) :
    @IsSmallCompact.{1, 0} (ULift.{1, 0} (Fin 3)) instULiftFin3SmallJoinFrame a := by
  let _ : SmallJoinFrame.{0, 0} (Fin 3) := instFin3SmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) := instULiftFin3SmallJoinFrame
  intro I d hd hle
  obtain ⟨i₀⟩ := hd.1
  have hle' : a.down ≤ ⨆ i : I, (d i).down := by
    have h1 : a.down ≤ (famSup d).down := SmallJoinFrame.ulift_down_le_iff.mp hle
    rw [SmallJoinFrame.ulift_famSup, SmallJoinFrame.famSup_of_frame] at h1
    exact h1
  match ha : a.down with
  | ⟨0, _⟩ =>
    refine ⟨i₀, SmallJoinFrame.ulift_down_le_iff.mpr ?_⟩
    rw [ha]
    exact Fin.zero_le _
  | ⟨1, h1lt⟩ =>
    by_contra hnot
    have hbound : ∀ i : I, (d i).down ≤ (0 : Fin 3) := by
      intro i
      have hni : ¬ a.down ≤ (d i).down := fun h ↦
        hnot ⟨i, SmallJoinFrame.ulift_down_le_iff.mpr h⟩
      rw [ha] at hni
      exact Nat.le_of_lt_succ (lt_of_not_ge hni)
    have hsup : (⨆ i : I, (d i).down) ≤ (0 : Fin 3) := iSup_le hbound
    rw [ha] at hle'
    have h01 : (1 : ℕ) ≤ 0 := hle'.trans hsup
    omega
  | ⟨2, h2lt⟩ =>
    by_contra hnot
    have hbound : ∀ i : I, (d i).down ≤ (1 : Fin 3) := by
      intro i
      have hni : ¬ a.down ≤ (d i).down := fun h ↦
        hnot ⟨i, SmallJoinFrame.ulift_down_le_iff.mpr h⟩
      rw [ha] at hni
      exact Nat.le_of_lt_succ (lt_of_not_ge hni)
    have hsup : (⨆ i : I, (d i).down) ≤ (1 : Fin 3) := iSup_le hbound
    rw [ha] at hle'
    have h21 : (2 : ℕ) ≤ 1 := hle'.trans hsup
    omega

private lemma uliftFin3_isSmallSpectral :
    @IsSmallSpectral.{1, 0} (ULift.{1, 0} (Fin 3)) instULiftFin3SmallJoinFrame := by
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) := instULiftFin3SmallJoinFrame
  have hsmU : Small.{0} (ULift.{1, 0} (Fin 3)) :=
    small_of_injective (f := ULift.down) fun _ _ h ↦ ULift.ext h
  refine ⟨uliftFin3_isSmallCompact _, fun _ _ ↦ uliftFin3_isSmallCompact _, fun a ↦ ?_,
    @small_subtype _ hsmU _⟩
  refine ⟨PUnit, fun _ ↦ a, fun _ ↦ uliftFin3_isSmallCompact a, isSmallDirected_punit a, ?_⟩
  exact (SmallJoinFrame.famSup_unique (fun _ : PUnit ↦ a)).symm

private lemma uliftFin3_not_isSmallStone :
    ¬ @IsSmallStone.{1, 0} (ULift.{1, 0} (Fin 3)) instULiftFin3SmallJoinFrame := by
  let _ : SmallJoinFrame.{0, 0} (Fin 3) := instFin3SmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) := instULiftFin3SmallJoinFrame
  intro hStone
  let mid : ULift.{1, 0} (Fin 3) := ⟨(1 : Fin 3)⟩
  have hcl : IsSmallClopen mid :=
    (@IsSmallStone.isSmallCompact_iff_isSmallClopen _ _ hStone _).mp (uliftFin3_isSmallCompact mid)
  obtain ⟨w, hinf, hsup⟩ := isSmallClopen_iff.mp hcl
  have hinf' : (1 : Fin 3) ⊓ w.down = ⊥ := by
    have h := congrArg ULift.down hinf
    simpa [mid, SmallJoinFrame.ulift_inf, SmallJoinFrame.ulift_bot] using h
  have hsup' : (1 : Fin 3) ⊔ w.down = ⊤ := by
    have h := congrArg ULift.down hsup
    simpa [mid, SmallJoinFrame.ulift_sup, SmallJoinFrame.ulift_top] using h
  have hno : ∀ x : Fin 3, ¬ ((1 : Fin 3) ⊓ x = ⊥ ∧ (1 : Fin 3) ⊔ x = ⊤) := by decide
  exact hno w.down ⟨hinf', hsup'⟩

private lemma uliftBool_isSmallCompact (b : ULift.{1, 0} Bool) :
    @IsSmallCompact.{1, 0} (ULift.{1, 0} Bool) instULiftBoolSmallJoinFrame b := by
  let _ : SmallJoinFrame.{0, 0} Bool := instBoolSmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) := instULiftBoolSmallJoinFrame
  intro I d hd hle
  obtain ⟨i₀⟩ := hd.1
  have hle' : b.down ≤ ⨆ i : I, (d i).down := by
    have h1 : b.down ≤ (famSup d).down := SmallJoinFrame.ulift_down_le_iff.mp hle
    rw [SmallJoinFrame.ulift_famSup, SmallJoinFrame.famSup_of_frame] at h1
    exact h1
  cases hb : b.down with
  | false =>
    refine ⟨i₀, SmallJoinFrame.ulift_down_le_iff.mpr ?_⟩
    rw [hb]
    exact bot_le
  | true =>
    by_contra hnot
    have hbound : ∀ i : I, (d i).down = false := by
      intro i
      have hni : ¬ b.down ≤ (d i).down := fun h ↦
        hnot ⟨i, SmallJoinFrame.ulift_down_le_iff.mpr h⟩
      rw [hb] at hni
      cases hdi : (d i).down with
      | false => rfl
      | true => exact absurd (by simp [hdi]) hni
    have hsup : (⨆ i : I, (d i).down) = false :=
      le_antisymm (iSup_le fun i ↦ by simp [hbound i]) bot_le
    rw [hb, hsup] at hle'
    exact absurd hle' (by decide)

private lemma uliftBool_isSmallClopen (b : ULift.{1, 0} Bool) :
    @IsSmallClopen (ULift.{1, 0} Bool) instULiftBoolSmallJoinFrame.toLattice
      instULiftBoolSmallJoinFrame.toBoundedOrder b := by
  let _ : SmallJoinFrame.{0, 0} Bool := instBoolSmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) := instULiftBoolSmallJoinFrame
  refine isSmallClopen_iff.mpr ⟨⟨!b.down⟩, ?_, ?_⟩
  · apply ULift.ext
    rw [SmallJoinFrame.ulift_inf, SmallJoinFrame.ulift_bot]
    cases b.down <;> decide
  · apply ULift.ext
    rw [SmallJoinFrame.ulift_sup, SmallJoinFrame.ulift_top]
    cases b.down <;> decide

private lemma uliftBool_isSmallStone :
    @IsSmallStone.{1, 0} (ULift.{1, 0} Bool) instULiftBoolSmallJoinFrame := by
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) := instULiftBoolSmallJoinFrame
  have hsmU : Small.{0} (ULift.{1, 0} Bool) :=
    small_of_injective (f := ULift.down) fun _ _ h ↦ ULift.ext h
  refine ⟨uliftBool_isSmallCompact _, fun b ↦ ?_, @small_subtype _ hsmU _⟩
  refine ⟨PUnit, fun _ ↦ b, fun _ ↦ uliftBool_isSmallClopen b, isSmallDirected_punit b, ?_⟩
  exact (SmallJoinFrame.famSup_unique (fun _ : PUnit ↦ b)).symm

private def fin3ToBoolFun (x : Fin 3) : Bool :=
  decide (x ≠ (0 : Fin 3))

private noncomputable def fin3ToBoolHom :
    @SmallFrameHom.{1, 1, 0} (ULift.{1, 0} (Fin 3)) (ULift.{1, 0} Bool)
      instULiftFin3SmallJoinFrame instULiftBoolSmallJoinFrame := by
  let _ : SmallJoinFrame.{0, 0} (Fin 3) := instFin3SmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) := instULiftFin3SmallJoinFrame
  let _ : SmallJoinFrame.{0, 0} Bool := instBoolSmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) := instULiftBoolSmallJoinFrame
  refine
    { toFun := fun x ↦ ⟨fin3ToBoolFun x.down⟩
      map_top' := ?_
      map_inf' := ?_
      map_famSup' := ?_ }
  · apply ULift.ext
    change fin3ToBoolFun (⊤ : Fin 3) = (⊤ : Bool)
    decide
  · intro a b
    apply ULift.ext
    change fin3ToBoolFun (a.down ⊓ b.down) = (fin3ToBoolFun a.down ⊓ fin3ToBoolFun b.down)
    have hinf : ∀ x y : Fin 3, fin3ToBoolFun (x ⊓ y) = (fin3ToBoolFun x ⊓ fin3ToBoolFun y) := by
      decide
    exact hinf a.down b.down
  · intro I g
    rw [SmallJoinFrame.ulift_famSup, SmallJoinFrame.ulift_famSup]
    apply ULift.ext
    rw [SmallJoinFrame.famSup_of_frame, SmallJoinFrame.famSup_of_frame]
    change fin3ToBoolFun (⨆ i : I, (g i).down) = ⨆ i : I, fin3ToBoolFun (g i).down
    by_cases hex : ∃ i : I, (g i).down ≠ (0 : Fin 3)
    · obtain ⟨i, hi⟩ := hex
      have hne : (⨆ j : I, (g j).down) ≠ (0 : Fin 3) := by
        intro h0
        have hle : (g i).down ≤ (0 : Fin 3) := h0 ▸ le_iSup (fun j : I ↦ (g j).down) i
        exact hi (le_antisymm hle (Fin.zero_le _))
      have htrue : (⨆ j : I, fin3ToBoolFun (g j).down) = true := by
        refine le_antisymm le_top ?_
        have hfi : fin3ToBoolFun (g i).down = true := by simp [fin3ToBoolFun, hi]
        exact hfi ▸ le_iSup (fun j : I ↦ fin3ToBoolFun (g j).down) i
      rw [htrue]
      simp [fin3ToBoolFun, hne]
    · push Not at hex
      have h0 : (⨆ j : I, (g j).down) = (0 : Fin 3) :=
        le_antisymm (iSup_le fun j ↦ (hex j).le) (Fin.zero_le _)
      have hfalse : (⨆ j : I, fin3ToBoolFun (g j).down) = false := by
        refine le_antisymm (iSup_le fun j ↦ ?_) bot_le
        simp [fin3ToBoolFun, hex j]
      rw [h0, hfalse]
      decide

/-- Intended-domain joint non-vacuity witness for the patch coreflection theorem:
`ULift.{1, 0} (Fin 3)` is a spectral frame that is not Stone, `ULift.{1, 0} Bool` is a nontrivial
Stone frame, and the spectral frame homomorphism `0 ↦ false, 1 ↦ true, 2 ↦ true` lifts uniquely
through `closedNucleusHom`. -/
theorem patch_coreflection_nonvacuous :
    ∃ (A X : Type 1)
      (instA : SmallJoinFrame.{1, 0} A) (instX : SmallJoinFrame.{1, 0} X)
      (_ : @IsSmallSpectral.{1, 0} A instA) (_ : @IsSmallStone.{1, 0} X instX),
      ¬ @IsSmallStone.{1, 0} A instA ∧ Nontrivial X ∧
      ∃ (f : @SmallFrameHom.{1, 1, 0} A X instA instX)
        (_ : @IsSpectralMap.{1, 1, 0} A X instA instX f),
        ∃! g : @SmallFrameHom.{1, 1, 0} (@PatchFrame.{1, 0} A instA) X
          (@ScottNucleus.instSmallJoinFrame.{1, 0} A instA) instX,
          @IsSpectralMap.{1, 1, 0} _ _ _ _ g ∧
            g.comp (@closedNucleusHom.{1, 0} A instA) = f := by
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} (Fin 3)) := instULiftFin3SmallJoinFrame
  let _ : SmallJoinFrame.{1, 0} (ULift.{1, 0} Bool) := instULiftBoolSmallJoinFrame
  let _ : IsSmallSpectral.{1, 0} (ULift.{1, 0} (Fin 3)) := uliftFin3_isSmallSpectral
  let _ : IsSmallStone.{1, 0} (ULift.{1, 0} Bool) := uliftBool_isSmallStone
  have hf : IsSpectralMap.{1, 1, 0} fin3ToBoolHom :=
    isSpectralMap_iff.mpr fun k _ ↦ uliftBool_isSmallCompact (fin3ToBoolHom k)
  have hnt : Nontrivial (ULift.{1, 0} Bool) := ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩⟩
  exact ⟨ULift.{1, 0} (Fin 3), ULift.{1, 0} Bool,
    instULiftFin3SmallJoinFrame, instULiftBoolSmallJoinFrame,
    uliftFin3_isSmallSpectral, uliftBool_isSmallStone,
    uliftFin3_not_isSmallStone, hnt,
    fin3ToBoolHom, hf,
    patch_coreflection_existsUnique fin3ToBoolHom hf⟩

end NonVacuityWitness

end Papers.arxiv_2402_03134
