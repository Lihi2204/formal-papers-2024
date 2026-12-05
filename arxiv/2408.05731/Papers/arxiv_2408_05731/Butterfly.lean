module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Amartya Goswami, Zurab
   Janelidze, "Isbell's subfactor projections in a noetherian form", arXiv:2408.05731,
   https://arxiv.org/abs/2408.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.NoetherianForm.HomomorphismInduction
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2408_05731.Subfactors

/-!
# Theorem A and the Butterfly Lemma in a Noetherian Form

This module formalizes `Theorem ThmA` (the zigzag isomorphism characterization of mutual
projections onto) and `Lemma butterfly` (the Butterfly / Zassenhaus Lemma) in an arbitrary
noetherian form, together with their concrete specialization to groups and subfactors
(`GroupSubfactor`), from Dayaram, Goswami, and Janelidze, *Isbell's subfactor projections in a
noetherian form* (`arXiv:2408.05731`, Sections 1 and 3), all proved under standard Lean axioms:

1. **Canonical subfactor zigzag and `Theorem ThmA` (Section 3)**:
   Given two subfactors `X, Y : FiberInterval F G` (with proofs `hX : X.IsSubfactor` and
   `hY : Y.IsSubfactor`), `subfactorCompZigzag F hX hY` is the four-step zigzag
   `X⁺/X⁻ ↞ X⁺ ↪ G ↩ Y⁺ ↠ Y⁺/Y⁻`. By `LemA` and the Universal Isomorphism Theorem, it
   induces a (unique) isomorphism `subfactorProjObj F hX ≅ subfactorProjObj F hY` if and only
   if `ProjectsOnto X Y ∧ ProjectsOnto Y X` (`thmA`, `thmA_uniqueIso`).
2. **Concrete group specialization of `Theorem ThmA` (Section 1)**:
   For `X, Y : GroupSubfactor G`, `GroupSubfactor.compZigzag X Y` is the explicit zigzag in
   `GrpCat` built from `QuotientGroup.mk'` and `Subgroup.subtype`. It induces a (unique)
   group isomorphism `X.quotObj ≅ Y.quotObj` in `grpFormFunctor` if and only if
   `X.proj Y = Y ∧ Y.proj X = X` (`groupSubfactor_thmA`, `groupSubfactor_thmA_uniqueIso`).
3. **Butterfly Lemma (`Lemma butterfly`, Section 3 & concrete group specialization)**:
   For any two subfactors `X, Y : FiberInterval F G`, `(YX)(XY) = XY` and `(XY)(YX) = YX`
   (`butterfly_proj_eq`); when `(projInterval Y X).upper` and `(projInterval X Y).upper` are
   conormal, `YX` and `XY` are subfactors whose subfactor zigzag induces a unique isomorphism
   between their quotients (`butterfly`, `butterfly_iso`, `butterfly_nonempty_iso`). In
   `GroupSubfactor G`, every subgroup is conormal, yielding `groupSubfactor_butterfly`.
-/

public section

namespace Papers.arxiv_2408_05731

open CategoryTheory CategoryTheory.Functor CategoryTheory.NoetherianForm Category
open scoped CategoryTheory.NoetherianForm

universe v₁ u₁ v₂ u₂ u

/-! ### 1. Canonical Subfactor Zigzag and `Theorem ThmA` (Section 3) -/

section ThmA

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  [F.IsModularForm] [F.IsNoetherianForm]

/-- The canonical four-step subfactor zigzag
`X⁺/X⁻ ↞ X⁺ ↪ G ↩ Y⁺ ↠ Y⁺/Y⁻` associated to subfactors `X` and `Y`. -/
@[expose]
noncomputable def subfactorCompZigzag {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    Zigzag 𝒞 (subfactorProjObj F hX) (subfactorProjObj F hY) :=
  (subfactorZigzag F hX).reverse.append (subfactorZigzag F hY)

/-- Definitional unfolding of `subfactorCompZigzag`. -/
lemma subfactorCompZigzag_def {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    subfactorCompZigzag F hX hY =
      (subfactorZigzag F hX).reverse.append (subfactorZigzag F hY) := rfl

/-- Forward chasing along `subfactorCompZigzag F hX hY` chases backward along `subfactorZigzag F hX`
and then forward along `subfactorZigzag F hY`. -/
lemma chaseFwd_subfactorCompZigzag {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (W : Fiber F (subfactorProjObj F hX)) :
    Zigzag.chaseFwd F (subfactorCompZigzag F hX hY) W =
      Zigzag.chaseFwd F (subfactorZigzag F hY)
        (Zigzag.chaseBwd F (subfactorZigzag F hX) W) := by
  rw [subfactorCompZigzag_def, Zigzag.chaseFwd_append, Zigzag.reverse_chaseFwd]

/-- Backward chasing along `subfactorCompZigzag F hX hY` chases backward along
`subfactorZigzag F hY` and then forward along `subfactorZigzag F hX`. -/
lemma chaseBwd_subfactorCompZigzag {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (W : Fiber F (subfactorProjObj F hY)) :
    Zigzag.chaseBwd F (subfactorCompZigzag F hX hY) W =
      Zigzag.chaseFwd F (subfactorZigzag F hX)
        (Zigzag.chaseBwd F (subfactorZigzag F hY) W) := by
  rw [subfactorCompZigzag_def, Zigzag.chaseBwd_append, Zigzag.reverse_chaseBwd]

private lemma chaseFwd_subfactorZigzag_eq_bot_iff {G : 𝒞} {Y : FiberInterval F G}
    (hY : F.IsRelNormal Y.lower Y.upper) (Z : Fiber F G) :
    Zigzag.chaseFwd F (subfactorZigzag F hY) Z = ⊥ ↔ projSubgroup Z Y = Y.lower := by
  constructor
  · intro h
    have hb := congrArg (Zigzag.chaseBwd F (subfactorZigzag F hY)) h
    rwa [lemA_chaseFwd_chaseBwd, lemA_chaseBwd_bot, ← projSubgroup_def] at hb
  · intro h
    have hb : Zigzag.chaseBwd F (subfactorZigzag F hY)
        (Zigzag.chaseFwd F (subfactorZigzag F hY) Z) =
        Zigzag.chaseBwd F (subfactorZigzag F hY) ⊥ := by
      rw [lemA_chaseFwd_chaseBwd, lemA_chaseBwd_bot, ← projSubgroup_def, h]
    have hf := congrArg (Zigzag.chaseFwd F (subfactorZigzag F hY)) hb
    rwa [lemA_chaseBwd_chaseFwd, lemA_chaseBwd_chaseFwd] at hf

private lemma chaseFwd_subfactorZigzag_eq_top_iff {G : 𝒞} {Y : FiberInterval F G}
    (hY : F.IsRelNormal Y.lower Y.upper) (Z : Fiber F G) :
    Zigzag.chaseFwd F (subfactorZigzag F hY) Z = ⊤ ↔ projSubgroup Z Y = Y.upper := by
  constructor
  · intro h
    have hb := congrArg (Zigzag.chaseBwd F (subfactorZigzag F hY)) h
    rwa [lemA_chaseFwd_chaseBwd, lemA_chaseBwd_top, ← projSubgroup_def] at hb
  · intro h
    have hb : Zigzag.chaseBwd F (subfactorZigzag F hY)
        (Zigzag.chaseFwd F (subfactorZigzag F hY) Z) =
        Zigzag.chaseBwd F (subfactorZigzag F hY) ⊤ := by
      rw [lemA_chaseFwd_chaseBwd, lemA_chaseBwd_top, ← projSubgroup_def, h]
    have hf := congrArg (Zigzag.chaseFwd F (subfactorZigzag F hY)) hb
    rwa [lemA_chaseBwd_chaseFwd, lemA_chaseBwd_chaseFwd] at hf

/-- Forward chasing `⊥` along `subfactorCompZigzag F hX hY` hits `⊥` iff `projSubgroup X.lower Y =
Y.lower`. -/
lemma chaseFwd_subfactorCompZigzag_bot_iff {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    Zigzag.chaseFwd F (subfactorCompZigzag F hX hY) ⊥ = ⊥ ↔
      projSubgroup X.lower Y = Y.lower := by
  let hX' : F.IsRelNormal X.lower X.upper := hX
  let hY' : F.IsRelNormal Y.lower Y.upper := hY
  have h0 : Zigzag.chaseFwd F (subfactorCompZigzag F hX hY) ⊥ =
      Zigzag.chaseFwd F (subfactorZigzag F hY')
        (Zigzag.chaseBwd F (subfactorZigzag F hX') ⊥) :=
    chaseFwd_subfactorCompZigzag F hX hY ⊥
  rw [h0, lemA_chaseBwd_bot F hX', chaseFwd_subfactorZigzag_eq_bot_iff F hY']

/-- Forward chasing `⊤` along `subfactorCompZigzag F hX hY` hits `⊤` iff `projSubgroup X.upper Y =
Y.upper`. -/
lemma chaseFwd_subfactorCompZigzag_top_iff {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    Zigzag.chaseFwd F (subfactorCompZigzag F hX hY) ⊤ = ⊤ ↔
      projSubgroup X.upper Y = Y.upper := by
  let hX' : F.IsRelNormal X.lower X.upper := hX
  let hY' : F.IsRelNormal Y.lower Y.upper := hY
  have h0 : Zigzag.chaseFwd F (subfactorCompZigzag F hX hY) ⊤ =
      Zigzag.chaseFwd F (subfactorZigzag F hY')
        (Zigzag.chaseBwd F (subfactorZigzag F hX') ⊤) :=
    chaseFwd_subfactorCompZigzag F hX hY ⊤
  rw [h0, lemA_chaseBwd_top F hX', chaseFwd_subfactorZigzag_eq_top_iff F hY']

/-- Backward chasing `⊥` along `subfactorCompZigzag F hX hY` hits `⊥` iff
`projSubgroup Y.lower X = X.lower`. -/
lemma chaseBwd_subfactorCompZigzag_bot_iff {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    Zigzag.chaseBwd F (subfactorCompZigzag F hX hY) ⊥ = ⊥ ↔
      projSubgroup Y.lower X = X.lower := by
  let hX' : F.IsRelNormal X.lower X.upper := hX
  let hY' : F.IsRelNormal Y.lower Y.upper := hY
  have h0 : Zigzag.chaseBwd F (subfactorCompZigzag F hX hY) ⊥ =
      Zigzag.chaseFwd F (subfactorZigzag F hX')
        (Zigzag.chaseBwd F (subfactorZigzag F hY') ⊥) :=
    chaseBwd_subfactorCompZigzag F hX hY ⊥
  rw [h0, lemA_chaseBwd_bot F hY', chaseFwd_subfactorZigzag_eq_bot_iff F hX']

/-- Backward chasing `⊤` along `subfactorCompZigzag F hX hY` hits `⊤` iff
`projSubgroup Y.upper X = X.upper`. -/
lemma chaseBwd_subfactorCompZigzag_top_iff {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    Zigzag.chaseBwd F (subfactorCompZigzag F hX hY) ⊤ = ⊤ ↔
      projSubgroup Y.upper X = X.upper := by
  let hX' : F.IsRelNormal X.lower X.upper := hX
  let hY' : F.IsRelNormal Y.lower Y.upper := hY
  have h0 : Zigzag.chaseBwd F (subfactorCompZigzag F hX hY) ⊤ =
      Zigzag.chaseFwd F (subfactorZigzag F hX')
        (Zigzag.chaseBwd F (subfactorZigzag F hY') ⊤) :=
    chaseBwd_subfactorCompZigzag F hX hY ⊤
  rw [h0, lemA_chaseBwd_top F hY', chaseFwd_subfactorZigzag_eq_top_iff F hX']

/-- **`Theorem ThmA` (abstract zigzag isomorphism characterization)**:
for subfactors `X` and `Y` in a noetherian form `F`, the canonical zigzag
`X⁺/X⁻ ↞ X⁺ ↪ G ↩ Y⁺ ↠ Y⁺/Y⁻` induces an isomorphism `subfactorProjObj F hX ≅
subfactorProjObj F hY` if and only if `X` projects onto `Y` and `Y` projects onto `X`. -/
theorem thmA {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    (∃ e : subfactorProjObj F hX ≅ subfactorProjObj F hY,
        Zigzag.InducesIso F (subfactorCompZigzag F hX hY) e) ↔
      ProjectsOnto X Y ∧ ProjectsOnto Y X := by
  rw [Zigzag.exists_inducesIso_iff,
    chaseFwd_subfactorCompZigzag_bot_iff, chaseFwd_subfactorCompZigzag_top_iff,
    chaseBwd_subfactorCompZigzag_bot_iff, chaseBwd_subfactorCompZigzag_top_iff,
    projectsOnto_iff, projectsOnto_iff]

/-- **Canonical uniqueness in `Theorem ThmA`**: when `ProjectsOnto X Y` and `ProjectsOnto Y X`,
`subfactorCompZigzag F hX hY` induces a unique isomorphism `subfactorProjObj F hX ≅
subfactorProjObj F hY`. -/
theorem thmA_uniqueIso {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (hXY : ProjectsOnto X Y) (hYX : ProjectsOnto Y X) :
    ∃! e : subfactorProjObj F hX ≅ subfactorProjObj F hY,
      Zigzag.InducesIso F (subfactorCompZigzag F hX hY) e := by
  obtain ⟨e, he⟩ := (thmA F hX hY).2 ⟨hXY, hYX⟩
  exact ⟨e, he, fun _ he' ↦ Zigzag.inducesIso_unique F he' he⟩

end ThmA

/-! ### 2. Butterfly Lemma (`Lemma butterfly`, Section 3) -/

section ButterflyLemma

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  [F.IsModularForm] [F.IsNoetherianForm]

/-- First part of `Lemma butterfly`: for any two subfactors `X` and `Y`, `(YX)(XY) = XY` and
`(XY)(YX) = YX`. -/
theorem butterfly_proj_eq {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    projInterval (projInterval Y X) (projInterval X Y) = projInterval X Y ∧
      projInterval (projInterval X Y) (projInterval Y X) = projInterval Y X :=
  ⟨butterfly_proj_idem_left hX (IsNoetherianForm.isConormal_inf hY.isConormal hX.isConormal),
    butterfly_proj_idem_right hY (IsNoetherianForm.isConormal_inf hX.isConormal hY.isConormal)⟩

/-- Canonical isomorphism part of `Lemma butterfly`: when `X` and `Y` are subfactors and both
`(projInterval Y X).upper` and `(projInterval X Y).upper` are conormal, the subfactor zigzag
between `YX` and `XY` induces a unique isomorphism `subfactorProjObj F hYX ≅
subfactorProjObj F hXY`. -/
theorem butterfly_iso {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (hconYX : F.IsConormal (projInterval Y X).upper)
    (hconXY : F.IsConormal (projInterval X Y).upper) :
    ∃! e : subfactorProjObj F (isSubfactor_projInterval hX hY hconYX) ≅
        subfactorProjObj F (isSubfactor_projInterval hY hX hconXY),
      Zigzag.InducesIso F
        (subfactorCompZigzag F (isSubfactor_projInterval hX hY hconYX)
          (isSubfactor_projInterval hY hX hconXY)) e :=
  thmA_uniqueIso F (isSubfactor_projInterval hX hY hconYX) (isSubfactor_projInterval hY hX hconXY)
    (butterfly_proj_eq F hX hY).1 (butterfly_proj_eq F hX hY).2

/-- Existence of the butterfly quotient isomorphism as a `Nonempty` statement. -/
theorem butterfly_nonempty_iso {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (hconYX : F.IsConormal (projInterval Y X).upper)
    (hconXY : F.IsConormal (projInterval X Y).upper) :
    Nonempty (subfactorProjObj F (isSubfactor_projInterval hX hY hconYX) ≅
      subfactorProjObj F (isSubfactor_projInterval hY hX hconXY)) := by
  obtain ⟨e, _⟩ := butterfly_iso F hX hY hconYX hconXY
  exact ⟨e⟩

/-- **`Lemma butterfly` (full statement)**: for any two subfactors `X, Y : FiberInterval F G`,
`(YX)(XY) = XY` and `(XY)(YX) = YX`; moreover, when `(projInterval Y X).upper` and
`(projInterval X Y).upper` are conormal, both `projInterval Y X` and `projInterval X Y` are
subfactors and their canonical quotient zigzag induces a unique isomorphism between their
quotients. -/
theorem butterfly {G : 𝒞} {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    (projInterval (projInterval Y X) (projInterval X Y) = projInterval X Y ∧
        projInterval (projInterval X Y) (projInterval Y X) = projInterval Y X) ∧
      (F.IsConormal (projInterval Y X).upper → F.IsConormal (projInterval X Y).upper →
        ∃ (hYX : (projInterval Y X).IsSubfactor) (hXY : (projInterval X Y).IsSubfactor),
          ∃! e : subfactorProjObj F hYX ≅ subfactorProjObj F hXY,
            Zigzag.InducesIso F (subfactorCompZigzag F hYX hXY) e) :=
  ⟨butterfly_proj_eq F hX hY, fun hconYX hconXY ↦
    ⟨isSubfactor_projInterval hX hY hconYX, isSubfactor_projInterval hY hX hconXY,
      butterfly_iso F hX hY hconYX hconXY⟩⟩

end ButterflyLemma

/-! ### 3. Concrete Group Specialization (`Theorem ThmA` and `Butterfly` in `GrpCat`) -/

section ConcreteGroupButterfly

namespace GroupSubfactor

variable {G : Type u} [Group G]

/-- The concrete quotient group `X.upper ⧸ X.lower.subgroupOf X.upper` in `GrpCat.{u}`
associated to a group subfactor `X : GroupSubfactor G`. -/
@[expose]
def quotObj (X : GroupSubfactor G) : GrpCat.{u} :=
  have := X.normal
  GrpCat.of (↥X.upper ⧸ X.lower.subgroupOf X.upper)

/-- Definitional unfolding of `GroupSubfactor.quotObj`. -/
lemma quotObj_def (X : GroupSubfactor G) :
    X.quotObj =
      have := X.normal
      GrpCat.of (↥X.upper ⧸ X.lower.subgroupOf X.upper) := rfl

/-- The canonical quotient projection `X⁺ ↠ X⁺/X⁻` in `GrpCat.{u}`. -/
@[expose]
def quotProj (X : GroupSubfactor G) : GrpCat.of X.upper ⟶ X.quotObj :=
  have := X.normal
  GrpCat.ofHom (QuotientGroup.mk' (X.lower.subgroupOf X.upper))

/-- Definitional unfolding of `GroupSubfactor.quotProj`. -/
lemma quotProj_def (X : GroupSubfactor G) :
    X.quotProj =
      have := X.normal
      GrpCat.ofHom (QuotientGroup.mk' (X.lower.subgroupOf X.upper)) := rfl

/-- The canonical subgroup inclusion `X⁺ ↪ G` in `GrpCat.{u}`. -/
@[expose]
def subEmbed (X : GroupSubfactor G) : GrpCat.of X.upper ⟶ GrpCat.of G :=
  GrpCat.ofHom X.upper.subtype

/-- Definitional unfolding of `GroupSubfactor.subEmbed`. -/
lemma subEmbed_def (X : GroupSubfactor G) :
    X.subEmbed = GrpCat.ofHom X.upper.subtype := rfl

/-- The concrete two-step zigzag `G ↩ X⁺ ↠ X⁺/X⁻` in `GrpCat.{u}` associated to
`X : GroupSubfactor G`. -/
@[expose]
def zigzag (X : GroupSubfactor G) : Zigzag GrpCat.{u} (GrpCat.of G) X.quotObj :=
  .consBwd X.subEmbed (.singleFwd X.quotProj)

/-- Definitional unfolding of `GroupSubfactor.zigzag`. -/
lemma zigzag_def (X : GroupSubfactor G) :
    X.zigzag = .consBwd X.subEmbed (.singleFwd X.quotProj) := rfl

/-- The concrete four-step zigzag `X⁺/X⁻ ↞ X⁺ ↪ G ↩ Y⁺ ↠ Y⁺/Y⁻` in `GrpCat.{u}` associated to
two subfactors `X, Y : GroupSubfactor G`. -/
@[expose]
def compZigzag (X Y : GroupSubfactor G) : Zigzag GrpCat.{u} X.quotObj Y.quotObj :=
  X.zigzag.reverse.append Y.zigzag

/-- Definitional unfolding of `GroupSubfactor.compZigzag`. -/
lemma compZigzag_def (X Y : GroupSubfactor G) :
    compZigzag X Y = X.zigzag.reverse.append Y.zigzag := rfl

private lemma isEmbed_subEmbed (X : GroupSubfactor G) :
    grpFormFunctor.IsEmbed X.subEmbed := by
  rw [isEmbed_grpFormFunctor_iff, subEmbed_def, GrpCat.hom_ofHom]
  exact Subtype.coe_injective

private lemma im_subEmbed (X : GroupSubfactor G) :
    grpFormFunctor.im X.subEmbed = (fiberOrderIso (GrpCat.of G)).symm X.upper := by
  apply (fiberOrderIso (GrpCat.of G)).injective
  rw [fiberOrderIso_im, OrderIso.apply_symm_apply, subEmbed_def, GrpCat.hom_ofHom,
    Subgroup.range_subtype]

private lemma isProj_quotProj (X : GroupSubfactor G) :
    grpFormFunctor.IsProj X.quotProj := by
  have := X.normal
  rw [isProj_grpFormFunctor_iff]
  exact QuotientGroup.mk'_surjective (X.lower.subgroupOf X.upper)

private lemma ker_quotProj (X : GroupSubfactor G) :
    grpFormFunctor.ker X.quotProj =
      grpFormFunctor.invImage X.subEmbed ((fiberOrderIso (GrpCat.of G)).symm X.lower) := by
  have := X.normal
  apply (fiberOrderIso (GrpCat.of X.upper)).injective
  rw [fiberOrderIso_ker, fiberOrderIso_invImage, OrderIso.apply_symm_apply,
    subEmbed_def, GrpCat.hom_ofHom, Subgroup.comap_subtype]
  exact QuotientGroup.ker_mk' (X.lower.subgroupOf X.upper)

private lemma chaseFwd_zigzag (X : GroupSubfactor G) (Z : Fiber grpFormFunctor.{u} (GrpCat.of G)) :
    Zigzag.chaseFwd grpFormFunctor X.zigzag Z =
      grpFormFunctor.dirImage X.quotProj (grpFormFunctor.invImage X.subEmbed Z) := by
  simp [zigzag_def]

private lemma chaseBwd_zigzag (X : GroupSubfactor G) (W : Fiber grpFormFunctor.{u} X.quotObj) :
    Zigzag.chaseBwd grpFormFunctor X.zigzag W =
      grpFormFunctor.dirImage X.subEmbed (grpFormFunctor.invImage X.quotProj W) := by
  simp [zigzag_def]

private lemma chaseBwd_zigzag_bot (X : GroupSubfactor G) :
    Zigzag.chaseBwd grpFormFunctor X.zigzag ⊥ = (fiberOrderIso (GrpCat.of G)).symm X.lower := by
  rw [chaseBwd_zigzag, ← grpFormFunctor.ker_def, ker_quotProj, grpFormFunctor.dirImage_invImage,
    im_subEmbed, ← fiberOrderIso_symm_inf, inf_eq_left.2 X.le]

private lemma chaseBwd_zigzag_top (X : GroupSubfactor G) :
    Zigzag.chaseBwd grpFormFunctor X.zigzag ⊤ = (fiberOrderIso (GrpCat.of G)).symm X.upper := by
  rw [chaseBwd_zigzag, grpFormFunctor.invImage_top, ← grpFormFunctor.im_def, im_subEmbed]

private lemma chaseBwd_chaseFwd_zigzag (X : GroupSubfactor G)
    (W : Fiber grpFormFunctor.{u} X.quotObj) :
    Zigzag.chaseFwd grpFormFunctor X.zigzag (Zigzag.chaseBwd grpFormFunctor X.zigzag W) = W := by
  rw [chaseFwd_zigzag, chaseBwd_zigzag,
    (isEmbed_subEmbed X).invImage_dirImage_eq, (isProj_quotProj X).dirImage_invImage_eq]

private lemma chaseFwd_chaseBwd_zigzag (X : GroupSubfactor G)
    (Z : Fiber grpFormFunctor.{u} (GrpCat.of G)) :
    Zigzag.chaseBwd grpFormFunctor X.zigzag (Zigzag.chaseFwd grpFormFunctor X.zigzag Z) =
      Papers.arxiv_2408_05731.projSubgroup Z X.toFiberInterval := by
  rw [chaseBwd_zigzag, chaseFwd_zigzag, grpFormFunctor.invImage_dirImage, ker_quotProj,
    grpFormFunctor.dirImage_sup, grpFormFunctor.dirImage_invImage, grpFormFunctor.dirImage_invImage,
    im_subEmbed, ← fiberOrderIso_symm_inf, inf_eq_left.2 X.le,
    ← toFiberInterval_upper, ← toFiberInterval_lower,
    Papers.arxiv_2408_05731.projSubgroup_def]

private lemma chaseFwd_zigzag_eq_bot_iff (X : GroupSubfactor G)
    (Z : Fiber grpFormFunctor.{u} (GrpCat.of G)) :
    Zigzag.chaseFwd grpFormFunctor X.zigzag Z = ⊥ ↔
      Papers.arxiv_2408_05731.projSubgroup Z X.toFiberInterval = X.toFiberInterval.lower := by
  constructor
  · intro h
    have hb := congrArg (Zigzag.chaseBwd grpFormFunctor X.zigzag) h
    rwa [chaseFwd_chaseBwd_zigzag, chaseBwd_zigzag_bot, ← toFiberInterval_lower] at hb
  · intro h
    have hb : Zigzag.chaseBwd grpFormFunctor X.zigzag (Zigzag.chaseFwd grpFormFunctor X.zigzag Z) =
        Zigzag.chaseBwd grpFormFunctor X.zigzag ⊥ := by
      rw [chaseFwd_chaseBwd_zigzag, chaseBwd_zigzag_bot, ← toFiberInterval_lower, h]
    have hf := congrArg (Zigzag.chaseFwd grpFormFunctor X.zigzag) hb
    rwa [chaseBwd_chaseFwd_zigzag, chaseBwd_chaseFwd_zigzag] at hf

private lemma chaseFwd_zigzag_eq_top_iff (X : GroupSubfactor G)
    (Z : Fiber grpFormFunctor.{u} (GrpCat.of G)) :
    Zigzag.chaseFwd grpFormFunctor X.zigzag Z = ⊤ ↔
      Papers.arxiv_2408_05731.projSubgroup Z X.toFiberInterval = X.toFiberInterval.upper := by
  constructor
  · intro h
    have hb := congrArg (Zigzag.chaseBwd grpFormFunctor X.zigzag) h
    rwa [chaseFwd_chaseBwd_zigzag, chaseBwd_zigzag_top, ← toFiberInterval_upper] at hb
  · intro h
    have hb : Zigzag.chaseBwd grpFormFunctor X.zigzag (Zigzag.chaseFwd grpFormFunctor X.zigzag Z) =
        Zigzag.chaseBwd grpFormFunctor X.zigzag ⊤ := by
      rw [chaseFwd_chaseBwd_zigzag, chaseBwd_zigzag_top, ← toFiberInterval_upper, h]
    have hf := congrArg (Zigzag.chaseFwd grpFormFunctor X.zigzag) hb
    rwa [chaseBwd_chaseFwd_zigzag, chaseBwd_chaseFwd_zigzag] at hf

/-- Forward chasing along `GroupSubfactor.compZigzag X Y`. -/
lemma chaseFwd_compZigzag (X Y : GroupSubfactor G) (W : Fiber grpFormFunctor.{u} X.quotObj) :
    Zigzag.chaseFwd grpFormFunctor (compZigzag X Y) W =
      Zigzag.chaseFwd grpFormFunctor Y.zigzag (Zigzag.chaseBwd grpFormFunctor X.zigzag W) := by
  rw [compZigzag_def, Zigzag.chaseFwd_append, Zigzag.reverse_chaseFwd]

/-- Backward chasing along `GroupSubfactor.compZigzag X Y`. -/
lemma chaseBwd_compZigzag (X Y : GroupSubfactor G) (W : Fiber grpFormFunctor.{u} Y.quotObj) :
    Zigzag.chaseBwd grpFormFunctor (compZigzag X Y) W =
      Zigzag.chaseFwd grpFormFunctor X.zigzag (Zigzag.chaseBwd grpFormFunctor Y.zigzag W) := by
  rw [compZigzag_def, Zigzag.chaseBwd_append, Zigzag.reverse_chaseBwd]

end GroupSubfactor

/-- **Concrete group specialization of `Theorem ThmA`**: for two subfactors
`X, Y : GroupSubfactor G`, the concrete zigzag `X⁺/X⁻ ↞ X⁺ ↪ G ↩ Y⁺ ↠ Y⁺/Y⁻` in `GrpCat`
induces an isomorphism `X.quotObj ≅ Y.quotObj` in `grpFormFunctor` if and only if
`X.proj Y = Y` and `Y.proj X = X`. -/
theorem groupSubfactor_thmA {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    (∃ e : X.quotObj ≅ Y.quotObj,
        Zigzag.InducesIso grpFormFunctor (GroupSubfactor.compZigzag X Y) e) ↔
      X.proj Y = Y ∧ Y.proj X = X := by
  rw [Zigzag.exists_inducesIso_iff]
  have h1 : Zigzag.chaseFwd grpFormFunctor (GroupSubfactor.compZigzag X Y) ⊥ = ⊥ ↔
      (X.proj Y).lower = Y.lower := by
    rw [GroupSubfactor.chaseFwd_compZigzag, GroupSubfactor.chaseBwd_zigzag_bot,
      ← GroupSubfactor.toFiberInterval_lower, GroupSubfactor.chaseFwd_zigzag_eq_bot_iff,
      GroupSubfactor.toFiberInterval_lower, GroupSubfactor.toFiberInterval_lower,
      GroupSubfactor.toFiberInterval_projSubgroup,
      (fiberOrderIso (GrpCat.of G)).symm.injective.eq_iff, GroupSubfactor.proj_lower]
  have h2 : Zigzag.chaseFwd grpFormFunctor (GroupSubfactor.compZigzag X Y) ⊤ = ⊤ ↔
      (X.proj Y).upper = Y.upper := by
    rw [GroupSubfactor.chaseFwd_compZigzag, GroupSubfactor.chaseBwd_zigzag_top,
      ← GroupSubfactor.toFiberInterval_upper, GroupSubfactor.chaseFwd_zigzag_eq_top_iff,
      GroupSubfactor.toFiberInterval_upper, GroupSubfactor.toFiberInterval_upper,
      GroupSubfactor.toFiberInterval_projSubgroup,
      (fiberOrderIso (GrpCat.of G)).symm.injective.eq_iff, GroupSubfactor.proj_upper]
  have h3 : Zigzag.chaseBwd grpFormFunctor (GroupSubfactor.compZigzag X Y) ⊥ = ⊥ ↔
      (Y.proj X).lower = X.lower := by
    rw [GroupSubfactor.chaseBwd_compZigzag, GroupSubfactor.chaseBwd_zigzag_bot,
      ← GroupSubfactor.toFiberInterval_lower, GroupSubfactor.chaseFwd_zigzag_eq_bot_iff,
      GroupSubfactor.toFiberInterval_lower, GroupSubfactor.toFiberInterval_lower,
      GroupSubfactor.toFiberInterval_projSubgroup,
      (fiberOrderIso (GrpCat.of G)).symm.injective.eq_iff, GroupSubfactor.proj_lower]
  have h4 : Zigzag.chaseBwd grpFormFunctor (GroupSubfactor.compZigzag X Y) ⊤ = ⊤ ↔
      (Y.proj X).upper = X.upper := by
    rw [GroupSubfactor.chaseBwd_compZigzag, GroupSubfactor.chaseBwd_zigzag_top,
      ← GroupSubfactor.toFiberInterval_upper, GroupSubfactor.chaseFwd_zigzag_eq_top_iff,
      GroupSubfactor.toFiberInterval_upper, GroupSubfactor.toFiberInterval_upper,
      GroupSubfactor.toFiberInterval_projSubgroup,
      (fiberOrderIso (GrpCat.of G)).symm.injective.eq_iff, GroupSubfactor.proj_upper]
  rw [h1, h2, h3, h4, GroupSubfactor.ext_iff, GroupSubfactor.ext_iff]

/-- Canonical uniqueness in `groupSubfactor_thmA`: if `X.proj Y = Y` and `Y.proj X = X`, then
`GroupSubfactor.compZigzag X Y` induces a unique isomorphism `X.quotObj ≅ Y.quotObj`. -/
theorem groupSubfactor_thmA_uniqueIso {G : Type u} [Group G] (X Y : GroupSubfactor G)
    (hXY : X.proj Y = Y) (hYX : Y.proj X = X) :
    ∃! e : X.quotObj ≅ Y.quotObj,
      Zigzag.InducesIso grpFormFunctor (GroupSubfactor.compZigzag X Y) e := by
  obtain ⟨e, he⟩ := (groupSubfactor_thmA X Y).2 ⟨hXY, hYX⟩
  exact ⟨e, he, fun _ he' ↦ Zigzag.inducesIso_unique grpFormFunctor he' he⟩

/-- **Concrete group Butterfly Lemma**: for any two subfactors `X, Y : GroupSubfactor G`,
`(Y.proj X).proj (X.proj Y) = X.proj Y`, `(X.proj Y).proj (Y.proj X) = Y.proj X`, and the
canonical butterfly zigzag `GroupSubfactor.compZigzag (Y.proj X) (X.proj Y)` induces a unique
group isomorphism `(Y.proj X).quotObj ≅ (X.proj Y).quotObj`. -/
theorem groupSubfactor_butterfly {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    (Y.proj X).proj (X.proj Y) = X.proj Y ∧
      (X.proj Y).proj (Y.proj X) = Y.proj X ∧
      ∃! e : (Y.proj X).quotObj ≅ (X.proj Y).quotObj,
        Zigzag.InducesIso grpFormFunctor (GroupSubfactor.compZigzag (Y.proj X) (X.proj Y)) e := by
  have h1 : (Y.proj X).proj (X.proj Y) = X.proj Y := by
    apply GroupSubfactor.toFiberInterval_injective
    rw [GroupSubfactor.proj_toFiberInterval, GroupSubfactor.proj_toFiberInterval,
      GroupSubfactor.proj_toFiberInterval]
    exact (butterfly_proj_eq grpFormFunctor
      X.toFiberInterval_isSubfactor Y.toFiberInterval_isSubfactor).1
  have h2 : (X.proj Y).proj (Y.proj X) = Y.proj X := by
    apply GroupSubfactor.toFiberInterval_injective
    rw [GroupSubfactor.proj_toFiberInterval, GroupSubfactor.proj_toFiberInterval,
      GroupSubfactor.proj_toFiberInterval]
    exact (butterfly_proj_eq grpFormFunctor
      X.toFiberInterval_isSubfactor Y.toFiberInterval_isSubfactor).2
  exact ⟨h1, h2, groupSubfactor_thmA_uniqueIso (Y.proj X) (X.proj Y) h1 h2⟩

end ConcreteGroupButterfly

end Papers.arxiv_2408_05731
