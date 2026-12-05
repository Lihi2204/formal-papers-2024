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

public import PaperLib.CategoryTheory.NoetherianForm.Zigzag
public import PaperLib.CategoryTheory.NoetherianForm.GroupForm

/-!
# Isbell's Subfactor Projections in a Noetherian Form

This module formalizes the canonical subfactor quotient zigzag, subgroup chasing (`LemA`),
intervals and subfactor projections, the Subfactor Projection Lemma (`Lemma proj`) together with
sharp repairs and `DihedralGroup 4` counterexamples for its omitted conormality/subfactor
hypotheses, and the concrete group-theoretic subfactor projection lemma from Dayaram, Goswami,
and Janelidze, *Isbell's subfactor projections in a noetherian form* (`arXiv:2408.05731`,
Sections 1–3), all proved under standard Lean axioms:

1. **Canonical quotient zigzag and `LemA` (Section 2)**:
   For `hXY : F.IsRelNormal X Y`, `subfactorZigzag F hXY` is the two-step span/cospan
   `G ←^{ι_Y} D_Y →^{π} Y/X`. Chasing `[⊥, ⊤]` backward hits `Set.Icc X Y`
   (`lemA_chaseBwd_Icc`), giving a lattice order isomorphism `lemA_orderIso` between
   `Fiber F (subfactorProjObj F hXY)` and `Set.Icc X Y`, while chasing `Z : Fiber F G` forward
   and then backward yields `(Z ⊓ Y) ⊔ X` (`lemA_chaseFwd_chaseBwd`).
2. **Intervals, projections, and sharp Subfactor Projection Lemma (Section 3)**:
   `FiberInterval F G` represents `[X.lower, X.upper]`, with `IsSubfactor`, interval inclusion
   `Subset` (`⊆`), subgroup projection `projSubgroup`, interval projection `projInterval`, and
   `ProjectsOnto`. Under the sharp conormality hypotheses missing from the abstract statement of
   `Lemma proj`, we prove `subfactorProjection_idem` (`(YX)Y = XY` when `X.IsSubfactor` and
   `F.IsConormal (Y.upper ⊓ X.upper)`), `isSubfactor_projInterval` (`YX` is a subfactor when
   `X.IsSubfactor`, `Y.IsSubfactor`, and `F.IsConormal (projInterval Y X).upper`), and the
   mutual projection identities `(YX)(XY) = XY` and `(XY)(YX) = YX`.
3. **Counterexamples to the unguarded `Lemma proj` claims**:
   `erratum_proj_idem_counterexample` constructs `X, Y` in `grpFormFunctor.op` over
   `DihedralGroup 4` with `X.IsSubfactor` where `(YX)Y ≠ XY` (`F.IsConormal (Y.upper ⊓ X.upper)`
   fails), and `erratum_proj_isSubfactor_counterexample` constructs `X, Y` in `grpFormFunctor`
   over `DihedralGroup 4` with `X.IsSubfactor` and `F.IsConormal (projInterval Y X).upper` where
   `¬ (projInterval Y X).IsSubfactor` (`Y.IsSubfactor` fails).
4. **Concrete group-theory subfactor projection lemma (Section 1)**:
   `GroupSubfactor G` models pairs `(X, X⁺)` with `X ≤ X⁺` and `(X.subgroupOf X⁺).Normal`,
   proving both directly and via `grpFormFunctor` that projecting `Y` into `X` yields a subfactor
   `M` satisfying `MY = XY`.
-/

public section

namespace Papers.arxiv_2408_05731

open CategoryTheory CategoryTheory.Functor CategoryTheory.NoetherianForm Category Opposite
open scoped CategoryTheory.NoetherianForm

universe v₁ u₁ v₂ u₂ u

/-! ### 1. Canonical Quotient Zigzag and `LemA` (Section 2) -/

section CanonicalZigzagAndLemA

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  [F.IsModularForm] [F.IsNoetherianForm]

/-- Chosen domain object `D_Y` of the canonical embedding associated to `Y` when `X ◁ Y`. -/
@[expose]
noncomputable def subfactorEmbedObj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) : 𝒞 :=
  F.embedObj hXY.isConormal

/-- Chosen embedding `ι_Y : D_Y ⟶ G` associated to `Y` when `X ◁ Y`. -/
@[expose]
noncomputable def subfactorEmbed {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorEmbedObj F hXY ⟶ G :=
  F.embed hXY.isConormal

/-- Definitional unfolding of `subfactorEmbedObj`. -/
lemma subfactorEmbedObj_def {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorEmbedObj F hXY = F.embedObj hXY.isConormal := rfl

/-- Definitional unfolding of `subfactorEmbed`. -/
lemma subfactorEmbed_def {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorEmbed F hXY = F.embed hXY.isConormal := rfl

/-- `subfactorEmbed F hXY` is an embedding associated to `Y`. -/
lemma isEmbedAt_subfactorEmbed {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.IsEmbedAt Y (subfactorEmbed F hXY) :=
  F.isEmbedAt_embed hXY.isConormal

/-- `subfactorEmbed F hXY` is an embedding. -/
lemma isEmbed_subfactorEmbed {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.IsEmbed (subfactorEmbed F hXY) :=
  F.isEmbed_embed hXY.isConormal

/-- The form image of `subfactorEmbed F hXY` equals `Y`. -/
@[simp]
lemma im_subfactorEmbed {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.im (subfactorEmbed F hXY) = Y :=
  F.im_embed hXY.isConormal

/-- When `X ◁ Y`, the inverse image `ι_Y⁻¹(X)` is normal in `subfactorEmbedObj F hXY`. -/
lemma isNormal_invImage_subfactorEmbed {G : 𝒞} {X Y : Fiber F G}
    (hXY : F.IsRelNormal X Y) :
    F.IsNormal (F.invImage (subfactorEmbed F hXY) X) :=
  hXY.invImage_isNormal F (isEmbedAt_subfactorEmbed F hXY)

/-- Chosen quotient object `Y/X` of the canonical projection associated to `ι_Y⁻¹(X)`. -/
@[expose]
noncomputable def subfactorProjObj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) : 𝒞 :=
  F.projObj (isNormal_invImage_subfactorEmbed F hXY)

/-- Chosen projection `π : D_Y ⟶ Y/X` associated to `ι_Y⁻¹(X)` when `X ◁ Y`. -/
@[expose]
noncomputable def subfactorProj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorEmbedObj F hXY ⟶ subfactorProjObj F hXY :=
  F.proj (isNormal_invImage_subfactorEmbed F hXY)

/-- Definitional unfolding of `subfactorProjObj`. -/
lemma subfactorProjObj_def {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorProjObj F hXY = F.projObj (isNormal_invImage_subfactorEmbed F hXY) := rfl

/-- Definitional unfolding of `subfactorProj`. -/
lemma subfactorProj_def {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorProj F hXY = F.proj (isNormal_invImage_subfactorEmbed F hXY) := rfl

/-- `subfactorProj F hXY` is a projection associated to `ι_Y⁻¹(X)`. -/
lemma isProjAt_subfactorProj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.IsProjAt (F.invImage (subfactorEmbed F hXY) X) (subfactorProj F hXY) :=
  F.isProjAt_proj (isNormal_invImage_subfactorEmbed F hXY)

/-- `subfactorProj F hXY` is a projection. -/
lemma isProj_subfactorProj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.IsProj (subfactorProj F hXY) :=
  F.isProj_proj (isNormal_invImage_subfactorEmbed F hXY)

/-- The form kernel of `subfactorProj F hXY` equals `ι_Y⁻¹(X)`. -/
@[simp]
lemma ker_subfactorProj {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    F.ker (subfactorProj F hXY) = F.invImage (subfactorEmbed F hXY) X :=
  F.ker_proj (isNormal_invImage_subfactorEmbed F hXY)

/-- The canonical two-step zigzag `G ←^{ι_Y} D_Y →^{π} Y/X` associated to `X ◁ Y`. -/
@[expose]
noncomputable def subfactorZigzag {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    Zigzag 𝒞 G (subfactorProjObj F hXY) :=
  .consBwd (subfactorEmbed F hXY) (.singleFwd (subfactorProj F hXY))

/-- Definitional unfolding of `subfactorZigzag`. -/
lemma subfactorZigzag_def {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    subfactorZigzag F hXY =
      .consBwd (subfactorEmbed F hXY) (.singleFwd (subfactorProj F hXY)) := rfl

/-- Forward chasing along `subfactorZigzag F hXY`. -/
lemma chaseFwd_subfactorZigzag {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (Z : Fiber F G) :
    Zigzag.chaseFwd F (subfactorZigzag F hXY) Z =
      F.dirImage (subfactorProj F hXY) (F.invImage (subfactorEmbed F hXY) Z) := by
  simp [subfactorZigzag_def]

/-- Backward chasing along `subfactorZigzag F hXY`. -/
lemma chaseBwd_subfactorZigzag {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W : Fiber F (subfactorProjObj F hXY)) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) W =
      F.dirImage (subfactorEmbed F hXY) (F.invImage (subfactorProj F hXY) W) := by
  simp [subfactorZigzag_def]

/-- Chasing `⊥` backward along `subfactorZigzag F hXY` yields `X`. -/
@[simp]
lemma lemA_chaseBwd_bot {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) ⊥ = X := by
  rw [chaseBwd_subfactorZigzag, ← F.ker_def, ker_subfactorProj, F.dirImage_invImage,
    im_subfactorEmbed, inf_eq_left.2 hXY.le]

/-- Chasing `⊤` backward along `subfactorZigzag F hXY` yields `Y`. -/
@[simp]
lemma lemA_chaseBwd_top {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) ⊤ = Y := by
  rw [chaseBwd_subfactorZigzag, F.invImage_top, ← F.im_def, im_subfactorEmbed]

/-- Any subgroup obtained by chasing backward along `subfactorZigzag F hXY` lies in
`Set.Icc X Y`. -/
lemma lemA_chaseBwd_mem_Icc {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W : Fiber F (subfactorProjObj F hXY)) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) W ∈ Set.Icc X Y :=
  ⟨(lemA_chaseBwd_bot F hXY).symm.trans_le
      (Zigzag.chaseBwd_mono F (subfactorZigzag F hXY) bot_le),
    (Zigzag.chaseBwd_mono F (subfactorZigzag F hXY) le_top).trans_eq
      (lemA_chaseBwd_top F hXY)⟩

/-- `LemA` (projection formula): for any `Z : Fiber F G`, chasing `Z` forward and then backward
along `subfactorZigzag F hXY` gives `(Z ⊓ Y) ⊔ X`. -/
theorem lemA_chaseFwd_chaseBwd {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (Z : Fiber F G) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z) =
      (Z ⊓ Y) ⊔ X := by
  rw [chaseBwd_subfactorZigzag, chaseFwd_subfactorZigzag, F.invImage_dirImage,
    ker_subfactorProj, F.dirImage_sup, F.dirImage_invImage, F.dirImage_invImage,
    im_subfactorEmbed, inf_eq_left.2 hXY.le]

/-- Chasing backward and then forward along `subfactorZigzag F hXY` is the identity on
`Fiber F (subfactorProjObj F hXY)`. -/
@[simp]
theorem lemA_chaseBwd_chaseFwd {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W : Fiber F (subfactorProjObj F hXY)) :
    Zigzag.chaseFwd F (subfactorZigzag F hXY) (Zigzag.chaseBwd F (subfactorZigzag F hXY) W) =
      W := by
  rw [chaseFwd_subfactorZigzag, chaseBwd_subfactorZigzag,
    (isEmbed_subfactorEmbed F hXY).invImage_dirImage_eq,
    (isProj_subfactorProj F hXY).dirImage_invImage_eq]

/-- For `Z ∈ Set.Icc X Y`, chasing forward and then backward returns `Z`. -/
lemma lemA_chaseFwd_chaseBwd_of_mem_Icc {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    {Z : Fiber F G} (hZ : Z ∈ Set.Icc X Y) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z) =
      Z := by
  rw [lemA_chaseFwd_chaseBwd, inf_eq_left.2 hZ.2, sup_eq_left.2 hZ.1]

/-- `LemA` (interval image): chasing `[⊥, ⊤]` backward along `subfactorZigzag F hXY` hits
precisely the interval `Set.Icc X Y`. -/
theorem lemA_chaseBwd_Icc {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) ⊥ = X ∧
      Zigzag.chaseBwd F (subfactorZigzag F hXY) ⊤ = Y ∧
      ∀ Z : Fiber F G, Z ∈ Set.Icc X Y ↔
        ∃ W : Fiber F (subfactorProjObj F hXY), Zigzag.chaseBwd F (subfactorZigzag F hXY) W = Z :=
  ⟨lemA_chaseBwd_bot F hXY, lemA_chaseBwd_top F hXY, fun Z ↦
    ⟨fun hZ ↦ ⟨Zigzag.chaseFwd F (subfactorZigzag F hXY) Z,
      lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY hZ⟩,
     fun ⟨W, hW⟩ ↦ hW ▸ lemA_chaseBwd_mem_Icc F hXY W⟩⟩

/-- `LemA` (order isomorphism): chasing backward and forward along `subfactorZigzag F hXY`
establishes an order isomorphism `Fiber F (Y/X) ≃o Set.Icc X Y`. -/
@[expose]
noncomputable def lemA_orderIso {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y) :
    Fiber F (subfactorProjObj F hXY) ≃o Set.Icc X Y where
  toFun W := ⟨Zigzag.chaseBwd F (subfactorZigzag F hXY) W, lemA_chaseBwd_mem_Icc F hXY W⟩
  invFun Z := Zigzag.chaseFwd F (subfactorZigzag F hXY) Z.1
  left_inv W := lemA_chaseBwd_chaseFwd F hXY W
  right_inv Z := Subtype.ext (lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY Z.2)
  map_rel_iff' {W₁ W₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Zigzag.chaseBwd_mono F (subfactorZigzag F hXY) h⟩
    have h1 : Zigzag.chaseFwd F (subfactorZigzag F hXY)
        (Zigzag.chaseBwd F (subfactorZigzag F hXY) W₁) ≤
        Zigzag.chaseFwd F (subfactorZigzag F hXY)
          (Zigzag.chaseBwd F (subfactorZigzag F hXY) W₂) :=
      Zigzag.chaseFwd_mono F (subfactorZigzag F hXY) h
    rwa [lemA_chaseBwd_chaseFwd, lemA_chaseBwd_chaseFwd] at h1

/-- Evaluation of `lemA_orderIso` in terms of `Zigzag.chaseBwd`. -/
@[simp]
lemma lemA_orderIso_apply {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W : Fiber F (subfactorProjObj F hXY)) :
    (lemA_orderIso F hXY W : Fiber F G) = Zigzag.chaseBwd F (subfactorZigzag F hXY) W := rfl

/-- Evaluation of `(lemA_orderIso F hXY).symm` in terms of `Zigzag.chaseFwd`. -/
@[simp]
lemma lemA_orderIso_symm_apply {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (Z : Set.Icc X Y) :
    (lemA_orderIso F hXY).symm Z = Zigzag.chaseFwd F (subfactorZigzag F hXY) Z.1 := rfl

/-- Backward chasing along `subfactorZigzag F hXY` preserves binary meets. -/
lemma lemA_chaseBwd_inf {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W₁ W₂ : Fiber F (subfactorProjObj F hXY)) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) (W₁ ⊓ W₂) =
      Zigzag.chaseBwd F (subfactorZigzag F hXY) W₁ ⊓
        Zigzag.chaseBwd F (subfactorZigzag F hXY) W₂ := by
  rw [chaseBwd_subfactorZigzag, chaseBwd_subfactorZigzag, chaseBwd_subfactorZigzag,
    F.invImage_inf, F.dirImage_inf_of_ker_le _
      ((isEmbed_subfactorEmbed F hXY).ker_eq_bot F ▸ bot_le)
      ((isEmbed_subfactorEmbed F hXY).ker_eq_bot F ▸ bot_le)]

/-- Backward chasing along `subfactorZigzag F hXY` preserves binary joins. -/
lemma lemA_chaseBwd_sup {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    (W₁ W₂ : Fiber F (subfactorProjObj F hXY)) :
    Zigzag.chaseBwd F (subfactorZigzag F hXY) (W₁ ⊔ W₂) =
      Zigzag.chaseBwd F (subfactorZigzag F hXY) W₁ ⊔
        Zigzag.chaseBwd F (subfactorZigzag F hXY) W₂ := by
  have him : F.im (subfactorProj F hXY) = ⊤ := (isProj_subfactorProj F hXY).im_eq_top F
  rw [chaseBwd_subfactorZigzag, chaseBwd_subfactorZigzag, chaseBwd_subfactorZigzag,
    F.invImage_sup_of_le_im _ (him ▸ le_top) (him ▸ le_top), F.dirImage_sup]

/-- Forward chasing along `subfactorZigzag F hXY` preserves binary meets on `Set.Icc X Y`. -/
lemma lemA_chaseFwd_inf_of_mem_Icc {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    {Z₁ Z₂ : Fiber F G} (h₁ : Z₁ ∈ Set.Icc X Y) (h₂ : Z₂ ∈ Set.Icc X Y) :
    Zigzag.chaseFwd F (subfactorZigzag F hXY) (Z₁ ⊓ Z₂) =
      Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₁ ⊓
        Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₂ := by
  have hmem : Z₁ ⊓ Z₂ ∈ Set.Icc X Y := ⟨le_inf h₁.1 h₂.1, inf_le_left.trans h₁.2⟩
  have h1 := lemA_chaseBwd_inf F hXY
    (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₁)
    (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₂)
  rw [lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY h₁,
    lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY h₂] at h1
  have h2 := congrArg (Zigzag.chaseFwd F (subfactorZigzag F hXY)) h1.symm
  rwa [lemA_chaseBwd_chaseFwd] at h2

/-- Forward chasing along `subfactorZigzag F hXY` preserves binary joins on `Set.Icc X Y`. -/
lemma lemA_chaseFwd_sup_of_mem_Icc {G : 𝒞} {X Y : Fiber F G} (hXY : F.IsRelNormal X Y)
    {Z₁ Z₂ : Fiber F G} (h₁ : Z₁ ∈ Set.Icc X Y) (h₂ : Z₂ ∈ Set.Icc X Y) :
    Zigzag.chaseFwd F (subfactorZigzag F hXY) (Z₁ ⊔ Z₂) =
      Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₁ ⊔
        Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₂ := by
  have h1 := lemA_chaseBwd_sup F hXY
    (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₁)
    (Zigzag.chaseFwd F (subfactorZigzag F hXY) Z₂)
  rw [lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY h₁,
    lemA_chaseFwd_chaseBwd_of_mem_Icc F hXY h₂] at h1
  have h2 := congrArg (Zigzag.chaseFwd F (subfactorZigzag F hXY)) h1.symm
  rwa [lemA_chaseBwd_chaseFwd] at h2

end CanonicalZigzagAndLemA

/-! ### 2. Intervals, Subfactors, and Projections (Section 3) -/

section FiberIntervalsAndProjections

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic]

/-- A closed interval `[X.lower, X.upper]` in the fiber `Fiber F G` of a form `F : 𝒳 ⥤ 𝒞`. -/
@[ext]
structure FiberInterval (G : 𝒞) where
  /-- Lower endpoint `X⁻` of the interval `[X⁻, X⁺]`. -/
  lower : Fiber F G
  /-- Upper endpoint `X⁺` of the interval `[X⁻, X⁺]`. -/
  upper : Fiber F G
  /-- Endpoint inclusion `X⁻ ≤ X⁺`. -/
  le : lower ≤ upper

variable {F}

namespace FiberInterval

section SubsetAndSubfactor

variable {G : 𝒞}

/-- Interval inclusion `Y ⊆ X`: `X.lower ≤ Y.lower ∧ Y.upper ≤ X.upper`. -/
@[expose]
def Subset (Y X : FiberInterval F G) : Prop :=
  X.lower ≤ Y.lower ∧ Y.upper ≤ X.upper

instance instHasSubset : HasSubset (FiberInterval F G) where
  Subset := Subset

/-- Definitional unfolding of interval inclusion `Y ⊆ X`. -/
lemma subset_def (Y X : FiberInterval F G) :
    (Y ⊆ X) = (X.lower ≤ Y.lower ∧ Y.upper ≤ X.upper) := rfl

/-- Characterization of interval inclusion `Y ⊆ X`. -/
@[simp]
lemma subset_iff {Y X : FiberInterval F G} :
    Y ⊆ X ↔ X.lower ≤ Y.lower ∧ Y.upper ≤ X.upper := Iff.rfl

/-- Reflexivity of interval inclusion. -/
lemma subset_refl (X : FiberInterval F G) : X ⊆ X := ⟨le_rfl, le_rfl⟩

/-- Transitivity of interval inclusion. -/
lemma subset_trans {X Y Z : FiberInterval F G} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) : X ⊆ Z :=
  ⟨hYZ.1.trans hXY.1, hXY.2.trans hYZ.2⟩

/-- Antisymmetry of interval inclusion. -/
lemma subset_antisymm {X Y : FiberInterval F G} (hXY : X ⊆ Y) (hYX : Y ⊆ X) : X = Y :=
  FiberInterval.ext (le_antisymm hYX.1 hXY.1) (le_antisymm hXY.2 hYX.2)

/-- An interval `X = [X⁻, X⁺]` is a *subfactor* when `F.IsRelNormal X.lower X.upper`. -/
@[expose]
def IsSubfactor [F.IsGaloisForm] [F.IsBoundedLatticeFibers] (X : FiberInterval F G) : Prop :=
  F.IsRelNormal X.lower X.upper

/-- Definitional unfolding of `FiberInterval.IsSubfactor`. -/
lemma isSubfactor_def [F.IsGaloisForm] [F.IsBoundedLatticeFibers] (X : FiberInterval F G) :
    X.IsSubfactor = F.IsRelNormal X.lower X.upper := rfl

/-- Characterization of `FiberInterval.IsSubfactor`. -/
@[simp]
lemma isSubfactor_iff [F.IsGaloisForm] [F.IsBoundedLatticeFibers] {X : FiberInterval F G} :
    X.IsSubfactor ↔ F.IsRelNormal X.lower X.upper := Iff.rfl

end SubsetAndSubfactor

end FiberInterval

section Projections

variable [F.IsBoundedLatticeFibers] {G : 𝒞}

/-- Projection of a subgroup `Z : Fiber F G` into an interval `X = [X⁻, X⁺]`, defined as
`(Z ⊓ X.upper) ⊔ X.lower`. -/
@[expose]
noncomputable def projSubgroup (Z : Fiber F G) (X : FiberInterval F G) : Fiber F G :=
  (Z ⊓ X.upper) ⊔ X.lower

/-- Definitional unfolding of `projSubgroup`. -/
lemma projSubgroup_def (Z : Fiber F G) (X : FiberInterval F G) :
    projSubgroup Z X = (Z ⊓ X.upper) ⊔ X.lower := rfl

/-- The projection `projSubgroup Z X` always lies in `Set.Icc X.lower X.upper`. -/
lemma projSubgroup_mem (Z : Fiber F G) (X : FiberInterval F G) :
    projSubgroup Z X ∈ Set.Icc X.lower X.upper :=
  ⟨le_sup_right, sup_le inf_le_right X.le⟩

/-- Monotonicity of `projSubgroup` in its subgroup argument. -/
lemma projSubgroup_mono (X : FiberInterval F G) :
    Monotone (fun Z : Fiber F G ↦ projSubgroup Z X) := by
  intro Z₁ Z₂ hZ
  exact sup_le_sup_right (inf_le_inf_right X.upper hZ) X.lower

/-- A subgroup already in `[X.lower, X.upper]` projects to itself. -/
lemma projSubgroup_eq_self_of_mem {Z : Fiber F G} {X : FiberInterval F G}
    (hZ : Z ∈ Set.Icc X.lower X.upper) : projSubgroup Z X = Z := by
  rw [projSubgroup_def, inf_eq_left.2 hZ.2, sup_eq_left.2 hZ.1]

/-- Projecting `⊥` into `X` yields `X.lower`. -/
@[simp]
lemma projSubgroup_bot (X : FiberInterval F G) : projSubgroup ⊥ X = X.lower := by
  rw [projSubgroup_def, bot_inf_eq, bot_sup_eq]

/-- Projecting `⊤` into `X` yields `X.upper`. -/
@[simp]
lemma projSubgroup_top (X : FiberInterval F G) : projSubgroup ⊤ X = X.upper := by
  rw [projSubgroup_def, top_inf_eq, sup_eq_left.2 X.le]

/-- Projection of an interval `Y` into an interval `X`, defined as
`[projSubgroup Y.lower X, projSubgroup Y.upper X]`. -/
@[expose]
noncomputable def projInterval (Y X : FiberInterval F G) : FiberInterval F G where
  lower := projSubgroup Y.lower X
  upper := projSubgroup Y.upper X
  le := projSubgroup_mono X Y.le

/-- Lower endpoint of `projInterval Y X`. -/
@[simp]
lemma projInterval_lower (Y X : FiberInterval F G) :
    (projInterval Y X).lower = projSubgroup Y.lower X := rfl

/-- Upper endpoint of `projInterval Y X`. -/
@[simp]
lemma projInterval_upper (Y X : FiberInterval F G) :
    (projInterval Y X).upper = projSubgroup Y.upper X := rfl

/-- The projection `projInterval Y X` is always contained in `X`. -/
lemma projInterval_subset (Y X : FiberInterval F G) : projInterval Y X ⊆ X :=
  ⟨(projSubgroup_mem Y.lower X).1, (projSubgroup_mem Y.upper X).2⟩

/-- Projecting an interval into itself fixes it. -/
@[simp]
lemma projInterval_self (X : FiberInterval F G) : projInterval X X = X :=
  FiberInterval.ext
    (projSubgroup_eq_self_of_mem ⟨le_rfl, X.le⟩)
    (projSubgroup_eq_self_of_mem ⟨X.le, le_rfl⟩)

/-- `ProjectsOnto Y X` holds when `Y` projects onto `X`, i.e., `projInterval Y X = X`. -/
@[expose]
def ProjectsOnto (Y X : FiberInterval F G) : Prop :=
  projInterval Y X = X

/-- Definitional unfolding of `ProjectsOnto`. -/
lemma projectsOnto_def (Y X : FiberInterval F G) :
    ProjectsOnto Y X = (projInterval Y X = X) := rfl

/-- Characterization of `ProjectsOnto` in terms of endpoints. -/
lemma projectsOnto_iff {Y X : FiberInterval F G} :
    ProjectsOnto Y X ↔
      projSubgroup Y.lower X = X.lower ∧ projSubgroup Y.upper X = X.upper := by
  rw [projectsOnto_def, FiberInterval.ext_iff, projInterval_lower, projInterval_upper]

end Projections

/-! ### 3. Sharp Subfactor Projection Lemma, Butterfly Equations, and Counterexamples -/

section SubfactorProjectionLemma

variable [F.IsGaloisForm] [F.IsBoundedLatticeFibers] [F.IsModularForm] [F.IsNoetherianForm]
  {G : 𝒞}

omit [F.IsGaloisForm] [F.IsModularForm] [F.IsNoetherianForm] in
/-- For arbitrary intervals `X` and `Y`, the upper endpoints of `(YX)Y` and `XY` always agree. -/
lemma projInterval_projInterval_upper (X Y : FiberInterval F G) :
    (projInterval (projInterval Y X) Y).upper = (projInterval X Y).upper := by
  apply le_antisymm
  · exact projSubgroup_mono Y (projInterval_subset Y X).2
  · simp only [projInterval_upper, projSubgroup_def]
    refine sup_le (le_sup_of_le_left ?_) le_sup_right
    exact le_inf (le_sup_of_le_left (le_inf inf_le_right inf_le_left)) inf_le_right

/-- **Subfactor Projection Lemma, Part 1 (sharp repaired form)**:
if `X` is a subfactor and `Y.upper ⊓ X.upper` is conormal (the hypothesis omitted in `Lemma proj`
when invoking `lessRestrictedModularLaw_left`), then `(YX)Y = XY`. -/
theorem subfactorProjection_idem {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hcon : F.IsConormal (Y.upper ⊓ X.upper)) :
    projInterval (projInterval Y X) Y = projInterval X Y := by
  refine FiberInterval.ext ?_ (projInterval_projInterval_upper X Y)
  simp only [projInterval_lower, projSubgroup_def]
  have hle_X : (Y.lower ⊓ X.upper) ⊔ X.lower ≤ X.upper := sup_le inf_le_right X.le
  have habsorb : ((Y.lower ⊓ X.upper) ⊔ X.lower) ⊓ Y.upper =
      ((Y.lower ⊓ X.upper) ⊔ X.lower) ⊓ (Y.upper ⊓ X.upper) := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hle_X)]
  have hrml : ((Y.lower ⊓ X.upper) ⊔ X.lower) ⊓ (Y.upper ⊓ X.upper) =
      (Y.lower ⊓ X.upper) ⊔ (X.lower ⊓ (Y.upper ⊓ X.upper)) :=
    F.lessRestrictedModularLaw_left hX inf_le_right hcon (inf_le_inf_right X.upper Y.le)
  have hXinf : X.lower ⊓ (Y.upper ⊓ X.upper) = X.lower ⊓ Y.upper := by
    rw [← inf_assoc, inf_right_comm, inf_eq_left.2 X.le]
  have hYinf : (Y.lower ⊓ X.upper) ⊔ Y.lower = Y.lower := sup_eq_right.2 inf_le_left
  rw [habsorb, hrml, hXinf, sup_right_comm, hYinf, sup_comm]

/-- Corollary of `subfactorProjection_idem` when `Y.upper` is conormal. -/
theorem subfactorProjection_idem_of_isConormal {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : F.IsConormal Y.upper) :
    projInterval (projInterval Y X) Y = projInterval X Y :=
  subfactorProjection_idem hX (IsNoetherianForm.isConormal_inf hY hX.isConormal)

/-- Corollary of `subfactorProjection_idem` when both `X` and `Y` are subfactors. -/
theorem subfactorProjection_idem_of_isSubfactor {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor) :
    projInterval (projInterval Y X) Y = projInterval X Y :=
  subfactorProjection_idem_of_isConormal hX hY.isConormal

/-- **Subfactor Projection Lemma, Part 2 (sharp repaired form)**:
if `X` is a subfactor, `Y` is a subfactor (omitted in `Lemma proj` when applying
`IsRelNormal.inf_left`), and `(projInterval Y X).upper` is conormal, then `projInterval Y X` is
a subfactor. -/
theorem isSubfactor_projInterval {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hY : Y.IsSubfactor)
    (hcon : F.IsConormal (projInterval Y X).upper) :
    (projInterval Y X).IsSubfactor := by
  have hX_le : X.lower ≤ (projInterval Y X).upper := (projSubgroup_mem Y.upper X).1
  have hU_le : (projInterval Y X).upper ≤ X.upper := (projSubgroup_mem Y.upper X).2
  have h1 : F.IsRelNormal X.lower (Y.upper ⊓ X.upper ⊔ X.lower) :=
    hX.of_le F hX_le hU_le hcon
  have h2 : F.IsRelNormal (Y.lower ⊓ X.upper) (Y.upper ⊓ X.upper) :=
    hY.inf_left F hX.isConormal
  exact h2.sup F h1

/-- First butterfly projection identity `(YX)(XY) = XY` under sharp conormality hypotheses. -/
theorem butterfly_proj_idem_left {X Y : FiberInterval F G}
    (hX : X.IsSubfactor) (hcon : F.IsConormal (Y.upper ⊓ X.upper)) :
    projInterval (projInterval Y X) (projInterval X Y) = projInterval X Y := by
  have hidem := subfactorProjection_idem hX hcon
  apply FiberInterval.subset_antisymm (projInterval_subset _ _)
  refine ⟨?_, ?_⟩
  · have hlo : (projInterval (projInterval Y X) Y).lower = (projInterval X Y).lower :=
      congrArg FiberInterval.lower hidem
    simp only [projInterval_lower, projSubgroup_def] at hlo ⊢
    refine sup_le ?_ le_rfl
    calc (projInterval Y X).lower ⊓ (X.upper ⊓ Y.upper ⊔ Y.lower)
        ≤ (projInterval Y X).lower ⊓ Y.upper :=
          inf_le_inf_left _ (sup_le inf_le_right Y.le)
      _ ≤ (projInterval Y X).lower ⊓ Y.upper ⊔ Y.lower := le_sup_left
      _ = X.lower ⊓ Y.upper ⊔ Y.lower := hlo
  · simp only [projInterval_upper, projSubgroup_def]
    refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right le_sup_right)
    exact le_inf (le_sup_of_le_left (le_inf inf_le_right inf_le_left)) le_sup_left

/-- Symmetric butterfly projection identity `(XY)(YX) = YX`. -/
theorem butterfly_proj_idem_right {X Y : FiberInterval F G}
    (hY : Y.IsSubfactor) (hcon : F.IsConormal (X.upper ⊓ Y.upper)) :
    projInterval (projInterval X Y) (projInterval Y X) = projInterval Y X :=
  butterfly_proj_idem_left hY hcon

end SubfactorProjectionLemma

section ErrataCounterexamples

/-- Counterexample to the unguarded first claim of `Lemma proj` (`(YX)Y = XY` assuming only
`X.IsSubfactor`): in the opposite form `grpFormFunctor.op` over `DihedralGroup 4`, `X` is a
subfactor (`X_grp⁺ = ⊥`, `X_grp⁻ = ⟨sr 1⟩`) and `Y` is an interval (`Y_grp⁺ = ⟨sr 0⟩`,
`Y_grp⁻ = ⟨r 2, sr 0⟩`), yet `(YX)Y ≠ XY`. -/
theorem erratum_proj_idem_counterexample :
    ∃ X Y : FiberInterval grpFormFunctor.op (op (GrpCat.of (DihedralGroup 4))),
      X.IsSubfactor ∧ projInterval (projInterval Y X) Y ≠ projInterval X Y := by
  let G : GrpCat.{0} := GrpCat.of (DihedralGroup 4)
  let X_lo : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 1)
  let X_hi : Subgroup (DihedralGroup 4) := ⊥
  let Y_lo : Subgroup (DihedralGroup 4) := Subgroup.dihedralFourKleinSubgroup
  let Y_hi : Subgroup (DihedralGroup 4) := Subgroup.dihedralFourReflSubgroup
  let X : FiberInterval grpFormFunctor.op (op G) :=
    { lower := fiberToOp ((fiberOrderIso G).symm X_lo)
      upper := fiberToOp ((fiberOrderIso G).symm X_hi)
      le := (fiberOpOrderIso grpFormFunctor G).map_rel_iff.1
        ((fiberOrderIso G).symm.map_rel_iff.2 bot_le) }
  let Y : FiberInterval grpFormFunctor.op (op G) :=
    { lower := fiberToOp ((fiberOrderIso G).symm Y_lo)
      upper := fiberToOp ((fiberOrderIso G).symm Y_hi)
      le := (fiberOpOrderIso grpFormFunctor G).map_rel_iff.1
        ((fiberOrderIso G).symm.map_rel_iff.2 Subgroup.isNormalStep_dihedralFourRefl_klein.le) }
  have hX_top : X.upper = (⊤ : Fiber grpFormFunctor.op (op G)) := by
    change fiberToOp ((fiberOrderIso G).symm ⊥) = ⊤
    rw [fiberOrderIso_symm_bot, fiberToOp_bot]
  have hX_sub : X.IsSubfactor := by
    rw [FiberInterval.isSubfactor_iff]
    refine grpFormFunctor.op.isRelNormal_of_isEmbedAt X.le
      (hX_top ▸ grpFormFunctor.op.isConormal_top (op G))
      (hX_top ▸ grpFormFunctor.op.isEmbedAt_id_top (op G)) ?_
    rw [grpFormFunctor.op.invImage_id]
    exact isNormal_grpFormFunctor_op _
  refine ⟨X, Y, hX_sub, fun heq ↦ ?_⟩
  have hlo := congrArg (fun I ↦ fiberOrderIso G (fiberOfOp I.lower)) heq
  simp only [X, Y, projInterval_lower, projSubgroup_def, fiberOfOp_inf, fiberOfOp_sup,
    fiberOrderIso_inf, fiberOrderIso_sup, fiberOfOp_fiberToOp, OrderIso.apply_symm_apply] at hlo
  have hX_inf : (Y_lo ⊔ X_hi) ⊓ X_lo = ⊥ := by
    have hsup : Y_lo ⊔ X_hi = Y_lo := sup_bot_eq Y_lo
    rw [hsup]
    let S₁ : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.sr 1}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
        inv_mem' := by rintro a (rfl | rfl) <;> decide }
    have hXle : X_lo ≤ S₁ := Subgroup.zpowers_le.mpr (Or.inr rfl)
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hxV, hxX⟩
    rcases hXle hxX with rfl | rfl
    · rfl
    · have hxV' : DihedralGroup.sr 1 ∈ Subgroup.dihedralFourKleinSubgroup := hxV
      rw [Subgroup.mem_dihedralFourKleinSubgroup_iff] at hxV'
      revert hxV'
      decide
  have hY_inf : (⊥ ⊔ Y_hi) ⊓ Y_lo = Y_hi := by
    rw [bot_sup_eq, inf_eq_left.2 Subgroup.isNormalStep_dihedralFourRefl_klein.le]
  rw [hX_inf, hY_inf] at hlo
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Y_hi :=
    Subgroup.mem_dihedralFourReflSubgroup_iff.mpr (Or.inr rfl)
  have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∈ X_lo :=
    Subgroup.mem_zpowers (DihedralGroup.sr 1)
  have hprod : DihedralGroup.sr (1 : ZMod 4) *
      (DihedralGroup.sr 0 * DihedralGroup.sr 1) = DihedralGroup.sr (2 : ZMod 4) := by decide
  have hsr2_rhs : DihedralGroup.sr (2 : ZMod 4) ∈ (X_lo ⊔ Y_hi) ⊓ Y_lo := by
    refine ⟨?_, Subgroup.mem_dihedralFourKleinSubgroup_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    rw [← hprod]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hsr1)
      (Subgroup.mul_mem _ (Subgroup.mem_sup_right hsr0) (Subgroup.mem_sup_left hsr1))
  rw [← hlo] at hsr2_rhs
  have hsr2' : DihedralGroup.sr (2 : ZMod 4) ∈ Subgroup.dihedralFourReflSubgroup := hsr2_rhs
  rw [Subgroup.mem_dihedralFourReflSubgroup_iff] at hsr2'
  revert hsr2'
  decide

/-- Counterexample to the unguarded second claim of `Lemma proj` (`YX` is a subfactor assuming
only `X.IsSubfactor` and `F.IsConormal (YX).upper`): in `grpFormFunctor` over `DihedralGroup 4`,
taking `X = [⊥, ⊤]` and `Y = [⟨sr 0⟩, ⊤]` gives `X.IsSubfactor` and `grpFormFunctor.IsConormal
(projInterval Y X).upper`, yet `¬ (projInterval Y X).IsSubfactor`. -/
theorem erratum_proj_isSubfactor_counterexample :
    ∃ X Y : FiberInterval grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)),
      X.IsSubfactor ∧ grpFormFunctor.IsConormal (projInterval Y X).upper ∧
        ¬ (projInterval Y X).IsSubfactor := by
  let X : FiberInterval grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) := ⟨⊥, ⊤, bot_le⟩
  let Y : FiberInterval grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) :=
    ⟨dihedralFourReflFiber, ⊤, le_top⟩
  refine ⟨X, Y, grpFormFunctor.isRelNormal_bot (grpFormFunctor.isConormal_top _),
    isConormal_grpFormFunctor _, fun hsub ↦ ?_⟩
  rw [FiberInterval.isSubfactor_iff, projInterval_lower, projInterval_upper, projSubgroup_def,
    projSubgroup_def] at hsub
  simp only [X, Y, inf_top_eq, sup_bot_eq] at hsub
  rw [isRelNormal_grpFormFunctor_iff, fiberOrderIso_dihedralFourReflFiber,
    fiberOrderIso_top] at hsub
  exact Subgroup.not_isNormalStep_dihedralFourRefl_top hsub

end ErrataCounterexamples

end FiberIntervalsAndProjections

/-! ### 4. Concrete Group-Theory Isbell Subfactor Projection Lemma (Section 1) -/

section ConcreteGroupSubfactors

/-- A subfactor `(X, X⁺)` of a group `G`, i.e., subgroups `X ≤ X⁺ ≤ G` with `X ⊴ X⁺`. -/
@[ext]
structure GroupSubfactor (G : Type u) [Group G] where
  /-- Lower subgroup `X`. -/
  lower : Subgroup G
  /-- Upper subgroup `X⁺`. -/
  upper : Subgroup G
  /-- Inclusion `X ≤ X⁺`. -/
  le : lower ≤ upper
  /-- Normality of `X` inside `X⁺`. -/
  normal : (lower.subgroupOf upper).Normal

namespace GroupSubfactor

variable {G : Type u} [Group G]

/-- Extract `Subgroup.IsNormalStep X.lower X.upper` from a `GroupSubfactor`. -/
lemma isNormalStep (X : GroupSubfactor G) : Subgroup.IsNormalStep X.lower X.upper :=
  ⟨X.le, X.normal⟩

/-- Projection of a subgroup `Z ≤ G` into a group subfactor `X = (X⁻, X⁺)`:
`(Z ⊓ X⁺) ⊔ X⁻`. -/
@[expose]
def projSubgroup (Z : Subgroup G) (X : GroupSubfactor G) : Subgroup G :=
  (Z ⊓ X.upper) ⊔ X.lower

/-- Definitional unfolding of `GroupSubfactor.projSubgroup`. -/
lemma projSubgroup_def (Z : Subgroup G) (X : GroupSubfactor G) :
    projSubgroup Z X = (Z ⊓ X.upper) ⊔ X.lower := rfl

/-- Embed a `GroupSubfactor G` into `FiberInterval grpFormFunctor (GrpCat.of G)`. -/
@[expose]
noncomputable def toFiberInterval (X : GroupSubfactor G) :
    FiberInterval grpFormFunctor.{u} (GrpCat.of G) where
  lower := (fiberOrderIso (GrpCat.of G)).symm X.lower
  upper := (fiberOrderIso (GrpCat.of G)).symm X.upper
  le := (fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 X.le

/-- Lower endpoint of `X.toFiberInterval`. -/
@[simp]
lemma toFiberInterval_lower (X : GroupSubfactor G) :
    X.toFiberInterval.lower = (fiberOrderIso (GrpCat.of G)).symm X.lower := rfl

/-- Upper endpoint of `X.toFiberInterval`. -/
@[simp]
lemma toFiberInterval_upper (X : GroupSubfactor G) :
    X.toFiberInterval.upper = (fiberOrderIso (GrpCat.of G)).symm X.upper := rfl

/-- `GroupSubfactor.toFiberInterval` is injective. -/
lemma toFiberInterval_injective :
    Function.Injective (toFiberInterval (G := G)) := by
  intro X Y hXY
  have hlo := (fiberOrderIso (GrpCat.of G)).symm.injective (congrArg FiberInterval.lower hXY)
  have hhi := (fiberOrderIso (GrpCat.of G)).symm.injective (congrArg FiberInterval.upper hXY)
  exact GroupSubfactor.ext hlo hhi

/-- Every `GroupSubfactor` yields a `FiberInterval.IsSubfactor` in `grpFormFunctor`. -/
lemma toFiberInterval_isSubfactor (X : GroupSubfactor G) :
    X.toFiberInterval.IsSubfactor :=
  (isRelNormal_grpFormFunctor_symm_iff (G := GrpCat.of G) X.lower X.upper).2 X.isNormalStep

/-- Transporting `projSubgroup` across `fiberOrderIso` agrees with `FiberInterval` projection. -/
lemma toFiberInterval_projSubgroup (Z : Subgroup G) (X : GroupSubfactor G) :
    Papers.arxiv_2408_05731.projSubgroup ((fiberOrderIso (GrpCat.of G)).symm Z)
        X.toFiberInterval =
      (fiberOrderIso (GrpCat.of G)).symm (projSubgroup Z X) := by
  rw [Papers.arxiv_2408_05731.projSubgroup_def, toFiberInterval_lower, toFiberInterval_upper,
    projSubgroup_def, ← fiberOrderIso_symm_inf, ← fiberOrderIso_symm_sup]

/-- **Direct group-theoretic proof** that projecting a subfactor `Y` in a subfactor `X` produces
a normal step `(Y.lower ⊓ X.upper) ⊔ X.lower ⊴ (Y.upper ⊓ X.upper) ⊔ X.lower`. -/
theorem groupSubfactor_proj_isNormalStep_direct (Y X : GroupSubfactor G) :
    Subgroup.IsNormalStep (projSubgroup Y.lower X) (projSubgroup Y.upper X) := by
  simpa only [projSubgroup_def, sup_comm] using
    Subgroup.isNormalStep_sup_inf_left Y.isNormalStep X.isNormalStep

/-- **Form-theoretic proof** (via `grpFormFunctor`) that projecting `Y` in `X` produces a normal
step. -/
theorem groupSubfactor_proj_isNormalStep (Y X : GroupSubfactor G) :
    Subgroup.IsNormalStep (projSubgroup Y.lower X) (projSubgroup Y.upper X) := by
  have hsub : (projInterval Y.toFiberInterval X.toFiberInterval).IsSubfactor :=
    isSubfactor_projInterval X.toFiberInterval_isSubfactor Y.toFiberInterval_isSubfactor
      (isConormal_grpFormFunctor _)
  rw [FiberInterval.isSubfactor_iff, projInterval_lower, projInterval_upper,
    toFiberInterval_lower, toFiberInterval_upper,
    toFiberInterval_projSubgroup, toFiberInterval_projSubgroup,
    isRelNormal_grpFormFunctor_symm_iff] at hsub
  exact hsub

/-- Projection `M = ((Y⁻ ⊓ X⁺) ⊔ X⁻, (Y⁺ ⊓ X⁺) ⊔ X⁻)` of a subfactor `Y` in a subfactor `X`. -/
@[expose]
def proj (Y X : GroupSubfactor G) : GroupSubfactor G where
  lower := projSubgroup Y.lower X
  upper := projSubgroup Y.upper X
  le := (groupSubfactor_proj_isNormalStep Y X).le
  normal := (groupSubfactor_proj_isNormalStep Y X).normal_subgroupOf

/-- Lower subgroup of `Y.proj X`. -/
@[simp]
lemma proj_lower (Y X : GroupSubfactor G) : (Y.proj X).lower = projSubgroup Y.lower X := rfl

/-- Upper subgroup of `Y.proj X`. -/
@[simp]
lemma proj_upper (Y X : GroupSubfactor G) : (Y.proj X).upper = projSubgroup Y.upper X := rfl

/-- Compatibility of `GroupSubfactor.proj` with `FiberInterval` projection in `grpFormFunctor`. -/
lemma proj_toFiberInterval (Y X : GroupSubfactor G) :
    (Y.proj X).toFiberInterval = projInterval Y.toFiberInterval X.toFiberInterval := by
  refine FiberInterval.ext ?_ ?_
  · rw [toFiberInterval_lower, proj_lower, projInterval_lower, toFiberInterval_lower,
      toFiberInterval_projSubgroup]
  · rw [toFiberInterval_upper, proj_upper, projInterval_upper, toFiberInterval_upper,
      toFiberInterval_projSubgroup]

end GroupSubfactor

/-- **Concrete group-theoretic Subfactor Projection Lemma, existence of subfactor `M`
(via `grpFormFunctor`)**: projecting `Y` into `X` yields a subfactor
`M = ((Y⁻ ⊓ X⁺) ⊔ X⁻, (Y⁺ ⊓ X⁺) ⊔ X⁻)`. -/
theorem groupSubfactor_proj_isSubfactor {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    ∃ M : GroupSubfactor G,
      M.lower = (Y.lower ⊓ X.upper) ⊔ X.lower ∧
        M.upper = (Y.upper ⊓ X.upper) ⊔ X.lower :=
  ⟨Y.proj X, rfl, rfl⟩

/-- **Direct group-theoretic proof** that projecting `Y` into `X` yields a subfactor
`M = ((Y⁻ ⊓ X⁺) ⊔ X⁻, (Y⁺ ⊓ X⁺) ⊔ X⁻)`. -/
theorem groupSubfactor_proj_isSubfactor_direct {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    ∃ M : GroupSubfactor G,
      M.lower = (Y.lower ⊓ X.upper) ⊔ X.lower ∧
        M.upper = (Y.upper ⊓ X.upper) ⊔ X.lower :=
  let h := GroupSubfactor.groupSubfactor_proj_isNormalStep_direct Y X
  ⟨⟨_, _, h.le, h.normal_subgroupOf⟩, rfl, rfl⟩

/-- **Concrete group-theoretic Subfactor Projection Lemma (via `grpFormFunctor`)**:
for any two subfactors `X, Y : GroupSubfactor G`, `(Y.proj X).proj Y = X.proj Y`. -/
theorem groupSubfactor_proj_idem {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    (Y.proj X).proj Y = X.proj Y := by
  apply GroupSubfactor.toFiberInterval_injective
  rw [GroupSubfactor.proj_toFiberInterval, GroupSubfactor.proj_toFiberInterval,
    GroupSubfactor.proj_toFiberInterval]
  exact subfactorProjection_idem_of_isSubfactor
    X.toFiberInterval_isSubfactor Y.toFiberInterval_isSubfactor

/-- **Concrete group-theoretic Subfactor Projection Lemma (direct proof)**:
for any two subfactors `X, Y : GroupSubfactor G`, `(Y.proj X).proj Y = X.proj Y`, proved
directly in `Subgroup G` using elementwise normal-step coset factorization. -/
theorem groupSubfactor_proj_idem_direct {G : Type u} [Group G] (X Y : GroupSubfactor G) :
    (Y.proj X).proj Y = X.proj Y := by
  refine GroupSubfactor.ext ?_ ?_
  · simp only [GroupSubfactor.proj_lower, GroupSubfactor.projSubgroup_def]
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ le_sup_right
      intro x ⟨hx_sup, hxY⟩
      rw [sup_comm] at hx_sup
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ :=
        (Subgroup.mem_sup_of_isNormalStep_left X.isNormalStep inf_le_right).mp hx_sup
      have hx₁Y : x₁ ∈ Y.upper := by
        have h1 : x₁ * y₁ * y₁⁻¹ ∈ Y.upper :=
          Subgroup.mul_mem _ hxY (Subgroup.inv_mem _ (Y.le hy₁.1))
        simpa only [mul_inv_cancel_right] using h1
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hx₁, hx₁Y⟩) (Subgroup.mem_sup_right hy₁.1)
    · refine sup_le_sup_right ?_ Y.lower
      exact le_inf (le_sup_of_le_right inf_le_left) inf_le_right
  · simp only [GroupSubfactor.proj_upper, GroupSubfactor.projSubgroup_def]
    refine le_antisymm ?_ ?_
    · refine sup_le_sup_right ?_ Y.lower
      exact inf_le_inf_right Y.upper (sup_le inf_le_right X.le)
    · refine sup_le (le_sup_of_le_left ?_) le_sup_right
      exact le_inf (le_sup_of_le_left (le_inf inf_le_right inf_le_left)) inf_le_right

end ConcreteGroupSubfactors

end Papers.arxiv_2408_05731
