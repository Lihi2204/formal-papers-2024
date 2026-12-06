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

public import PaperLib.Order.Frame.SmallJoinFrame.Basic
public import PaperLib.Order.Frame.SmallJoinFrame.Basis
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Foundations, Spectral Locales, and Stone Locales via Small Bases

Formalization of Sections 2–4 of Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun,
*The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`), building directly on the predicative small-join
frame infrastructure in `PaperLib.Order.Frame.SmallJoinFrame.Basic` and
`PaperLib.Order.Frame.SmallJoinFrame.Basis`. Covers size foundations (subsingleton smallness,
local smallness, propositional resizing, set replacement, embedding families), local smallness
equivalence, smallness of basis images, spectral maps, intensional and extensional spectral bases
and clopen bases, split support for spectral bases, and the six-way characterizations of spectral
and Stone locales.

## Main declarations

* `Papers.arxiv_2402_03134.subsingleton_small`,
  `Papers.arxiv_2402_03134.not_subsingleton_sigma_equiv`,
  `Papers.arxiv_2402_03134.not_forall_subsingleton_sigma_equiv`,
  `Papers.arxiv_2402_03134.IsLocallySmall`,
  `Papers.arxiv_2402_03134.PropResizing`, `Papers.arxiv_2402_03134.setReplacement`:
  smallness, untruncated copy-type refutation under UIP, local smallness, propositional
  resizing, and set replacement.
* `Papers.arxiv_2402_03134.EmbFam`, `Papers.arxiv_2402_03134.localSmallness_le_iff_eq`,
  `Papers.arxiv_2402_03134.small_basisRange`: embedding families, local smallness equivalence
  for frame order vs equality, and smallness of basis images.
* `Papers.arxiv_2402_03134.subsingleton_smallWayBelow`,
  `Papers.arxiv_2402_03134.subsingleton_isSmallSpectral`,
  `Papers.arxiv_2402_03134.IsSpectralMap`,
  `Papers.arxiv_2402_03134.IntensionalSpectralBasis`,
  `Papers.arxiv_2402_03134.ExtensionalSpectralBasis`: propositional nature of way-below and
  spectrality, spectral maps, and spectral bases.
* `Papers.arxiv_2402_03134.basisRangeEquivCompact`,
  `Papers.arxiv_2402_03134.isSmallSpectral_of_intensional`,
  `Papers.arxiv_2402_03134.extensionalSpectralBasisOfSpectral`,
  `Papers.arxiv_2402_03134.splitSupportSpectralBasis`,
  `Papers.arxiv_2402_03134.isSmallSpectral_tfae`,
  `Papers.arxiv_2402_03134.spectralBasisSpecifiedEquiv`: equivalence between spectrality,
  split-supported unspecified bases, the canonical compact-open basis, and specified bases.
* `PaperLib.Order.SmallWellInside`,
  `PaperLib.Order.SmallWellInside.mono`,
  `PaperLib.Order.SmallWellInside.smallWayBelow`,
  `PaperLib.Order.IsSmallStone.smallWayBelow_implies_wellInside`,
  `PaperLib.Order.IsSmallStone.compactEquivClopen` (imported from
  `PaperLib.Order.Frame.SmallJoinFrame.Basis`), together with
  `Papers.arxiv_2402_03134.subsingleton_isSmallStone`,
  `Papers.arxiv_2402_03134.isSpectralMap_of_stone`,
  `Papers.arxiv_2402_03134.IntensionalClopenBasis`,
  `Papers.arxiv_2402_03134.ExtensionalClopenBasis`,
  `Papers.arxiv_2402_03134.isSmallStone_of_intensional`,
  `Papers.arxiv_2402_03134.isSmallStone_tfae`,
  `Papers.arxiv_2402_03134.stoneBasisSpecifiedEquiv`: well-inside relation, Stone locale
  properties, and six-way characterization via clopen bases.

## Source correspondence

* `patch-locale-full.tex`:
  * `lem:being-small-is-prop`: `subsingleton_small` (clause (1) on Mathlib's `Prop`-valued
    `Small`, proved unconditionally via proof irrelevance) together with
    `not_subsingleton_sigma_equiv` and `not_forall_subsingleton_sigma_equiv` (showing that the
    untruncated HoTT copy type `(B : Type w) × (A ≃ B)` is not a subsingleton under Lean 4's UIP;
    clause (2), Univalence, does not hold on `Type` in Lean 4 because `Eq` is `Prop`-valued and
    satisfies UIP rather than Univalence).
  * `defn:local-smallness`: `IsLocallySmall`, `isLocallySmall_of_type`.
  * Propositional resizing definition (`sec:foundations`): `PropResizing`, `propResizing_holds`.
  * `defn:sr` / `rmk:sr-special-case`: `setReplacement`.
  * `defn:emb-family`: `EmbFam`.
  * `prop:local-smallness-equiv`: `localSmallness_le_iff_eq`,
    `le_iff_inf_eq_and_eq_iff_le_and_le`.
  * `prop:img-small`: `small_basisRange`.
  * `prop:way-below-prop`: `subsingleton_smallWayBelow`.
  * `prop:spectral-is-prop`: `subsingleton_isSmallSpectral`.
  * `defn:spectral-map`: `IsSpectralMap`.
  * `defn:int-spec-basis`: `IntensionalSpectralBasis`, `ExtensionalSpectralBasis`.
  * `prop:basis-img-equiv`: `basisRangeEquivCompact`.
  * `lem:basis-to-spec`: `isSmallSpectral_of_intensional`.
  * `lem:spec-gives-basis`: `extensionalSpectralBasisOfSpectral`.
  * `def:extensionalization`: `IntensionalSpectralBasis.extensionalize`.
  * `lem:split-support`: `splitSupportSpectralBasis`.
  * `thm:answer`: `isSmallSpectral_tfae`, `spectralBasisSpecifiedEquiv`.
  * `defn:well-inside`: `PaperLib.Order.SmallWellInside` (imported).
  * `defn:clopen`: `PaperLib.Order.IsSmallClopen` (imported).
  * `prop:well-inside-upwards-downwards`: `PaperLib.Order.SmallWellInside.mono` (imported).
  * `lem:stone-prop`: `subsingleton_isSmallStone`.
  * `prop:well-inside-implies-way-below`: `PaperLib.Order.SmallWellInside.smallWayBelow`
    (imported).
  * `prop:way-below-implies-well-inside`:
    `PaperLib.Order.IsSmallStone.smallWayBelow_implies_wellInside` (imported).
  * `cor:compact-equiv-clopen`: `PaperLib.Order.IsSmallStone.compactEquivClopen`,
    `PaperLib.Order.IsSmallStone.isSmallCompact_iff_isSmallClopen` (imported).
  * `cor:stone-implies-spectral`: `PaperLib.Order.IsSmallStone.toIsSmallSpectral` (imported).
  * Morphisms of Stone locales remark (`subsec:stone`): `isSpectralMap_of_stone`.
  * `lem:basis-to-stone`: `isSmallStone_of_intensional`.
  * `thm:answer-stone`: `isSmallStone_tfae`, `stoneBasisSpecifiedEquiv`.
-/

public section

universe u v v₁ v₂ v₃ w

namespace Papers.arxiv_2402_03134

open PaperLib.Order
open scoped PaperLib

section Foundations

/-- Being `Type w`-small is a proposition (`lem:being-small-is-prop`, clause (1)): because
Mathlib's `Small.{w} A` is `Prop`-valued, `Subsingleton (Small.{w} A)` holds unconditionally via
proof irrelevance without Univalence. The equivalence with Univalence (clause (2)) does not
hold on `Type` in Lean 4 because `Eq` is `Prop`-valued and satisfies UIP rather than
Univalence. -/
theorem subsingleton_small (A : Type u) : Subsingleton (Small.{w} A) :=
  inferInstance

/-- Under Lean 4's `Prop`-valued equality (UIP) rather than HoTT Univalence, the untruncated
smallness witness type `(B : Type w) × (A ≃ B)` is not a `Subsingleton` (witnessed on
`ULift.{u, 0} Bool`). -/
theorem not_subsingleton_sigma_equiv :
    ¬ Subsingleton ((B : Type w) × (ULift.{u, 0} Bool ≃ B)) := by
  intro h
  let flip : Bool ≃ Bool :=
    { toFun := (!·)
      invFun := (!·)
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  let e₁ : ULift.{u, 0} Bool ≃ ULift.{w, 0} Bool :=
    Equiv.ulift.{u, 0}.trans Equiv.ulift.{w, 0}.symm
  let e₂ : ULift.{u, 0} Bool ≃ ULift.{w, 0} Bool :=
    Equiv.ulift.{u, 0}.trans (flip.trans Equiv.ulift.{w, 0}.symm)
  have heq : (⟨ULift.{w, 0} Bool, e₁⟩ : (B : Type w) × (ULift.{u, 0} Bool ≃ B)) =
      ⟨ULift.{w, 0} Bool, e₂⟩ := @Subsingleton.elim _ h _ _
  have he : e₁ = e₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
  have hval := congrArg (fun e ↦ (e ⟨true⟩).down) he
  simp [e₁, e₂, flip] at hval

/-- Lean 4 counterpart of the negative direction of `lem:being-small-is-prop` without Univalence:
the universal assertion that `(B : Type w) × (A ≃ B)` is always a `Subsingleton` is false in
Lean 4's type theory. -/
theorem not_forall_subsingleton_sigma_equiv :
    ¬ ∀ A : Type u, Subsingleton ((B : Type w) × (A ≃ B)) :=
  fun h ↦ not_subsingleton_sigma_equiv.{u, w} (h (ULift.{u, 0} Bool))

/-- A type `X` is locally `Type w`-small if every equality type `PLift (x = y)` is
`Type w`-small. -/
@[nolint defsWithUnderscore]
def IsLocallySmall (X : Type u) : Prop :=
  ∀ x y : X, Small.{w} (PLift (x = y))

/-- Definitional formula for `IsLocallySmall`. -/
lemma isLocallySmall_def (X : Type u) :
    IsLocallySmall.{u, w} X = (∀ x y : X, Small.{w} (PLift (x = y))) := by
  rw [IsLocallySmall]

/-- Characterization of local `Type w`-smallness. -/
lemma isLocallySmall_iff {X : Type u} :
    IsLocallySmall.{u, w} X ↔ ∀ x y : X, Small.{w} (PLift (x = y)) := by
  rw [isLocallySmall_def]

/-- Every type in Lean is locally `Type w`-small since equality lies in `Prop`. -/
theorem isLocallySmall_of_type (X : Type u) : IsLocallySmall.{u, w} X :=
  fun _ _ ↦ inferInstance

/-- Propositional resizing from `Type u` to `Type v`: every subsingleton type in `Type u` is
`Type v`-small. -/
@[nolint defsWithUnderscore]
def PropResizing : Prop :=
  ∀ P : Type u, Subsingleton P → Small.{v} P

/-- Definitional formula for `PropResizing`. -/
lemma propResizing_def :
    PropResizing.{u, v} = (∀ P : Type u, Subsingleton P → Small.{v} P) := by
  rw [PropResizing]

/-- Characterization of `PropResizing`. -/
lemma propResizing_iff :
    PropResizing.{u, v} ↔ ∀ P : Type u, Subsingleton P → Small.{v} P := by
  rw [propResizing_def]

/-- Propositional resizing holds in Lean's type theory. -/
theorem propResizing_holds : PropResizing.{u, v} :=
  fun _ _ ↦ inferInstance

/-- Set replacement: the image `Set.range f` of a function out of a `Type w`-small domain is
`Type w`-small. -/
theorem setReplacement {I : Type u} {Y : Type v} (f : I → Y) (hI : Small.{w} I) :
    Small.{w} (Set.range f) := by
  let _ : Small.{w} I := hI
  exact small_of_surjective Set.rangeFactorization_surjective

/-- Type of `Type w`-indexed embedding families on `A : Type v`. -/
@[nolint defsWithUnderscore]
abbrev EmbFam (A : Type v) : Type (max v (w + 1)) :=
  {f : Fam.{v, w} A // IsEmbedding f.2}

/-- Order characterization `x ≤ y ↔ x ⊓ y = x` and `x = y ↔ x ≤ y ∧ y ≤ x` in any
`SmallJoinFrame`. -/
theorem le_iff_inf_eq_and_eq_iff_le_and_le {L : Type v} [SmallJoinFrame.{v, w} L] (x y : L) :
    (x ≤ y ↔ x ⊓ y = x) ∧ (x = y ↔ x ≤ y ∧ y ≤ x) :=
  ⟨inf_eq_left.symm, le_antisymm_iff⟩

/-- Equivalence between local smallness of the frame order and local smallness of equality. -/
theorem localSmallness_le_iff_eq {L : Type v} [SmallJoinFrame.{v, w} L] :
    (∀ x y : L, Small.{w} (PLift (x ≤ y))) ↔ (∀ x y : L, Small.{w} (PLift (x = y))) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · let _ : Small.{w} (PLift (x ≤ y)) := h x y
    let _ : Small.{w} (PLift (y ≤ x)) := h y x
    refine small_of_injective (f := fun p : PLift (x = y) ↦
      (equivShrink (PLift (x ≤ y)) ⟨(le_iff_inf_eq_and_eq_iff_le_and_le x y).2.mp p.down |>.1⟩,
       equivShrink (PLift (y ≤ x)) ⟨(le_iff_inf_eq_and_eq_iff_le_and_le x y).2.mp p.down |>.2⟩))
      fun ⟨_⟩ ⟨_⟩ _ ↦ rfl
  · let _ : Small.{w} (PLift (x ⊓ y = x)) := h (x ⊓ y) x
    exact small_of_injective (f := fun p : PLift (x ≤ y) ↦
      equivShrink (PLift (x ⊓ y = x)) ⟨(le_iff_inf_eq_and_eq_iff_le_and_le x y).1.mp p.down⟩)
      fun ⟨_⟩ ⟨_⟩ _ ↦ rfl

/-- The image `Set.range B.elem` of any small intensional basis is `Type w`-small. -/
theorem small_basisRange {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L) : Small.{w} (Set.range B.elem) :=
  small_range_of_small_index B.elem

end Foundations

section Spectral

/-- The small way-below relation is a proposition. -/
theorem subsingleton_smallWayBelow {L : Type v} [SmallJoinFrame.{v, w} L] (u v' : L) :
    Subsingleton (SmallWayBelow.{v, w} u v') :=
  inferInstance

/-- Being a spectral `SmallJoinFrame` is a proposition. -/
theorem subsingleton_isSmallSpectral (L : Type v) [SmallJoinFrame.{v, w} L] :
    Subsingleton (IsSmallSpectral.{v, w} L) :=
  inferInstance

/-- A `SmallFrameHom f : K → L` is spectral if it preserves small-compact opens. -/
@[nolint defsWithUnderscore]
def IsSpectralMap {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) : Prop :=
  ∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k)

/-- Definitional formula for `IsSpectralMap`. -/
lemma isSpectralMap_def {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    IsSpectralMap.{v₁, v₂, w} f =
      (∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k)) := by
  rw [IsSpectralMap]

/-- Characterization of spectral `SmallFrameHom`s. -/
lemma isSpectralMap_iff {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    {f : SmallFrameHom.{v₁, v₂, w} K L} :
    IsSpectralMap.{v₁, v₂, w} f ↔
      ∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k) := by
  rw [isSpectralMap_def]

/-- An intensional small spectral basis on `L`: a `SmallIntensionalBasis.{v, w} L` whose basic
opens are small compact, contain `⊤`, and are closed under binary meets. -/
structure IntensionalSpectralBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  /-- Every basic open is small compact. -/
  compact_elem : ∀ i : index, IsSmallCompact.{v, w} (elem i)
  /-- `⊤` is in the basis. -/
  exists_top : ∃ t : index, elem t = ⊤
  /-- The basis is closed under binary meets. -/
  exists_inf : ∀ i j : index, ∃ k : index, elem k = elem i ⊓ elem j

/-- An extensional small spectral basis on `L`: an `IntensionalSpectralBasis` whose underlying
map `elem : index → L` is an embedding (`IsEmbedding elem`). -/
structure ExtensionalSpectralBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    IntensionalSpectralBasis.{v, w} L where
  /-- Extensionality (embedding / injectivity) of `elem`. -/
  embedding : IsEmbedding elem

/-- Forget the spectral conditions of an `ExtensionalSpectralBasis` to obtain a `SmallBasis`. -/
@[nolint defsWithUnderscore]
def ExtensionalSpectralBasis.toSmallBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : ExtensionalSpectralBasis.{v, w} L) : SmallBasis.{v, w} L where
  __ := B.toSmallIntensionalBasis
  embedding := B.embedding

/-- Extensionalize an `IntensionalSpectralBasis` to an `ExtensionalSpectralBasis`. -/
@[nolint defsWithUnderscore]
noncomputable def IntensionalSpectralBasis.extensionalize {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : IntensionalSpectralBasis.{v, w} L) : ExtensionalSpectralBasis.{v, w} L :=
  let img := Set.range B.elem
  have hsm : Small.{w} img := small_basisRange B.toSmallIntensionalBasis
  let e : @Shrink.{w} img hsm ≃ img := (@equivShrink.{w} img hsm).symm
  { index := @Shrink.{w} img hsm
    elem := fun x ↦ (e x).1
    coverIndex := B.coverIndex
    coverMap := fun a j ↦ e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩
    cover_directed := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_directed a
    cover_eq := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_eq a
    compact_elem := fun x ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      rw [← hi]
      exact B.compact_elem i
    exists_top := by
      obtain ⟨t, ht⟩ := B.exists_top
      refine ⟨e.symm ⟨⊤, t, ht⟩, ?_⟩
      simp [e]
    exists_inf := fun x y ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      obtain ⟨j, hj⟩ := (e y).2
      obtain ⟨k, hk⟩ := B.exists_inf i j
      refine ⟨e.symm ⟨(e x).1 ⊓ (e y).1, k, ?_⟩, ?_⟩
      · rw [hk, hi, hj]
      · simp [e]
    embedding := isEmbedding_iff_injective.mpr fun x₁ x₂ hx ↦ e.injective (Subtype.ext hx) }

/-- Equivalence between `Set.range B.elem` and `SmallCompactOpens.{v, w} L` for any small
intensional basis `B` consisting of small-compact opens. -/
@[nolint defsWithUnderscore]
noncomputable def basisRangeEquivCompact {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L)
    (hcmp : ∀ i : B.index, IsSmallCompact.{v, w} (B.elem i)) :
    Set.range B.elem ≃ SmallCompactOpens.{v, w} L where
  toFun x := ⟨x.1, by obtain ⟨i, hi⟩ := x.2; rw [← hi]; exact hcmp i⟩
  invFun k := ⟨k.1, by
    obtain ⟨i, hi⟩ := B.exists_eq_of_isSmallCompact k.2
    exact ⟨i, hi⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- A `SmallJoinFrame` admitting an unspecified intensional small spectral basis is spectral. -/
theorem isSmallSpectral_of_intensional {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : Nonempty (IntensionalSpectralBasis.{v, w} L)) : IsSmallSpectral.{v, w} L := by
  obtain ⟨B⟩ := h
  have hsm_img : Small.{w} (Set.range B.elem) := small_basisRange B.toSmallIntensionalBasis
  have hsm_cmp : Small.{w} (SmallCompactOpens.{v, w} L) :=
    @small_map _ _ hsm_img (basisRangeEquivCompact B.toSmallIntensionalBasis B.compact_elem).symm
  refine ⟨?_, ?_, ?_, hsm_cmp⟩
  · obtain ⟨t, ht⟩ := B.exists_top
    rw [← ht]
    exact B.compact_elem t
  · intro k₁ k₂ hk₁ hk₂
    obtain ⟨i₁, rfl⟩ := B.exists_eq_of_isSmallCompact hk₁
    obtain ⟨i₂, rfl⟩ := B.exists_eq_of_isSmallCompact hk₂
    obtain ⟨k, hk⟩ := B.exists_inf i₁ i₂
    rw [← hk]
    exact B.compact_elem k
  · intro a
    exact ⟨B.coverIndex a, fun j ↦ B.elem (B.coverMap a j),
      fun j ↦ B.compact_elem (B.coverMap a j), B.cover_directed a, B.cover_eq a⟩

/-- Any spectral `SmallJoinFrame` carries a specified extensional small spectral basis whose
index type is `Shrink.{w} (SmallCompactOpens.{v, w} L)`. -/
@[nolint defsWithUnderscore]
noncomputable def extensionalSpectralBasisOfSpectral (L : Type v) [SmallJoinFrame.{v, w} L]
    [IsSmallSpectral.{v, w} L] : ExtensionalSpectralBasis.{v, w} L :=
  let sb := IsSmallSpectral.toSmallBasis (L := L)
  have hsm : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
  let e := @equivShrink.{w} (SmallCompactOpens.{v, w} L) hsm
  { __ := sb.toSmallIntensionalBasis
    compact_elem := fun i ↦ (e.symm i).2
    exists_top := ⟨e ⟨⊤, IsSmallSpectral.compact_top⟩, by
      change ((e.symm (e ⟨⊤, IsSmallSpectral.compact_top⟩)).1) = ⊤
      simp [e]⟩
    exists_inf := fun i j ↦ by
      let k₁ := e.symm i
      let k₂ := e.symm j
      let k₁₂ : SmallCompactOpens.{v, w} L :=
        ⟨k₁.1 ⊓ k₂.1, IsSmallSpectral.compact_inf k₁.2 k₂.2⟩
      refine ⟨e k₁₂, ?_⟩
      change (e.symm (e k₁₂)).1 = (e.symm i).1 ⊓ (e.symm j).1
      simp [e, k₁₂, k₁, k₂]
    embedding := sb.embedding }

/-- Split support for intensional spectral bases: from `Nonempty (IntensionalSpectralBasis L)`,
we canonically construct a specified `ExtensionalSpectralBasis L` without applying choice to the
input witness. -/
@[nolint defsWithUnderscore]
noncomputable def splitSupportSpectralBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : Nonempty (IntensionalSpectralBasis.{v, w} L)) :
    ExtensionalSpectralBasis.{v, w} L :=
  let _ : IsSmallSpectral.{v, w} L := isSmallSpectral_of_intensional h
  extensionalSpectralBasisOfSpectral L

/-- Predicate asserting that `SmallCompactOpens L` is `Type w`-small and the canonical inclusion
`SmallCompactOpens L → L` with the `≤ a` covering family forms an extensional spectral basis. -/
@[nolint defsWithUnderscore]
def IsCanonicalCompactBasis (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  ∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
    IsSmallCompact.{v, w} (⊤ : L) ∧
      (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
        IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
      (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
          (@small_subtype _ hsm _) ↦
        ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
          (@small_subtype _ hsm _)).symm j).1.1))

/-- Definitional formula for `IsCanonicalCompactBasis`. -/
lemma isCanonicalCompactBasis_def (L : Type v) [SmallJoinFrame.{v, w} L] :
    IsCanonicalCompactBasis.{v, w} L =
      (∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
        IsSmallCompact.{v, w} (⊤ : L) ∧
          (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
            IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1))) := by
  rw [IsCanonicalCompactBasis]

/-- Characterization of `IsCanonicalCompactBasis`. -/
lemma isCanonicalCompactBasis_iff {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsCanonicalCompactBasis.{v, w} L ↔
      ∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
        IsSmallCompact.{v, w} (⊤ : L) ∧
          (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
            IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1)) := by
  rw [isCanonicalCompactBasis_def]

/-- Helper extracting `IsSmallSpectral` from `IsCanonicalCompactBasis`. -/
lemma isSmallSpectral_of_isCanonicalCompactBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : IsCanonicalCompactBasis.{v, w} L) : IsSmallSpectral.{v, w} L := by
  obtain ⟨hsm, htop, hinf, hcov⟩ := isCanonicalCompactBasis_iff.mp h
  have hsmSub : ∀ a : L, Small.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} :=
    fun a ↦ @small_subtype _ hsm _
  refine ⟨htop, fun hk₁ hk₂ ↦ hinf _ _ hk₁ hk₂, fun a ↦ ?_, hsm⟩
  let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)
  refine ⟨@Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a),
    fun j ↦ (eSub.symm j).1.1, fun j ↦ (eSub.symm j).1.2, ?_, ?_⟩
  · refine ⟨⟨eSub ⟨⟨⊥, isSmallCompact_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
    let k₁ := (eSub.symm j₁).1
    let k₂ := (eSub.symm j₂).1
    let k₁₂ : SmallCompactOpens.{v, w} L := ⟨k₁.1 ⊔ k₂.1, k₁.2.sup k₂.2⟩
    refine ⟨eSub ⟨k₁₂, sup_le (eSub.symm j₁).2 (eSub.symm j₂).2⟩, ?_, ?_⟩
    · simp [k₁₂, k₁]
    · simp [k₁₂, k₂]
  · exact hcov a

/-- Propositional equivalence between spectrality, unspecified intensional and extensional
spectral bases, and the canonical compact-open basis. -/
theorem isSmallSpectral_tfae (L : Type v) [SmallJoinFrame.{v, w} L] :
    List.TFAE
      [IsSmallSpectral.{v, w} L,
       Nonempty (IntensionalSpectralBasis.{v, w} L),
       Nonempty (ExtensionalSpectralBasis.{v, w} L),
       IsCanonicalCompactBasis.{v, w} L] := by
  tfae_have 1 → 3 := fun h ↦ ⟨@extensionalSpectralBasisOfSpectral L _ h⟩
  tfae_have 3 → 2 := fun ⟨B⟩ ↦ ⟨B.toIntensionalSpectralBasis⟩
  tfae_have 2 → 1 := isSmallSpectral_of_intensional
  tfae_have 1 → 4 := fun h ↦ by
    rw [isCanonicalCompactBasis_iff]
    refine ⟨h.small_compactOpens, h.compact_top, fun _ _ hk₁ hk₂ ↦ h.compact_inf hk₁ hk₂, ?_⟩
    intro a
    let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
      (@small_subtype _ h.small_compactOpens _)
    refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).2)
    rw [IsSmallSpectral.le_iff_forall_compact]
    intro k hk hka
    exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hk⟩, hka⟩) (by simp [eSub])
  tfae_have 4 → 1 := isSmallSpectral_of_isCanonicalCompactBasis
  tfae_finish

/-- Specified basis maps connecting `IsSmallSpectral L`, `IntensionalSpectralBasis`, and
`ExtensionalSpectralBasis`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralBasisSpecifiedEquiv (L : Type v) [SmallJoinFrame.{v, w} L] :
    (IsSmallSpectral.{v, w} L → ExtensionalSpectralBasis.{v, w} L) ×
      (ExtensionalSpectralBasis.{v, w} L → IntensionalSpectralBasis.{v, w} L) ×
      (Nonempty (IntensionalSpectralBasis.{v, w} L) → ExtensionalSpectralBasis.{v, w} L) ×
      PLift (IntensionalSpectralBasis.{v, w} L → IsSmallSpectral.{v, w} L) :=
  ⟨fun h ↦ @extensionalSpectralBasisOfSpectral L _ h,
   fun B ↦ B.toIntensionalSpectralBasis,
   splitSupportSpectralBasis,
   ⟨fun B ↦ isSmallSpectral_of_intensional ⟨B⟩⟩⟩

end Spectral

section Stone

/-- Being a Stone `SmallJoinFrame` is a proposition. -/
theorem subsingleton_isSmallStone (L : Type v) [SmallJoinFrame.{v, w} L] :
    Subsingleton (IsSmallStone.{v, w} L) :=
  inferInstance

/-- Every `SmallFrameHom` between Stone `SmallJoinFrame`s preserves clopens and is spectral. -/
theorem isSpectralMap_of_stone {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    [IsSmallStone.{v₁, w} K] [IsSmallStone.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    IsSpectralMap.{v₁, v₂, w} f := by
  rw [isSpectralMap_iff]
  intro k hk
  rw [IsSmallStone.isSmallCompact_iff_isSmallClopen] at hk ⊢
  exact IsSmallClopen.map f hk

/-- An intensional small basis of clopens on `L`: a `SmallIntensionalBasis.{v, w} L` whose
basic opens are all clopen (`IsSmallClopen`). -/
structure IntensionalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  /-- Every basic open is clopen. -/
  clopen_elem : ∀ i : index, IsSmallClopen (elem i)

/-- An extensional small basis of clopens on `L`. -/
structure ExtensionalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    IntensionalClopenBasis.{v, w} L where
  /-- Extensionality (embedding / injectivity) of `elem`. -/
  embedding : IsEmbedding elem

/-- Extensionalization of an `IntensionalClopenBasis` is an `ExtensionalClopenBasis`. -/
@[nolint defsWithUnderscore]
noncomputable def IntensionalClopenBasis.extensionalize {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : IntensionalClopenBasis.{v, w} L) : ExtensionalClopenBasis.{v, w} L :=
  let img := Set.range B.elem
  have hsm : Small.{w} img := small_basisRange B.toSmallIntensionalBasis
  let e : @Shrink.{w} img hsm ≃ img := (@equivShrink.{w} img hsm).symm
  { index := @Shrink.{w} img hsm
    elem := fun x ↦ (e x).1
    coverIndex := B.coverIndex
    coverMap := fun a j ↦ e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩
    cover_directed := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_directed a
    cover_eq := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_eq a
    clopen_elem := fun x ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      rw [← hi]
      exact B.clopen_elem i
    embedding := isEmbedding_iff_injective.mpr fun x₁ x₂ hx ↦ e.injective (Subtype.ext hx) }

/-- If `L` is compact (`IsSmallCompactFrame L`) and has an unspecified small intensional basis of
clopens, then `L` is Stone (`IsSmallStone L`). -/
theorem isSmallStone_of_intensional {L : Type v} [SmallJoinFrame.{v, w} L]
    (hcomp : IsSmallCompactFrame.{v, w} L)
    (h : Nonempty (IntensionalClopenBasis.{v, w} L)) : IsSmallStone.{v, w} L := by
  obtain ⟨B⟩ := h
  have hsm_img : Small.{w} (Set.range B.elem) := small_basisRange B.toSmallIntensionalBasis
  let e : Set.range B.elem ≃ SmallClopens L :=
    { toFun := fun x ↦ ⟨x.1, by obtain ⟨i, hi⟩ := x.2; rw [← hi]; exact B.clopen_elem i⟩
      invFun := fun c ↦ ⟨c.1, by
        obtain ⟨i, hi⟩ := B.exists_eq_of_isSmallCompact (IsSmallClopen.isSmallCompact hcomp c.2)
        exact ⟨i, hi⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨hcomp, fun a ↦ ⟨B.coverIndex a, fun j ↦ B.elem (B.coverMap a j),
    fun j ↦ B.clopen_elem (B.coverMap a j), B.cover_directed a, B.cover_eq a⟩, ?_⟩
  exact @small_map _ _ hsm_img e.symm

/-- Construct a specified extensional small basis of clopens on any Stone `SmallJoinFrame`. -/
@[nolint defsWithUnderscore]
noncomputable def extensionalClopenBasisOfStone (L : Type v) [SmallJoinFrame.{v, w} L]
    [IsSmallStone.{v, w} L] : ExtensionalClopenBasis.{v, w} L :=
  let sb := @extensionalSpectralBasisOfSpectral L _ IsSmallStone.toIsSmallSpectral
  { __ := sb.toSmallIntensionalBasis
    clopen_elem := fun i ↦
      IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (sb.compact_elem i)
    embedding := sb.embedding }

/-- Canonical clopen basis predicate: `L` is compact, `SmallClopens L` is `Type w`-small, and
every `a : L` is the join of the `Small.{w}` copy of clopens below `a`. -/
@[nolint defsWithUnderscore]
def IsCanonicalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  IsSmallCompactFrame.{v, w} L ∧
    ∃ hsm : Small.{w} (SmallClopens L),
      (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
          (@small_subtype _ hsm _) ↦
        ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
          (@small_subtype _ hsm _)).symm j).1.1))

/-- Definitional formula for `IsCanonicalClopenBasis`. -/
lemma isCanonicalClopenBasis_def (L : Type v) [SmallJoinFrame.{v, w} L] :
    IsCanonicalClopenBasis.{v, w} L =
      (IsSmallCompactFrame.{v, w} L ∧
        ∃ hsm : Small.{w} (SmallClopens L),
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1))) := by
  rw [IsCanonicalClopenBasis]

/-- Characterization of `IsCanonicalClopenBasis`. -/
lemma isCanonicalClopenBasis_iff {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsCanonicalClopenBasis.{v, w} L ↔
      IsSmallCompactFrame.{v, w} L ∧
        ∃ hsm : Small.{w} (SmallClopens L),
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1)) := by
  rw [isCanonicalClopenBasis_def]

/-- Propositional equivalence between Stone locales, compact locales with unspecified intensional
or extensional clopen bases, and the canonical clopen basis. -/
theorem isSmallStone_tfae (L : Type v) [SmallJoinFrame.{v, w} L] :
    List.TFAE
      [IsSmallStone.{v, w} L,
       IsSmallCompactFrame.{v, w} L ∧ Nonempty (IntensionalClopenBasis.{v, w} L),
       IsSmallCompactFrame.{v, w} L ∧ Nonempty (ExtensionalClopenBasis.{v, w} L),
       IsCanonicalClopenBasis.{v, w} L] := by
  tfae_have 1 → 4 := fun h ↦ by
    rw [isCanonicalClopenBasis_iff]
    refine ⟨h.compact_top, h.small_clopens, fun a ↦ ?_⟩
    let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
      (@small_subtype _ h.small_clopens _)
    refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).2)
    rw [IsSmallSpectral.le_iff_forall_compact (L := L)]
    intro k hk hka
    have hcl : IsSmallClopen k := IsSmallStone.isSmallCompact_iff_isSmallClopen.mp hk
    exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hcl⟩, hka⟩) (by simp [eSub])
  tfae_have 4 → 3 := fun h ↦ by
    obtain ⟨hcomp, hsm, hcov⟩ := isCanonicalClopenBasis_iff.mp h
    refine ⟨hcomp, ⟨?_⟩⟩
    have hsmSub : ∀ a : L, Small.{w} {c : SmallClopens L // c.1 ≤ a} :=
      fun a ↦ @small_subtype _ hsm _
    let e := @equivShrink.{w} (SmallClopens L) hsm
    exact {
      index := @Shrink.{w} (SmallClopens L) hsm
      elem := fun i ↦ (e.symm i).1
      coverIndex := fun a ↦ @Shrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
      coverMap := fun a j ↦
        e ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)).symm j).1
      cover_directed := fun a ↦ by
        let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
        have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
          ext j; simp [eSub]
        rw [hsimp]
        refine ⟨⟨eSub ⟨⟨⊥, isSmallClopen_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
        let c₁ := (eSub.symm j₁).1
        let c₂ := (eSub.symm j₂).1
        let c₁₂ : SmallClopens L := ⟨c₁.1 ⊔ c₂.1, c₁.2.sup c₂.2⟩
        refine ⟨eSub ⟨c₁₂, sup_le (eSub.symm j₁).2 (eSub.symm j₂).2⟩, ?_, ?_⟩
        · simp [c₁₂, c₁]
        · simp [c₁₂, c₂]
      cover_eq := fun a ↦ by
        let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
        have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
          ext j; simp [eSub]
        rw [hsimp]
        exact hcov a
      clopen_elem := fun i ↦ (e.symm i).2
      embedding := isEmbedding_iff_injective.mpr fun i₁ i₂ heq ↦
        e.symm.injective (Subtype.ext heq) }
  tfae_have 3 → 2 := fun ⟨hcomp, ⟨B⟩⟩ ↦ ⟨hcomp, ⟨B.toIntensionalClopenBasis⟩⟩
  tfae_have 2 → 1 := fun ⟨hcomp, hB⟩ ↦ isSmallStone_of_intensional hcomp hB
  tfae_finish

/-- Specified basis maps for Stone locales connecting `IsSmallStone L`,
`IntensionalClopenBasis`, and `ExtensionalClopenBasis`. -/
@[nolint defsWithUnderscore]
noncomputable def stoneBasisSpecifiedEquiv (L : Type v) [SmallJoinFrame.{v, w} L] :
    (IsSmallStone.{v, w} L → ExtensionalClopenBasis.{v, w} L) ×
      (ExtensionalClopenBasis.{v, w} L → IntensionalClopenBasis.{v, w} L) ×
      (IsSmallCompactFrame.{v, w} L → Nonempty (IntensionalClopenBasis.{v, w} L) →
        ExtensionalClopenBasis.{v, w} L) ×
      PLift (IsSmallCompactFrame.{v, w} L → IntensionalClopenBasis.{v, w} L →
        IsSmallStone.{v, w} L) :=
  ⟨fun h ↦ @extensionalClopenBasisOfStone L _ h,
   fun B ↦ B.toIntensionalClopenBasis,
   fun hcomp hB ↦ @extensionalClopenBasisOfStone L _
     (isSmallStone_of_intensional hcomp hB),
   ⟨fun hcomp B ↦ isSmallStone_of_intensional hcomp ⟨B⟩⟩⟩

end Stone

end Papers.arxiv_2402_03134
