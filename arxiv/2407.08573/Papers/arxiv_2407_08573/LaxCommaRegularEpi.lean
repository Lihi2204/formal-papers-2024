module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Rui Prezado,
   "Effective descent morphisms of ordered families", arXiv:2407.08573,
   https://arxiv.org/abs/2407.08573. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import Papers.arxiv_2407_08573.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Papers.arxiv_2407_08573.FamilialDescent
import Papers.arxiv_2407_08573.PartOrdDescent
import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Regular Epimorphisms, Stable Regular Epimorphisms, and Descent in `Ord // X`

This module formalizes the characterizations of regular epimorphisms, pullback-stable regular
epimorphisms, and descent morphisms in the lax comma category `LaxCommaPreord X`
($\mathsf{Ord} // X$) under standard Lean axioms, together with finite locally-frame poset
counterexamples demonstrating why global binary meets are needed to equate descent morphisms with
pullback-stable regular epimorphisms and to characterize regular epimorphisms via local joins.

## Main declarations
- `Papers.arxiv_2407_08573.laxComma_isRegularEpi_imp_preord`
- `Papers.arxiv_2407_08573.laxComma_isRegularEpi_imp_localLUB`
- `Papers.arxiv_2407_08573.laxComma_isRegularEpi_of_global_isLUB`
- `Papers.arxiv_2407_08573.laxComma_isRegularEpi_iff_of_hasBinaryMeets`
- `Papers.arxiv_2407_08573.laxComma_isStableRegularEpi_iff`
- `Papers.arxiv_2407_08573.laxComma_isStableRegularEpi_iff_of_hasBinaryMeets`
- `Papers.arxiv_2407_08573.laxComma_isStableRegularEpi_iff_preord_and_fam`
- `Papers.arxiv_2407_08573.laxComma_isDescent_iff`
- `Papers.arxiv_2407_08573.laxComma_isDescent_iff_preord_and_fam`
- `Papers.arxiv_2407_08573.laxComma_isDescent_iff_isStableRegularEpi`
- `Papers.arxiv_2407_08573.laxCommaToPreord_preserves_isDescent`
- `Papers.arxiv_2407_08573.laxCommaToFam_preserves_isDescent`
- `Papers.arxiv_2407_08573.ErratumTwoFivePoset`, `Papers.arxiv_2407_08573.ErratumTwoSixPoset`
- `Papers.arxiv_2407_08573.not_isRegularEpi_erratumTwoFive`
- `Papers.arxiv_2407_08573.not_isRegularEpi_partOrd_erratumTwoFive`
- `Papers.arxiv_2407_08573.not_isRegularEpi_formalCoproduct_erratumTwoFive`
- `Papers.arxiv_2407_08573.isRegularEpi_erratumTwoSix_no_global_lub`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 2, Proposition `lem:stabregepi` (lines 496--559): parts (1) and (2), sharpened to exact
  global-join characterizations under `HasLocalBinaryMeets X` and local-join characterizations under
  `HasBinaryMeets X`.
- Section 2, Remark `rem:stabregepi.to.edm` (lines 561--585): characterization of stable regular
  epimorphisms and descent morphisms in `Ord // X` via the forgetful functors to `Ord` and
  `Fam(X)`.

## Formalization Notes
- **Section 2, Proposition `lem:stabregepi` (1)--(2)** (and the corresponding regular/stable
  regular epimorphism claims in `thm:stabregepi.2` and the Appendix): When `X` is only locally
  complete (even locally a frame with bottom) and lacks global binary meets, the local-join
  conditions characterize descent morphisms (`laxComma_isDescent_iff`) rather than regular or
  pullback-stable regular epimorphisms. On `ErratumTwoFivePoset`, there is a descent morphism
  satisfying all local-join conditions that is neither a regular epimorphism nor a pullback-stable
  regular epimorphism in `Ord // X`, `Pos // X`, or `Fam(X)` (`not_isRegularEpi_erratumTwoFive`,
  `not_isRegularEpi_partOrd_erratumTwoFive`, `not_isRegularEpi_formalCoproduct_erratumTwoFive`).
  Conversely, on `ErratumTwoSixPoset`, there is a regular epimorphism in `Ord // X` and `Pos // X`
  whose fiberwise join is only local and fails to be a global least upper bound
  (`isRegularEpi_erratumTwoSix_no_global_lub`). Under global binary meets (`HasBinaryMeets X`),
  local and global joins coincide and both characterizations hold verbatim.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section PrivateHelpers

universe u

private lemma preord_hom_congr {A B : Preord.{u}} {f g : A ⟶ B} (h : f = g) (a : A) :
    f a = g a :=
  congrFun (congrArg (fun k : A ⟶ B ↦ (k : A → B)) h) a

private lemma laxComma_hom_congr {X : Type u} [Preorder X] {A B : LaxCommaPreord X}
    {f g : A ⟶ B} (h : f = g) (a : A.base) : f.hom a = g.hom a :=
  preord_hom_congr (congrArg LaxCommaPreord.Hom.hom h) a

private structure IndiscreteBool : Type u where
  val : ULift.{u} Bool

private instance : Preorder IndiscreteBool.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

private structure DiscreteFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : Preorder DiscreteFin2.{u} where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

private structure LinearFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : Preorder LinearFin2.{u} where
  le a b := a.val.down ≤ b.val.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

private def fin2Map {B : Type u} (b₀ b₁ : B) : Fin 2 → B
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁

private lemma fin2Map_mono {B : Type u} [Preorder B] {b₀ b₁ : B} (hb : b₀ ≤ b₁) :
    Monotone (fun x : LinearFin2.{u} ↦ fin2Map b₀ b₁ x.val.down) := by
  intro x y hxy
  rcases x with ⟨⟨i⟩⟩
  rcases y with ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hb
  · exact absurd hxy (by decide)
  · exact le_rfl

private structure ReflTransCarrier {Z : Type u} (R : Z → Z → Prop) : Type u where
  val : Z

private instance {Z : Type u} {R : Z → Z → Prop} : Preorder (ReflTransCarrier R) where
  le a b := Relation.ReflTransGen R a.val b.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

private lemma exists_rel_zero_one_of_reflTransGen {R : LinearFin2.{u} → LinearFin2.{u} → Prop}
    (h : Relation.ReflTransGen R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) :
    R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
  have aux : ∀ {x y : LinearFin2.{u}}, Relation.ReflTransGen R x y →
      x.val.down = 0 → y.val.down = 1 → R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
    intro x y hxy hx hy
    induction hxy with
    | refl => exact absurd (hx.symm.trans hy) (by decide)
    | @tail a b _ hbc ih =>
      rcases ha : a with ⟨⟨ia⟩⟩
      rcases hb : b with ⟨⟨ib⟩⟩
      fin_cases ia
      · have hib : b = ⟨⟨1⟩⟩ := by
          rw [hb] at hy ⊢
          exact congrArg (fun t : Fin 2 ↦ (⟨⟨t⟩⟩ : LinearFin2.{u})) hy
        rwa [ha, hib] at hbc
      · exact ih (by rw [ha]; rfl)
  exact aux h rfl rfl

private noncomputable def laxCommaPullbackIso {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) :
    Limits.pullback f g ≅ (LaxCommaPreord.pullbackCone f g).pt :=
  limit.isoLimitCone ⟨LaxCommaPreord.pullbackCone f g, LaxCommaPreord.isLimitPullbackCone f g⟩

private lemma laxCommaPullbackIso_hom_fst {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) :
    (laxCommaPullbackIso f g).hom ≫ (LaxCommaPreord.pullbackCone f g).fst =
      Limits.pullback.fst f g :=
  limit.isoLimitCone_hom_π
    ⟨LaxCommaPreord.pullbackCone f g, LaxCommaPreord.isLimitPullbackCone f g⟩ WalkingCospan.left

private lemma laxCommaPullbackIso_hom_snd {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) :
    (laxCommaPullbackIso f g).hom ≫ (LaxCommaPreord.pullbackCone f g).snd =
      Limits.pullback.snd f g :=
  limit.isoLimitCone_hom_π
    ⟨LaxCommaPreord.pullbackCone f g, LaxCommaPreord.isLimitPullbackCone f g⟩ WalkingCospan.right

private lemma laxCommaPullbackIso_inv_fst {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) :
    (laxCommaPullbackIso f g).inv ≫ Limits.pullback.fst f g =
      (LaxCommaPreord.pullbackCone f g).fst :=
  limit.isoLimitCone_inv_π
    ⟨LaxCommaPreord.pullbackCone f g, LaxCommaPreord.isLimitPullbackCone f g⟩ WalkingCospan.left

private lemma laxCommaPullbackIso_inv_snd {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) :
    (laxCommaPullbackIso f g).inv ≫ Limits.pullback.snd f g =
      (LaxCommaPreord.pullbackCone f g).snd :=
  limit.isoLimitCone_inv_π
    ⟨LaxCommaPreord.pullbackCone f g, LaxCommaPreord.isLimitPullbackCone f g⟩ WalkingCospan.right

private noncomputable def laxCommaPullbackMk {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) : (Limits.pullback f g).base :=
  (laxCommaPullbackIso f g).inv.hom ⟨(a, c), h⟩

private lemma laxCommaPullbackMk_fst {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) :
    (Limits.pullback.fst f g).hom (laxCommaPullbackMk f g a c h) = a :=
  laxComma_hom_congr (laxCommaPullbackIso_inv_fst f g) ⟨(a, c), h⟩

private lemma laxCommaPullbackMk_snd {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) :
    (Limits.pullback.snd f g).hom (laxCommaPullbackMk f g a c h) = c :=
  laxComma_hom_congr (laxCommaPullbackIso_inv_snd f g) ⟨(a, c), h⟩

private lemma laxCommaPullback_cond {X : Type u} [Preorder X] [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : C ⟶ B) (w : (Limits.pullback f g).base) :
    f.hom ((Limits.pullback.fst f g).hom w) = g.hom ((Limits.pullback.snd f g).hom w) :=
  laxComma_hom_congr (Limits.pullback.condition (f := f) (g := g)) w

private lemma isRegularEpi_of_arrowIso {C : Type*} [Category C] {A B A' B' : C}
    {f : A ⟶ B} {g : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (hcomm : eA.hom ≫ g = f ≫ eB.hom) (hf : IsRegularEpi f) : IsRegularEpi g := by
  let S := IsRegularEpi.getStruct f
  have hw : (S.left ≫ eA.hom) ≫ g = (S.right ≫ eA.hom) ≫ g := by
    rw [assoc, assoc, hcomm, ← assoc, ← assoc, S.w]
  refine ⟨⟨{
    W := S.W
    left := S.left ≫ eA.hom
    right := S.right ≫ eA.hom
    w := hw
    isColimit := Cofork.IsColimit.mk _
      (fun s ↦ eB.inv ≫ Cofork.IsColimit.desc S.isColimit (eA.hom ≫ s.π) (by
        rw [← assoc, ← assoc, s.condition]))
      (fun s ↦ by
        have hfac : f ≫ Cofork.IsColimit.desc S.isColimit (eA.hom ≫ s.π) (by
            rw [← assoc, ← assoc, s.condition]) = eA.hom ≫ s.π :=
          Cofork.IsColimit.π_desc S.isColimit
        change g ≫ eB.inv ≫ _ = s.π
        rw [← cancel_epi eA.hom, ← assoc, hcomm, assoc, Iso.hom_inv_id_assoc, hfac])
      (fun s m hm ↦ by
        have hfac : f ≫ Cofork.IsColimit.desc S.isColimit (eA.hom ≫ s.π) (by
            rw [← assoc, ← assoc, s.condition]) = eA.hom ≫ s.π :=
          Cofork.IsColimit.π_desc S.isColimit
        change g ≫ m = s.π at hm
        rw [← cancel_epi eB.hom, Iso.hom_inv_id_assoc]
        apply Cofork.IsColimit.hom_ext S.isColimit
        change f ≫ eB.hom ≫ m = f ≫ _
        rw [hfac, ← assoc, ← hcomm, assoc, hm]) }⟩⟩

end PrivateHelpers

section RegularAndStableEpi

universe u
variable {X : Type u} [Preorder X]

/-- Every regular epimorphism in `LaxCommaPreord X` has a regular epimorphism in `Preord` as its
underlying monotone map. -/
theorem laxComma_isRegularEpi_imp_preord {A B : LaxCommaPreord X} {f : A ⟶ B}
    (hf : IsRegularEpi f) : IsRegularEpi f.hom := by
  classical
  have hsurj : Function.Surjective f.hom := by
    have : Epi f := (IsRegularEpi.getStruct f).epi
    intro b
    let W : LaxCommaPreord X :=
      { base := Preord.of (B.base × IndiscreteBool.{u})
        val := ⟨fun p ↦ B.val p.1, fun _ _ h ↦ B.val.monotone h.1⟩ }
    let h₁ : B ⟶ W :=
      ⟨Preord.ofHom ⟨fun b' ↦ (b', ⟨⟨true⟩⟩), fun _ _ h ↦ ⟨h, trivial⟩⟩, fun _ ↦ le_rfl⟩
    let h₂ : B ⟶ W :=
      ⟨Preord.ofHom ⟨fun b' ↦ (b', ⟨⟨if b' ∈ Set.range f.hom then true else false⟩⟩),
        fun _ _ h ↦ ⟨h, trivial⟩⟩, fun _ ↦ le_rfl⟩
    have heq : h₁ = h₂ := (cancel_epi f).mp (LaxCommaPreord.Hom.ext (Preord.ext fun a ↦ by
      change (f.hom a, (⟨⟨true⟩⟩ : IndiscreteBool.{u})) =
        (f.hom a, ⟨⟨if f.hom a ∈ Set.range f.hom then true else false⟩⟩)
      simp))
    have hb := congrArg (fun p : B.base × IndiscreteBool.{u} ↦ p.2.val.down)
      (laxComma_hom_congr heq b)
    change true = (if b ∈ Set.range f.hom then true else false) at hb
    by_contra hnot
    simp [hnot] at hb
  rw [preord_isRegularEpi_iff]
  refine ⟨hsurj, fun b₀ b₁ hb ↦ ?_⟩
  let R : B.base → B.base → Prop :=
    fun x y ↦ ∃ a₀ a₁ : A.base, a₀ ≤ a₁ ∧ f.hom a₀ = x ∧ f.hom a₁ = y
  have hval_mono : Monotone (fun b : ReflTransCarrier R ↦ B.val b.val) := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    change Relation.ReflTransGen R x y at hxy
    induction hxy with
    | refl => exact le_rfl
    | @tail p q _ hpq ih =>
      obtain ⟨a₀, a₁, ha, hp, hq⟩ := hpq
      refine ih.trans ?_
      rw [← hp, ← hq]
      exact B.val.monotone (f.hom.hom.monotone ha)
  let W : LaxCommaPreord X :=
    { base := Preord.of (ReflTransCarrier R)
      val := ⟨fun b ↦ B.val b.val, hval_mono⟩ }
  let f' : A ⟶ W :=
    ⟨Preord.ofHom ⟨fun a ↦ ⟨f.hom a⟩,
      fun a₀ a₁ ha ↦ Relation.ReflTransGen.single ⟨a₀, a₁, ha, rfl, rfl⟩⟩,
     f.le_val⟩
  let S := IsRegularEpi.getStruct f
  have hcond : S.left ≫ f' = S.right ≫ f' :=
    LaxCommaPreord.Hom.ext (Preord.ext fun z ↦
      congrArg ReflTransCarrier.mk (laxComma_hom_congr S.w z))
  let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit f' hcond
  have hd_fac : f ≫ d = f' := Cofork.IsColimit.π_desc S.isColimit
  have hd_id : ∀ b : B.base, (d.hom b).val = b := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    exact congrArg ReflTransCarrier.val (laxComma_hom_congr hd_fac a)
  have hmono : Relation.ReflTransGen R (d.hom b₀).val (d.hom b₁).val := d.hom.hom.monotone hb
  rwa [hd_id b₀, hd_id b₁] at hmono

/-- Every regular epimorphism in `LaxCommaPreord X` satisfies the local fiberwise join condition
whenever `X` has local binary meets. -/
theorem laxComma_isRegularEpi_imp_localLUB [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    {f : A ⟶ B} (hf : IsRegularEpi f) (b : B.base) :
    IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  classical
  have hsurj : Function.Surjective f.hom :=
    have : IsRegularEpi f.hom := laxComma_isRegularEpi_imp_preord hf
    preord_isRegularEpi_surjective f.hom
  refine ⟨le_rfl, ?_, fun u hu hub ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (f.le_val a).trans (B.val.monotone ha)
  · let wVal (b' : B.base) : X :=
      if h : b' ≤ b then localMeet hu (B.val.monotone h) else B.val b'
    have hwMono : Monotone wVal := by
      intro b₁ b₂ h₁₂
      dsimp only [wVal]
      split_ifs with h₁ h₂ h₂
      · exact localMeet_mono hu (B.val.monotone h₁) hu (B.val.monotone h₂)
          le_rfl (B.val.monotone h₁₂)
      · exact (localMeet_le_right hu (B.val.monotone h₁)).trans (B.val.monotone h₁₂)
      · exact absurd (h₁₂.trans h₂) h₁
      · exact B.val.monotone h₁₂
    let W : LaxCommaPreord X := ⟨B.base, ⟨wVal, hwMono⟩⟩
    have hf'_le : ∀ a : A.base, A.val a ≤ W.val (f.hom a) := fun a ↦ by
      change A.val a ≤ wVal (f.hom a)
      dsimp only [wVal]
      split_ifs with ha
      · exact le_localMeet hu (B.val.monotone ha) (hub _ ⟨a, ha, rfl⟩) (f.le_val a)
      · exact f.le_val a
    let f' : A ⟶ W := ⟨f.hom, hf'_le⟩
    let S := IsRegularEpi.getStruct f
    have hcond : S.left ≫ f' = S.right ≫ f' :=
      LaxCommaPreord.Hom.ext (Preord.ext fun z ↦ laxComma_hom_congr S.w z)
    let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit f' hcond
    have hd_fac : f ≫ d = f' := Cofork.IsColimit.π_desc S.isColimit
    have hd_b : d.hom b = b := by
      obtain ⟨a, rfl⟩ := hsurj b
      exact laxComma_hom_congr hd_fac a
    have hle : B.val b ≤ W.val b := by
      simpa [hd_b] using d.le_val b
    change B.val b ≤ wVal b at hle
    have hw_eq : wVal b = localMeet hu (B.val.monotone le_rfl) := by
      dsimp only [wVal]
      split_ifs with h
      · rfl
      · exact absurd le_rfl h
    rw [hw_eq] at hle
    exact hle.trans (localMeet_le_left hu (B.val.monotone le_rfl))

/-- A morphism in `LaxCommaPreord X` whose underlying map is a regular epimorphism in `Preord` and
whose weights are global least upper bounds of `{ A.val a | f.hom a ≤ b }` is a regular epimorphism
in `LaxCommaPreord X`. -/
theorem laxComma_isRegularEpi_of_global_isLUB [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) (hOrd : IsRegularEpi f.hom)
    (hLUB : ∀ b : B.base,
      IsLUB { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b)) :
    IsRegularEpi f := by
  obtain ⟨hsurj, hrt⟩ := (preord_isRegularEpi_iff f.hom).mp hOrd
  rw [isRegularEpi_iff_isColimit_kernelPair]
  refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
  · have hfib : ∀ {a₁ a₂ : A.base}, f.hom a₁ = f.hom a₂ → s.π.hom a₁ = s.π.hom a₂ :=
      fun {a₁ a₂} heq ↦ by
        have hc := laxComma_hom_congr s.condition (laxCommaPullbackMk f f a₁ a₂ heq)
        change s.π.hom ((Limits.pullback.fst f f).hom _) =
          s.π.hom ((Limits.pullback.snd f f).hom _) at hc
        rwa [laxCommaPullbackMk_fst, laxCommaPullbackMk_snd] at hc
    let mHom : B.base ⟶ s.pt.base :=
      Preord.ofHom ⟨fun b ↦ s.π.hom (hsurj b).choose, fun b₀ b₁ hle ↦ by
        have hchain := hrt b₀ b₁ hle
        clear hle
        induction hchain with
        | refl => exact le_rfl
        | @tail x y _ hxy ih =>
          obtain ⟨a₀, a₁, ha, hx, hy⟩ := hxy
          refine ih.trans ?_
          dsimp only
          rw [hfib ((hsurj x).choose_spec.trans hx.symm),
            hfib ((hsurj y).choose_spec.trans hy.symm)]
          exact s.π.hom.hom.monotone ha⟩
    have hm_le : ∀ b : B.base, B.val b ≤ s.pt.val (mHom b) := fun b ↦ by
      refine (hLUB b).2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have h1 : A.val a ≤ s.pt.val (s.π.hom a) := s.π.le_val a
      have h2 : s.π.hom a = mHom (f.hom a) :=
        (hfib (hsurj (f.hom a)).choose_spec).symm
      rw [h2] at h1
      exact h1.trans (s.pt.val.monotone (mHom.hom.monotone ha))
    exact ⟨mHom, hm_le⟩
  · apply LaxCommaPreord.Hom.ext
    apply Preord.ext
    intro a
    have hc := laxComma_hom_congr s.condition
      (laxCommaPullbackMk f f (hsurj (f.hom a)).choose a (hsurj (f.hom a)).choose_spec)
    change s.π.hom ((Limits.pullback.fst f f).hom _) =
      s.π.hom ((Limits.pullback.snd f f).hom _) at hc
    rwa [laxCommaPullbackMk_fst, laxCommaPullbackMk_snd] at hc
  · apply LaxCommaPreord.Hom.ext
    apply Preord.ext
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    have hma := laxComma_hom_congr hm a
    have hc := laxComma_hom_congr s.condition
      (laxCommaPullbackMk f f (hsurj (f.hom a)).choose a (hsurj (f.hom a)).choose_spec)
    change s.π.hom ((Limits.pullback.fst f f).hom _) =
      s.π.hom ((Limits.pullback.snd f f).hom _) at hc
    rw [laxCommaPullbackMk_fst, laxCommaPullbackMk_snd] at hc
    exact hma.trans hc.symm

/-- When `X` admits global binary meets, a morphism in `LaxCommaPreord X` is a regular epimorphism
if and only if its underlying map is a regular epimorphism in `Preord` and every `B.val b` is the
local least upper bound of `{ A.val a | f.hom a ≤ b }` in `↓ B.val b`. -/
theorem laxComma_isRegularEpi_iff_of_hasBinaryMeets [HasBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsRegularEpi f ↔
      IsRegularEpi f.hom ∧
        ∀ b : B.base,
          IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  constructor
  · intro hf
    exact ⟨laxComma_isRegularEpi_imp_preord hf, laxComma_isRegularEpi_imp_localLUB hf⟩
  · rintro ⟨hOrd, hLoc⟩
    refine laxComma_isRegularEpi_of_global_isLUB f hOrd fun b ↦
      (hLoc b).isLUB_of_hasBinaryMeets ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (f.le_val a).trans (B.val.monotone ha)

/-- Characterization of pullback-stable regular epimorphisms in `LaxCommaPreord X` for any preorder
`X` with local binary meets: `f` is a pullback-stable regular epimorphism if and only if `f.hom` is
a pullback-stable regular epimorphism in `Preord` and every `w ≤ B.val b` is a global least upper
bound of `{ localMeet w (A.val a) | f.hom a = b }`. -/
theorem laxComma_isStableRegularEpi_iff [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLUB
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  constructor
  · intro hf
    refine ⟨?_, fun b w hw ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · rw [preord_isStableRegularEpi_iff]
      intro b₀ b₁ hb
      let C : LaxCommaPreord X :=
        { base := Preord.of LinearFin2.{u}
          val := ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.val.down),
            fun _ _ h ↦ B.val.monotone (fin2Map_mono hb h)⟩ }
      let g : C ⟶ B :=
        ⟨Preord.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩, fun _ ↦ le_rfl⟩
      let c := LaxCommaPreord.pullbackCone g f
      have hcReg : IsRegularEpi c.fst :=
        (isStableRegularEpi_iff f).mp hf ⟨⟨c.condition⟩, ⟨LaxCommaPreord.isLimitPullbackCone g f⟩⟩
      have : IsRegularEpi c.fst.hom := laxComma_isRegularEpi_imp_preord hcReg
      have hrt := preord_isRegularEpi_reflTransGen c.fst.hom
        (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
      obtain ⟨p₀, p₁, hp, h₀, h₁⟩ := exists_rel_zero_one_of_reflTransGen hrt
      refine ⟨c.snd.hom p₀, c.snd.hom p₁, c.snd.hom.hom.monotone hp, ?_, ?_⟩
      · have hcond : g.hom (c.fst.hom p₀) = f.hom (c.snd.hom p₀) := p₀.2
        rw [h₀] at hcond
        exact hcond.symm
      · have hcond : g.hom (c.fst.hom p₁) = f.hom (c.snd.hom p₁) := p₁.2
        rw [h₁] at hcond
        exact hcond.symm
    · rintro _ ⟨a, ha, rfl⟩
      exact localMeet_le_left hw ((f.le_val a).trans_eq (congrArg B.val ha))
    · let C : LaxCommaPreord X :=
        { base := Preord.of PUnit.{u + 1}
          val := ⟨fun _ ↦ w, fun _ _ _ ↦ le_rfl⟩ }
      let g : C ⟶ B := ⟨Preord.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hw⟩
      let c := LaxCommaPreord.pullbackCone g f
      have hcReg : IsRegularEpi c.fst :=
        (isStableRegularEpi_iff f).mp hf ⟨⟨c.condition⟩, ⟨LaxCommaPreord.isLimitPullbackCone g f⟩⟩
      let W : LaxCommaPreord X :=
        { base := Preord.of PUnit.{u + 1}
          val := ⟨fun _ ↦ u, fun _ _ _ ↦ le_rfl⟩ }
      let e : c.pt ⟶ W :=
        ⟨Preord.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩,
         fun p ↦ (localMeet_mono (g.le_val p.1.1) (p.2 ▸ f.le_val p.1.2)
           hw ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm)) le_rfl le_rfl).trans
           (hu ⟨p.1.2, p.2.symm, rfl⟩)⟩
      let S := IsRegularEpi.getStruct c.fst
      let d : C ⟶ W := Cofork.IsColimit.desc S.isColimit e
        (LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
      exact d.le_val PUnit.unit
  · rintro ⟨hOrd, hLUB⟩
    rw [isStableRegularEpi_iff_forall_pullback_fst]
    intro C g
    let c := LaxCommaPreord.pullbackCone g f
    let eIso := laxCommaPullbackIso g f
    have hcReg : IsRegularEpi c.fst := by
      refine laxComma_isRegularEpi_of_global_isLUB c.fst ?_ fun c₀ ↦ ⟨?_, fun u hu ↦ ?_⟩
      · apply preord_isRegularEpi_of_lift_le
        intro c₀ c₁ hc
        obtain ⟨a₀, a₁, ha, h₀, h₁⟩ :=
          (preord_isStableRegularEpi_iff f.hom).mp hOrd (g.hom c₀) (g.hom c₁)
            (g.hom.hom.monotone hc)
        exact ⟨⟨(c₀, a₀), h₀.symm⟩, ⟨(c₁, a₁), h₁.symm⟩, ⟨hc, ha⟩, rfl, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact (localMeet_le_left (g.le_val p.1.1) (p.2 ▸ f.le_val p.1.2)).trans
          (C.val.monotone hp)
      · refine (hLUB (g.hom c₀) (C.val c₀) (g.le_val c₀)).2 ?_
        rintro _ ⟨a, ha, rfl⟩
        let p : c.pt.base := ⟨(c₀, a), ha.symm⟩
        have hle : localMeet (g.le_val c₀) ((f.le_val a).trans_eq (congrArg B.val ha)) ≤
            c.pt.val p :=
          localMeet_mono (g.le_val c₀) ((f.le_val a).trans_eq (congrArg B.val ha))
            (g.le_val c₀) (ha.symm ▸ f.le_val a) le_rfl le_rfl
        exact hle.trans (hu ⟨p, le_rfl, rfl⟩)
    exact isRegularEpi_of_arrowIso eIso.symm (Iso.refl C)
      (by
        change eIso.inv ≫ Limits.pullback.fst g f = c.fst ≫ 𝟙 C
        rw [comp_id, laxCommaPullbackIso_inv_fst]) hcReg

/-- When `X` admits global binary meets, pullback-stable regular epimorphisms in `LaxCommaPreord X`
are characterized by `IsStableRegularEpi f.hom` together with the local join condition. -/
theorem laxComma_isStableRegularEpi_iff_of_hasBinaryMeets [HasBinaryMeets X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [laxComma_isStableRegularEpi_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun b ↦ forall_congr' fun w ↦
    forall_congr' fun hw ↦ ?_
  refine ⟨fun h ↦ IsLUB.isLocalLUB h hw, fun h ↦ h.isLUB_of_hasBinaryMeets ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact localMeet_le_bound hw ((f.le_val a).trans_eq (congrArg B.val ha))

/-- A morphism in `LaxCommaPreord X` is a pullback-stable regular epimorphism if and only if its
images under the forgetful functors to `Preord` and `FormalCoproduct X` are pullback-stable regular
epimorphisms. -/
theorem laxComma_isStableRegularEpi_iff_preord_and_fam [HasLocalBinaryMeets X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧ IsStableRegularEpi ((laxCommaToFam X).map f) := by
  rw [laxComma_isStableRegularEpi_iff, formalCoproduct_isStableRegularEpi_iff]
  constructor
  · rintro ⟨hOrd, hLUB⟩
    have hSurj : Function.Surjective f.hom := fun b ↦
      let ⟨a, _, _, ha, _⟩ := (preord_isStableRegularEpi_iff f.hom).mp hOrd b b le_rfl
      ⟨a, ha⟩
    exact ⟨hOrd, hSurj, hLUB⟩
  · rintro ⟨hOrd, _, hLUB⟩
    exact ⟨hOrd, hLUB⟩

end RegularAndStableEpi

section DescentInLaxComma

universe u
variable {X : Type u} [Preorder X]

/-- Exact characterization of descent morphisms in `LaxCommaPreord X` for any preorder `X` with
local binary meets: `f` is a descent morphism if and only if `f.hom` is a descent morphism in
`Preord` and every `w ≤ B.val b` is a local least upper bound in `↓ B.val b` of
`{ localMeet w (A.val a) | f.hom a = b }`. -/
theorem laxComma_isDescent_iff [HasLocalBinaryMeets X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsDescent f ↔
      IsDescent f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [isDescent_iff_slice_coequalizer f]
  constructor
  · intro hSlice
    have hsurj : Function.Surjective f.hom := fun b ↦ by
      by_contra hnot
      let X₀_obj : LaxCommaPreord X :=
        ⟨Preord.of (ULift.{u} PUnit), ⟨fun _ ↦ B.val b, fun _ _ _ ↦ le_rfl⟩⟩
      let X₀ : Over B :=
        Over.mk (⟨Preord.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ le_rfl⟩ : X₀_obj ⟶ B)
      let W_obj : LaxCommaPreord X :=
        ⟨Preord.of DiscreteFin2.{u}, ⟨fun _ ↦ B.val b, fun _ _ _ ↦ le_rfl⟩⟩
      let W : Over B :=
        Over.mk (⟨Preord.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ le_rfl⟩ : W_obj ⟶ B)
      let u₀ : X₀ ⟶ W := Over.homMk
        ⟨Preord.ofHom ⟨fun _ ↦ ⟨⟨0⟩⟩, fun _ _ _ ↦ rfl⟩, fun _ ↦ le_rfl⟩
        (LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
      let u₁ : X₀ ⟶ W := Over.homMk
        ⟨Preord.ofHom ⟨fun _ ↦ ⟨⟨1⟩⟩, fun _ _ _ ↦ rfl⟩, fun _ ↦ le_rfl⟩
        (LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
      have heq : (Over.mapPullbackAdj f).counit.app X₀ ≫ u₁ =
          (Over.mapPullbackAdj f).counit.app X₀ ≫ u₀ :=
        Over.OverMorphism.ext (LaxCommaPreord.Hom.ext (Preord.ext fun w ↦ by
          exfalso
          exact hnot ⟨(Limits.pullback.snd X₀.hom f).hom w,
            (laxCommaPullback_cond X₀.hom f w).symm⟩))
      obtain ⟨_, _, huniq⟩ := hSlice X₀ W ((Over.mapPullbackAdj f).counit.app X₀ ≫ u₀)
        (fun _ _ _ h ↦ by rw [← assoc, h, assoc])
      have hu : u₀ = u₁ := (huniq u₀ rfl).trans (huniq u₁ heq).symm
      have h01 := laxComma_hom_congr (congrArg Over.Hom.left hu) ⟨PUnit.unit⟩
      change (⟨⟨0⟩⟩ : DiscreteFin2.{u}) = ⟨⟨1⟩⟩ at h01
      exact absurd (congrArg (fun x : DiscreteFin2.{u} ↦ x.val.down) h01) (by decide)
    refine ⟨(preord_isDescent_iff f.hom).mpr ?_, fun b w hw ↦ ⟨hw, ?_, fun u hub hu ↦ ?_⟩⟩
    · intro b₀ b₁ hb
      by_contra hno
      let Y_obj : LaxCommaPreord X :=
        { base := Preord.of LinearFin2.{u}
          val := ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.val.down),
            fun _ _ h ↦ B.val.monotone (fin2Map_mono hb h)⟩ }
      let Y : Over B := Over.mk
        (⟨Preord.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩,
          fun _ ↦ le_rfl⟩ : Y_obj ⟶ B)
      let W_obj : LaxCommaPreord X :=
        { base := Preord.of DiscreteFin2.{u}
          val := ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.val.down),
            fun x₁ x₂ h ↦ by
              have hval : x₁.val = x₂.val := h
              dsimp only; rw [hval]⟩ }
      let W : Over B := Over.mk
        (⟨Preord.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.val.down,
          fun x₁ x₂ h ↦ by
            have hval : x₁.val = x₂.val := h
            dsimp only; rw [hval]⟩, fun _ ↦ le_rfl⟩ : W_obj ⟶ B)
      have hε : ((Over.mapPullbackAdj f).counit.app Y).left = Limits.pullback.fst Y.hom f := by
        rw [Over.mapPullbackAdj_counit_app]; rfl
      have he_mono : Monotone (fun w : (Limits.pullback Y.hom f).base ↦
          (⟨((Limits.pullback.fst Y.hom f).hom w).val⟩ : DiscreteFin2.{u})) := by
        intro w₁ w₂ hw
        have hfst : ((Limits.pullback.fst Y.hom f).hom w₁).val.down ≤
            ((Limits.pullback.fst Y.hom f).hom w₂).val.down :=
          (Limits.pullback.fst Y.hom f).hom.hom.monotone hw
        have hsnd := (Limits.pullback.snd Y.hom f).hom.hom.monotone hw
        change ((Limits.pullback.fst Y.hom f).hom w₁).val =
          ((Limits.pullback.fst Y.hom f).hom w₂).val
        rcases h₁ : ((Limits.pullback.fst Y.hom f).hom w₁).val with ⟨i₁⟩
        rcases h₂ : ((Limits.pullback.fst Y.hom f).hom w₂).val with ⟨i₂⟩
        rw [h₁, h₂] at hfst
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exfalso
          refine hno ⟨(Limits.pullback.snd Y.hom f).hom w₁,
            (Limits.pullback.snd Y.hom f).hom w₂, hsnd, ?_, ?_⟩
          · have hc := (laxCommaPullback_cond Y.hom f w₁).symm
            change f.hom _ = fin2Map b₀ b₁ ((Limits.pullback.fst Y.hom f).hom w₁).val.down at hc
            rw [h₁] at hc; exact hc
          · have hc := (laxCommaPullback_cond Y.hom f w₂).symm
            change f.hom _ = fin2Map b₀ b₁ ((Limits.pullback.fst Y.hom f).hom w₂).val.down at hc
            rw [h₂] at hc; exact hc
        · exact absurd hfst (by decide)
        · rfl
      let e : (Over.map f).obj ((Over.pullback f).obj Y) ⟶ W :=
        Over.homMk
          ⟨Preord.ofHom ⟨fun w ↦ ⟨((Limits.pullback.fst Y.hom f).hom w).val⟩, he_mono⟩,
           fun w ↦ (Limits.pullback.fst Y.hom f).le_val w⟩
          (LaxCommaPreord.Hom.ext (Preord.ext fun w ↦ laxCommaPullback_cond Y.hom f w))
      obtain ⟨u, hu, _⟩ := hSlice Y W e (fun Z g₁ g₂ hg ↦ by
        apply Over.OverMorphism.ext
        apply LaxCommaPreord.Hom.ext
        apply Preord.ext
        intro z
        have hgz := laxComma_hom_congr (congrArg Over.Hom.left hg) z
        change ((Over.mapPullbackAdj f).counit.app Y).left.hom (g₁.left.hom z) =
          ((Over.mapPullbackAdj f).counit.app Y).left.hom (g₂.left.hom z) at hgz
        rw [hε] at hgz
        change (⟨((Limits.pullback.fst Y.hom f).hom (g₁.left.hom z)).val⟩ : DiscreteFin2.{u}) =
          ⟨((Limits.pullback.fst Y.hom f).hom (g₂.left.hom z)).val⟩
        rw [hgz])
      obtain ⟨a₀, ha₀⟩ := hsurj b₀
      obtain ⟨a₁, ha₁⟩ := hsurj b₁
      have hu_eq : ∀ w : (Limits.pullback Y.hom f).base,
          u.left.hom ((Limits.pullback.fst Y.hom f).hom w) =
            ⟨((Limits.pullback.fst Y.hom f).hom w).val⟩ := fun w ↦ by
        have hw := laxComma_hom_congr (congrArg Over.Hom.left hu) w
        change u.left.hom (((Over.mapPullbackAdj f).counit.app Y).left.hom w) = _ at hw
        rwa [hε] at hw
      have hu0 : u.left.hom ⟨⟨0⟩⟩ = ⟨⟨0⟩⟩ := by
        have h := hu_eq (laxCommaPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm)
        have hfst0 : (Limits.pullback.fst Y.hom f).hom
            (laxCommaPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm) = ⟨⟨0⟩⟩ :=
          laxCommaPullbackMk_fst Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm
        rwa [hfst0] at h
      have hu1 : u.left.hom ⟨⟨1⟩⟩ = ⟨⟨1⟩⟩ := by
        have h := hu_eq (laxCommaPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm)
        have hfst1 : (Limits.pullback.fst Y.hom f).hom
            (laxCommaPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm) = ⟨⟨1⟩⟩ :=
          laxCommaPullbackMk_fst Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm
        rwa [hfst1] at h
      have hle : u.left.hom ⟨⟨0⟩⟩ ≤ u.left.hom ⟨⟨1⟩⟩ :=
        u.left.hom.hom.monotone (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
      rw [hu0, hu1] at hle
      exact absurd (congrArg ULift.down hle) (by decide)
    · rintro _ ⟨a, ha, rfl⟩
      exact localMeet_le_left hw ((f.le_val a).trans_eq (congrArg B.val ha))
    · let X₀_obj : LaxCommaPreord X :=
        ⟨Preord.of PUnit.{u + 1}, ⟨fun _ ↦ w, fun _ _ _ ↦ le_rfl⟩⟩
      let g : X₀_obj ⟶ B := ⟨Preord.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hw⟩
      let X₀ : Over B := Over.mk g
      let W_obj : LaxCommaPreord X :=
        ⟨Preord.of PUnit.{u + 1}, ⟨fun _ ↦ u, fun _ _ _ ↦ le_rfl⟩⟩
      let W : Over B :=
        Over.mk (⟨Preord.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hub⟩ : W_obj ⟶ B)
      let c := LaxCommaPreord.pullbackCone g f
      let e_c : c.pt ⟶ W_obj :=
        ⟨Preord.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩,
         fun p ↦ (localMeet_mono (g.le_val p.1.1) (p.2 ▸ f.le_val p.1.2)
           hw ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm)) le_rfl le_rfl).trans
           (hu _ ⟨p.1.2, p.2.symm, rfl⟩)⟩
      let e : (Over.map f).obj ((Over.pullback f).obj X₀) ⟶ W :=
        Over.homMk ((laxCommaPullbackIso g f).hom ≫ e_c)
          (LaxCommaPreord.Hom.ext (Preord.ext fun q ↦ laxCommaPullback_cond g f q))
      obtain ⟨m, _, _⟩ := hSlice X₀ W e (fun _ _ _ _ ↦
        Over.OverMorphism.ext (LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl)))
      exact m.left.le_val PUnit.unit
  · rintro ⟨hDescOrd, hJoin⟩ X₀ W e he
    have hLift := (preord_isDescent_iff f.hom).mp hDescOrd
    have hSurj : Function.Surjective f.hom := fun b ↦
      let ⟨a, _, _, ha, _⟩ := hLift b b le_rfl
      ⟨a, ha⟩
    let c := LaxCommaPreord.pullbackCone X₀.hom f
    let eIso := laxCommaPullbackIso X₀.hom f
    let e_c : c.pt ⟶ W.left := eIso.inv ≫ e.left
    have he_c_w : e_c ≫ W.hom = c.fst ≫ X₀.hom := by
      dsimp only [e_c]
      rw [assoc, Over.w e]
      change eIso.inv ≫ Limits.pullback.snd X₀.hom f ≫ f = c.fst ≫ X₀.hom
      rw [← Limits.pullback.condition, ← assoc, laxCommaPullbackIso_inv_fst]
    let idx (z : X₀.left.base) : W.left.base :=
      e_c.hom ⟨(z, (hSurj (X₀.hom.hom z)).choose), (hSurj (X₀.hom.hom z)).choose_spec.symm⟩
    have hidx (z : X₀.left.base) (a : A.base) (ha : f.hom a = X₀.hom.hom z) :
        e_c.hom ⟨(z, a), ha.symm⟩ = idx z := by
      let p₀ : c.pt.base :=
        ⟨(z, (hSurj (X₀.hom.hom z)).choose), (hSurj (X₀.hom.hom z)).choose_spec.symm⟩
      let p₁ : c.pt.base := ⟨(z, a), ha.symm⟩
      let Qobj : LaxCommaPreord X :=
        ⟨Preord.of PUnit.{u + 1},
          ⟨fun _ ↦ localMeet (c.fst.le_val p₁) (c.fst.le_val p₀), fun _ _ _ ↦ le_rfl⟩⟩
      let v₁ : Qobj ⟶ c.pt :=
        ⟨Preord.ofHom ⟨fun _ ↦ p₁, fun _ _ _ ↦ le_rfl⟩,
          fun _ ↦ localMeet_le_left (c.fst.le_val p₁) (c.fst.le_val p₀)⟩
      let v₂ : Qobj ⟶ c.pt :=
        ⟨Preord.ofHom ⟨fun _ ↦ p₀, fun _ _ _ ↦ le_rfl⟩,
          fun _ ↦ localMeet_le_right (c.fst.le_val p₁) (c.fst.le_val p₀)⟩
      let Q : Over B := Over.mk (v₁ ≫ c.fst ≫ X₀.hom)
      let g₁ : Q ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) :=
        Over.homMk (v₁ ≫ eIso.inv) (by
          change (v₁ ≫ eIso.inv) ≫ Limits.pullback.snd X₀.hom f ≫ f = v₁ ≫ c.fst ≫ X₀.hom
          rw [assoc, ← Limits.pullback.condition, ← assoc eIso.inv, laxCommaPullbackIso_inv_fst])
      let g₂ : Q ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) :=
        Over.homMk (v₂ ≫ eIso.inv) (by
          change (v₂ ≫ eIso.inv) ≫ Limits.pullback.snd X₀.hom f ≫ f = v₁ ≫ c.fst ≫ X₀.hom
          rw [assoc, ← Limits.pullback.condition, ← assoc eIso.inv, laxCommaPullbackIso_inv_fst]
          exact LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
      have hg : g₁ ≫ (Over.mapPullbackAdj f).counit.app X₀ =
          g₂ ≫ (Over.mapPullbackAdj f).counit.app X₀ :=
        Over.OverMorphism.ext (by
          change (v₁ ≫ eIso.inv) ≫ Limits.pullback.fst X₀.hom f =
            (v₂ ≫ eIso.inv) ≫ Limits.pullback.fst X₀.hom f
          rw [assoc, assoc, laxCommaPullbackIso_inv_fst]
          exact LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
      exact laxComma_hom_congr (congrArg Over.Hom.left (he Q g₁ g₂ hg)) PUnit.unit
    have hidx_mono : Monotone idx := by
      intro z₀ z₁ hz
      obtain ⟨a₀, a₁, ha, h₀, h₁⟩ :=
        hLift (X₀.hom.hom z₀) (X₀.hom.hom z₁) (X₀.hom.hom.hom.monotone hz)
      rw [← hidx z₀ a₀ h₀, ← hidx z₁ a₁ h₁]
      exact e_c.hom.hom.monotone (show (⟨(z₀, a₀), h₀.symm⟩ : c.pt.base) ≤ ⟨(z₁, a₁), h₁.symm⟩
        from ⟨hz, ha⟩)
    have hidx_w (z : X₀.left.base) : W.hom.hom (idx z) = X₀.hom.hom z :=
      laxComma_hom_congr he_c_w
        ⟨(z, (hSurj (X₀.hom.hom z)).choose), (hSurj (X₀.hom.hom z)).choose_spec.symm⟩
    let u_left : X₀.left ⟶ W.left :=
      ⟨Preord.ofHom ⟨idx, hidx_mono⟩, fun z ↦ by
        have hw : X₀.left.val z ≤ B.val (X₀.hom.hom z) := X₀.hom.le_val z
        have huk : W.left.val (idx z) ≤ B.val (X₀.hom.hom z) :=
          (W.hom.le_val (idx z)).trans_eq (congrArg B.val (hidx_w z))
        refine (hJoin (X₀.hom.hom z) (X₀.left.val z) hw).2.2 (W.left.val (idx z)) huk ?_
        rintro _ ⟨a, ha, rfl⟩
        let p₁ : c.pt.base := ⟨(z, a), ha.symm⟩
        have hle₁ : localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) ≤ c.pt.val p₁ :=
          localMeet_mono hw ((f.le_val a).trans_eq (congrArg B.val ha))
            (X₀.hom.le_val z) (ha.symm ▸ f.le_val a) le_rfl le_rfl
        have hle₂ : c.pt.val p₁ ≤ W.left.val (idx z) :=
          (e_c.le_val p₁).trans_eq (congrArg W.left.val (hidx z a ha))
        exact hle₁.trans hle₂⟩
    let u : X₀ ⟶ W := Over.homMk u_left (LaxCommaPreord.Hom.ext (Preord.ext hidx_w))
    refine ⟨u, Over.OverMorphism.ext ?_,
      fun u' hu' ↦ Over.OverMorphism.ext (LaxCommaPreord.Hom.ext (Preord.ext fun z ↦ ?_))⟩
    · refine (cancel_epi eIso.inv).mp ?_
      change eIso.inv ≫ Limits.pullback.fst X₀.hom f ≫ u_left = e_c
      rw [← assoc, laxCommaPullbackIso_inv_fst]
      exact LaxCommaPreord.Hom.ext (Preord.ext fun p ↦ (hidx p.1.1 p.1.2 p.2.symm).symm)
    · have h1 : c.fst ≫ u'.left = e_c := by
        rw [← laxCommaPullbackIso_inv_fst, assoc]
        exact eIso.inv ≫= congrArg Over.Hom.left hu'
      exact laxComma_hom_congr h1
        ⟨(z, (hSurj (X₀.hom.hom z)).choose), (hSurj (X₀.hom.hom z)).choose_spec.symm⟩

/-- A morphism in `LaxCommaPreord X` is a descent morphism if and only if its images under the
forgetful functors to `Preord` and `FormalCoproduct X` are descent morphisms. -/
theorem laxComma_isDescent_iff_preord_and_fam [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsDescent f ↔ IsDescent f.hom ∧ IsDescent ((laxCommaToFam X).map f) := by
  rw [laxComma_isDescent_iff, formalCoproduct_isDescent_iff]
  constructor
  · rintro ⟨hOrd, hJoin⟩
    have hSurj : Function.Surjective f.hom := fun b ↦
      let ⟨a, _, _, ha, _⟩ := (preord_isDescent_iff f.hom).mp hOrd b b le_rfl
      ⟨a, ha⟩
    exact ⟨hOrd, hSurj, hJoin⟩
  · rintro ⟨hOrd, _, hJoin⟩
    exact ⟨hOrd, hJoin⟩

/-- When `X` admits global binary meets, descent morphisms and pullback-stable regular epimorphisms
coincide in `LaxCommaPreord X`. -/
theorem laxComma_isDescent_iff_isStableRegularEpi [HasBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsDescent f ↔ IsStableRegularEpi f := by
  rw [laxComma_isDescent_iff, laxComma_isStableRegularEpi_iff_of_hasBinaryMeets,
    preord_isDescent_iff_isStableRegularEpi]

/-- The forgetful functor `laxCommaToPreord X : LaxCommaPreord X ⥤ Preord` preserves descent
morphisms. -/
theorem laxCommaToPreord_preserves_isDescent [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    {f : A ⟶ B} (hf : IsDescent f) :
    IsDescent ((laxCommaToPreord X).map f) :=
  ((laxComma_isDescent_iff_preord_and_fam f).mp hf).1

/-- The forgetful functor `laxCommaToFam X : LaxCommaPreord X ⥤ FormalCoproduct X` preserves descent
morphisms. -/
theorem laxCommaToFam_preserves_isDescent [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    {f : A ⟶ B} (hf : IsDescent f) :
    IsDescent ((laxCommaToFam X).map f) :=
  ((laxComma_isDescent_iff_preord_and_fam f).mp hf).2

end DescentInLaxComma

section FiniteFrameHelper

/-- Every finite distributive lattice with top and bottom is an `Order.Frame` for its given partial
order. -/
private noncomputable def frameOfFiniteDistribLattice {α : Type*} [Fintype α]
    [instD : DistribLattice α] [BoundedOrder α] :
    { hF : Order.Frame α // hF.toPartialOrder = instD.toPartialOrder } := by
  classical
  let sSupFn : Set α → α := fun S ↦ (Finset.univ.filter (· ∈ S)).sup id
  let sInfFn : Set α → α := fun S ↦ (Finset.univ.filter (· ∈ S)).inf id
  let instCL : CompleteLattice α :=
    { (inferInstance : DistribLattice α), (inferInstance : BoundedOrder α) with
      sSup := sSupFn
      isLUB_sSup := fun S ↦
        ⟨fun a ha ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
         fun u hu ↦ Finset.sup_le fun a ha ↦ hu (Finset.mem_filter.mp ha).2⟩
      sInf := sInfFn
      isGLB_sInf := fun S ↦
        ⟨fun a ha ↦ Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
         fun u hu ↦ Finset.le_inf fun a ha ↦ hu (Finset.mem_filter.mp ha).2⟩ }
  let hF : Order.Frame α :=
    @Order.Frame.ofMinimalAxioms α instCL
      { inf_sSup_le_iSup_inf := fun a S ↦ by
          let : CompleteLattice α := instCL
          change a ⊓ (Finset.univ.filter (· ∈ S)).sup id ≤ ⨆ b ∈ S, a ⊓ b
          have hdist : ∀ t : Finset α, a ⊓ t.sup id = t.sup (fun b ↦ a ⊓ b) := fun t ↦ by
            induction t using Finset.induction_on with
            | empty => simp
            | @insert x t hx ih =>
              simp only [Finset.sup_insert, id_eq, inf_sup_left, ih]
          rw [hdist]
          refine Finset.sup_le fun b hb ↦ ?_
          exact le_iSup₂_of_le (α := α) (f := fun b (_ : b ∈ S) ↦ a ⊓ b) b
            (Finset.mem_filter.mp hb).2 le_rfl }
  exact ⟨hF, rfl⟩

end FiniteFrameHelper

section ErratumTwoFive

/-- Five-element locally-frame poset with bottom element and no global binary meet of `x` and `v`:
`bot ≤ _`, `a ≤ x, v`, `b ≤ x, v`, with `x` and `v` incomparable. -/
inductive ErratumTwoFivePoset : Type
  | bot
  | a
  | b
  | x
  | v
  deriving DecidableEq

instance instPartialOrderErratumTwoFivePoset : PartialOrder ErratumTwoFivePoset where
  le p q :=
    match p, q with
    | .bot, _ => True
    | .a, .a | .a, .x | .a, .v => True
    | .b, .b | .b, .x | .b, .v => True
    | .x, .x => True
    | .v, .v => True
    | _, _ => False
  le_refl p := by cases p <;> trivial
  le_trans p q r := by cases p <;> cases q <;> cases r <;> simp
  le_antisymm p q := by cases p <;> cases q <;> simp

instance instDecidableRelLeErratumTwoFivePoset :
    DecidableRel (· ≤ · : ErratumTwoFivePoset → ErratumTwoFivePoset → Prop) :=
  fun p q ↦ by cases p <;> cases q <;> first | exact isTrue trivial | exact isFalse id

instance instOrderBotErratumTwoFivePoset : OrderBot ErratumTwoFivePoset where
  bot := .bot
  bot_le p := by cases p <;> trivial

private def erratumTwoFiveSup (z p q : ErratumTwoFivePoset) : ErratumTwoFivePoset :=
  match p, q with
  | .bot, r | r, .bot => r
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => z
  | .x, _ | _, .x => .x
  | .v, _ | _, .v => .v

private def erratumTwoFiveInf (p q : ErratumTwoFivePoset) : ErratumTwoFivePoset :=
  match p, q with
  | .bot, _ | _, .bot => .bot
  | .a, .a | .a, .x | .x, .a | .a, .v | .v, .a => .a
  | .b, .b | .b, .x | .x, .b | .b, .v | .v, .b => .b
  | .x, .x => .x
  | .v, .v => .v
  | _, _ => .bot

private instance instFintypeErratumTwoFivePoset : Fintype ErratumTwoFivePoset where
  elems := {.bot, .a, .b, .x, .v}
  complete p := by cases p <;> simp

instance instIsLocallyFrameErratumTwoFivePoset : IsLocallyFrame ErratumTwoFivePoset where
  iic_frame z := by
    have hsup_mem : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → erratumTwoFiveSup z p q ≤ z := by decide
    have hinf_mem : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → erratumTwoFiveInf p q ≤ z := by decide
    have hle_sup_l : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → p ≤ erratumTwoFiveSup z p q := by decide
    have hle_sup_r : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → q ≤ erratumTwoFiveSup z p q := by decide
    have hsup_le : ∀ z p q r : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → r ≤ z → p ≤ r → q ≤ r → erratumTwoFiveSup z p q ≤ r := by decide
    have hinf_le_l : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → erratumTwoFiveInf p q ≤ p := by decide
    have hinf_le_r : ∀ z p q : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → erratumTwoFiveInf p q ≤ q := by decide
    have hle_inf : ∀ z p q r : ErratumTwoFivePoset,
        p ≤ z → q ≤ z → r ≤ z → p ≤ q → p ≤ r → p ≤ erratumTwoFiveInf q r := by decide
    have hdist : ∀ z p q r : ErratumTwoFivePoset, p ≤ z → q ≤ z → r ≤ z →
        erratumTwoFiveInf (erratumTwoFiveSup z p q) (erratumTwoFiveSup z p r) ≤
          erratumTwoFiveSup z p (erratumTwoFiveInf q r) := by decide
    let instDL : DistribLattice (Set.Iic z) :=
      { (inferInstance : PartialOrder (Set.Iic z)) with
        sup := fun p q ↦ ⟨erratumTwoFiveSup z p.1 q.1, hsup_mem z p.1 q.1 p.2 q.2⟩
        le_sup_left := fun p q ↦ hle_sup_l z p.1 q.1 p.2 q.2
        le_sup_right := fun p q ↦ hle_sup_r z p.1 q.1 p.2 q.2
        sup_le := fun p q r hp hq ↦ hsup_le z p.1 q.1 r.1 p.2 q.2 r.2 hp hq
        inf := fun p q ↦ ⟨erratumTwoFiveInf p.1 q.1, hinf_mem z p.1 q.1 p.2 q.2⟩
        inf_le_left := fun p q ↦ hinf_le_l z p.1 q.1 p.2 q.2
        inf_le_right := fun p q ↦ hinf_le_r z p.1 q.1 p.2 q.2
        le_inf := fun p q r hq hr ↦ hle_inf z p.1 q.1 r.1 p.2 q.2 r.2 hq hr
        le_sup_inf := fun p q r ↦ hdist z p.1 q.1 r.1 p.2 q.2 r.2 }
    let instBO : BoundedOrder (Set.Iic z) :=
      { top := ⟨z, Set.mem_Iic.mpr le_rfl⟩
        le_top := fun p ↦ p.2
        bot := ⟨.bot, trivial⟩
        bot_le := fun _ ↦ trivial }
    let ⟨hF, hord⟩ := @frameOfFiniteDistribLattice (Set.Iic z) _ instDL instBO
    exact ⟨hF, hord⟩

private inductive TwoDiscPts : Type
  | p0
  | p1
  deriving DecidableEq

private instance : PartialOrder TwoDiscPts where
  le p q := p = q
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private def twoFiveVal : TwoDiscPts → ErratumTwoFivePoset
  | .p0 => .a
  | .p1 => .b

private lemma twoFiveVal_mono : Monotone twoFiveVal := by
  intro p q h; cases h; exact le_rfl

private lemma twoFiveVal_le_x (p : TwoDiscPts) : twoFiveVal p ≤ ErratumTwoFivePoset.x := by
  cases p <;> trivial

private lemma twoFiveVal_le_v (p : TwoDiscPts) : twoFiveVal p ≤ ErratumTwoFivePoset.v := by
  cases p <;> trivial

private lemma isLocalLUB_twoFive_x :
    IsLocalLUB ErratumTwoFivePoset.x
      { z : ErratumTwoFivePoset | ∃ p : TwoDiscPts, z = twoFiveVal p }
      ErratumTwoFivePoset.x := by
  refine ⟨le_rfl, ?_, fun u hux hu ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩; exact twoFiveVal_le_x p
  · have ha : ErratumTwoFivePoset.a ≤ u := hu _ ⟨.p0, rfl⟩
    have hb : ErratumTwoFivePoset.b ≤ u := hu _ ⟨.p1, rfl⟩
    cases u <;> simp_all [LE.le]

private lemma isLocalLUB_twoFive_meet (w : ErratumTwoFivePoset) (hw : w ≤ .x) :
    IsLocalLUB ErratumTwoFivePoset.x
      { z : ErratumTwoFivePoset | ∃ p : TwoDiscPts,
        z = localMeet hw (twoFiveVal_le_x p) } w := by
  refine ⟨hw, ?_, fun u hux hu ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩; exact localMeet_le_left hw (twoFiveVal_le_x p)
  · have ha : localMeet hw (twoFiveVal_le_x .p0) ≤ u := hu _ ⟨.p0, rfl⟩
    have hb : localMeet hw (twoFiveVal_le_x .p1) ≤ u := hu _ ⟨.p1, rfl⟩
    have hwa : ErratumTwoFivePoset.a ≤ w → ErratumTwoFivePoset.a ≤ u := fun h ↦
      (le_localMeet hw (twoFiveVal_le_x .p0) h le_rfl).trans ha
    have hwb : ErratumTwoFivePoset.b ≤ w → ErratumTwoFivePoset.b ≤ u := fun h ↦
      (le_localMeet hw (twoFiveVal_le_x .p1) h le_rfl).trans hb
    cases w
    · exact trivial
    · exact hwa trivial
    · exact hwb trivial
    · have hau : ErratumTwoFivePoset.a ≤ u := hwa trivial
      have hbu : ErratumTwoFivePoset.b ≤ u := hwb trivial
      cases u <;> simp_all [LE.le]
    · exact False.elim hw

/-- On the locally-frame poset `ErratumTwoFivePoset`, there is a morphism `f : A ⟶ B` in
`LaxCommaPreord ErratumTwoFivePoset` that is a descent morphism, has a pullback-stable regular
epimorphism as its underlying map in `Preord`, and satisfies both local-join conditions, yet is
neither a regular epimorphism nor a pullback-stable regular epimorphism. -/
theorem not_isRegularEpi_erratumTwoFive :
    ∃ (A B : LaxCommaPreord ErratumTwoFivePoset) (f : A ⟶ B),
      IsDescent f ∧
      IsStableRegularEpi f.hom ∧
      (∀ b : B.base,
        IsLocalLUB (B.val b) { z : ErratumTwoFivePoset | ∃ a : A.base, f.hom a ≤ b ∧ z = A.val a }
          (B.val b)) ∧
      (∀ (b : B.base) (w : ErratumTwoFivePoset) (hw : w ≤ B.val b),
        IsLocalLUB (B.val b)
          { z : ErratumTwoFivePoset | ∃ (a : A.base) (ha : f.hom a = b),
            z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w) ∧
      ¬ IsRegularEpi f ∧
      ¬ IsStableRegularEpi f := by
  let A : LaxCommaPreord ErratumTwoFivePoset :=
    ⟨Preord.of TwoDiscPts, ⟨twoFiveVal, twoFiveVal_mono⟩⟩
  let B : LaxCommaPreord ErratumTwoFivePoset :=
    ⟨Preord.of PUnit, ⟨fun _ ↦ .x, fun _ _ _ ↦ le_rfl⟩⟩
  let f : A ⟶ B := ⟨Preord.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, twoFiveVal_le_x⟩
  have hOrd : IsStableRegularEpi f.hom :=
    (preord_isStableRegularEpi_iff f.hom).mpr fun _ _ _ ↦ ⟨.p0, .p0, le_rfl, rfl, rfl⟩
  have hLoc1 : ∀ b : B.base,
      IsLocalLUB (B.val b) { z : ErratumTwoFivePoset | ∃ a : A.base, f.hom a ≤ b ∧ z = A.val a }
        (B.val b) := fun ⟨⟩ ↦ by
    convert isLocalLUB_twoFive_x using 1; ext z; simp [A, f]
  have hLoc2 : ∀ (b : B.base) (w : ErratumTwoFivePoset) (hw : w ≤ B.val b),
      IsLocalLUB (B.val b)
        { z : ErratumTwoFivePoset | ∃ (a : A.base) (ha : f.hom a = b),
          z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := fun ⟨⟩ w hw ↦ by
    have h := isLocalLUB_twoFive_meet w hw
    refine ⟨h.1, ?_, fun u hux hu ↦ h.2.2 u hux ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact localMeet_le_left hw _
    · rintro _ ⟨p, rfl⟩
      exact (localMeet_mono hw (twoFiveVal_le_x p) hw _ le_rfl le_rfl).trans (hu _ ⟨p, rfl, rfl⟩)
  have hDesc : IsDescent f :=
    (laxComma_isDescent_iff f).mpr ⟨(preord_isDescent_iff_isStableRegularEpi f.hom).mpr hOrd, hLoc2⟩
  have hNotReg : ¬ IsRegularEpi f := by
    intro hReg
    let W : LaxCommaPreord ErratumTwoFivePoset :=
      ⟨Preord.of PUnit, ⟨fun _ ↦ .v, fun _ _ _ ↦ le_rfl⟩⟩
    let e : A ⟶ W := ⟨Preord.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, twoFiveVal_le_v⟩
    let S := IsRegularEpi.getStruct f
    let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit e
      (LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦ rfl))
    exact d.le_val PUnit.unit
  exact ⟨A, B, f, hDesc, hOrd, hLoc1, hLoc2, hNotReg, fun hStab ↦ hNotReg hStab.isRegularEpi⟩

/-- The same counterexample on `ErratumTwoFivePoset` in the antisymmetric lax comma category
`LaxCommaPartOrd ErratumTwoFivePoset`: `f.hom` is a pullback-stable regular epimorphism in
`PartOrd` and both local-join conditions hold, yet `f` is not a regular epimorphism. -/
theorem not_isRegularEpi_partOrd_erratumTwoFive :
    ∃ (A B : LaxCommaPartOrd ErratumTwoFivePoset) (f : A ⟶ B),
      IsStableRegularEpi f.hom ∧
      (∀ b : B.base,
        IsLocalLUB (B.val b) { z : ErratumTwoFivePoset | ∃ a : A.base, f.hom a ≤ b ∧ z = A.val a }
          (B.val b)) ∧
      (∀ (b : B.base) (w : ErratumTwoFivePoset) (hw : w ≤ B.val b),
        IsLocalLUB (B.val b)
          { z : ErratumTwoFivePoset | ∃ (a : A.base) (ha : f.hom a = b),
            z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w) ∧
      ¬ IsRegularEpi f ∧
      ¬ IsStableRegularEpi f := by
  let A : LaxCommaPartOrd ErratumTwoFivePoset :=
    ⟨PartOrd.of TwoDiscPts, ⟨twoFiveVal, twoFiveVal_mono⟩⟩
  let B : LaxCommaPartOrd ErratumTwoFivePoset :=
    ⟨PartOrd.of PUnit, ⟨fun _ ↦ .x, fun _ _ _ ↦ le_rfl⟩⟩
  let f : A ⟶ B := ⟨PartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, twoFiveVal_le_x⟩
  have hOrd : IsStableRegularEpi f.hom :=
    (partOrd_isStableRegularEpi_iff f.hom).mpr fun _ _ _ ↦ ⟨.p0, .p0, le_rfl, rfl, rfl⟩
  have hLoc1 : ∀ b : B.base,
      IsLocalLUB (B.val b) { z : ErratumTwoFivePoset | ∃ a : A.base, f.hom a ≤ b ∧ z = A.val a }
        (B.val b) := fun ⟨⟩ ↦ by
    convert isLocalLUB_twoFive_x using 1; ext z; simp [A, f]
  have hLoc2 : ∀ (b : B.base) (w : ErratumTwoFivePoset) (hw : w ≤ B.val b),
      IsLocalLUB (B.val b)
        { z : ErratumTwoFivePoset | ∃ (a : A.base) (ha : f.hom a = b),
          z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := fun ⟨⟩ w hw ↦ by
    have h := isLocalLUB_twoFive_meet w hw
    refine ⟨h.1, ?_, fun u hux hu ↦ h.2.2 u hux ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact localMeet_le_left hw _
    · rintro _ ⟨p, rfl⟩
      exact (localMeet_mono hw (twoFiveVal_le_x p) hw _ le_rfl le_rfl).trans (hu _ ⟨p, rfl, rfl⟩)
  have hNotReg : ¬ IsRegularEpi f := by
    intro hReg
    let W : LaxCommaPartOrd ErratumTwoFivePoset :=
      ⟨PartOrd.of PUnit, ⟨fun _ ↦ .v, fun _ _ _ ↦ le_rfl⟩⟩
    let e : A ⟶ W := ⟨PartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, twoFiveVal_le_v⟩
    let S := IsRegularEpi.getStruct f
    let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit e
      (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ rfl))
    exact d.le_val PUnit.unit
  exact ⟨A, B, f, hOrd, hLoc1, hLoc2, hNotReg, fun hStab ↦ hNotReg hStab.isRegularEpi⟩

/-- In `FormalCoproduct ErratumTwoFivePoset`, the image of the counterexample under
`laxCommaToFam` is a descent morphism yet not a regular epimorphism (and hence not a
pullback-stable regular epimorphism). -/
theorem not_isRegularEpi_formalCoproduct_erratumTwoFive :
    ∃ (A B : LaxCommaPreord ErratumTwoFivePoset) (f : A ⟶ B),
      IsDescent ((laxCommaToFam ErratumTwoFivePoset).map f) ∧
      ¬ IsRegularEpi ((laxCommaToFam ErratumTwoFivePoset).map f) ∧
      ¬ IsStableRegularEpi ((laxCommaToFam ErratumTwoFivePoset).map f) := by
  let A : LaxCommaPreord ErratumTwoFivePoset :=
    ⟨Preord.of TwoDiscPts, ⟨twoFiveVal, twoFiveVal_mono⟩⟩
  let B : LaxCommaPreord ErratumTwoFivePoset :=
    ⟨Preord.of PUnit, ⟨fun _ ↦ .x, fun _ _ _ ↦ le_rfl⟩⟩
  let f : A ⟶ B := ⟨Preord.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, twoFiveVal_le_x⟩
  let ff := (laxCommaToFam ErratumTwoFivePoset).map f
  have hDesc : IsDescent ff := by
    rw [formalCoproduct_isDescent_iff]
    refine ⟨fun _ ↦ ⟨.p0, rfl⟩, fun ⟨⟩ w hw ↦ ?_⟩
    have h := isLocalLUB_twoFive_meet w hw
    refine ⟨h.1, ?_, fun u hux hu ↦ h.2.2 u hux ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact localMeet_le_left hw _
    · rintro _ ⟨p, rfl⟩
      exact (localMeet_mono hw (twoFiveVal_le_x p) hw _ le_rfl le_rfl).trans (hu _ ⟨p, rfl, rfl⟩)
  have hNotReg : ¬ IsRegularEpi ff := by
    intro hReg
    let W : FormalCoproduct.{0} ErratumTwoFivePoset := ⟨PUnit, fun _ ↦ .v⟩
    let e : (laxCommaToFam ErratumTwoFivePoset).obj A ⟶ W :=
      ⟨fun _ ↦ PUnit.unit, fun p ↦ homOfLE (twoFiveVal_le_v p)⟩
    let S := IsRegularEpi.getStruct ff
    let d : (laxCommaToFam ErratumTwoFivePoset).obj B ⟶ W :=
      Cofork.IsColimit.desc S.isColimit e
        (FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _)
    exact leOfHom (d.φ PUnit.unit)
  exact ⟨A, B, f, hDesc, hNotReg, fun hStab ↦ hNotReg hStab.isRegularEpi⟩

end ErratumTwoFive

section ErratumTwoSix

/-- Six-element locally-frame poset with bottom element: `bot ≤ _`, `a, b ≤ x, v, w`, `x ≤ w`,
with `v` incomparable to both `x` and `w`. -/
inductive ErratumTwoSixPoset : Type
  | bot
  | a
  | b
  | x
  | v
  | w
  deriving DecidableEq

instance instPartialOrderErratumTwoSixPoset : PartialOrder ErratumTwoSixPoset where
  le p q :=
    match p, q with
    | .bot, _ => True
    | .a, .a | .a, .x | .a, .v | .a, .w => True
    | .b, .b | .b, .x | .b, .v | .b, .w => True
    | .x, .x | .x, .w => True
    | .v, .v => True
    | .w, .w => True
    | _, _ => False
  le_refl p := by cases p <;> trivial
  le_trans p q r := by cases p <;> cases q <;> cases r <;> simp
  le_antisymm p q := by cases p <;> cases q <;> simp

instance instDecidableRelLeErratumTwoSixPoset :
    DecidableRel (· ≤ · : ErratumTwoSixPoset → ErratumTwoSixPoset → Prop) :=
  fun p q ↦ by cases p <;> cases q <;> first | exact isTrue trivial | exact isFalse id

instance instOrderBotErratumTwoSixPoset : OrderBot ErratumTwoSixPoset where
  bot := .bot
  bot_le p := by cases p <;> trivial

private def erratumTwoSixSup (z p q : ErratumTwoSixPoset) : ErratumTwoSixPoset :=
  match p, q with
  | .bot, r | r, .bot => r
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => if z = .v then .v else .x
  | .x, .a | .a, .x | .x, .b | .b, .x | .x, .x => .x
  | .v, _ | _, .v => .v
  | .w, _ | _, .w => .w

private def erratumTwoSixInf (p q : ErratumTwoSixPoset) : ErratumTwoSixPoset :=
  match p, q with
  | .bot, _ | _, .bot => .bot
  | .a, .a | .a, .x | .x, .a | .a, .v | .v, .a | .a, .w | .w, .a => .a
  | .b, .b | .b, .x | .x, .b | .b, .v | .v, .b | .b, .w | .w, .b => .b
  | .x, .x | .x, .w | .w, .x => .x
  | .v, .v => .v
  | .w, .w => .w
  | _, _ => .bot

private instance instFintypeErratumTwoSixPoset : Fintype ErratumTwoSixPoset where
  elems := {.bot, .a, .b, .x, .v, .w}
  complete p := by cases p <;> simp

instance instIsLocallyFrameErratumTwoSixPoset : IsLocallyFrame ErratumTwoSixPoset where
  iic_frame z := by
    have hsup_mem : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → erratumTwoSixSup z p q ≤ z := by decide
    have hinf_mem : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → erratumTwoSixInf p q ≤ z := by decide
    have hle_sup_l : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → p ≤ erratumTwoSixSup z p q := by decide
    have hle_sup_r : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → q ≤ erratumTwoSixSup z p q := by decide
    have hsup_le : ∀ z p q r : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → r ≤ z → p ≤ r → q ≤ r → erratumTwoSixSup z p q ≤ r := by decide
    have hinf_le_l : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → erratumTwoSixInf p q ≤ p := by decide
    have hinf_le_r : ∀ z p q : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → erratumTwoSixInf p q ≤ q := by decide
    have hle_inf : ∀ z p q r : ErratumTwoSixPoset,
        p ≤ z → q ≤ z → r ≤ z → p ≤ q → p ≤ r → p ≤ erratumTwoSixInf q r := by decide
    have hdist : ∀ z p q r : ErratumTwoSixPoset, p ≤ z → q ≤ z → r ≤ z →
        erratumTwoSixInf (erratumTwoSixSup z p q) (erratumTwoSixSup z p r) ≤
          erratumTwoSixSup z p (erratumTwoSixInf q r) := by decide
    let instDL : DistribLattice (Set.Iic z) :=
      { (inferInstance : PartialOrder (Set.Iic z)) with
        sup := fun p q ↦ ⟨erratumTwoSixSup z p.1 q.1, hsup_mem z p.1 q.1 p.2 q.2⟩
        le_sup_left := fun p q ↦ hle_sup_l z p.1 q.1 p.2 q.2
        le_sup_right := fun p q ↦ hle_sup_r z p.1 q.1 p.2 q.2
        sup_le := fun p q r hp hq ↦ hsup_le z p.1 q.1 r.1 p.2 q.2 r.2 hp hq
        inf := fun p q ↦ ⟨erratumTwoSixInf p.1 q.1, hinf_mem z p.1 q.1 p.2 q.2⟩
        inf_le_left := fun p q ↦ hinf_le_l z p.1 q.1 p.2 q.2
        inf_le_right := fun p q ↦ hinf_le_r z p.1 q.1 p.2 q.2
        le_inf := fun p q r hq hr ↦ hle_inf z p.1 q.1 r.1 p.2 q.2 r.2 hq hr
        le_sup_inf := fun p q r ↦ hdist z p.1 q.1 r.1 p.2 q.2 r.2 }
    let instBO : BoundedOrder (Set.Iic z) :=
      { top := ⟨z, Set.mem_Iic.mpr le_rfl⟩
        le_top := fun p ↦ p.2
        bot := ⟨.bot, trivial⟩
        bot_le := fun _ ↦ trivial }
    let ⟨hF, hord⟩ := @frameOfFiniteDistribLattice (Set.Iic z) _ instDL instBO
    exact ⟨hF, hord⟩

private inductive ThreeVee : Type
  | a0
  | b0
  | c1
  deriving DecidableEq

private instance : PartialOrder ThreeVee where
  le p q :=
    match p, q with
    | .a0, .a0 | .a0, .c1 | .b0, .b0 | .b0, .c1 | .c1, .c1 => True
    | _, _ => False
  le_refl p := by cases p <;> trivial
  le_trans p q r := by cases p <;> cases q <;> cases r <;> simp
  le_antisymm p q := by cases p <;> cases q <;> simp

private def twoSixAVal : ThreeVee → ErratumTwoSixPoset
  | .a0 => .a
  | .b0 => .b
  | .c1 => .w

private def twoSixBVal : Fin 2 → ErratumTwoSixPoset
  | ⟨0, _⟩ => .x
  | ⟨1, _⟩ => .w

private def twoSixMap : ThreeVee → Fin 2
  | .a0 => 0
  | .b0 => 0
  | .c1 => 1

private lemma twoSixAVal_mono : Monotone twoSixAVal := by
  intro p q h; cases p <;> cases q <;> first | exact trivial | exact False.elim h

private lemma twoSixBVal_mono : Monotone twoSixBVal := by
  intro p q h; fin_cases p <;> fin_cases q <;> first | exact trivial | exact absurd h (by decide)

private lemma twoSixMap_mono : Monotone twoSixMap := by
  intro p q h; cases p <;> cases q <;> first | exact le_rfl | decide | exact False.elim h

private lemma twoSix_le_val (p : ThreeVee) : twoSixAVal p ≤ twoSixBVal (twoSixMap p) := by
  cases p <;> trivial

private lemma twoSix_x_le_of_ab_le_w {u v' : ErratumTwoSixPoset}
    (ha : ErratumTwoSixPoset.a ≤ u) (hb : ErratumTwoSixPoset.b ≤ u)
    (hw : ErratumTwoSixPoset.w ≤ v') (huv : u ≤ v') : ErratumTwoSixPoset.x ≤ u := by
  cases u <;> cases v' <;> simp_all [LE.le]

private noncomputable def laxCommaPartOrdPullbackMk.{u} {X : Type u} [PartialOrder X]
    [HasLocalBinaryMeets X] {A B C : LaxCommaPartOrd X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) : (Limits.pullback f g).base :=
  (limit.isoLimitCone ⟨LaxCommaPartOrd.pullbackCone f g,
    LaxCommaPartOrd.isLimitPullbackCone f g⟩).inv.hom ⟨(a, c), h⟩

private lemma laxCommaPartOrdPullbackMk_fst.{u} {X : Type u} [PartialOrder X]
    [HasLocalBinaryMeets X] {A B C : LaxCommaPartOrd X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) :
    (Limits.pullback.fst f g).hom (laxCommaPartOrdPullbackMk f g a c h) = a :=
  congrFun (congrArg (fun k : (LaxCommaPartOrd.pullbackCone f g).pt.base ⟶ A.base ↦
    (k : (LaxCommaPartOrd.pullbackCone f g).pt.base → A.base))
    (congrArg LaxCommaPartOrd.Hom.hom (limit.isoLimitCone_inv_π
      ⟨LaxCommaPartOrd.pullbackCone f g, LaxCommaPartOrd.isLimitPullbackCone f g⟩
      WalkingCospan.left))) ⟨(a, c), h⟩

private lemma laxCommaPartOrdPullbackMk_snd.{u} {X : Type u} [PartialOrder X]
    [HasLocalBinaryMeets X] {A B C : LaxCommaPartOrd X} (f : A ⟶ B) (g : C ⟶ B)
    (a : A.base) (c : C.base) (h : f.hom a = g.hom c) :
    (Limits.pullback.snd f g).hom (laxCommaPartOrdPullbackMk f g a c h) = c :=
  congrFun (congrArg (fun k : (LaxCommaPartOrd.pullbackCone f g).pt.base ⟶ C.base ↦
    (k : (LaxCommaPartOrd.pullbackCone f g).pt.base → C.base))
    (congrArg LaxCommaPartOrd.Hom.hom (limit.isoLimitCone_inv_π
      ⟨LaxCommaPartOrd.pullbackCone f g, LaxCommaPartOrd.isLimitPullbackCone f g⟩
      WalkingCospan.right))) ⟨(a, c), h⟩

/-- On the locally-frame poset `ErratumTwoSixPoset`, there is a morphism `f : A ⟶ B` in
`LaxCommaPartOrd ErratumTwoSixPoset` that is a regular epimorphism in both
`LaxCommaPartOrd ErratumTwoSixPoset` and `LaxCommaPreord ErratumTwoSixPoset`, yet at `b = 0` the
weight `B.val 0 = x` fails to be a global least upper bound of `{ A.val a | f.hom a ≤ 0 }`. -/
theorem isRegularEpi_erratumTwoSix_no_global_lub :
    ∃ (A B : LaxCommaPartOrd ErratumTwoSixPoset) (f : A ⟶ B) (b : B.base),
      IsRegularEpi f ∧
      IsRegularEpi ((laxCommaPartOrdToPreord ErratumTwoSixPoset).map f) ∧
      ¬ IsLUB
        { z : ErratumTwoSixPoset | ∃ a : A.base, f.hom a ≤ b ∧ z = A.val a } (B.val b) := by
  let A : LaxCommaPartOrd ErratumTwoSixPoset := ⟨PartOrd.of ThreeVee, ⟨twoSixAVal, twoSixAVal_mono⟩⟩
  let B : LaxCommaPartOrd ErratumTwoSixPoset := ⟨PartOrd.of (Fin 2), ⟨twoSixBVal, twoSixBVal_mono⟩⟩
  let f : A ⟶ B := ⟨PartOrd.ofHom ⟨twoSixMap, twoSixMap_mono⟩, twoSix_le_val⟩
  have hRegPartOrd : IsRegularEpi f := by
    rw [isRegularEpi_iff_isColimit_kernelPair]
    have hfab : ∀ (s : Cofork (Limits.pullback.fst f f) (Limits.pullback.snd f f)),
        s.π.hom (ThreeVee.a0 : A.base) = s.π.hom (ThreeVee.b0 : A.base) := fun s ↦ by
      let p := laxCommaPartOrdPullbackMk f f (ThreeVee.a0 : A.base) (ThreeVee.b0 : A.base) rfl
      have hc : s.π.hom ((Limits.pullback.fst f f).hom p) =
          s.π.hom ((Limits.pullback.snd f f).hom p) :=
        congrFun (congrArg (fun k : (Limits.pullback f f).base ⟶ s.pt.base ↦
          (k : (Limits.pullback f f).base → s.pt.base))
          (congrArg LaxCommaPartOrd.Hom.hom s.condition)) p
      have h1 : (Limits.pullback.fst f f).hom p = (ThreeVee.a0 : A.base) :=
        laxCommaPartOrdPullbackMk_fst f f (ThreeVee.a0 : A.base) (ThreeVee.b0 : A.base) rfl
      have h2 : (Limits.pullback.snd f f).hom p = (ThreeVee.b0 : A.base) :=
        laxCommaPartOrdPullbackMk_snd f f (ThreeVee.a0 : A.base) (ThreeVee.b0 : A.base) rfl
      rwa [h1, h2] at hc
    refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
    · have hab := hfab s
      let mFun : Fin 2 → s.pt.base
        | ⟨0, _⟩ => s.π.hom (ThreeVee.a0 : A.base)
        | ⟨1, _⟩ => s.π.hom (ThreeVee.c1 : A.base)
      have hmMono : Monotone mFun := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact s.π.hom.hom.monotone (show (ThreeVee.a0 : ThreeVee) ≤ .c1 from trivial)
        · exact absurd hij (by decide)
        · exact le_rfl
      have hmLe : ∀ i : B.base, B.val i ≤ s.pt.val (mFun i) := by
        rintro ⟨i, hi⟩
        match i, hi with
        | 0, _ =>
          have hb_le : ErratumTwoSixPoset.b ≤ s.pt.val (s.π.hom (ThreeVee.a0 : A.base)) := by
            rw [hab]; exact s.π.le_val (ThreeVee.b0 : A.base)
          exact twoSix_x_le_of_ab_le_w (s.π.le_val (ThreeVee.a0 : A.base)) hb_le
            (s.π.le_val (ThreeVee.c1 : A.base))
            (s.pt.val.monotone (s.π.hom.hom.monotone
              (show (ThreeVee.a0 : ThreeVee) ≤ .c1 from trivial)))
        | 1, _ => exact s.π.le_val (ThreeVee.c1 : A.base)
      exact ⟨PartOrd.ofHom ⟨mFun, hmMono⟩, hmLe⟩
    · apply LaxCommaPartOrd.Hom.ext; apply PartOrd.ext; intro p
      cases p
      · rfl
      · exact hfab s
      · rfl
    · apply LaxCommaPartOrd.Hom.ext; apply PartOrd.ext
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        exact congrFun (congrArg (fun k : A.base ⟶ s.pt.base ↦ (k : A.base → s.pt.base))
          (congrArg LaxCommaPartOrd.Hom.hom hm)) (ThreeVee.a0 : A.base)
      | 1, _ =>
        exact congrFun (congrArg (fun k : A.base ⟶ s.pt.base ↦ (k : A.base → s.pt.base))
          (congrArg LaxCommaPartOrd.Hom.hom hm)) (ThreeVee.c1 : A.base)
  have hRegPreord : IsRegularEpi ((laxCommaPartOrdToPreord ErratumTwoSixPoset).map f) := by
    let f' := (laxCommaPartOrdToPreord ErratumTwoSixPoset).map f
    rw [isRegularEpi_iff_isColimit_kernelPair]
    let pa0 : ((laxCommaPartOrdToPreord ErratumTwoSixPoset).obj A).base := ThreeVee.a0
    let pb0 : ((laxCommaPartOrdToPreord ErratumTwoSixPoset).obj A).base := ThreeVee.b0
    let pc1 : ((laxCommaPartOrdToPreord ErratumTwoSixPoset).obj A).base := ThreeVee.c1
    have hfab : ∀ (s : Cofork (Limits.pullback.fst f' f') (Limits.pullback.snd f' f')),
        s.π.hom pa0 = s.π.hom pb0 := fun s ↦ by
      let p := laxCommaPullbackMk f' f' pa0 pb0 rfl
      have hc : s.π.hom ((Limits.pullback.fst f' f').hom p) =
          s.π.hom ((Limits.pullback.snd f' f').hom p) :=
        laxComma_hom_congr s.condition p
      have h1 : (Limits.pullback.fst f' f').hom p = pa0 := laxCommaPullbackMk_fst f' f' pa0 pb0 rfl
      have h2 : (Limits.pullback.snd f' f').hom p = pb0 := laxCommaPullbackMk_snd f' f' pa0 pb0 rfl
      rwa [h1, h2] at hc
    refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
    · have hab := hfab s
      let mFun : Fin 2 → s.pt.base
        | ⟨0, _⟩ => s.π.hom pa0
        | ⟨1, _⟩ => s.π.hom pc1
      have hmMono : Monotone mFun := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact s.π.hom.hom.monotone (show (ThreeVee.a0 : ThreeVee) ≤ .c1 from trivial)
        · exact absurd hij (by decide)
        · exact le_rfl
      have hmLe : ∀ i : ((laxCommaPartOrdToPreord ErratumTwoSixPoset).obj B).base,
          ((laxCommaPartOrdToPreord ErratumTwoSixPoset).obj B).val i ≤ s.pt.val (mFun i) := by
        rintro ⟨i, hi⟩
        match i, hi with
        | 0, _ =>
          have hb_le : ErratumTwoSixPoset.b ≤ s.pt.val (s.π.hom pa0) := by
            rw [hab]; exact s.π.le_val pb0
          exact twoSix_x_le_of_ab_le_w (s.π.le_val pa0) hb_le (s.π.le_val pc1)
            (s.pt.val.monotone (s.π.hom.hom.monotone
              (show (ThreeVee.a0 : ThreeVee) ≤ .c1 from trivial)))
        | 1, _ => exact s.π.le_val pc1
      exact ⟨Preord.ofHom ⟨mFun, hmMono⟩, hmLe⟩
    · apply LaxCommaPreord.Hom.ext; apply Preord.ext; intro p
      cases p
      · rfl
      · exact hfab s
      · rfl
    · apply LaxCommaPreord.Hom.ext; apply Preord.ext
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact laxComma_hom_congr hm pa0
      | 1, _ => exact laxComma_hom_congr hm pc1
  have hNotLUB : ¬ IsLUB
      { z : ErratumTwoSixPoset | ∃ a : A.base, f.hom a ≤ (0 : Fin 2) ∧ z = A.val a }
      (B.val (0 : Fin 2)) := by
    intro hLUB
    have hv_ub : ErratumTwoSixPoset.v ∈ upperBounds
        { z : ErratumTwoSixPoset | ∃ a : A.base, f.hom a ≤ (0 : Fin 2) ∧ z = A.val a } := by
      rintro _ ⟨p, hp, rfl⟩
      cases p
      · trivial
      · trivial
      · exact absurd hp (by decide)
    exact hLUB.2 hv_ub
  exact ⟨A, B, f, (0 : Fin 2), hRegPartOrd, hRegPreord, hNotLUB⟩

end ErratumTwoSix

end Papers.arxiv_2407_08573
