module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.MultiringCategory
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Localization.Linear

import Mathlib.CategoryTheory.Simple

/-!
# Preliminaries on Serre Subcategories, Quotient Categories, and Multiring Categories

This module formalizes Section 2 of Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a
Multiring Category* (`arXiv:2403.06244`), on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_06244.isSerreClass_iff_exact`: Lemma 2.2 characterizing a nonempty full
  replete subcategory as a Serre subcategory via exact sequences `X' ⟶ X ⟶ X''`.
* `Papers.arxiv_2403_06244.SerreQuot`, `Papers.arxiv_2403_06244.canonFunctor`, and
  `Papers.arxiv_2403_06244.serreQuotAbelian`: Definition 2.3 realizing the Gabriel quotient
  category `A / C` via `P.isoModSerre.Localization` and its abelian structure.
* `Papers.arxiv_2403_06244.GabrielRoof`, `Papers.arxiv_2403_06244.GabrielRoof.eval`,
  `Papers.arxiv_2403_06244.exists_gabrielRoof`, and
  `Papers.arxiv_2403_06244.gabrielRoof_eq_iff`: Gabriel's direct-system representation
  `Hom_{A/C}(M, N) = lim_{M', N'} Hom_A(M', N / N')` for any Serre localization `T : A ⥤ D`.
* `Papers.arxiv_2403_06244.map_eq_zero_iff`, `Papers.arxiv_2403_06244.mono_map_iff`,
  `Papers.arxiv_2403_06244.epi_map_iff`, `Papers.arxiv_2403_06244.isIso_map_iff`,
  `Papers.arxiv_2403_06244.isZero_obj_iff`: Lemma 2.4 (Gabriel's Lemma 2) characterizing zero
  morphisms, monomorphisms, epimorphisms, isomorphisms, and zero objects in `A / C`.

The canonical carriers for Definitions 2.1, 2.5, 2.6, and 2.8 are imported directly from `Mathlib`
and `PaperLib.CategoryTheory.Monoidal.MultiringCategory`:
* Definition 2.1: `CategoryTheory.ObjectProperty.IsSerreClass`
* Definition 2.5: `CategoryTheory.IsLocallyFiniteLinearAbelian`
* Definition 2.6: `CategoryTheory.IsMultiringCategory`, `CategoryTheory.IsRingCategory`,
  `CategoryTheory.IsMultitensorCategory`, `CategoryTheory.IsTensorCategory`
* Definition 2.8: `CategoryTheory.ObjectProperty.IsTwoSidedSerreTensorIdeal`
-/

public section

universe v u v' u'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty ZeroObject

section SerreCharacterization

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **Lemma 2.2** (`main.tex:294-296`): A nonempty full subcategory `P : ObjectProperty A` of an
abelian category `A` is a Serre subcategory if and only if for every exact sequence
`X' ⟶ X ⟶ X''` in `A` with `X', X'' ∈ P`, we also have `X ∈ P`. -/
theorem isSerreClass_iff_exact (P : ObjectProperty A) (hne : ∃ X : A, P X) :
    P.IsSerreClass ↔ ∀ (S : ShortComplex A), S.Exact → P S.X₁ → P S.X₃ → P S.X₂ := by
  constructor
  · intro hP S hS h₁ h₃
    exact P.prop_X₂_of_exact hS h₁ h₃
  · intro h
    obtain ⟨X, hX⟩ := hne
    have hzero : P (0 : A) := by
      let S : ShortComplex A := ShortComplex.mk (0 : X ⟶ 0) (0 : 0 ⟶ X) (by simp)
      have hS : S.Exact := ShortComplex.exact_of_isZero_X₂ S (isZero_zero A)
      exact h S hS hX hX
    have hCZ : P.ContainsZero := ⟨0, isZero_zero A, hzero⟩
    have hSub : P.IsClosedUnderSubobjects :=
      { prop_of_mono := fun {X₁ X₂} i hi h₂ ↦ by
          let S : ShortComplex A := ShortComplex.mk (0 : (0 : A) ⟶ X₁) i (by simp)
          have hS : S.Exact := (S.exact_iff_mono rfl).mpr hi
          exact h S hS hzero h₂ }
    have hQuot : P.IsClosedUnderQuotients :=
      { prop_of_epi := fun {X₁ X₂} p hp h₁ ↦ by
          let S : ShortComplex A := ShortComplex.mk p (0 : X₂ ⟶ (0 : A)) (by simp)
          have hS : S.Exact := (S.exact_iff_epi rfl).mpr hp
          exact h S hS h₁ hzero }
    have hExt : P.IsClosedUnderExtensions :=
      { prop_X₂_of_shortExact := fun {S} hS h₁ h₃ ↦ h S hS.exact h₁ h₃ }
    exact {}

end SerreCharacterization

section GabrielQuotient

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **Definition 2.3** (`main.tex:300-310`): The canonical Gabriel quotient category `A / P` of an
abelian category `A` by a Serre subcategory `P`, realized as the localization
`P.isoModSerre.Localization`. -/
abbrev SerreQuot (P : ObjectProperty A) [P.IsSerreClass] :=
  P.isoModSerre.Localization

/-- The canonical localization functor `T : A ⥤ A / P` to the Gabriel quotient category. -/
abbrev canonFunctor (P : ObjectProperty A) [P.IsSerreClass] : A ⥤ SerreQuot P :=
  P.isoModSerre.Q

/-- The canonical abelian category structure on the Gabriel quotient `SerreQuot P`. -/
@[instance_reducible]
noncomputable def serreQuotAbelian (P : ObjectProperty A) [P.IsSerreClass] :
    Abelian (SerreQuot P) :=
  SerreClassLocalization.abelian P.isoModSerre.Q P

/-- A Gabriel direct-system representative of a morphism `M ⟶ N` in `A / P` (Definition 2.3,
`main.tex:306-312`): a subobject inclusion `incl : sub ⟶ M` with `cokernel incl ∈ P`, a quotient
projection `proj : N ⟶ quot` with `kernel proj ∈ P`, and a morphism `hom : sub ⟶ quot` in `A`. -/
structure GabrielRoof (P : ObjectProperty A) [P.IsSerreClass] (M N : A) where
  /-- Domain subobject `M' ↪ M`. -/
  sub : A
  /-- Inclusion morphism `M' ⟶ M`. -/
  incl : sub ⟶ M
  /-- The inclusion is a monomorphism. -/
  mono_incl : Mono incl
  /-- The cokernel `M / M'` lies in `P`. -/
  cokernel_incl_mem : P (cokernel incl)
  /-- Codomain quotient `N ↠ Q`. -/
  quot : A
  /-- Projection morphism `N ⟶ Q`. -/
  proj : N ⟶ quot
  /-- The projection is an epimorphism. -/
  epi_proj : Epi proj
  /-- The kernel of `N ⟶ Q` lies in `P`. -/
  kernel_proj_mem : P (kernel proj)
  /-- Representative morphism `M' ⟶ Q` in `A`. -/
  hom : sub ⟶ quot

variable {P : ObjectProperty A} [P.IsSerreClass]

/-- The inclusion leg of a `GabrielRoof` belongs to `P.isoModSerre`. -/
theorem GabrielRoof.isoModSerre_incl {M N : A} (r : GabrielRoof P M N) :
    P.isoModSerre r.incl :=
  have : Mono r.incl := r.mono_incl
  P.isoModSerre_of_mono r.incl ((P.epiModSerre_iff r.incl).mpr r.cokernel_incl_mem)

/-- The projection leg of a `GabrielRoof` belongs to `P.isoModSerre`. -/
theorem GabrielRoof.isoModSerre_proj {M N : A} (r : GabrielRoof P M N) :
    P.isoModSerre r.proj :=
  have : Epi r.proj := r.epi_proj
  P.isoModSerre_of_epi r.proj ((P.monoModSerre_iff r.proj).mpr r.kernel_proj_mem)

/-- The trivial Gabriel roof representing a morphism `f : M ⟶ N` in `A`. -/
def GabrielRoof.ofHom (P : ObjectProperty A) [P.IsSerreClass] {M N : A} (f : M ⟶ N) :
    GabrielRoof P M N where
  sub := M
  incl := 𝟙 M
  mono_incl := inferInstance
  cokernel_incl_mem := P.prop_of_isZero (isZero_cokernel_of_epi (𝟙 M))
  quot := N
  proj := 𝟙 N
  epi_proj := inferInstance
  kernel_proj_mem := P.prop_of_isZero (isZero_kernel_of_mono (𝟙 N))
  hom := f

variable {D : Type u'} [Category.{v'} D]

/-- Evaluate a Gabriel roof `r : GabrielRoof P M N` to a morphism `T.obj M ⟶ T.obj N` in any
Serre localization `T : A ⥤ D`, namely `(T.map r.incl)⁻¹ ≫ T.map r.hom ≫ (T.map r.proj)⁻¹`. -/
noncomputable def GabrielRoof.eval (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    {M N : A} (r : GabrielRoof P M N) : T.obj M ⟶ T.obj N :=
  have : IsIso (T.map r.incl) := Localization.inverts T P.isoModSerre r.incl r.isoModSerre_incl
  have : IsIso (T.map r.proj) := Localization.inverts T P.isoModSerre r.proj r.isoModSerre_proj
  inv (T.map r.incl) ≫ T.map r.hom ≫ inv (T.map r.proj)

/-- Unapplied definitional formula for `GabrielRoof.eval`. -/
theorem GabrielRoof.eval_def (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    {M N : A} (r : GabrielRoof P M N) :
    r.eval T =
      have : IsIso (T.map r.incl) :=
        Localization.inverts T P.isoModSerre r.incl r.isoModSerre_incl
      have : IsIso (T.map r.proj) :=
        Localization.inverts T P.isoModSerre r.proj r.isoModSerre_proj
      inv (T.map r.incl) ≫ T.map r.hom ≫ inv (T.map r.proj) := by
  unfold GabrielRoof.eval
  rfl

/-- Characteristic equation of `GabrielRoof.eval`:
`T.map r.incl ≫ r.eval T ≫ T.map r.proj = T.map r.hom`. -/
@[reassoc (attr := simp)]
theorem GabrielRoof.map_incl_comp_eval_comp_map_proj (T : A ⥤ D)
    [T.IsLocalization P.isoModSerre] {M N : A} (r : GabrielRoof P M N) :
    T.map r.incl ≫ r.eval T ≫ T.map r.proj = T.map r.hom := by
  have : IsIso (T.map r.incl) := Localization.inverts T P.isoModSerre r.incl r.isoModSerre_incl
  have : IsIso (T.map r.proj) := Localization.inverts T P.isoModSerre r.proj r.isoModSerre_proj
  rw [GabrielRoof.eval_def]
  simp [Category.assoc]

/-- Evaluating `GabrielRoof.ofHom P f` yields `T.map f`. -/
@[simp]
theorem GabrielRoof.eval_ofHom (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    {M N : A} (f : M ⟶ N) :
    (GabrielRoof.ofHom P f).eval T = T.map f := by
  rw [GabrielRoof.eval_def]
  simp [GabrielRoof.ofHom]

/-- Every morphism `φ : T.obj M ⟶ T.obj N` in a Serre localization `T : A ⥤ D` is represented by
a Gabriel roof `r : GabrielRoof P M N` (`main.tex:306-312`). -/
theorem exists_gabrielRoof (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    [Preadditive D] [T.Additive] {M N : A} (φ : T.obj M ⟶ T.obj N) :
    ∃ r : GabrielRoof P M N, r.eval T = φ := by
  obtain ⟨ψ, rfl⟩ := Localization.exists_rightFraction (L := T) (W := P.isoModSerre) φ
  have hker : P (kernel ψ.s) := (P.monoModSerre_iff ψ.s).mp ((P.isoModSerre_iff ψ.s).mp ψ.hs).1
  have hcok : P (cokernel ψ.s) := (P.epiModSerre_iff ψ.s).mp ((P.isoModSerre_iff ψ.s).mp ψ.hs).2
  have himg_iso : P.isoModSerre (Abelian.image.ι ψ.s) :=
    ObjectProperty.epiModSerre.isoModSerre_image_ι ((P.epiModSerre_iff ψ.s).mpr hcok)
  have hcok_img : P (cokernel (Abelian.image.ι ψ.s)) :=
    (P.epiModSerre_iff _).mp ((P.isoModSerre_iff _).mp himg_iso).2
  let u : kernel ψ.s ⟶ N := kernel.ι ψ.s ≫ ψ.f
  have himg_u : P (Abelian.image u) := P.prop_of_epi (Abelian.factorThruImage u) hker
  have hker_proj : P (kernel (cokernel.π u)) := himg_u
  have hcond : kernel.ι ψ.s ≫ (ψ.f ≫ cokernel.π u) = 0 := by
    rw [← Category.assoc]
    exact cokernel.condition u
  let desc : Abelian.coimage ψ.s ⟶ cokernel u :=
    cokernel.desc (kernel.ι ψ.s) (ψ.f ≫ cokernel.π u) hcond
  let hom' : Abelian.image ψ.s ⟶ cokernel u :=
    inv (Abelian.coimageImageComparison ψ.s) ≫ desc
  have hfac : Abelian.factorThruImage ψ.s ≫ hom' = ψ.f ≫ cokernel.π u := by
    have hci : Abelian.factorThruImage ψ.s =
        Abelian.coimage.π ψ.s ≫ Abelian.coimageImageComparison ψ.s := by
      apply (cancel_mono (Abelian.image.ι ψ.s)).mp
      rw [Abelian.image.fac, Category.assoc, Abelian.coimage_image_factorisation]
    rw [hci, Category.assoc, IsIso.hom_inv_id_assoc]
    exact cokernel.π_desc (kernel.ι ψ.s) (ψ.f ≫ cokernel.π u) hcond
  let r : GabrielRoof P M N :=
    { sub := Abelian.image ψ.s
      incl := Abelian.image.ι ψ.s
      mono_incl := inferInstance
      cokernel_incl_mem := hcok_img
      quot := cokernel u
      proj := cokernel.π u
      epi_proj := inferInstance
      kernel_proj_mem := hker_proj
      hom := hom' }
  refine ⟨r, ?_⟩
  have : IsIso (T.map r.incl) := Localization.inverts T P.isoModSerre r.incl r.isoModSerre_incl
  have : IsIso (T.map r.proj) := Localization.inverts T P.isoModSerre r.proj r.isoModSerre_proj
  have : T.PreservesEpimorphisms := SerreClassLocalization.preservesEpimorphisms T P
  have : Epi (T.map (Abelian.factorThruImage ψ.s)) := inferInstance
  apply (cancel_epi (T.map (Abelian.factorThruImage ψ.s) ≫ T.map r.incl)).mp
  apply (cancel_mono (T.map r.proj)).mp
  have hs_fac : Abelian.factorThruImage ψ.s ≫ r.incl = ψ.s := Abelian.image.fac ψ.s
  calc
    ((T.map (Abelian.factorThruImage ψ.s) ≫ T.map r.incl) ≫ r.eval T) ≫ T.map r.proj
        = T.map (Abelian.factorThruImage ψ.s) ≫
            (T.map r.incl ≫ r.eval T ≫ T.map r.proj) := by
          simp [Category.assoc]
    _ = T.map (Abelian.factorThruImage ψ.s) ≫ T.map r.hom := by
          rw [GabrielRoof.map_incl_comp_eval_comp_map_proj]
    _ = T.map (Abelian.factorThruImage ψ.s ≫ hom') := (T.map_comp _ _).symm
    _ = T.map (ψ.f ≫ cokernel.π u) := by rw [hfac]
    _ = T.map ψ.f ≫ T.map r.proj := T.map_comp _ _
    _ = (T.map ψ.s ≫ ψ.map T (Localization.inverts T P.isoModSerre)) ≫ T.map r.proj := by
          rw [MorphismProperty.RightFraction.map_s_comp_map]
    _ = ((T.map (Abelian.factorThruImage ψ.s) ≫ T.map r.incl) ≫
          ψ.map T (Localization.inverts T P.isoModSerre)) ≫ T.map r.proj := by
          rw [← T.map_comp, hs_fac]

/-- Direct-system equivalence criterion for `GabrielRoof` (Definition 2.3, `main.tex:306-312`):
two Gabriel roofs `r₁, r₂ : GabrielRoof P M N` evaluate to the same morphism in `A / P` if and only
if they admit a common refinement `r₃ : GabrielRoof P M N` dominating both. -/
theorem gabrielRoof_eq_iff (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    [Preadditive D] [T.Additive] {M N : A} (r₁ r₂ : GabrielRoof P M N) :
    r₁.eval T = r₂.eval T ↔
      ∃ (r₃ : GabrielRoof P M N)
        (α₁ : r₃.sub ⟶ r₁.sub) (α₂ : r₃.sub ⟶ r₂.sub)
        (β₁ : r₁.quot ⟶ r₃.quot) (β₂ : r₂.quot ⟶ r₃.quot),
        α₁ ≫ r₁.incl = r₃.incl ∧ α₂ ≫ r₂.incl = r₃.incl ∧
        r₁.proj ≫ β₁ = r₃.proj ∧ r₂.proj ≫ β₂ = r₃.proj ∧
        α₁ ≫ r₁.hom ≫ β₁ = r₃.hom ∧ α₂ ≫ r₂.hom ≫ β₂ = r₃.hom := by
  constructor
  · intro heq
    have : Mono r₁.incl := r₁.mono_incl
    have : Mono r₂.incl := r₂.mono_incl
    have : Epi r₁.proj := r₁.epi_proj
    have : Epi r₂.proj := r₂.epi_proj
    let a₁ : pullback r₁.incl r₂.incl ⟶ r₁.sub := pullback.fst r₁.incl r₂.incl
    let a₂ : pullback r₁.incl r₂.incl ⟶ r₂.sub := pullback.snd r₁.incl r₂.incl
    have ha₁_iso : P.isoModSerre a₁ :=
      P.isoModSerre.of_isPullback (IsPullback.of_hasPullback r₁.incl r₂.incl).flip
        r₂.isoModSerre_incl
    let i₀ : pullback r₁.incl r₂.incl ⟶ M := a₁ ≫ r₁.incl
    have hi₀_mono : Mono i₀ := inferInstance
    have hi₀_iso : P.isoModSerre i₀ := P.isoModSerre.comp_mem _ _ ha₁_iso r₁.isoModSerre_incl
    have hi₀_cok : P (cokernel i₀) :=
      (P.epiModSerre_iff i₀).mp ((P.isoModSerre_iff i₀).mp hi₀_iso).2
    let b₁ : r₁.quot ⟶ pushout r₁.proj r₂.proj := pushout.inl r₁.proj r₂.proj
    let b₂ : r₂.quot ⟶ pushout r₁.proj r₂.proj := pushout.inr r₁.proj r₂.proj
    have hb₁_iso : P.isoModSerre b₁ :=
      P.isoModSerre.of_isPushout (IsPushout.of_hasPushout r₁.proj r₂.proj) r₂.isoModSerre_proj
    let p₀ : N ⟶ pushout r₁.proj r₂.proj := r₁.proj ≫ b₁
    have hp₀_epi : Epi p₀ := inferInstance
    have hp₀_iso : P.isoModSerre p₀ := P.isoModSerre.comp_mem _ _ r₁.isoModSerre_proj hb₁_iso
    let f₁ : pullback r₁.incl r₂.incl ⟶ pushout r₁.proj r₂.proj := a₁ ≫ r₁.hom ≫ b₁
    let f₂ : pullback r₁.incl r₂.incl ⟶ pushout r₁.proj r₂.proj := a₂ ≫ r₂.hom ≫ b₂
    have hf_eq : T.map (f₁ - f₂) = 0 := by
      rw [T.map_sub, sub_eq_zero]
      have h1 : T.map f₁ = T.map i₀ ≫ r₁.eval T ≫ T.map p₀ := by
        dsimp [f₁, i₀, p₀]
        simp [Category.assoc]
      have h2 : T.map f₂ = T.map i₀ ≫ r₂.eval T ≫ T.map p₀ := by
        dsimp [f₂, i₀, p₀]
        have ha : a₂ ≫ r₂.incl = a₁ ≫ r₁.incl :=
          (pullback.condition (f := r₁.incl) (g := r₂.incl)).symm
        have hb : r₂.proj ≫ b₂ = r₁.proj ≫ b₁ :=
          (pushout.condition (f := r₁.proj) (g := r₂.proj)).symm
        calc
          T.map (a₂ ≫ r₂.hom ≫ b₂)
              = T.map (a₂ ≫ r₂.incl) ≫ r₂.eval T ≫ T.map (r₂.proj ≫ b₂) := by
                simp [Category.assoc]
          _ = T.map (a₁ ≫ r₁.incl) ≫ r₂.eval T ≫ T.map (r₁.proj ≫ b₁) := by
                rw [ha, hb]
      rw [h1, h2, heq]
    have himg : P (Abelian.image (f₁ - f₂)) :=
      (SerreClassLocalization.map_eq_zero_iff T P (f₁ - f₂)).mp hf_eq
    let q : pushout r₁.proj r₂.proj ⟶ cokernel (f₁ - f₂) := cokernel.π (f₁ - f₂)
    have hq_iso : P.isoModSerre q :=
      P.isoModSerre_of_epi q ((P.monoModSerre_iff q).mpr himg)
    have hpq_iso : P.isoModSerre (p₀ ≫ q) := P.isoModSerre.comp_mem _ _ hp₀_iso hq_iso
    have hpq_ker : P (kernel (p₀ ≫ q)) :=
      (P.monoModSerre_iff _).mp ((P.isoModSerre_iff _).mp hpq_iso).1
    let r₃ : GabrielRoof P M N :=
      { sub := pullback r₁.incl r₂.incl
        incl := i₀
        mono_incl := hi₀_mono
        cokernel_incl_mem := hi₀_cok
        quot := cokernel (f₁ - f₂)
        proj := p₀ ≫ q
        epi_proj := inferInstance
        kernel_proj_mem := hpq_ker
        hom := f₁ ≫ q }
    refine ⟨r₃, a₁, a₂, b₁ ≫ q, b₂ ≫ q, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact (pullback.condition (f := r₁.incl) (g := r₂.incl)).symm
    · simp [r₃, p₀, Category.assoc]
    · dsimp [r₃, p₀]
      rw [← Category.assoc, (pushout.condition (f := r₁.proj) (g := r₂.proj)).symm]
    · simp [r₃, f₁, Category.assoc]
    · have hdiff : (f₁ - f₂) ≫ q = 0 := cokernel.condition (f₁ - f₂)
      rw [Preadditive.sub_comp, sub_eq_zero] at hdiff
      simpa [r₃, f₂, Category.assoc] using hdiff.symm
  · rintro ⟨r₃, α₁, α₂, β₁, β₂, hα₁, hα₂, hβ₁, hβ₂, hf₁, hf₂⟩
    have : IsIso (T.map r₃.incl) := Localization.inverts T P.isoModSerre r₃.incl r₃.isoModSerre_incl
    have : IsIso (T.map r₃.proj) := Localization.inverts T P.isoModSerre r₃.proj r₃.isoModSerre_proj
    have h1 : r₁.eval T = r₃.eval T := by
      apply (cancel_epi (T.map r₃.incl)).mp
      apply (cancel_mono (T.map r₃.proj)).mp
      rw [Category.assoc, Category.assoc, GabrielRoof.map_incl_comp_eval_comp_map_proj]
      rw [← hα₁, ← hβ₁, ← hf₁]
      simp [Category.assoc]
    have h2 : r₂.eval T = r₃.eval T := by
      apply (cancel_epi (T.map r₃.incl)).mp
      apply (cancel_mono (T.map r₃.proj)).mp
      rw [Category.assoc, Category.assoc, GabrielRoof.map_incl_comp_eval_comp_map_proj]
      rw [← hα₂, ← hβ₂, ← hf₂]
      simp [Category.assoc]
    exact h1.trans h2.symm

end GabrielQuotient

section GabrielLemma

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A} [P.IsSerreClass]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre]

/-- **Lemma 2.4(1)** (`main.tex:316-319`, Gabriel's Lemma 2): `T.map u = 0` in `A / P` if and only
if `Abelian.image u ∈ P`. -/
theorem map_eq_zero_iff {M N : A} (u : M ⟶ N) :
    T.map u = 0 ↔ P (Abelian.image u) :=
  SerreClassLocalization.map_eq_zero_iff T P u

/-- **Lemma 2.4(2)** (`main.tex:316-320`, Gabriel's Lemma 2): `T.map u` is a monomorphism in
`A / P` if and only if `kernel u ∈ P`. -/
theorem mono_map_iff {M N : A} (u : M ⟶ N) :
    Mono (T.map u) ↔ P (kernel u) :=
  (SerreClassLocalization.mono_map_iff T P u).trans (P.monoModSerre_iff u)

/-- **Lemma 2.4(3)** (`main.tex:316-321`, Gabriel's Lemma 2): `T.map u` is an epimorphism in
`A / P` if and only if `cokernel u ∈ P`. -/
theorem epi_map_iff {M N : A} (u : M ⟶ N) :
    Epi (T.map u) ↔ P (cokernel u) :=
  (SerreClassLocalization.epi_map_iff T P u).trans (P.epiModSerre_iff u)

/-- `T.map u` is an isomorphism in `A / P` if and only if `kernel u ∈ P` and `cokernel u ∈ P`. -/
theorem isIso_map_iff {M N : A} (u : M ⟶ N) :
    IsIso (T.map u) ↔ P (kernel u) ∧ P (cokernel u) := by
  rw [SerreClassLocalization.isIso_map_iff T P u, P.isoModSerre_iff u,
    P.monoModSerre_iff u, P.epiModSerre_iff u]

/-- `T.obj X` is zero in `A / P` if and only if `X ∈ P`. -/
theorem isZero_obj_iff (X : A) :
    IsZero (T.obj X) ↔ P X :=
  SerreClassLocalization.isZero_obj_iff T P X

end GabrielLemma

section Exactness

variable {A : Type u} [Category.{v} A] [Abelian A]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The Serre localization functor `T : A ⥤ D` preserves short exact sequences when `D` is
abelian. -/
theorem shortExact_map (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre]
    {S : ShortComplex A} (hS : S.ShortExact) :
    (S.map T).ShortExact := by
  have : PreservesFiniteLimits T := SerreClassLocalization.preservesFiniteLimits T P
  have : PreservesFiniteColimits T := SerreClassLocalization.preservesFiniteColimits T P
  exact hS.map_of_exact T

end Exactness

end Papers.arxiv_2403_06244
