module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fethi Kadhi, "Optimisation Abstraite",
   arXiv:2410.07734, https://arxiv.org/abs/2410.07734. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Yoneda

/-!
# Left and Right Kan Extensions, Representables, and Limits

Formalization of Section 2 (Definitions 1--2, Equations (1)--(2), the adjoint triple
$\mathrm{Lan}_K \dashv K^* \dashv \mathrm{Ran}_K$, and Examples 1--2) of Fethi Kadhi,
*Optimisation Abstraite* (`arXiv:2410.07734v1`).

## Main declarations

* `Papers.arxiv_2410_07734.leftKanExtensionHomEquiv`: Equation (1), the natural bijection
  $(L \longrightarrow H) \simeq (X \longrightarrow K \ggg H)$ for a left Kan extension
  $(L, \eta)$ of $X$ along $K$.
* `Papers.arxiv_2410_07734.rightKanExtensionHomEquiv`: Equation (2), the natural bijection
  $(H \longrightarrow R) \simeq (K \ggg H \longrightarrow X)$ for a right Kan extension
  $(R, \varepsilon)$ of $X$ along $K$.
* `Papers.arxiv_2410_07734.lanPrecompRanAdjointTriple`: the adjoint triple
  $\mathrm{Lan}_K \dashv (-\ggg K) \dashv \mathrm{Ran}_K$.
* `Papers.arxiv_2410_07734.isLeftKanExtension_coyoneda`: Example 1, showing that the covariant
  representable functor $H^c = C(c, -)$ is the left Kan extension of the constant singleton
  functor $* : 1 \to \mathbf{Set}$ along $c : 1 \to C$.
* `Papers.arxiv_2410_07734.hasLimit_iff_hasRightKanExtension_star`,
  `Papers.arxiv_2410_07734.isRightKanExtension_fromPUnit_limit`,
  `Papers.arxiv_2410_07734.limitIsoRightKanExtensionObj`: Example 2, showing that $\lim_I D$
  exists if and only if $\mathrm{Ran}_{\Delta_1}(D)$ exists, and in that case
  $\lim_I D \cong \mathrm{Ran}_{\Delta_1}(D)(*)$.

## Source correspondence

* `main.tex` (`arXiv:2410.07734v1`, Section 2, lines 449--612).
-/

public section

namespace Papers.arxiv_2410_07734

open CategoryTheory CategoryTheory.Limits Opposite

section KanUniversalProperties

variable {A : Type*} [Category* A] {B : Type*} [Category* B] {C : Type*} [Category* C]

/-- Equation (1): if `(L, η)` is a left Kan extension of `X : A ⥤ C` along `K : A ⥤ B`,
then natural transformations `L ⟶ H` are in bijection with natural transformations
`X ⟶ K ⋙ H` via `α ↦ η ≫ whiskerLeft K α`. -/
@[expose] noncomputable def leftKanExtensionHomEquiv {X : A ⥤ C} {K : A ⥤ B} (L : B ⥤ C)
    (η : X ⟶ K ⋙ L) [L.IsLeftKanExtension η] (H : B ⥤ C) :
    (L ⟶ H) ≃ (X ⟶ K ⋙ H) :=
  L.homEquivOfIsLeftKanExtension η H

@[simp]
lemma leftKanExtensionHomEquiv_apply {X : A ⥤ C} {K : A ⥤ B} (L : B ⥤ C)
    (η : X ⟶ K ⋙ L) [L.IsLeftKanExtension η] (H : B ⥤ C) (α : L ⟶ H) :
    leftKanExtensionHomEquiv L η H α = η ≫ Functor.whiskerLeft K α :=
  rfl

@[simp]
lemma leftKanExtensionHomEquiv_symm_fac {X : A ⥤ C} {K : A ⥤ B} (L : B ⥤ C)
    (η : X ⟶ K ⋙ L) [L.IsLeftKanExtension η] (H : B ⥤ C) (γ : X ⟶ K ⋙ H) :
    η ≫ Functor.whiskerLeft K ((leftKanExtensionHomEquiv L η H).symm γ) = γ :=
  L.descOfIsLeftKanExtension_fac η H γ

lemma leftKanExtensionHomEquiv_naturality {X : A ⥤ C} {K : A ⥤ B} (L : B ⥤ C)
    (η : X ⟶ K ⋙ L) [L.IsLeftKanExtension η] {H₁ H₂ : B ⥤ C} (f : H₁ ⟶ H₂) (α : L ⟶ H₁) :
    leftKanExtensionHomEquiv L η H₂ (α ≫ f) =
      leftKanExtensionHomEquiv L η H₁ α ≫ Functor.whiskerLeft K f := by
  simp [Functor.whiskerLeft_comp, Category.assoc]

/-- Equation (2): if `(R, ε)` is a right Kan extension of `X : A ⥤ C` along `K : A ⥤ B`,
then natural transformations `H ⟶ R` are in bijection with natural transformations
`K ⋙ H ⟶ X` via `α ↦ whiskerLeft K α ≫ ε`. -/
@[expose] noncomputable def rightKanExtensionHomEquiv {X : A ⥤ C} {K : A ⥤ B} (R : B ⥤ C)
    (ε : K ⋙ R ⟶ X) [R.IsRightKanExtension ε] (H : B ⥤ C) :
    (H ⟶ R) ≃ (K ⋙ H ⟶ X) :=
  R.homEquivOfIsRightKanExtension ε H

@[simp]
lemma rightKanExtensionHomEquiv_apply {X : A ⥤ C} {K : A ⥤ B} (R : B ⥤ C)
    (ε : K ⋙ R ⟶ X) [R.IsRightKanExtension ε] (H : B ⥤ C) (α : H ⟶ R) :
    rightKanExtensionHomEquiv R ε H α = Functor.whiskerLeft K α ≫ ε :=
  rfl

@[simp]
lemma rightKanExtensionHomEquiv_symm_fac {X : A ⥤ C} {K : A ⥤ B} (R : B ⥤ C)
    (ε : K ⋙ R ⟶ X) [R.IsRightKanExtension ε] (H : B ⥤ C) (γ : K ⋙ H ⟶ X) :
    Functor.whiskerLeft K ((rightKanExtensionHomEquiv R ε H).symm γ) ≫ ε = γ :=
  R.liftOfIsRightKanExtension_fac ε H γ

lemma rightKanExtensionHomEquiv_naturality {X : A ⥤ C} {K : A ⥤ B} (R : B ⥤ C)
    (ε : K ⋙ R ⟶ X) [R.IsRightKanExtension ε] {H₁ H₂ : B ⥤ C} (f : H₁ ⟶ H₂) (α : H₂ ⟶ R) :
    rightKanExtensionHomEquiv R ε H₁ (f ≫ α) =
      Functor.whiskerLeft K f ≫ rightKanExtensionHomEquiv R ε H₂ α := by
  simp [Functor.whiskerLeft_comp, Category.assoc]

/-- The adjoint triple `Lan_K ⊣ (- ⋙ K) ⊣ Ran_K` when all left and right Kan extensions
along `K : A ⥤ B` into `C` exist. -/
noncomputable def lanPrecompRanAdjointTriple (K : A ⥤ B)
    [∀ X : A ⥤ C, Functor.HasLeftKanExtension K X]
    [∀ X : A ⥤ C, Functor.HasRightKanExtension K X] :
    (K.lan (H := C) ⊣ (Functor.whiskeringLeft A B C).obj K) ×
      ((Functor.whiskeringLeft A B C).obj K ⊣ K.ran (H := C)) :=
  ⟨K.lanAdjunction C, K.ranAdjunction C⟩

end KanUniversalProperties

section RepresentableAsKanExtension

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The constant singleton functor `* : Discrete PUnit ⥤ Type v` from the terminal category. -/
@[expose] def terminalSingletonFunctor : Discrete PUnit.{w + 1} ⥤ Type v :=
  (Functor.const (Discrete PUnit.{w + 1})).obj PUnit.{v + 1}

/-- The canonical unit natural transformation `* ⟶ c ⋙ coyoneda.obj (op c)` selecting `𝟙 c`
at the unique object of the terminal category. -/
@[expose] def representableLeftKanUnit (c : C) :
    terminalSingletonFunctor.{w, v} ⟶ Functor.fromPUnit.{w} c ⋙ coyoneda.obj (op c) where
  app _ := TypeCat.ofHom (fun _ ↦ 𝟙 c)
  naturality _ _ f := by
    obtain ⟨⟨⟨⟩⟩⟩ := f
    ext ⟨⟩
    dsimp [terminalSingletonFunctor]
    simp

@[simp]
lemma representableLeftKanUnit_app_apply (c : C) (x : Discrete PUnit.{w + 1})
    (u : PUnit.{v + 1}) :
    dsimp% ((representableLeftKanUnit.{w} c).app x u) = 𝟙 c :=
  rfl

/-- Example 1: for any object `c : C` in a locally small category, the covariant representable
functor `H^c = coyoneda.obj (op c) : C ⥤ Type v` is the left Kan extension of the constant
singleton functor `* : 1 ⥤ Type v` along `c : 1 ⥤ C`. -/
instance isLeftKanExtension_coyoneda (c : C) :
    (coyoneda.obj (op c)).IsLeftKanExtension (representableLeftKanUnit.{w} c) where
  nonempty_isUniversal :=
    ⟨IsInitial.ofUniqueHom
      (fun E ↦ StructuredArrow.homMk
        (coyonedaEquiv.symm (E.hom.app ⟨PUnit.unit⟩ PUnit.unit))
        (by
          ext ⟨⟨⟩⟩ ⟨⟩
          change (E.right.map (𝟙 c)) (E.hom.app ⟨PUnit.unit⟩ PUnit.unit) =
            E.hom.app ⟨PUnit.unit⟩ PUnit.unit
          simp))
      (fun E m ↦ by
        ext : 1
        apply coyonedaEquiv.injective
        have hm :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (StructuredArrow.w m) ⟨PUnit.unit⟩)
            PUnit.unit
        dsimp [coyonedaEquiv]
        simp only [E.right.map_id, ConcreteCategory.id_apply]
        exact hm)⟩

end RepresentableAsKanExtension

section LimitAsKanExtension

universe w'' w' w v u

variable {I : Type w} [Category.{w'} I] {A : Type u} [Category.{v} A]

/-- Precomposing `Functor.fromPUnit a : Discrete PUnit ⥤ A` with the unique functor
`Δ₁ = Functor.star I : I ⥤ Discrete PUnit` recovers the constant diagram
`(Functor.const I).obj a`. -/
@[expose, simps!]
def starCompFromPUnitIso (a : A) :
    Functor.star.{w''} I ⋙ Functor.fromPUnit.{w''} a ≅ (Functor.const I).obj a :=
  NatIso.ofComponents (fun _ ↦ Iso.refl a)

/-- Convert a right extension of `D : I ⥤ A` along `Functor.star I` into a cone on `D`. -/
abbrev rightExtensionStarCone {D : I ⥤ A}
    (E : Functor.RightExtension (Functor.star.{w''} I) D) : Cone D where
  pt := E.left.obj ⟨PUnit.unit⟩
  π :=
    { app := fun i ↦ E.hom.app i
      naturality := fun i j f ↦ by
        have h := E.hom.naturality f
        dsimp at h ⊢
        have hid : (Functor.star.{w''} I).map f =
            𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{w'' + 1}) :=
          Subsingleton.elim _ _
        have hmap : (CostructuredArrow.left E).map
            (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{w'' + 1})) = 𝟙 _ :=
          Functor.map_id _ _
        rw [hid, hmap] at h
        exact h }

/-- Convert a cone on `D : I ⥤ A` into a right extension of `D` along `Functor.star I`. -/
abbrev coneRightExtensionStar {D : I ⥤ A} (c : Cone D) :
    Functor.RightExtension (Functor.star.{w''} I) D :=
  Functor.RightExtension.mk (Functor.fromPUnit.{w''} c.pt)
    ((starCompFromPUnitIso.{w''} c.pt).hom ≫ c.π)

/-- A cone `c : Cone D` is a limit cone if and only if the corresponding constant functor
`Functor.fromPUnit c.pt` is a right Kan extension of `D` along `Δ₁ = Functor.star I`. -/
lemma isLimit_iff_isRightKanExtension_fromPUnit (D : I ⥤ A) (c : Cone D) :
    Nonempty (IsLimit c) ↔
      (Functor.fromPUnit.{w''} c.pt).IsRightKanExtension
        ((starCompFromPUnitIso.{w''} c.pt).hom ≫ c.π) := by
  rw [Functor.isRightKanExtension_iff]
  constructor
  · rintro ⟨hc⟩
    refine ⟨IsTerminal.ofUniqueHom
      (fun E ↦ CostructuredArrow.homMk
        { app := fun x ↦ match x with
            | ⟨PUnit.unit⟩ => hc.lift (rightExtensionStarCone.{w''} E)
          naturality := fun x y g ↦ by
            obtain ⟨⟨⟩⟩ := x
            obtain ⟨⟨⟩⟩ := y
            have hg : g = 𝟙 _ := Subsingleton.elim g _
            rw [hg]
            simp }
        (by
          ext i
          simp))
      (fun E m ↦ by
        ext ⟨⟨⟩⟩
        apply hc.hom_ext
        intro i
        have hm := NatTrans.congr_app (CostructuredArrow.w m) i
        simpa using hm)⟩
  · rintro ⟨ht⟩
    refine ⟨IsLimit.mk
      (fun s ↦ (ht.from (coneRightExtensionStar.{w''} s)).left.app ⟨PUnit.unit⟩)
      (fun s i ↦ by
        have hw := NatTrans.congr_app
          (CostructuredArrow.w (ht.from (coneRightExtensionStar.{w''} s))) i
        simpa using hw)
      (fun s m hm ↦ by
        let φ : coneRightExtensionStar.{w''} s ⟶ coneRightExtensionStar.{w''} c :=
          CostructuredArrow.homMk
            { app := fun _ ↦ m
              naturality := fun _ _ g ↦ by
                obtain ⟨⟨⟨⟩⟩⟩ := g
                simp }
            (by
              ext i
              simpa using hm i)
        have hφ : φ = ht.from (coneRightExtensionStar.{w''} s) :=
          IsTerminal.hom_ext ht φ (ht.from (coneRightExtensionStar.{w''} s))
        exact NatTrans.congr_app (congr_arg CostructuredArrow.Hom.left hφ) ⟨PUnit.unit⟩)⟩

/-- Example 2 (existence): `lim_I D` exists if and only if the right Kan extension
`Ran_{Δ₁}(D)` along `Δ₁ : I ⥤ 1` exists. -/
theorem hasLimit_iff_hasRightKanExtension_star (D : I ⥤ A) :
    HasLimit D ↔ Functor.HasRightKanExtension (Functor.star.{w''} I) D := by
  rw [Functor.HasRightKanExtension]
  constructor
  · intro _
    have hKan : (Functor.fromPUnit.{w''} (limit D)).IsRightKanExtension
        ((starCompFromPUnitIso.{w''} (limit D)).hom ≫ (limit.cone D).π) :=
      (isLimit_iff_isRightKanExtension_fromPUnit.{w''} D (limit.cone D)).mp ⟨limit.isLimit D⟩
    exact hKan.nonempty_isUniversal.some.hasTerminal
  · intro _
    let E₀ : Functor.RightExtension (Functor.star.{w''} I) D :=
      terminal (Functor.RightExtension (Functor.star.{w''} I) D)
    have hUniv : E₀.IsUniversal := terminalIsTerminal
    have hc : IsLimit (rightExtensionStarCone.{w''} E₀) :=
      IsLimit.mk
        (fun s ↦ (hUniv.from (coneRightExtensionStar.{w''} s)).left.app ⟨PUnit.unit⟩)
        (fun s i ↦ by
          have hw := NatTrans.congr_app
            (CostructuredArrow.w (hUniv.from (coneRightExtensionStar.{w''} s))) i
          simpa using hw)
        (fun s m hm ↦ by
          let φ : coneRightExtensionStar.{w''} s ⟶ E₀ :=
            CostructuredArrow.homMk
              { app := fun x ↦ match x with
                  | ⟨PUnit.unit⟩ => m
                naturality := fun x y g ↦ by
                  obtain ⟨⟨⟩⟩ := x
                  obtain ⟨⟨⟩⟩ := y
                  have hg : g = 𝟙 _ := Subsingleton.elim g _
                  rw [hg]
                  simp }
              (by
                ext i
                simpa using hm i)
          have hφ : φ = hUniv.from (coneRightExtensionStar.{w''} s) :=
            IsTerminal.hom_ext hUniv φ (hUniv.from (coneRightExtensionStar.{w''} s))
          exact NatTrans.congr_app (congr_arg CostructuredArrow.Hom.left hφ) ⟨PUnit.unit⟩)
    exact ⟨⟨_, hc⟩⟩

/-- Example 2 (explicit extension): when `HasLimit D` holds, `Functor.fromPUnit (limit D)`
is a right Kan extension of `D` along `Δ₁ : I ⥤ 1`. -/
instance isRightKanExtension_fromPUnit_limit (D : I ⥤ A) [HasLimit D] :
    (Functor.fromPUnit.{w''} (limit D)).IsRightKanExtension
      ((starCompFromPUnitIso.{w''} (limit D)).hom ≫ (limit.cone D).π) :=
  (isLimit_iff_isRightKanExtension_fromPUnit.{w''} D (limit.cone D)).mp ⟨limit.isLimit D⟩

/-- Example 2 (isomorphism): when `HasLimit D` holds, `limit D` is canonically isomorphic to
`Ran_{Δ₁}(D)(*)`. -/
noncomputable def limitIsoRightKanExtensionObj (D : I ⥤ A) [HasLimit D]
    [Functor.HasRightKanExtension (Functor.star.{w''} I) D] :
    limit D ≅
      ((Functor.star.{w''} I).rightKanExtension D).obj ⟨PUnit.unit⟩ :=
  ((Functor.star.{w''} I).rightKanExtension D).rightKanExtensionUnique
    ((Functor.star.{w''} I).rightKanExtensionCounit D)
    (Functor.fromPUnit.{w''} (limit D))
    ((starCompFromPUnitIso.{w''} (limit D)).hom ≫ (limit.cone D).π) |>.symm.app ⟨PUnit.unit⟩

end LimitAsKanExtension

end Papers.arxiv_2410_07734
