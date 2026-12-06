module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fethi Kadhi, "Optimisation Abstraite",
   arXiv:2410.07734, https://arxiv.org/abs/2410.07734. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves

/-!
# Adjunctions and Codensity Monads via Kan Extensions

Formalization of Section 2 (Examples 3 and 4) of Fethi Kadhi, *Optimisation Abstraite*
(`arXiv:2410.07734v1`).

## Main declarations

* `Papers.arxiv_2410_07734.isLeftKanExtension_right_of_adjunction`,
  `Papers.arxiv_2410_07734.isLeftKanExtension_comp_of_adjunction`,
  `Papers.arxiv_2410_07734.adjunctionOfIsLeftKanExtension`,
  `Papers.arxiv_2410_07734.isLeftAdjoint_iff_isLeftKanExtension`: Example 3, showing that
  $L \dashv R$ if and only if there exists $\eta : 1_A \Longrightarrow L \ggg R$ exhibiting
  $R = \mathrm{Lan}_L(1_A)$ and $R \ggg L = \mathrm{Lan}_L(L)$.
* `Papers.arxiv_2410_07734.codensityUnit`, `Papers.arxiv_2410_07734.codensityMul`,
  `Papers.arxiv_2410_07734.codensityMonadOfIsRightKanExtension`: Example 4, showing that if
  $(T, \varepsilon)$ is a right Kan extension of $G : D \to C$ along $G$ itself, then $T$ carries
  a canonical monad structure $(T, \eta, \mu)$ characterized by
  $\varepsilon \circ \eta G = 1_G$ and $\varepsilon \circ \mu G = \varepsilon \circ T\varepsilon$.

## Source correspondence

* `main.tex` (`arXiv:2410.07734v1`, Section 2, lines 613--725).
-/

public section

namespace Papers.arxiv_2410_07734

open CategoryTheory CategoryTheory.Limits

section AdjunctionAsKanExtension

variable {A : Type*} [Category* A] {B : Type*} [Category* B]

/-- Example 3 (forward part 1): if `adj : L ⊣ R` with `L : A ⥤ B` and `R : B ⥤ A`, then `R` is
the left Kan extension of `𝟭 A` along `L` with unit `adj.unit`. -/
lemma isLeftKanExtension_right_of_adjunction {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    R.IsLeftKanExtension adj.unit where
  nonempty_isUniversal :=
    ⟨IsInitial.ofUniqueHom
      (fun E ↦ StructuredArrow.homMk
        { app := fun b ↦ E.hom.app (R.obj b) ≫ E.right.map (adj.counit.app b)
          naturality := fun b₁ b₂ f ↦ by
            dsimp
            have hnat := E.hom.naturality (R.map f)
            have hc := adj.counit.naturality f
            dsimp at hnat hc
            rw [reassoc_of% hnat, ← E.right.map_comp, hc, E.right.map_comp, Category.assoc] }
        (by
          ext a
          dsimp
          have hnat := E.hom.naturality (adj.unit.app a)
          dsimp at hnat
          rw [reassoc_of% hnat, ← E.right.map_comp,
            adj.left_triangle_components a, E.right.map_id, Category.comp_id]))
      (fun E m ↦ by
        ext1
        ext b
        have hw := congr_app (StructuredArrow.w m) (R.obj b)
        dsimp at hw ⊢
        have hnat := m.right.naturality (adj.counit.app b)
        dsimp at hnat
        rw [← hw, Category.assoc, ← hnat, ← Category.assoc,
          adj.right_triangle_components b, Category.id_comp])⟩

/-- Example 3 (forward part 2): if `adj : L ⊣ R` with `L : A ⥤ B` and `R : B ⥤ A`, then
`R ⋙ L` (written `LR` in diagrammatic composition) is the left Kan extension of `L` along `L`
with unit `whiskerRight adj.unit L ≫ (associator L R L).hom`. -/
lemma isLeftKanExtension_comp_of_adjunction {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    (R ⋙ L).IsLeftKanExtension
      (Functor.whiskerRight adj.unit L ≫ (Functor.associator L R L).hom) := by
  have : R.IsLeftKanExtension adj.unit := isLeftKanExtension_right_of_adjunction adj
  have : L.PreservesLeftKanExtension (𝟭 A) L := adj.preservesLeftKanExtension (𝟭 A) L
  exact Functor.PreservesLeftKanExtension.preserves R adj.unit

/-- Example 3 (converse): if `η : 𝟭 A ⟶ L ⋙ R` exhibits `R = Lan_L(1_A)` and
`R ⋙ L = Lan_L(L)`, then `L` is left adjoint to `R`. -/
noncomputable def adjunctionOfIsLeftKanExtension {L : A ⥤ B} {R : B ⥤ A}
    (η : 𝟭 A ⟶ L ⋙ R) [R.IsLeftKanExtension η]
    [(R ⋙ L).IsLeftKanExtension
      (Functor.whiskerRight η L ≫ (Functor.associator L R L).hom)] :
    L ⊣ R :=
  let ε : R ⋙ L ⟶ 𝟭 B :=
    (R ⋙ L).descOfIsLeftKanExtension
      (Functor.whiskerRight η L ≫ (Functor.associator L R L).hom)
      (𝟭 B) L.rightUnitor.inv
  Adjunction.mkOfUnitCounit
    { unit := η
      counit := ε
      left_triangle := by
        ext a
        have h := congr_app ((R ⋙ L).descOfIsLeftKanExtension_fac
          (Functor.whiskerRight η L ≫ (Functor.associator L R L).hom)
          (𝟭 B) L.rightUnitor.inv) a
        simpa [ε] using h
      right_triangle := by
        apply R.hom_ext_of_isLeftKanExtension η
        ext a
        have h := congr_app ((R ⋙ L).descOfIsLeftKanExtension_fac
          (Functor.whiskerRight η L ≫ (Functor.associator L R L).hom)
          (𝟭 B) L.rightUnitor.inv) a
        dsimp [ε] at h ⊢
        simp only [Category.comp_id] at h
        have hnat := η.naturality (η.app a)
        dsimp at hnat
        calc
          η.app a ≫ η.app (R.obj (L.obj a)) ≫ 𝟙 (R.obj (L.obj (R.obj (L.obj a)))) ≫
              R.map (ε.app (L.obj a))
            = (η.app a ≫ η.app (R.obj (L.obj a))) ≫ R.map (ε.app (L.obj a)) := by
              simp [ε]
          _ = (η.app a ≫ R.map (L.map (η.app a))) ≫ R.map (ε.app (L.obj a)) := by
              rw [hnat]
          _ = η.app a ≫ R.map (L.map (η.app a) ≫ ε.app (L.obj a)) := by
              rw [Category.assoc, ← R.map_comp]
          _ = η.app a ≫ 𝟙 (R.obj (L.obj a)) := by
              rw [h, R.map_id] }

/-- Example 3 (full equivalence): `L` is left adjoint to `R` if and only if there exists
`η : 𝟭 A ⟶ L ⋙ R` exhibiting `R = Lan_L(1_A)` and `R ⋙ L = Lan_L(L)`. -/
theorem isLeftAdjoint_iff_isLeftKanExtension (L : A ⥤ B) (R : B ⥤ A) :
    Nonempty (L ⊣ R) ↔
      ∃ η : 𝟭 A ⟶ L ⋙ R,
        R.IsLeftKanExtension η ∧
          (R ⋙ L).IsLeftKanExtension
            (Functor.whiskerRight η L ≫ (Functor.associator L R L).hom) := by
  refine ⟨fun ⟨adj⟩ ↦ ⟨adj.unit, isLeftKanExtension_right_of_adjunction adj,
    isLeftKanExtension_comp_of_adjunction adj⟩, ?_⟩
  rintro ⟨η, hR, hRL⟩
  exact ⟨@adjunctionOfIsLeftKanExtension _ _ _ _ L R η hR hRL⟩

end AdjunctionAsKanExtension

section CodensityMonad

variable {D : Type*} [Category* D] {C : Type*} [Category* C]

/-- The unit `η : 𝟭 C ⟶ T` of the codensity monad induced by a right Kan extension `(T, ε)`
of `G : D ⥤ C` along `G` itself, uniquely characterized by
`whiskerLeft G η ≫ ε = G.leftUnitor.hom`. -/
noncomputable def codensityUnit (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] : 𝟭 C ⟶ T :=
  T.liftOfIsRightKanExtension ε (𝟭 C) G.leftUnitor.hom

@[reassoc (attr := simp)]
lemma whiskerLeft_codensityUnit_comp (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] :
    Functor.whiskerLeft G (codensityUnit G T ε) ≫ ε = G.leftUnitor.hom :=
  T.liftOfIsRightKanExtension_fac ε (𝟭 C) G.leftUnitor.hom

@[reassoc (attr := simp)]
lemma codensityUnit_app_comp_app (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] (d : D) :
    (codensityUnit G T ε).app (G.obj d) ≫ ε.app d = 𝟙 (G.obj d) := by
  simp [codensityUnit]

lemma codensityUnit_unique (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] (η' : 𝟭 C ⟶ T)
    (hη' : Functor.whiskerLeft G η' ≫ ε = G.leftUnitor.hom) :
    η' = codensityUnit G T ε :=
  T.hom_ext_of_isRightKanExtension ε η' (codensityUnit G T ε) (by simp [hη'])

/-- The multiplication `μ : T ⋙ T ⟶ T` of the codensity monad induced by a right Kan extension
`(T, ε)` of `G : D ⥤ C` along `G`, uniquely characterized by
`whiskerLeft G μ ≫ ε = (associator G T T).inv ≫ whiskerRight ε T ≫ ε`. -/
noncomputable def codensityMul (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] : T ⋙ T ⟶ T :=
  T.liftOfIsRightKanExtension ε (T ⋙ T)
    ((Functor.associator G T T).inv ≫ Functor.whiskerRight ε T ≫ ε)

@[reassoc (attr := simp)]
lemma whiskerLeft_codensityMul_comp (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] :
    Functor.whiskerLeft G (codensityMul G T ε) ≫ ε =
      (Functor.associator G T T).inv ≫ Functor.whiskerRight ε T ≫ ε :=
  T.liftOfIsRightKanExtension_fac ε (T ⋙ T)
    ((Functor.associator G T T).inv ≫ Functor.whiskerRight ε T ≫ ε)

@[reassoc (attr := simp)]
lemma codensityMul_app_comp_app (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] (d : D) :
    (codensityMul G T ε).app (G.obj d) ≫ ε.app d = T.map (ε.app d) ≫ ε.app d := by
  simp [codensityMul]

lemma codensityMul_unique (G : D ⥤ C) (T : C ⥤ C) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε] (μ' : T ⋙ T ⟶ T)
    (hμ' : Functor.whiskerLeft G μ' ≫ ε =
      (Functor.associator G T T).inv ≫ Functor.whiskerRight ε T ≫ ε) :
    μ' = codensityMul G T ε :=
  T.hom_ext_of_isRightKanExtension ε μ' (codensityMul G T ε) (by simp [hμ'])

/-- Example 4: if `(T, ε)` is a right Kan extension of `G : D ⥤ C` along `G` itself, then
`(T, codensityUnit G T ε, codensityMul G T ε)` defines a monad on `C`. -/
noncomputable def codensityMonadOfIsRightKanExtension (G : D ⥤ C) (T : C ⥤ C)
    (ε : G ⋙ T ⟶ G) [T.IsRightKanExtension ε] : Monad C where
  toFunctor := T
  η := codensityUnit G T ε
  μ := codensityMul G T ε
  assoc X := by
    have hNat :
        Functor.whiskerRight (codensityMul G T ε) T ≫ codensityMul G T ε =
          Functor.whiskerLeft T (codensityMul G T ε) ≫ codensityMul G T ε := by
      apply T.hom_ext_of_isRightKanExtension ε
      ext d
      dsimp
      simp only [Category.assoc]
      have hnat := (codensityMul G T ε).naturality (ε.app d)
      dsimp at hnat
      calc
        T.map ((codensityMul G T ε).app (G.obj d)) ≫
            (codensityMul G T ε).app (G.obj d) ≫ ε.app d
          = T.map ((codensityMul G T ε).app (G.obj d)) ≫ T.map (ε.app d) ≫ ε.app d := by
            rw [codensityMul_app_comp_app]
        _ = T.map ((codensityMul G T ε).app (G.obj d) ≫ ε.app d) ≫ ε.app d := by
            rw [← T.map_comp_assoc]
        _ = T.map (T.map (ε.app d) ≫ ε.app d) ≫ ε.app d := by
            rw [codensityMul_app_comp_app]
        _ = T.map (T.map (ε.app d)) ≫ T.map (ε.app d) ≫ ε.app d := by
            rw [T.map_comp_assoc]
        _ = T.map (T.map (ε.app d)) ≫ (codensityMul G T ε).app (G.obj d) ≫ ε.app d := by
            rw [← codensityMul_app_comp_app]
        _ = (codensityMul G T ε).app (T.obj (G.obj d)) ≫ T.map (ε.app d) ≫ ε.app d := by
            rw [reassoc_of% hnat]
        _ = (codensityMul G T ε).app (T.obj (G.obj d)) ≫
              (codensityMul G T ε).app (G.obj d) ≫ ε.app d := by
            rw [← codensityMul_app_comp_app]
    simpa using congr_app hNat X
  left_unit X := by
    have hNat :
        Functor.whiskerLeft T (codensityUnit G T ε) ≫ codensityMul G T ε = 𝟙 T := by
      apply T.hom_ext_of_isRightKanExtension ε
      ext d
      dsimp
      simp only [Category.assoc, Category.id_comp]
      have hnat := (codensityUnit G T ε).naturality (ε.app d)
      dsimp at hnat
      calc
        (codensityUnit G T ε).app (T.obj (G.obj d)) ≫
            (codensityMul G T ε).app (G.obj d) ≫ ε.app d
          = (codensityUnit G T ε).app (T.obj (G.obj d)) ≫ T.map (ε.app d) ≫ ε.app d := by
            rw [codensityMul_app_comp_app]
        _ = ε.app d ≫ (codensityUnit G T ε).app (G.obj d) ≫ ε.app d := by
            rw [reassoc_of% hnat]
        _ = ε.app d := by
            rw [codensityUnit_app_comp_app, Category.comp_id]
    simpa using congr_app hNat X
  right_unit X := by
    have hNat :
        Functor.whiskerRight (codensityUnit G T ε) T ≫ codensityMul G T ε = 𝟙 T := by
      apply T.hom_ext_of_isRightKanExtension ε
      ext d
      dsimp
      simp only [Category.assoc, Category.id_comp]
      calc
        T.map ((codensityUnit G T ε).app (G.obj d)) ≫
            (codensityMul G T ε).app (G.obj d) ≫ ε.app d
          = T.map ((codensityUnit G T ε).app (G.obj d)) ≫ T.map (ε.app d) ≫ ε.app d := by
            rw [codensityMul_app_comp_app]
        _ = T.map ((codensityUnit G T ε).app (G.obj d) ≫ ε.app d) ≫ ε.app d := by
            rw [← T.map_comp_assoc]
        _ = ε.app d := by
            rw [codensityUnit_app_comp_app]
            simp
    simpa using congr_app hNat X

end CodensityMonad

end Papers.arxiv_2410_07734
