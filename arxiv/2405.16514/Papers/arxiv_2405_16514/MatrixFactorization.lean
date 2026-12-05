module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi,
   Mohammad Amin Hamlehdari, Shokrollah Salarian, "The stable category of monomorphisms between
   (Gorenstein) projective modules with applications", arXiv:2405.16514,
   https://arxiv.org/abs/2405.16514, DOI: https://doi.org/10.1515/forum-2023-0317. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16514.Frobenius
public import TauCeti.CategoryTheory.Exact.Stable.Functor.Equivalence
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Triangulated

/-!
# Matrix Factorizations and the Category of D-Branes of Type B (`arXiv:2405.16514`)

Formalization of Section 3 (part 1) and Theorem 1.1(2) of Bahlekeh, Fotouhi, Hamlehdari, and
Salarian, *The stable category of monomorphisms between (Gorenstein) projective modules with
applications* (`arXiv:2405.16514`).

Let $S$ be a commutative Noetherian ring and $\omega \in S$ a non-zerodivisor. Following the
paper's identification of the category of pairs $\mathsf{Pair}(\omega)$ with finite-projective
matrix factorizations `TauCeti.MatrixFactorization S ω` and of the category $\mathsf{DB}(\omega)$
of D-branes of type B with the homotopy category
`TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := ω)` (equipped with its triangulated
structure `TauCeti.MatrixFactorization.HomotopyCategory.instIsTriangulated` and its triangle
equivalence `TauCeti.MatrixFactorization.stableHomotopyEquivalence S ω` from the Frobenius stable
category `(TauCeti.MatrixFactorization.splitExact S ω).ProjectiveStableCategory`), we construct:

1. An additive equivalence `monProjectiveEquivMatrixFactorization hω` between
   $\mathrm{Mon}(\omega, \mathcal{P})$ and `TauCeti.MatrixFactorization S ω`, sending
   $(P_1 \xrightarrow{f} P_0)$ to the matrix factorization
   $(P_1 \xrightarrow{f} P_0 \xrightarrow{f_\Sigma} P_1)$ constructed via the companion morphism
   `sigmaHom`.
2. Conflation-exactness and stable conflation-exactness of both directions between
   `projectiveExactStructure S ω` and `TauCeti.MatrixFactorization.splitExact S ω`: because every
   component module in $\mathrm{Mon}(\omega, \mathcal{P})$ is projective, a short complex in
   $\mathrm{Mon}(\omega, \mathcal{P})$ is componentwise short exact if and only if it is
   componentwise split.
3. The induced triangle equivalence
   `stableMonProjectiveEquivPair hω : (projectiveExactStructure S ω).ProjectiveStableCategory ≌
   (TauCeti.MatrixFactorization.splitExact S ω).ProjectiveStableCategory`.
4. The composed triangle equivalence
   `stableMonProjectiveEquivDB hω : (projectiveExactStructure S ω).ProjectiveStableCategory ≌
   TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := ω)`.
5. A concrete non-vacuity witness over the commutative Noetherian local ring $S = \mathbb{Z}_{(2)}$
   with non-zerodivisor $\omega = 4 \in \mathfrak{m}$ (whose factor ring is the singular
   hypersurface ring $\mathbb{Z}_{(2)}/(4) \cong \mathbb{Z}/4\mathbb{Z}$), exhibiting an object
   $(S \xrightarrow{\cdot 2} S)$ of $\mathrm{Mon}(4, \mathcal{P})$ whose images in both
   $\underline{\mathrm{Mon}}(4, \mathcal{P})$ and $\mathsf{DB}(4)$ are nonzero.

## Main declarations

- `Papers.arxiv_2405_16514.monProjectiveToMatrixFactorization`,
  `Papers.arxiv_2405_16514.matrixFactorizationToMonProjective`,
  `Papers.arxiv_2405_16514.monProjectiveEquivMatrixFactorization`: the additive equivalence
  $\mathrm{Mon}(\omega, \mathcal{P}) \simeq \mathsf{Pair}(\omega)$.
- `Papers.arxiv_2405_16514.monProjectiveToMatrixFactorizationIdObjIso`,
  `Papers.arxiv_2405_16514.monProjectiveToMatrixFactorizationSmulObjIso`: identification of the
  images of the canonical projective-injective objects $(Q \xrightarrow{\mathrm{id}} Q)$ and
  $(Q \xrightarrow{\omega} Q)$ with the elementary disk factorization and its parity shift.
- `Papers.arxiv_2405_16514.isConflationExact_monProjectiveToMatrixFactorization`,
  `Papers.arxiv_2405_16514.isConflationExact_matrixFactorizationToMonProjective`,
  `Papers.arxiv_2405_16514.stableConflationExact_monProjectiveToMatrixFactorization`,
  `Papers.arxiv_2405_16514.stableConflationExact_matrixFactorizationToMonProjective`: exactness
  and preservation of projective-injective objects in both directions.
- `Papers.arxiv_2405_16514.isNullHomotopicMonProj_iff_map_mem_nullHomotopic`: equivalence between
  null-homotopy in $\mathrm{Mon}(\omega, \mathcal{P})$ and null-homotopy of matrix factorizations.
- `Papers.arxiv_2405_16514.stableMonProjectiveEquivPair`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivPairFunctorCommShift`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivPairInverseCommShift`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivPair_isTriangulated`: the triangle equivalence
  $\underline{\mathrm{Mon}}(\omega, \mathcal{P}) \simeq \underline{\mathsf{Pair}}(\omega)$.
- `Papers.arxiv_2405_16514.stableMonProjectiveEquivDB`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivDBFunctorCommShift`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivDBInverseCommShift`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivDB_isTriangulated`: the triangle equivalence
  $\underline{\mathrm{Mon}}(\omega, \mathcal{P}) \simeq \mathsf{DB}(\omega)$.
- `Papers.arxiv_2405_16514.exists_nonzero_stableMonProjectiveEquivDB_intLocTwo`: concrete
  non-vacuity witness on the local hypersurface pair $(\mathbb{Z}_{(2)}, 4)$.

## Source correspondence

`main.tex`:
- Paragraph 3.1 (`\label{matrix}`, lines 421–427): `TauCeti.MatrixFactorization`,
  `TauCeti.MatrixFactorization.HomotopyCategory`,
  `TauCeti.MatrixFactorization.splitExact_isFrobenius`,
  `TauCeti.MatrixFactorization.stableHomotopyEquivalence`,
  `TauCeti.MatrixFactorization.stableToHomotopy_isTriangulated`,
  `TauCeti.MatrixFactorization.HomotopyCategory.instIsTriangulated`.
- Theorem 3.2 (`\label{sg}`, lines 429–442):
  `monProjectiveToMatrixFactorization`, `matrixFactorizationToMonProjective`,
  `monProjectiveEquivMatrixFactorization`,
  `stableConflationExact_monProjectiveToMatrixFactorization`,
  `stableConflationExact_matrixFactorizationToMonProjective`,
  `stableMonProjectiveEquivPair`, `stableMonProjectiveEquivPairFunctorCommShift`,
  `stableMonProjectiveEquivPairInverseCommShift`, `stableMonProjectiveEquivPair_isTriangulated`.
- Corollary 3.3 (`\label{sg1}`, lines 444–446) and Theorem 1.1(2) (line 240):
  `stableMonProjectiveEquivDB`, `stableMonProjectiveEquivDBFunctorCommShift`,
  `stableMonProjectiveEquivDBInverseCommShift`, `stableMonProjectiveEquivDB_isTriangulated`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace Papers.arxiv_2405_16514

open scoped ArrowAbelian

universe u

/-! ### 1. Exact Additive Equivalence `Mon(ω, P) ≃ Pair(ω)` -/

section MatrixFactorizationEquivalence

variable {S : Type u} [CommRing S] {ω : S}

/-- The functor sending an object `(P₁ --f--> P₀)` of `Mon(ω, P)` to the matrix factorization
`(P₁ --f--> P₀ --f_Σ--> P₁)` in `TauCeti.MatrixFactorization S ω`, where `f_Σ` is the unique
companion morphism `sigmaHom`. -/
noncomputable def monProjectiveToMatrixFactorization :
    MonProjectiveCat S ω ⥤ MatrixFactorization S ω where
  obj X :=
    let X' := (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X
    MatrixFactorization.ofCurvedDuplex
      { X₀ := X.obj.left
        X₁ := X.obj.right
        d₀ := X.obj.hom
        d₁ := sigmaHom X'
        d₀_comp_d₁ := hom_comp_sigmaHom X'
        d₁_comp_d₀ := sigmaHom_comp_hom X' }
      X.property.2.1 X.property.2.2.1
  map {X Y} ψ :=
    ObjectProperty.homMk <|
      CurvedDuplex.homMk ψ.hom.left ψ.hom.right ψ.hom.w
        (sigmaHom_naturality ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).map ψ))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply CurvedDuplex.hom_ext <;> rfl
  map_comp ψ φ := by
    apply ObjectProperty.hom_ext
    apply CurvedDuplex.hom_ext <;> rfl

/-- The even component of `monProjectiveToMatrixFactorization.obj X` is `X.obj.left`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_obj_X₀ (X : MonProjectiveCat S ω) :
    (monProjectiveToMatrixFactorization.obj X).obj.X₀ = X.obj.left := rfl

/-- The odd component of `monProjectiveToMatrixFactorization.obj X` is `X.obj.right`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_obj_X₁ (X : MonProjectiveCat S ω) :
    (monProjectiveToMatrixFactorization.obj X).obj.X₁ = X.obj.right := rfl

/-- The even-to-odd differential of `monProjectiveToMatrixFactorization.obj X` is `X.obj.hom`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_obj_d₀ (X : MonProjectiveCat S ω) :
    (monProjectiveToMatrixFactorization.obj X).obj.d₀ = X.obj.hom := rfl

/-- The odd-to-even differential of `monProjectiveToMatrixFactorization.obj X` is `sigmaHom`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_obj_d₁ (X : MonProjectiveCat S ω) :
    (monProjectiveToMatrixFactorization.obj X).obj.d₁ =
      sigmaHom ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) := rfl

/-- The even component of `monProjectiveToMatrixFactorization.map ψ` is `ψ.hom.left`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_map_f₀ {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    (monProjectiveToMatrixFactorization.map ψ).hom.f₀ = ψ.hom.left := rfl

/-- The odd component of `monProjectiveToMatrixFactorization.map ψ` is `ψ.hom.right`. -/
@[simp, grind =]
theorem monProjectiveToMatrixFactorization_map_f₁ {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    (monProjectiveToMatrixFactorization.map ψ).hom.f₁ = ψ.hom.right := rfl

/-- `monProjectiveToMatrixFactorization` is an additive functor. -/
instance : (monProjectiveToMatrixFactorization (S := S) (ω := ω)).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    apply CurvedDuplex.hom_ext <;> rfl

/-- The image of the canonical object `(Q --𝟙 Q--> Q)` under `monProjectiveToMatrixFactorization`
is isomorphic to the elementary contractible disk factorization `MatrixFactorization.disk Q`. -/
noncomputable def monProjectiveToMatrixFactorizationIdObjIso (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] :
    monProjectiveToMatrixFactorization.obj (idObjProj ω Q) ≅
      MatrixFactorization.disk (w := ω) Q :=
  ObjectProperty.isoMk (P := MatrixFactorization.isProjective S ω) <|
    CurvedDuplex.isoMk (Iso.refl Q) (Iso.refl Q) (by simp) (by simp)

/-- The image of `(Q --ω • 𝟙 Q--> Q)` under `monProjectiveToMatrixFactorization` is isomorphic
to the parity shift of the elementary disk factorization `MatrixFactorization.disk Q`. -/
noncomputable def monProjectiveToMatrixFactorizationSmulObjIso (hω : ω ∈ nonZeroDivisors S)
    (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    monProjectiveToMatrixFactorization.obj (smulObjProj hω Q) ≅
      MatrixFactorization.parityShift.obj (MatrixFactorization.disk (w := ω) Q) :=
  ObjectProperty.isoMk (P := MatrixFactorization.isProjective S ω) <|
    CurvedDuplex.isoMk (Iso.refl Q) (-Iso.refl Q) (by simp) (by simp)

/-- For a nonzerodivisor `ω`, the even-to-odd differential `Y.obj.d₀` of a finite-projective
matrix factorization is a monomorphism in `FGModuleCat S`. -/
theorem mono_matrixFactorization_d₀ (hω : ω ∈ nonZeroDivisors S) (Y : MatrixFactorization S ω) :
    Mono Y.obj.d₀ :=
  (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective
        ((forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).map Y.obj.d₀)).mpr
      (MatrixFactorization.d₀_injective hω Y))

/-- The inverse functor sending a finite-projective matrix factorization
`(P₁ --d₀--> P₀ --d₁--> P₁)` of a nonzerodivisor `ω` to the monomorphism `(P₁ --d₀--> P₀)` in
`Mon(ω, P)`. -/
def matrixFactorizationToMonProjective (hω : ω ∈ nonZeroDivisors S) :
    MatrixFactorization S ω ⥤ MonProjectiveCat S ω where
  obj Y :=
    @mkMonProjective S _ ω Y.obj.X₀ Y.obj.X₁ Y.obj.d₀
      (mono_matrixFactorization_d₀ hω Y) Y.property.1 Y.property.2
      (fun p ↦ ⟨Y.obj.d₁.hom.hom p, MatrixFactorization.d₁_comp_d₀_apply Y p⟩)
  map {X Y} f :=
    ObjectProperty.homMk (Arrow.homMk f.hom.f₀ f.hom.f₁ f.hom.comm₀)
  map_id X := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext <;> rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext <;> rfl

/-- The source module of `(matrixFactorizationToMonProjective hω).obj Y` is `Y.obj.X₀`. -/
@[simp, grind =]
theorem matrixFactorizationToMonProjective_obj_left (hω : ω ∈ nonZeroDivisors S)
    (Y : MatrixFactorization S ω) :
    ((matrixFactorizationToMonProjective hω).obj Y).obj.left = Y.obj.X₀ := rfl

/-- The target module of `(matrixFactorizationToMonProjective hω).obj Y` is `Y.obj.X₁`. -/
@[simp, grind =]
theorem matrixFactorizationToMonProjective_obj_right (hω : ω ∈ nonZeroDivisors S)
    (Y : MatrixFactorization S ω) :
    ((matrixFactorizationToMonProjective hω).obj Y).obj.right = Y.obj.X₁ := rfl

/-- The underlying arrow of `(matrixFactorizationToMonProjective hω).obj Y` is `Y.obj.d₀`. -/
@[simp, grind =]
theorem matrixFactorizationToMonProjective_obj_hom (hω : ω ∈ nonZeroDivisors S)
    (Y : MatrixFactorization S ω) :
    ((matrixFactorizationToMonProjective hω).obj Y).obj.hom = Y.obj.d₀ := rfl

/-- The left component of `(matrixFactorizationToMonProjective hω).map f` is `f.hom.f₀`. -/
@[simp, grind =]
theorem matrixFactorizationToMonProjective_map_left (hω : ω ∈ nonZeroDivisors S)
    {X Y : MatrixFactorization S ω} (f : X ⟶ Y) :
    ((matrixFactorizationToMonProjective hω).map f).hom.left = f.hom.f₀ := rfl

/-- The right component of `(matrixFactorizationToMonProjective hω).map f` is `f.hom.f₁`. -/
@[simp, grind =]
theorem matrixFactorizationToMonProjective_map_right (hω : ω ∈ nonZeroDivisors S)
    {X Y : MatrixFactorization S ω} (f : X ⟶ Y) :
    ((matrixFactorizationToMonProjective hω).map f).hom.right = f.hom.f₁ := rfl

/-- `matrixFactorizationToMonProjective hω` is an additive functor. -/
instance (hω : ω ∈ nonZeroDivisors S) : (matrixFactorizationToMonProjective hω).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext <;> rfl

/-- For a nonzerodivisor `ω`, the category `Mon(ω, P)` is equivalent to the category of
finite-projective matrix factorizations `TauCeti.MatrixFactorization S ω`. -/
noncomputable def monProjectiveEquivMatrixFactorization (hω : ω ∈ nonZeroDivisors S) :
    MonProjectiveCat S ω ≌ MatrixFactorization S ω where
  functor := monProjectiveToMatrixFactorization
  inverse := matrixFactorizationToMonProjective hω
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        ObjectProperty.isoMk (P := isMonProjective S ω)
          (Arrow.isoMk (Iso.refl X.obj.left) (Iso.refl X.obj.right) (by simp)))
      (fun _ ↦ by
        apply ObjectProperty.hom_ext
        apply Arrow.hom_ext
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp)
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦
        ObjectProperty.isoMk (P := MatrixFactorization.isProjective S ω)
          (CurvedDuplex.isoMk (Iso.refl Y.obj.X₀) (Iso.refl Y.obj.X₁) (by simp) (by
            have hσ :
                Y.obj.d₁ =
                  sigmaHom ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj
                    ((matrixFactorizationToMonProjective hω).obj Y)) :=
              eq_sigmaHom_of_comp_hom
                ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj
                  ((matrixFactorizationToMonProjective hω).obj Y))
                Y.obj.d₁_comp_d₀
            exact (Category.id_comp Y.obj.d₁).trans
              (hσ.trans (Category.comp_id _).symm))))
      (fun _ ↦ by
        apply ObjectProperty.hom_ext
        apply CurvedDuplex.hom_ext
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp)
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    apply CurvedDuplex.hom_ext
    · change 𝟙 X.obj.left ≫ 𝟙 X.obj.left = 𝟙 X.obj.left
      simp
    · change 𝟙 X.obj.right ≫ 𝟙 X.obj.right = 𝟙 X.obj.right
      simp

/-- The forward functor of `monProjectiveEquivMatrixFactorization hω` is
`monProjectiveToMatrixFactorization`. -/
@[simp]
theorem monProjectiveEquivMatrixFactorization_functor (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveEquivMatrixFactorization hω).functor = monProjectiveToMatrixFactorization := rfl

/-- The inverse functor of `monProjectiveEquivMatrixFactorization hω` is
`matrixFactorizationToMonProjective hω`. -/
@[simp]
theorem monProjectiveEquivMatrixFactorization_inverse (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveEquivMatrixFactorization hω).inverse =
      matrixFactorizationToMonProjective hω := rfl

/-- The forward functor of `monProjectiveEquivMatrixFactorization hω` is additive. -/
instance (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveEquivMatrixFactorization hω).functor.Additive :=
  inferInstanceAs (monProjectiveToMatrixFactorization (S := S) (ω := ω)).Additive

/-- The inverse functor of `monProjectiveEquivMatrixFactorization hω` is additive. -/
instance (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveEquivMatrixFactorization hω).inverse.Additive :=
  inferInstanceAs (matrixFactorizationToMonProjective hω).Additive

end MatrixFactorizationEquivalence

/-! ### 2. Exactness, Projective-Injective Preservation, and Null-Homotopy Comparison -/

section ExactComparison

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- Helper: in `FGModuleCat S` over a commutative Noetherian ring `S`, every short exact sequence
whose quotient term is projective admits a splitting. -/
private theorem nonempty_splitting_of_shortExact_of_projective
    {K : ShortComplex (FGModuleCat.{u} S)} (hK : K.ShortExact)
    [Module.Projective S K.X₃] : Nonempty K.Splitting := by
  have : Projective K.X₃ := FGModuleCat.projective_of_moduleProjective S K.X₃
  have : Epi K.g := hK.epi_g
  let s : K.X₃ ⟶ K.X₂ := Projective.factorThru (𝟙 K.X₃) K.g
  have hs : s ≫ K.g = 𝟙 K.X₃ := Projective.factorThru_comp (𝟙 K.X₃) K.g
  exact ⟨ShortComplex.Splitting.ofExactOfSection K hK.exact s hs hK.mono_f⟩

/-- `monProjectiveToMatrixFactorization` is conflation-exact from `projectiveExactStructure S ω`
to `MatrixFactorization.splitExact S ω`: because every component module in `Mon(ω, P)` is
projective, componentwise short exact sequences split in each degree. -/
theorem isConflationExact_monProjectiveToMatrixFactorization :
    (projectiveExactStructure S ω).IsConflationExact (MatrixFactorization.splitExact S ω)
      (monProjectiveToMatrixFactorization (S := S) (ω := ω)) where
  map_conflation {T} hT := by
    rw [projectiveExactStructure_conflation_iff, ArrowAbelian.shortExact_iff] at hT
    rw [MatrixFactorization.splitExact_conflation_iff]
    exact ⟨@nonempty_splitting_of_shortExact_of_projective _ _ _ _ hT.1 T.X₃.property.2.1,
      @nonempty_splitting_of_shortExact_of_projective _ _ _ _ hT.2 T.X₃.property.2.2.1⟩

/-- `matrixFactorizationToMonProjective hω` is conflation-exact from
`MatrixFactorization.splitExact S ω` to `projectiveExactStructure S ω`: every componentwise split
short complex of matrix factorizations is componentwise short exact. -/
theorem isConflationExact_matrixFactorizationToMonProjective (hω : ω ∈ nonZeroDivisors S) :
    (MatrixFactorization.splitExact S ω).IsConflationExact (projectiveExactStructure S ω)
      (matrixFactorizationToMonProjective hω) where
  map_conflation {U} hU := by
    rw [MatrixFactorization.splitExact_conflation_iff] at hU
    rw [projectiveExactStructure_conflation_iff, ArrowAbelian.shortExact_iff]
    obtain ⟨⟨sp₀⟩, ⟨sp₁⟩⟩ := hU
    exact ⟨sp₀.shortExact, sp₁.shortExact⟩

/-- `monProjectiveToMatrixFactorization` is stable conflation-exact: it preserves conflations and
projective-injective objects between `projectiveExactStructure S ω` and
`MatrixFactorization.splitExact S ω`. -/
theorem stableConflationExact_monProjectiveToMatrixFactorization (hω : ω ∈ nonZeroDivisors S) :
    StableConflationExact (projectiveExactStructure S ω) (MatrixFactorization.splitExact S ω)
      (monProjectiveEquivMatrixFactorization hω).functor :=
  ExactStructure.IsConflationExact.stableConflationExact_of_equivalence
    (e := monProjectiveEquivMatrixFactorization hω)
    isConflationExact_monProjectiveToMatrixFactorization
    (isConflationExact_matrixFactorizationToMonProjective hω)

/-- `matrixFactorizationToMonProjective hω` is stable conflation-exact: it preserves conflations
and projective-injective objects between `MatrixFactorization.splitExact S ω` and
`projectiveExactStructure S ω`. -/
theorem stableConflationExact_matrixFactorizationToMonProjective (hω : ω ∈ nonZeroDivisors S) :
    StableConflationExact (MatrixFactorization.splitExact S ω) (projectiveExactStructure S ω)
      (monProjectiveEquivMatrixFactorization hω).inverse :=
  @ExactStructure.IsConflationExact.stableConflationExact_of_equivalence _ _ _ _ _ _ _ _ _ _
    (MatrixFactorization.splitExact S ω) (projectiveExactStructure S ω)
    (monProjectiveEquivMatrixFactorization hω).symm
    (inferInstanceAs (matrixFactorizationToMonProjective hω).Additive)
    (isConflationExact_matrixFactorizationToMonProjective hω)
    isConflationExact_monProjectiveToMatrixFactorization

/-- A morphism `ψ` in `Mon(ω, P)` is null-homotopic iff its image under
`monProjectiveToMatrixFactorization` is null-homotopic as a morphism of matrix factorizations. -/
theorem isNullHomotopicMonProj_iff_map_mem_nullHomotopic (hω : ω ∈ nonZeroDivisors S)
    {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    IsNullHomotopicMonProj ψ ↔
      monProjectiveToMatrixFactorization.map ψ ∈
        (MatrixFactorization.nullHomotopic (S := S) (w := ω)).hom _ _ := by
  rw [isNullHomotopicMonProj_iff_mem_projectiveStableIdeal hω ψ,
    ← MatrixFactorization.splitExact_projectiveStableIdeal_eq S ω]
  have hF := stableConflationExact_monProjectiveToMatrixFactorization hω
  have hG := stableConflationExact_matrixFactorizationToMonProjective hω
  have hEq :
      (projectiveExactStructure S ω).projectiveStableIdeal =
        (MatrixFactorization.splitExact S ω).projectiveStableIdeal.comap
          (monProjectiveEquivMatrixFactorization hω).functor :=
    le_antisymm
      (hF.projectiveStableIdeal_le_comap (projectiveExactStructure_isFrobenius hω)) <| by
        simpa only [MorphismIdeal.comap_functor_comap_inverse] using
          MorphismIdeal.comap_mono (monProjectiveEquivMatrixFactorization hω).functor
            (hG.projectiveStableIdeal_le_comap (MatrixFactorization.splitExact_isFrobenius S ω))
  rw [hEq, MorphismIdeal.mem_comap_hom]
  rfl

end ExactComparison

/-! ### 3. Triangle Equivalences `Mon_(ω, P) ≃ Pair_(ω) ≃ DB(ω)` -/

section TriangleEquivalences

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- The induced equivalence of Frobenius stable categories
$\underline{\mathrm{Mon}}(\omega, \mathcal{P}) \simeq \underline{\mathsf{Pair}}(\omega)$. -/
noncomputable def stableMonProjectiveEquivPair (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).ProjectiveStableCategory ≌
      (MatrixFactorization.splitExact S ω).ProjectiveStableCategory :=
  StableConflationExact.stableEquivalence (monProjectiveEquivMatrixFactorization hω)
    (stableConflationExact_monProjectiveToMatrixFactorization hω)
    (stableConflationExact_matrixFactorizationToMonProjective hω)
    (projectiveExactStructure_isFrobenius hω)
    (MatrixFactorization.splitExact_isFrobenius S ω)

/-- On objects from `Mon(ω, P)`, the forward functor of `stableMonProjectiveEquivPair hω` applies
`monProjectiveToMatrixFactorization`. -/
@[simp]
theorem stableMonProjectiveEquivPair_functor_obj (hω : ω ∈ nonZeroDivisors S)
    (X : MonProjectiveCat S ω) :
    (stableMonProjectiveEquivPair hω).functor.obj
        ((projectiveExactStructure S ω).projectiveStableFunctor.obj X) =
      (MatrixFactorization.splitExact S ω).projectiveStableFunctor.obj
        (monProjectiveToMatrixFactorization.obj X) := by
  rw [stableMonProjectiveEquivPair, StableConflationExact.stableEquivalence_functor,
    StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj]
  rfl

/-- On objects from `MatrixFactorization S ω`, the inverse functor of
`stableMonProjectiveEquivPair hω` applies `matrixFactorizationToMonProjective hω`. -/
@[simp]
theorem stableMonProjectiveEquivPair_inverse_obj (hω : ω ∈ nonZeroDivisors S)
    (Y : MatrixFactorization S ω) :
    (stableMonProjectiveEquivPair hω).inverse.obj
        ((MatrixFactorization.splitExact S ω).projectiveStableFunctor.obj Y) =
      (projectiveExactStructure S ω).projectiveStableFunctor.obj
        ((matrixFactorizationToMonProjective hω).obj Y) := by
  rw [stableMonProjectiveEquivPair, StableConflationExact.stableEquivalence_inverse,
    StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj]
  rfl

/-- Shift-commutation structure on the forward functor of `stableMonProjectiveEquivPair hω`. -/
@[instance_reducible]
noncomputable def stableMonProjectiveEquivPairFunctorCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let := (MatrixFactorization.splitExact_isFrobenius S ω).stableHasShift
    (stableMonProjectiveEquivPair hω).functor.CommShift ℤ :=
  StableConflationExact.stableEquivalenceFunctorCommShift
    (e := monProjectiveEquivMatrixFactorization hω)
    (stableConflationExact_monProjectiveToMatrixFactorization hω)
    (stableConflationExact_matrixFactorizationToMonProjective hω)
    (projectiveExactStructure_isFrobenius hω)
    (MatrixFactorization.splitExact_isFrobenius S ω)

/-- Shift-commutation structure on the inverse functor of `stableMonProjectiveEquivPair hω`. -/
@[instance_reducible]
noncomputable def stableMonProjectiveEquivPairInverseCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let := (MatrixFactorization.splitExact_isFrobenius S ω).stableHasShift
    (stableMonProjectiveEquivPair hω).inverse.CommShift ℤ :=
  StableConflationExact.stableEquivalenceInverseCommShift
    (e := monProjectiveEquivMatrixFactorization hω)
    (stableConflationExact_monProjectiveToMatrixFactorization hω)
    (stableConflationExact_matrixFactorizationToMonProjective hω)
    (projectiveExactStructure_isFrobenius hω)
    (MatrixFactorization.splitExact_isFrobenius S ω)

/-- The equivalence `stableMonProjectiveEquivPair hω` between the Frobenius stable categories
$\underline{\mathrm{Mon}}(\omega, \mathcal{P})$ and $\underline{\mathsf{Pair}}(\omega)$ is a
triangle equivalence. -/
theorem stableMonProjectiveEquivPair_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let := (MatrixFactorization.splitExact_isFrobenius S ω).stableHasShift
    let : ∀ n : ℤ,
        (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
      (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
    let : ∀ n : ℤ,
        (shiftFunctor (MatrixFactorization.splitExact S ω).ProjectiveStableCategory n).Additive :=
      (MatrixFactorization.splitExact_isFrobenius S ω).stableShiftFunctor_additive
    let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
    let := (MatrixFactorization.splitExact_isFrobenius S ω).stablePretriangulated
    let := stableMonProjectiveEquivPairFunctorCommShift hω
    let := stableMonProjectiveEquivPairInverseCommShift hω
    let := (stableMonProjectiveEquivPair hω).commShift_of_functor ℤ
    (stableMonProjectiveEquivPair hω).IsTriangulated :=
  StableConflationExact.stableEquivalenceIsTriangulated
    (e := monProjectiveEquivMatrixFactorization hω)
    (stableConflationExact_monProjectiveToMatrixFactorization hω)
    (stableConflationExact_matrixFactorizationToMonProjective hω)
    (projectiveExactStructure_isFrobenius hω)
    (MatrixFactorization.splitExact_isFrobenius S ω)

/-- The composed equivalence between the stable category
$\underline{\mathrm{Mon}}(\omega, \mathcal{P})$ and the category of D-branes of type B
$\mathsf{DB}(\omega) = \mathrm{HMF}(S, \omega)$ (`MatrixFactorization.HomotopyCategory`). -/
noncomputable def stableMonProjectiveEquivDB (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).ProjectiveStableCategory ≌
      MatrixFactorization.HomotopyCategory (S := S) (w := ω) :=
  (stableMonProjectiveEquivPair hω).trans (MatrixFactorization.stableHomotopyEquivalence S ω)

/-- On objects from `Mon(ω, P)`, the forward functor of `stableMonProjectiveEquivDB hω` sends
$(P_1 \xrightarrow{f} P_0)$ to the homotopy class of the matrix factorization
$(P_1 \xrightarrow{f} P_0 \xrightarrow{f_\Sigma} P_1)$. -/
@[simp]
theorem stableMonProjectiveEquivDB_functor_obj (hω : ω ∈ nonZeroDivisors S)
    (X : MonProjectiveCat S ω) :
    (stableMonProjectiveEquivDB hω).functor.obj
        ((projectiveExactStructure S ω).projectiveStableFunctor.obj X) =
      (MatrixFactorization.nullHomotopic (S := S) (w := ω)).quotientFunctor.obj
        (monProjectiveToMatrixFactorization.obj X) := by
  change (MatrixFactorization.stableHomotopyEquivalence S ω).functor.obj
      ((stableMonProjectiveEquivPair hω).functor.obj
        ((projectiveExactStructure S ω).projectiveStableFunctor.obj X)) = _
  rw [stableMonProjectiveEquivPair_functor_obj,
    MatrixFactorization.stableHomotopyEquivalence_functor,
    MatrixFactorization.stableToHomotopy_obj]

/-- Shift-commutation structure on the forward functor of `stableMonProjectiveEquivDB hω`. -/
@[instance_reducible]
noncomputable def stableMonProjectiveEquivDBFunctorCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    (stableMonProjectiveEquivDB hω).functor.CommShift ℤ := by
  let := (projectiveExactStructure_isFrobenius hω).stableHasShift
  let := (MatrixFactorization.splitExact_isFrobenius S ω).stableHasShift
  let := stableMonProjectiveEquivPairFunctorCommShift hω
  let := MatrixFactorization.stableToHomotopyCommShift S ω
  let : (MatrixFactorization.stableHomotopyEquivalence S ω).functor.CommShift ℤ :=
    Functor.CommShift.ofIso
      (eqToIso (MatrixFactorization.stableHomotopyEquivalence_functor S ω).symm) ℤ
  exact Functor.CommShift.comp
    (stableMonProjectiveEquivPair hω).functor
    (MatrixFactorization.stableHomotopyEquivalence S ω).functor

/-- Shift-commutation structure on the inverse functor of `stableMonProjectiveEquivDB hω`. -/
@[instance_reducible]
noncomputable def stableMonProjectiveEquivDBInverseCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    (stableMonProjectiveEquivDB hω).inverse.CommShift ℤ := by
  let := (projectiveExactStructure_isFrobenius hω).stableHasShift
  let := stableMonProjectiveEquivDBFunctorCommShift hω
  exact (stableMonProjectiveEquivDB hω).commShiftInverse ℤ

/-- The equivalence `stableMonProjectiveEquivDB hω` between the stable category
$\underline{\mathrm{Mon}}(\omega, \mathcal{P})$ and the triangulated category of D-branes of
type B $\mathsf{DB}(\omega)$ (`MatrixFactorization.HomotopyCategory`) is a triangle equivalence. -/
theorem stableMonProjectiveEquivDB_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let : ∀ n : ℤ,
        (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
      (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
    let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
    let := stableMonProjectiveEquivDBFunctorCommShift hω
    let := stableMonProjectiveEquivDBInverseCommShift hω
    let := (stableMonProjectiveEquivDB hω).commShift_of_functor ℤ
    (stableMonProjectiveEquivDB hω).IsTriangulated := by
  let := (projectiveExactStructure_isFrobenius hω).stableHasShift
  let := (MatrixFactorization.splitExact_isFrobenius S ω).stableHasShift
  let : ∀ n : ℤ,
      (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
    (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
  let : ∀ n : ℤ,
      (shiftFunctor (MatrixFactorization.splitExact S ω).ProjectiveStableCategory n).Additive :=
    (MatrixFactorization.splitExact_isFrobenius S ω).stableShiftFunctor_additive
  let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
  let := (MatrixFactorization.splitExact_isFrobenius S ω).stablePretriangulated
  let := stableMonProjectiveEquivPairFunctorCommShift hω
  let := stableMonProjectiveEquivPairInverseCommShift hω
  let := (stableMonProjectiveEquivPair hω).commShift_of_functor ℤ
  let := MatrixFactorization.stableToHomotopyCommShift S ω
  let : (MatrixFactorization.stableHomotopyEquivalence S ω).functor.CommShift ℤ :=
    Functor.CommShift.ofIso
      (eqToIso (MatrixFactorization.stableHomotopyEquivalence_functor S ω).symm) ℤ
  let := stableMonProjectiveEquivDBFunctorCommShift hω
  let := stableMonProjectiveEquivDBInverseCommShift hω
  let := (stableMonProjectiveEquivDB hω).commShift_of_functor ℤ
  have hPair : (stableMonProjectiveEquivPair hω).functor.IsTriangulated :=
    (stableMonProjectiveEquivPair_isTriangulated hω).leftAdjoint_isTriangulated
  have hToHom : (MatrixFactorization.stableToHomotopy S ω).IsTriangulated :=
    MatrixFactorization.stableToHomotopy_isTriangulated S ω
  have hCompat := Functor.CommShift.ofIso_compatibility
    (eqToIso (MatrixFactorization.stableHomotopyEquivalence_functor S ω).symm) ℤ
  have hHomotopy : (MatrixFactorization.stableHomotopyEquivalence S ω).functor.IsTriangulated :=
    Functor.isTriangulated_of_iso
      (eqToIso (MatrixFactorization.stableHomotopyEquivalence_functor S ω).symm)
  exact Equivalence.IsTriangulated.mk' (stableMonProjectiveEquivDB hω)
    (inferInstanceAs
      ((stableMonProjectiveEquivPair hω).functor ⋙
        (MatrixFactorization.stableHomotopyEquivalence S ω).functor).IsTriangulated)

end TriangleEquivalences

/-! ### 4. Non-Vacuity Witness on the Local Hypersurface Pair `(ℤ_{(2)}, 4)` -/

section NonVacuityWitness

/-- Non-vacuity witness: over the commutative Noetherian local ring $S = \mathbb{Z}_{(2)}$ with
non-zerodivisor $\omega = 4 \in \mathfrak{m}$ (giving the singular hypersurface factor ring
$\mathbb{Z}_{(2)}/(4) \cong \mathbb{Z}/4\mathbb{Z}$), there exists an object
$X = (S \xrightarrow{\cdot 2} S)$ of $\mathrm{Mon}(4, \mathcal{P})$ whose images in both
$\underline{\mathrm{Mon}}(4, \mathcal{P})$ and $\mathsf{DB}(4)$ under
`stableMonProjectiveEquivDB` are nonzero. -/
theorem exists_nonzero_stableMonProjectiveEquivDB_intLocTwo :
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let ω : R := algebraMap ℤ R 4
    ∃ (hω : ω ∈ nonZeroDivisors R),
      ω ∈ IsLocalRing.maximalIdeal R ∧
      ∃ X : MonProjectiveCat R ω,
        ¬ IsZero ((projectiveExactStructure R ω).projectiveStableFunctor.obj X) ∧
        ¬ IsZero ((stableMonProjectiveEquivDB hω).functor.obj
          ((projectiveExactStructure R ω).projectiveStableFunctor.obj X)) := by
  intro R ω
  have hDom : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  let two : R := algebraMap ℤ R 2
  have htwo_mul : two * two = ω := by
    change algebraMap ℤ R 2 * algebraMap ℤ R 2 = algebraMap ℤ R 4
    rw [← map_mul]
    norm_num
  have htwo_ne : two ≠ 0 := by
    intro h0
    have hinj := FaithfulSMul.algebraMap_injective ℤ R
    exact (by decide : (2 : ℤ) ≠ 0) (hinj (h0.trans (map_zero _).symm))
  have hω_ne : ω ≠ 0 := by
    rw [← htwo_mul]
    exact mul_ne_zero htwo_ne htwo_ne
  have hω : ω ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hω_ne
  have htwo_mem : two ∈ IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))
  have htwo_not_unit : ¬ IsUnit two := (IsLocalRing.mem_maximalIdeal two).mp htwo_mem
  have hω_mem : ω ∈ IsLocalRing.maximalIdeal R := by
    rw [← htwo_mul]
    exact Ideal.mul_mem_left _ two htwo_mem
  let M : FGModuleCat.{0} R := FGModuleCat.of R R
  let mulTwo : R →ₗ[R] R := LinearMap.lsmul R R two
  let f : M ⟶ M := FGModuleCat.ofHom mulTwo
  have hmono : Mono f :=
    (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective (ModuleCat.ofHom mulTwo)).mpr (mul_right_injective₀ htwo_ne))
  have hcok : ∀ p : M, ω • p ∈ LinearMap.range f.hom.hom := fun p ↦ by
    refine ⟨two * p, ?_⟩
    change two * (two * p) = ω * p
    rw [← mul_assoc, htwo_mul]
  let X : MonProjectiveCat R ω := mkMonProjective f inferInstance inferInstance hcok
  have hf_comp : f ≫ f = ω • 𝟙 M := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change two * (two * x) = ω * x
    rw [← mul_assoc, htwo_mul]
  have hσ : sigmaHom ((monProjectiveToMonGorensteinProjective (S := R) (ω := ω)).obj X) = f :=
    (eq_sigmaHom_of_comp_hom _ hf_comp).symm
  have hDB_nonzero :
      ¬ IsZero ((stableMonProjectiveEquivDB hω).functor.obj
        ((projectiveExactStructure R ω).projectiveStableFunctor.obj X)) := by
    rw [stableMonProjectiveEquivDB_functor_obj, MorphismIdeal.isZero_quotientFunctor_obj_iff,
      MatrixFactorization.mem_nullHomotopic_iff]
    rintro ⟨h₀, h₁, hh⟩
    let h₀' : M ⟶ M := h₀
    let h₁' : M ⟶ M := h₁
    have h1 := congrArg (fun k ↦ k.f₀.hom.hom (1 : R)) hh
    simp only [CurvedDuplex.nullHomotopicMap_f₀, ObjectProperty.FullSubcategory.id_hom,
      CurvedDuplex.id_f₀, monProjectiveToMatrixFactorization_obj_d₀,
      monProjectiveToMatrixFactorization_obj_d₁, hσ] at h1
    have h1'' : h₁'.hom.hom (two • (1 : R)) + two * h₀'.hom.hom (1 : R) = 1 := h1
    rw [map_smul, smul_eq_mul] at h1''
    have hmul : two * (h₁'.hom.hom (1 : R) + h₀'.hom.hom (1 : R)) = 1 := by
      rw [mul_add]
      exact h1''
    exact htwo_not_unit (IsUnit.of_mul_eq_one _ hmul)
  have hSt_nonzero : ¬ IsZero ((projectiveExactStructure R ω).projectiveStableFunctor.obj X) :=
    fun hz ↦ hDB_nonzero ((stableMonProjectiveEquivDB hω).functor.map_isZero hz)
  exact ⟨hω, hω_mem, X, hSt_nonzero, hDB_nonzero⟩

end NonVacuityWitness

end Papers.arxiv_2405_16514
