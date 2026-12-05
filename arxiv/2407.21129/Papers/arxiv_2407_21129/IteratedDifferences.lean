module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21129.DifferenceOperator
public import Papers.arxiv_2407_21129.FiniteSurjection
public import Papers.arxiv_2407_21129.PolynomialAndDividedPower

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Iterated Differences and the Difference Soft Species

Formalization of Section 5.1 (`Section5.tex`, lines 1–338) of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`): the naive second
difference counterexample on $F(X) = X^2$ (`naiveSecondDiff_counterexample_sq`), translation
functors $S_A(X) = X \oplus A$ (`translationFunctor`, `isTaut_translationFunctor`,
`translationSubsetInclusion`), set-indexed difference functors $D_A[F]$ as taut and complemented
subfunctors (`\label{Prop-DATaut}`: `iteratedDiffSubfunctor`, `iteratedDiff`,
`properUnionCoprodIteratedDiffIso`, `isTaut_iteratedDiff`, `iteratedDiffMap`), iterated composition
$D_A[D_B[F]] \cong D_{A \oplus B}[F]$ (`iteratedDiffIteratedIso`), finite iterated differences
$\Delta^n[F] \cong D_n[F]$ and the proper-monomorphism criterion (`\label{Cor-DeltaK}`:
`deltaIter`, `deltaIterIsoIteratedDiffFin`, `mem_iteratedDiffSubfunctor_ulift_fin_iff_properMono`),
and the soft species functors $\Delta^*_A$ and $\Delta^* = \Delta^*_0$ (`\label{Prop-FunSurj}`,
`\label{Prop-FunTaut}`: `deltaStarAtObj`, `deltaStarAtFunctor`, `deltaStarFunctor`,
`deltaStarIncl`, `mem_range_deltaStarIncl_app_iff_properMono`). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section HelpersAndNaiveRemark
universe u

private lemma map_map_eq (F : Type u ⥤ Type u) {U V W : Type u} (f : U → V) (g : V → W)
    (h : U → W) (hfg : ∀ u, g (f u) = h u) (x : F.obj U) :
    F.map (↾g) (F.map (↾f) x) = F.map (↾h) x :=
  (F.map_comp_apply (↾f) (↾g) x).symm.trans (congrArg (fun k : U → W ↦ F.map (↾k) x) (funext hfg))

private lemma map_map_comm (F : Type u ⥤ Type u) {U V₁ V₂ W : Type u} (f₁ : U → V₁)
    (g₁ : V₁ → W) (f₂ : U → V₂) (g₂ : V₂ → W) (h : ∀ u, g₁ (f₁ u) = g₂ (f₂ u)) (x : F.obj U) :
    F.map (↾g₁) (F.map (↾f₁) x) = F.map (↾g₂) (F.map (↾f₂) x) :=
  (map_map_eq F f₁ g₁ (g₂ ∘ f₂) h x).trans (map_map_eq F f₂ g₂ (g₂ ∘ f₂) (fun _ ↦ rfl) x).symm

private lemma map_map_id (F : Type u ⥤ Type u) {U V : Type u} (f : U → V) (g : V → U)
    (hfg : ∀ u, g (f u) = u) (x : F.obj U) : F.map (↾g) (F.map (↾f) x) = x :=
  (map_map_eq F f g (fun u ↦ u) hfg x).trans <| by
    have hid : (↾(fun u : U ↦ u) : U ⟶ U) = 𝟙 U := rfl; rw [hid, F.map_id]; rfl

private lemma exists_notMem_of_ne_univ {α : Type*} {s : Set α} (hs : s ≠ Set.univ) :
    ∃ a : α, a ∉ s := by
  classical by_contra! h; exact hs (Set.eq_univ_of_forall h)

/-- Demonstration on $F(X) = X^2$ (`powerFunctor (Fin 2)`) of why the naive second difference
$F((X \oplus 1) \oplus 1) \setminus F(X \oplus 1)$ differs from $\Delta[\Delta[F]](X)$: the
constant tuple sending both coordinates to the outer `Sum.inr PUnit.unit` avoids $F(X \oplus 1)$
under the outer `shiftInclusion`, yet comes from $\Delta[F](X)$ under `(delta F).map` of the inner
`shiftInclusion` and therefore never arises from $\Delta[\Delta[F]](X)$. -/
theorem naiveSecondDiff_counterexample_sq (X : Type u) :
    have : IsTaut (powerFunctor.{0, u} (Fin 2)) := isTaut_powerFunctor (Fin 2)
    let u₀ : (powerFunctor.{0, u} (Fin 2)).obj ((X ⊕ PUnit.{u + 1}) ⊕ PUnit.{u + 1}) :=
      fun _ ↦ Sum.inr PUnit.unit
    u₀ ∈ (deltaSubfunctor (powerFunctor.{0, u} (Fin 2))).obj (X ⊕ PUnit.{u + 1}) ∧
      ∀ w : (delta (delta (powerFunctor.{0, u} (Fin 2)))).obj X, w.1.1 ≠ u₀ := by
  have : IsTaut (powerFunctor.{0, u} (Fin 2)) := isTaut_powerFunctor (Fin 2)
  refine ⟨fun ⟨φ, hφ⟩ ↦ Sum.inl_ne_inr (congrFun hφ 0), fun w hw ↦ ?_⟩
  let v₀ : (delta (powerFunctor.{0, u} (Fin 2))).obj X :=
    ⟨fun _ ↦ Sum.inr PUnit.unit, fun ⟨ψ, hψ⟩ ↦ Sum.inl_ne_inr (congrFun hψ 0)⟩
  exact w.2 ⟨v₀, delta_ext hw.symm⟩

end HelpersAndNaiveRemark

section TranslationFunctor
universe u

/-- The translation endofunctor $S_A(X) = X \oplus A$ on `Type u`. -/
def translationFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := X ⊕ A; map f := ↾Sum.map f id
  map_id _ := by ext x; cases x <;> rfl
  map_comp _ _ := by ext x; cases x <;> rfl
/-- Object evaluation of `translationFunctor`. -/
@[simp, grind =] lemma translationFunctor_obj (A X : Type u) :
    (translationFunctor A).obj X = (X ⊕ A) := rfl
/-- Morphism formula for `translationFunctor`. -/
@[simp] lemma translationFunctor_map (A : Type u) {X Y : Type u} (f : X ⟶ Y) :
    (translationFunctor A).map f = ↾Sum.map f id := rfl
/-- Morphism evaluation of `translationFunctor`. -/
@[grind =] lemma translationFunctor_map_apply (A : Type u) {X Y : Type u} (f : X ⟶ Y)
    (x : X ⊕ A) : (translationFunctor A).map f x = Sum.map f id x := rfl

private lemma isPullback_sumMap_id_left {A P X Y Z : Type u} {fst : P → X} {snd : P → Y}
    {f : X → Z} {g : Y → Z} (hp : IsPullback (↾fst) (↾snd) (↾f) (↾g)) :
    IsPullback (↾Sum.map (id : A → A) fst) (↾Sum.map (id : A → A) snd)
      (↾Sum.map (id : A → A) f) (↾Sum.map (id : A → A) g) := by
  rw [Types.isPullback_iff] at hp ⊢
  refine ⟨by ext (a | p); exacts [rfl, congrArg Sum.inr (ConcreteCategory.congr_hom hp.1 p)],
    ?_, ?_⟩
  · rintro (a₁ | p₁) (a₂ | p₂) ⟨h₁, h₂⟩
    · exact congrArg Sum.inl (Sum.inl_injective h₁)
    · exact absurd h₁ Sum.inl_ne_inr
    · exact absurd h₁ Sum.inr_ne_inl
    · exact congrArg Sum.inr (hp.2.1 p₁ p₂ ⟨Sum.inr_injective h₁, Sum.inr_injective h₂⟩)
  · rintro (a₁ | x) (a₂ | y) hxy
    · obtain rfl : a₁ = a₂ := Sum.inl_injective hxy; exact ⟨Sum.inl a₁, rfl, rfl⟩
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inr_ne_inl
    · obtain ⟨p, hp₁, hp₂⟩ := hp.2.2 x y (Sum.inr_injective hxy)
      exact ⟨Sum.inr p, congrArg Sum.inr hp₁, congrArg Sum.inr hp₂⟩

/-- Every translation functor $S_A(X) = X \oplus A$ on `Type u` is taut. -/
theorem isTaut_translationFunctor (A : Type u) : IsTaut (translationFunctor A) where
  map_isPullback {_ _ _ _ _ _ _ _} _ hp := by
    rw [Types.isPullback_iff]; refine ⟨by rw [← map_comp, ← map_comp, hp.w], ?_, ?_⟩
    · rintro (x₁ | a₁) (x₂ | a₂) ⟨h₁, h₂⟩
      · exact congrArg Sum.inl
          (Types.ext_of_isPullback hp (Sum.inl_injective h₁) (Sum.inl_injective h₂))
      · exact absurd h₁ Sum.inl_ne_inr
      · exact absurd h₁ Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective h₁)
    · rintro (x | a₁) (y | a₂) hxy
      · obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback hp x y (Sum.inl_injective hxy)
        exact ⟨Sum.inl p, congrArg Sum.inl hp₁, congrArg Sum.inl hp₂⟩
      · exact absurd hxy Sum.inl_ne_inr
      · exact absurd hxy Sum.inr_ne_inl
      · obtain rfl : a₁ = a₂ := Sum.inr_injective hxy; exact ⟨Sum.inr a₁, rfl, rfl⟩

/-- Typeclass instance witnessing that `translationFunctor A` is taut. -/
instance instIsTautTranslationFunctor (A : Type u) : IsTaut (translationFunctor A) :=
  isTaut_translationFunctor A

/-- Canonical natural transformation $S_{A_0} \longrightarrow S_A$ induced by $A_0 \subseteq A$. -/
def translationSubsetInclusion {A : Type u} (A₀ : Set A) :
    translationFunctor ↥A₀ ⟶ translationFunctor A where
  app _ := ↾Sum.map id (Subtype.val : A₀ → A); naturality _ _ _ := by ext x; cases x <;> rfl
/-- Component formula for `translationSubsetInclusion`. -/
@[simp] lemma translationSubsetInclusion_app {A : Type u} (A₀ : Set A) (X : Type u) :
    (translationSubsetInclusion A₀).app X = ↾Sum.map id (Subtype.val : A₀ → A) := rfl
/-- Component evaluation of `translationSubsetInclusion`. -/
@[grind =] lemma translationSubsetInclusion_app_apply {A : Type u} (A₀ : Set A) (X : Type u)
    (x : X ⊕ ↥A₀) :
    (translationSubsetInclusion A₀).app X x = Sum.map id (Subtype.val : A₀ → A) x := rfl
/-- Each component of `translationSubsetInclusion A₀` is a monomorphism in `Type u`. -/
instance mono_translationSubsetInclusion_app {A : Type u} (A₀ : Set A) (X : Type u) :
    Mono ((translationSubsetInclusion A₀).app X) :=
  (ofHom_mono_iff_injective _).2
    (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩)

/-- For any subset $A_0 \subseteq A$, `translationSubsetInclusion A₀` is cartesian. -/
theorem isCartesianNatTrans_translationSubsetInclusion {A : Type u} (A₀ : Set A) :
    IsCartesianNatTrans (translationSubsetInclusion A₀) := by
  rw [isCartesianNatTrans_iff]; intro X Y f; rw [Types.isPullback_iff]
  refine ⟨by ext z; cases z <;> rfl, ?_, ?_⟩
  · rintro (x₁ | a₁) (x₂ | a₂) ⟨h₁, _⟩
    · exact congrArg Sum.inl (Sum.inl_injective h₁)
    · exact absurd h₁ Sum.inl_ne_inr
    · exact absurd h₁ Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h₁))
  · rintro (x | a) (y | b) hxy
    · exact ⟨Sum.inl x, rfl, congrArg Sum.inl (Sum.inl_injective hxy)⟩
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inr_ne_inl
    · have hab : a = b.1 := Sum.inr_injective hxy
      exact ⟨Sum.inr ⟨a, hab ▸ b.2⟩, rfl, congrArg Sum.inr (Subtype.ext hab)⟩

end TranslationFunctor

section IteratedDiff
universe u

/-- The subfunctor $D_A[F] \subseteq F \circ S_A$ of a taut endofunctor $F : \mathbf{Set} \to
\mathbf{Set}$, consisting at $X$ of those elements of $F(X \oplus A)$ outside the image of
$F(X \oplus A_0) \to F(X \oplus A)$ for every proper subset $A_0 \subsetneq A$. -/
def iteratedDiffSubfunctor (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    Subfunctor (translationFunctor A ⋙ F) where
  obj X := { a : F.obj (X ⊕ A) | ∀ A₀ : Set A, A₀ ≠ Set.univ →
      a ∉ Set.range (F.map (↾Sum.map id (Subtype.val : A₀ → A))) }
  map {_ Y} f a ha A₀ hA₀ hmem := by
    have heq := Types.range_fst_of_isPullback
      (IsTaut.map_isPullback (F := F)
        ((isCartesianNatTrans_translationSubsetInclusion A₀).isPullback f))
    exact ha A₀ hA₀ ((Set.ext_iff.mp heq a).mpr hmem)
/-- Object evaluation of `iteratedDiffSubfunctor`. -/
@[simp] lemma iteratedDiffSubfunctor_obj (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    (X : Type u) : (iteratedDiffSubfunctor A F).obj X =
      { a : F.obj (X ⊕ A) | ∀ A₀ : Set A, A₀ ≠ Set.univ →
        a ∉ Set.range (F.map (↾Sum.map id (Subtype.val : A₀ → A))) } := rfl
/-- Membership criterion for `iteratedDiffSubfunctor`. -/
@[grind =] lemma mem_iteratedDiffSubfunctor_iff (A : Type u) (F : Type u ⥤ Type u)
    [IsTaut F] (X : Type u) (a : F.obj (X ⊕ A)) :
    a ∈ (iteratedDiffSubfunctor A F).obj X ↔ ∀ A₀ : Set A, A₀ ≠ Set.univ →
      a ∉ Set.range (F.map (↾Sum.map id (Subtype.val : A₀ → A))) := Iff.rfl

/-- The $A$-indexed difference endofunctor $D_A[F] : \mathrm{Type}\ u \⥤ \mathrm{Type}\ u$ of a
taut functor $F$. -/
def iteratedDiff (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] : Type u ⥤ Type u :=
  (iteratedDiffSubfunctor A F).toFunctor
/-- Definitional unfolding of `iteratedDiff`. -/
lemma iteratedDiff_def (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff A F = (iteratedDiffSubfunctor A F).toFunctor := rfl
/-- Object evaluation of `iteratedDiff`. -/
@[simp] lemma iteratedDiff_obj (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] (X : Type u) :
    (iteratedDiff A F).obj X = ↑((iteratedDiffSubfunctor A F).obj X) := rfl
/-- Morphism evaluation of `iteratedDiff` on underlying values. -/
@[grind =] lemma iteratedDiff_map_apply (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    {X Y : Type u} (f : X ⟶ Y) (x : (iteratedDiff A F).obj X) :
    ((iteratedDiff A F).map f x).1 = F.map ((translationFunctor A).map f) x.1 := rfl
/-- Extensionality for elements of `(iteratedDiff A F).obj X`. -/
@[ext] lemma iteratedDiff_ext {A : Type u} {F : Type u ⥤ Type u} [IsTaut F] {X : Type u}
    {x y : (iteratedDiff A F).obj X} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Canonical subfunctor inclusion $D_A[F] \longrightarrow F \circ S_A$. -/
def iteratedDiffι (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff A F ⟶ translationFunctor A ⋙ F := (iteratedDiffSubfunctor A F).ι
/-- Definitional unfolding of `iteratedDiffι`. -/
lemma iteratedDiffι_def (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiffι A F = (iteratedDiffSubfunctor A F).ι := rfl
/-- Component evaluation of `iteratedDiffι`. -/
@[grind =] lemma iteratedDiffι_app_apply (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    (X : Type u) (x : (iteratedDiff A F).obj X) : (iteratedDiffι A F).app X x = x.1 := rfl

/-- The subfunctor inclusion `iteratedDiffι A F` is cartesian. -/
theorem isCartesianNatTrans_iteratedDiffι (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    IsCartesianNatTrans (iteratedDiffι A F) := by
  rw [isCartesianNatTrans_iff]; intro X Y f; rw [Types.isPullback_iff]
  refine ⟨((iteratedDiffι A F).naturality f).symm, fun _ _ ⟨h, _⟩ ↦ Subtype.ext h,
    fun a b hab ↦ ?_⟩
  have hmem : a ∈ (iteratedDiffSubfunctor A F).obj X := fun A₀ hA₀ ⟨z, hz⟩ ↦
    b.2 A₀ hA₀ ⟨F.map (↾Sum.map f (id : ↥A₀ → ↥A₀)) z,
      (map_map_comm F (Sum.map f (id : ↥A₀ → ↥A₀)) (Sum.map id (Subtype.val : A₀ → A))
        (Sum.map id (Subtype.val : A₀ → A)) (Sum.map f id) (by rintro (w | u) <;> rfl) z).trans
        ((congrArg _ hz).trans hab)⟩
  exact ⟨⟨a, hmem⟩, rfl, Subtype.ext hab⟩

/-- The subfunctor inclusion `iteratedDiffι A F` is taut. -/
theorem isTautNatTrans_iteratedDiffι (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    IsTautNatTrans (iteratedDiffι A F) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_iteratedDiffι A F)

/-- Proposition: for any set `A` and taut functor `F`, `iteratedDiff A F`
($D_A[F]$) is a taut functor. -/
theorem isTaut_iteratedDiff (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    IsTaut (iteratedDiff A F) :=
  IsTaut.of_natTrans (iteratedDiffι A F) (isTautNatTrans_iteratedDiffι A F)

/-- Typeclass instance witnessing that `iteratedDiff A F` is taut. -/
instance instIsTautIteratedDiff (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    IsTaut (iteratedDiff A F) := isTaut_iteratedDiff A F

/-- The proper-subset union subfunctor $\bigcup_{A_0 \subsetneq A} F(X \oplus A_0) \subseteq
F(X \oplus A)$, whose point-by-point complement in $F \circ S_A$ is `iteratedDiffSubfunctor A F`. -/
def properUnionSubfunctor (A : Type u) (F : Type u ⥤ Type u) :
    Subfunctor (translationFunctor A ⋙ F) where
  obj X := { a : F.obj (X ⊕ A) | ∃ A₀ : Set A, A₀ ≠ Set.univ ∧
      a ∈ Set.range (F.map (↾Sum.map id (Subtype.val : A₀ → A))) }
  map {_ _} f _ h := by
    obtain ⟨A₀, hA₀, z, hz⟩ := h
    exact ⟨A₀, hA₀, F.map (↾Sum.map f (id : ↥A₀ → ↥A₀)) z,
      (map_map_comm F (Sum.map f (id : ↥A₀ → ↥A₀)) (Sum.map id (Subtype.val : A₀ → A))
        (Sum.map id (Subtype.val : A₀ → A)) (Sum.map f id) (by rintro (w | u) <;> rfl) z).trans
        (congrArg _ hz)⟩
/-- Membership criterion for `properUnionSubfunctor`. -/
@[simp, grind =] lemma mem_properUnionSubfunctor_iff (A : Type u) (F : Type u ⥤ Type u)
    (X : Type u) (a : F.obj (X ⊕ A)) :
    a ∈ (properUnionSubfunctor A F).obj X ↔ ∃ A₀ : Set A, A₀ ≠ Set.univ ∧
      a ∈ Set.range (F.map (↾Sum.map id (Subtype.val : A₀ → A))) := Iff.rfl

/-- Complemented-subfunctor coproduct decomposition (`Section5.tex:137–145`):
$(\bigcup_{A_0 \subsetneq A} F(\cdot \oplus A_0)) \amalg D_A[F] \cong F \circ S_A$. -/
@[no_expose]
noncomputable def properUnionCoprodIteratedDiffIso (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    (properUnionSubfunctor A F).toFunctor ⨿ iteratedDiff A F ≅ translationFunctor A ⋙ F := by
  classical
  let c := BinaryCofan.mk (properUnionSubfunctor A F).ι (iteratedDiffι A F)
  have hc : IsColimit c := BinaryCofan.IsColimit.mk c
    (fun {T} f₁ f₂ ↦
      { app := fun X ↦ ↾fun z ↦
          if hz : z ∈ (properUnionSubfunctor A F).obj X then f₁.app X ⟨z, hz⟩
          else f₂.app X ⟨z, fun A₀ hA₀ hm ↦ hz ⟨A₀, hA₀, hm⟩⟩
        naturality := fun {X Y} g ↦ by
          ext z
          change (if hz : F.map (↾Sum.map g id) z ∈ (properUnionSubfunctor A F).obj Y then
              f₁.app Y ⟨_, hz⟩ else f₂.app Y ⟨_, fun A₀ hA₀ hm ↦ hz ⟨A₀, hA₀, hm⟩⟩) =
            T.map g (if hz : z ∈ (properUnionSubfunctor A F).obj X then f₁.app X ⟨z, hz⟩
              else f₂.app X ⟨z, fun A₀ hA₀ hm ↦ hz ⟨A₀, hA₀, hm⟩⟩)
          split_ifs with hY hX hX
          · exact NatTrans.naturality_apply f₁ g ⟨z, hX⟩
          · obtain ⟨A₀, hA₀, hm⟩ := hY
            exact absurd hm (((iteratedDiff A F).map g ⟨z, fun B hB h ↦ hX ⟨B, hB, h⟩⟩).2 A₀ hA₀)
          · exact absurd ((properUnionSubfunctor A F).map g hX) hY
          · exact NatTrans.naturality_apply f₂ g ⟨z, fun A₀ hA₀ hm ↦ hX ⟨A₀, hA₀, hm⟩⟩ })
    (fun f₁ _ ↦ by
      ext X x; change (if hz : x.1 ∈ _ then f₁.app X ⟨x.1, hz⟩ else _) = _
      split_ifs with h; exacts [rfl, absurd x.2 h])
    (fun f₁ f₂ ↦ by
      ext X y
      change (if hz : y.1 ∈ (properUnionSubfunctor A F).obj X then f₁.app X ⟨y.1, hz⟩
        else f₂.app X ⟨y.1, fun A₀ hA₀ hm ↦ hz ⟨A₀, hA₀, hm⟩⟩) = _
      split_ifs with h; · obtain ⟨A₀, hA₀, hm⟩ := h; exact absurd hm (y.2 A₀ hA₀)
      · rfl)
    (fun f₁ f₂ m h₁ h₂ ↦ by
      ext X z; change m.app X z = if hz : z ∈ _ then f₁.app X ⟨z, hz⟩ else f₂.app X ⟨z, _⟩
      split_ifs with hz
      · exact ConcreteCategory.congr_hom (congr_app h₁ X) ⟨z, hz⟩
      · exact ConcreteCategory.congr_hom (congr_app h₂ X) ⟨z, fun A₀ hA₀ hm ↦ hz ⟨A₀, hA₀, hm⟩⟩)
  exact colimit.isoColimitCocone ⟨c, hc⟩

/-- Action of $D_A$ on a taut natural transformation $t : F \longrightarrow G$. -/
def iteratedDiffMap (A : Type u) {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (t : F ⟶ G)
    (ht : IsTautNatTrans t) : iteratedDiff A F ⟶ iteratedDiff A G where
  app X := ↾fun x ↦ ⟨t.app (X ⊕ A) x.1, fun A₀ hA₀ hmem ↦ by
    have heq := Types.range_snd_of_isPullback
      (ht.isPullback ((translationSubsetInclusion A₀).app X))
    exact x.2 A₀ hA₀ ((Set.ext_iff.mp heq x.1).mpr hmem)⟩
  naturality _ _ f := by ext x; exact NatTrans.naturality_apply t ((translationFunctor A).map f) x.1
/-- Underlying-value evaluation of `iteratedDiffMap`. -/
@[grind =] lemma iteratedDiffMap_app_val (A : Type u) {F G : Type u ⥤ Type u}
    [IsTaut F] [IsTaut G] (t : F ⟶ G) (ht : IsTautNatTrans t) (X : Type u)
    (x : (iteratedDiff A F).obj X) :
    ((iteratedDiffMap A t ht).app X x).1 = t.app (X ⊕ A) x.1 := rfl
/-- Compatibility of `iteratedDiffMap` with `iteratedDiffι`. -/
@[reassoc (attr := simp)] lemma iteratedDiffMap_ι (A : Type u) {F G : Type u ⥤ Type u}
    [IsTaut F] [IsTaut G] (t : F ⟶ G) (ht : IsTautNatTrans t) :
    iteratedDiffMap A t ht ≫ iteratedDiffι A G =
      iteratedDiffι A F ≫ whiskerLeft (translationFunctor A) t := rfl
/-- Functoriality of `iteratedDiffMap` on identities. -/
@[simp] lemma iteratedDiffMap_id (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiffMap A (𝟙 F) (isTautNatTrans_id F) = 𝟙 (iteratedDiff A F) := by ext X x; rfl
/-- Functoriality of `iteratedDiffMap` on compositions. -/
lemma iteratedDiffMap_comp (A : Type u) {F G H : Type u ⥤ Type u}
    [IsTaut F] [IsTaut G] [IsTaut H] (t : F ⟶ G) (ht : IsTautNatTrans t)
    (u : G ⟶ H) (hu : IsTautNatTrans u) :
    iteratedDiffMap A (t ≫ u) (ht.comp hu) =
      iteratedDiffMap A t ht ≫ iteratedDiffMap A u hu := by ext X x; rfl

/-- Natural isomorphism $D_A[F] \cong D_A[G]$ induced by $e : F \cong G$. -/
def iteratedDiffMapIso (A : Type u) {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (e : F ≅ G) :
    iteratedDiff A F ≅ iteratedDiff A G where
  hom := iteratedDiffMap A e.hom (IsTautNatTrans.of_isIso e.hom)
  inv := iteratedDiffMap A e.inv (IsTautNatTrans.of_isIso e.inv)
  hom_inv_id := by rw [← iteratedDiffMap_comp]; simp
  inv_hom_id := by rw [← iteratedDiffMap_comp]; simp

/-- If $t : F \longrightarrow G$ is taut, then `iteratedDiffMap A t ht` ($D_A[t]$) is taut. -/
theorem isTautNatTrans_iteratedDiffMap (A : Type u) {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) : IsTautNatTrans (iteratedDiffMap A t ht) := by
  rw [isTautNatTrans_iff]; intro X Y m hm
  have : Mono ((translationFunctor A).map m) := (ofHom_mono_iff_injective _).2
    (Sum.map_injective.2 ⟨(mono_iff_injective _).1 hm, Function.injective_id⟩)
  have hOuter : IsPullback ((iteratedDiffMap A t ht).app X ≫ (iteratedDiffι A G).app X)
      ((iteratedDiff A F).map m) ((translationFunctor A ⋙ G).map m)
      ((iteratedDiffMap A t ht).app Y ≫ (iteratedDiffι A G).app Y) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, iteratedDiffMap_ι]
    exact IsPullback.paste_horiz ((isCartesianNatTrans_iteratedDiffι A F).isPullback m)
      (ht.isPullback ((translationFunctor A).map m))
  exact IsPullback.of_right hOuter ((iteratedDiffMap A t ht).naturality m).symm
    ((isCartesianNatTrans_iteratedDiffι A G).isPullback m)

private lemma map_mem_iteratedDiff_of_equiv {C D : Type u} (σ : C ≃ D) (F : Type u ⥤ Type u)
    [IsTaut F] (X : Type u) (x : F.obj (X ⊕ C)) (hx : x ∈ (iteratedDiffSubfunctor C F).obj X) :
    F.map (↾Sum.map id σ) x ∈ (iteratedDiffSubfunctor D F).obj X := by
  intro D₀ hD₀ ⟨z, hz⟩
  let C₀ : Set C := σ ⁻¹' D₀
  have hC₀ : C₀ ≠ Set.univ := FiniteSurjection.preimage_ne_univ_of_surjective σ.surjective hD₀
  let σ₀Inv : ↥D₀ → ↥C₀ := fun d ↦ ⟨σ.symm d.1, by simp [C₀, σ.apply_symm_apply, d.2]⟩
  refine hx C₀ hC₀ ⟨F.map (↾Sum.map id σ₀Inv) z, ?_⟩
  exact (map_map_comm F (Sum.map id σ₀Inv) (Sum.map id (Subtype.val : C₀ → C))
    (Sum.map id (Subtype.val : D₀ → D)) (Sum.map id σ.symm) (by rintro (w | d) <;> rfl) z).trans
    ((congrArg _ hz).trans (map_map_id F _ _ (by rintro (w | c) <;> simp) x))

/-- Natural isomorphism $D_A[F] \cong D_B[F]$ induced by a bijection $e : A \simeq B$. -/
def iteratedDiffEquivIso {A B : Type u} (e : A ≃ B) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff A F ≅ iteratedDiff B F :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun x ↦ ⟨F.map (↾Sum.map id e) x.1,
           by exact map_mem_iteratedDiff_of_equiv e F X x.1 x.2⟩
         invFun := fun y ↦ ⟨F.map (↾Sum.map id e.symm) y.1,
           by exact map_mem_iteratedDiff_of_equiv e.symm F X y.1 y.2⟩
         left_inv := fun x ↦ by
           exact iteratedDiff_ext (map_map_id F _ _ (by rintro (w | a) <;> simp) x.1)
         right_inv := fun y ↦ by
           exact iteratedDiff_ext (map_map_id F _ _ (by rintro (w | b) <;> simp) y.1) } :
        (iteratedDiff A F).obj X ≃ (iteratedDiff B F).obj X).toIso)
    fun {_ _} _ ↦ by ext x; exact map_map_comm F _ _ _ _ (by rintro (w | a) <;> rfl) x.1
/-- Forward evaluation of `iteratedDiffEquivIso`. -/
@[grind =] lemma iteratedDiffEquivIso_hom_app_val {A B : Type u} (e : A ≃ B)
    (F : Type u ⥤ Type u) [IsTaut F] (X : Type u) (x : (iteratedDiff A F).obj X) :
    ((iteratedDiffEquivIso e F).hom.app X x).1 = F.map (↾Sum.map id e) x.1 := rfl
/-- Inverse evaluation of `iteratedDiffEquivIso`. -/
@[grind =] lemma iteratedDiffEquivIso_inv_app_val {A B : Type u} (e : A ≃ B)
    (F : Type u ⥤ Type u) [IsTaut F] (X : Type u) (y : (iteratedDiff B F).obj X) :
    ((iteratedDiffEquivIso e F).inv.app X y).1 = F.map (↾Sum.map id e.symm) y.1 := rfl

end IteratedDiff

section IteratedDiffComposition
universe u

private lemma mem_iteratedDiff_iterated_iff (A B : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    (X : Type u) (x : F.obj ((X ⊕ A) ⊕ B)) :
    (∃ hx : x ∈ (iteratedDiffSubfunctor B F).obj (X ⊕ A),
        (⟨x, hx⟩ : (iteratedDiff B F).obj (X ⊕ A)) ∈
          (iteratedDiffSubfunctor A (iteratedDiff B F)).obj X) ↔
      (∀ B₀ : Set B, B₀ ≠ Set.univ →
          x ∉ Set.range (F.map (↾Sum.map id (Subtype.val : B₀ → B)))) ∧
      (∀ A₀ : Set A, A₀ ≠ Set.univ →
          x ∉ Set.range (F.map (↾Sum.map (Sum.map id (Subtype.val : A₀ → A)) id))) := by
  constructor
  · rintro ⟨hxB, hxA⟩
    refine ⟨hxB, fun A₀ hA₀ ⟨y, hy⟩ ↦ ?_⟩
    have hyB : y ∈ (iteratedDiffSubfunctor B F).obj (X ⊕ ↥A₀) := fun B₀ hB₀ ⟨z, hz⟩ ↦
      hxB B₀ hB₀ ⟨F.map (↾Sum.map (Sum.map id (Subtype.val : A₀ → A)) id) z,
        (map_map_comm F (Sum.map (Sum.map id (Subtype.val : A₀ → A)) id)
          (Sum.map id (Subtype.val : B₀ → B)) (Sum.map id (Subtype.val : B₀ → B))
          (Sum.map (Sum.map id (Subtype.val : A₀ → A)) id)
          (by rintro ((w | a) | b) <;> rfl) z).trans ((congrArg _ hz).trans hy)⟩
    exact hxA A₀ hA₀ ⟨⟨y, hyB⟩, iteratedDiff_ext hy⟩
  · exact fun ⟨hxB, hxA⟩ ↦ ⟨hxB, fun A₀ hA₀ ⟨y, hy⟩ ↦ hxA A₀ hA₀ ⟨y.1, congrArg Subtype.val hy⟩⟩

/-- Proposition (`Section5.tex:149–178`): iterating the set-indexed difference operator adds the
index sets via coproduct, $D_A[D_B[F]] \cong D_{A \oplus B}[F]$. -/
@[no_expose]
def iteratedDiffIteratedIso (A B : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff A (iteratedDiff B F) ≅ iteratedDiff (A ⊕ B) F := by
  have hfwd (X : Type u) (x : (iteratedDiff A (iteratedDiff B F)).obj X) :
      F.map (↾Equiv.sumAssoc X A B) x.1.1 ∈ (iteratedDiffSubfunctor (A ⊕ B) F).obj X := by
    obtain ⟨hxB, hxA⟩ := (mem_iteratedDiff_iterated_iff A B F X x.1.1).1 ⟨x.1.2, x.2⟩
    intro C hC ⟨z, hz⟩
    obtain ⟨s, hs⟩ := exists_notMem_of_ne_univ hC
    have hx_eq : x.1.1 = F.map (↾(Equiv.sumAssoc X A B).symm)
        (F.map (↾Sum.map id (Subtype.val : C → A ⊕ B)) z) :=
      (map_map_id F _ _ (by rintro ((w | a) | b) <;> rfl) x.1.1).symm.trans (congrArg _ hz.symm)
    rcases s with a₀ | b₀
    · let A₀ : Set A := Sum.inl ⁻¹' C
      have hA₀ : A₀ ≠ Set.univ := fun hu ↦ hs (Set.eq_univ_iff_forall.mp hu a₀)
      let liftA : X ⊕ ↥C → (X ⊕ ↥A₀) ⊕ B := fun
        | Sum.inl w => Sum.inl (Sum.inl w)
        | Sum.inr ⟨Sum.inl a, ha⟩ => Sum.inl (Sum.inr ⟨a, ha⟩)
        | Sum.inr ⟨Sum.inr b, _⟩ => Sum.inr b
      exact hxA A₀ hA₀ ⟨F.map (↾liftA) z,
        (map_map_comm F liftA (Sum.map (Sum.map id (Subtype.val : A₀ → A)) id)
          (Sum.map id (Subtype.val : C → A ⊕ B)) (Equiv.sumAssoc X A B).symm
          (by rintro (w | ⟨a | b, _⟩) <;> rfl) z).trans hx_eq.symm⟩
    · let B₀ : Set B := Sum.inr ⁻¹' C
      have hB₀ : B₀ ≠ Set.univ := fun hu ↦ hs (Set.eq_univ_iff_forall.mp hu b₀)
      let liftB : X ⊕ ↥C → (X ⊕ A) ⊕ ↥B₀ := fun
        | Sum.inl w => Sum.inl (Sum.inl w)
        | Sum.inr ⟨Sum.inl a, _⟩ => Sum.inl (Sum.inr a)
        | Sum.inr ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
      exact hxB B₀ hB₀ ⟨F.map (↾liftB) z,
        (map_map_comm F liftB (Sum.map id (Subtype.val : B₀ → B))
          (Sum.map id (Subtype.val : C → A ⊕ B)) (Equiv.sumAssoc X A B).symm
          (by rintro (w | ⟨a | b, _⟩) <;> rfl) z).trans hx_eq.symm⟩
  have hbwd (X : Type u) (y : (iteratedDiff (A ⊕ B) F).obj X) :
      ∃ hx : F.map (↾(Equiv.sumAssoc X A B).symm) y.1 ∈ (iteratedDiffSubfunctor B F).obj (X ⊕ A),
        (⟨F.map (↾(Equiv.sumAssoc X A B).symm) y.1, hx⟩ : (iteratedDiff B F).obj (X ⊕ A)) ∈
          (iteratedDiffSubfunctor A (iteratedDiff B F)).obj X := by
    rw [mem_iteratedDiff_iterated_iff]
    refine ⟨fun B₀ hB₀ ⟨z, hz⟩ ↦ ?_, fun A₀ hA₀ ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨b₀, hb₀⟩ := exists_notMem_of_ne_univ hB₀
      let C : Set (A ⊕ B) := { s | ∀ b, s = Sum.inr b → b ∈ B₀ }
      have hC : C ≠ Set.univ := fun hu ↦ hb₀ ((Set.eq_univ_iff_forall.mp hu (Sum.inr b₀)) b₀ rfl)
      let liftB : (X ⊕ A) ⊕ ↥B₀ → X ⊕ ↥C := fun
        | Sum.inl (Sum.inl w) => Sum.inl w
        | Sum.inl (Sum.inr a) => Sum.inr ⟨Sum.inl a, fun _ h ↦ absurd h Sum.inl_ne_inr⟩
        | Sum.inr b => Sum.inr ⟨Sum.inr b.1, fun _ h ↦ Sum.inr_injective h ▸ b.2⟩
      exact y.2 C hC ⟨F.map (↾liftB) z,
        (map_map_comm F liftB (Sum.map id (Subtype.val : C → A ⊕ B))
          (Sum.map id (Subtype.val : B₀ → B)) (Equiv.sumAssoc X A B)
          (by rintro ((w | a) | b) <;> rfl) z).trans
          ((congrArg _ hz).trans (map_map_id F _ _ (by rintro (w | (a | b)) <;> rfl) y.1))⟩
    · obtain ⟨a₀, ha₀⟩ := exists_notMem_of_ne_univ hA₀
      let C : Set (A ⊕ B) := { s | ∀ a, s = Sum.inl a → a ∈ A₀ }
      have hC : C ≠ Set.univ := fun hu ↦ ha₀ ((Set.eq_univ_iff_forall.mp hu (Sum.inl a₀)) a₀ rfl)
      let liftA : (X ⊕ ↥A₀) ⊕ B → X ⊕ ↥C := fun
        | Sum.inl (Sum.inl w) => Sum.inl w
        | Sum.inl (Sum.inr a) => Sum.inr ⟨Sum.inl a.1, fun _ h ↦ Sum.inl_injective h ▸ a.2⟩
        | Sum.inr b => Sum.inr ⟨Sum.inr b, fun _ h ↦ absurd h Sum.inr_ne_inl⟩
      exact y.2 C hC ⟨F.map (↾liftA) z,
        (map_map_comm F liftA (Sum.map id (Subtype.val : C → A ⊕ B))
          (Sum.map (Sum.map id (Subtype.val : A₀ → A)) id) (Equiv.sumAssoc X A B)
          (by rintro ((w | a) | b) <;> rfl) z).trans
          ((congrArg _ hz).trans (map_map_id F _ _ (by rintro (w | (a | b)) <;> rfl) y.1))⟩
  refine NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun x ↦ ⟨F.map (↾Equiv.sumAssoc X A B) x.1.1, hfwd X x⟩
         invFun := fun y ↦ ⟨⟨F.map (↾(Equiv.sumAssoc X A B).symm) y.1, (hbwd X y).1⟩, (hbwd X y).2⟩
         left_inv := fun x ↦ iteratedDiff_ext <| iteratedDiff_ext <|
           map_map_id F _ _ (by rintro ((w | a) | b) <;> rfl) x.1.1
         right_inv := fun y ↦ iteratedDiff_ext <|
           map_map_id F _ _ (by rintro (w | (a | b)) <;> rfl) y.1 } :
        (iteratedDiff A (iteratedDiff B F)).obj X ≃ (iteratedDiff (A ⊕ B) F).obj X).toIso)
    fun {_ _} _ ↦ by
      ext x; exact map_map_comm F _ _ _ _ (by rintro ((w | a) | b) <;> rfl) x.1.1

end IteratedDiffComposition

section DeltaIterAndCorDeltaK
universe u

/-- Endofunctor $\Delta^n$ on `TautEndo (Type u)` via $n$-fold iteration of `deltaFunctor`. -/
def deltaIterFunctor : ℕ → TautEndo (Type u) ⥤ TautEndo (Type u)
  | 0 => 𝟭 (TautEndo (Type u))
  | n + 1 => deltaIterFunctor n ⋙ deltaFunctor

/-- The $n$-th iterated difference $\Delta^n[F] : \mathrm{Type}\ u \⥤ \mathrm{Type}\ u$ of a taut
functor $F$. -/
def deltaIter (n : ℕ) (F : Type u ⥤ Type u) [IsTaut F] : Type u ⥤ Type u :=
  ((deltaIterFunctor n).obj ⟨F, ‹IsTaut F›⟩).1
/-- Typeclass instance witnessing that $\Delta^n[F]$ (`deltaIter n F`) is taut. -/
instance instIsTautDeltaIter (n : ℕ) (F : Type u ⥤ Type u) [IsTaut F] :
    IsTaut (deltaIter n F) := ((deltaIterFunctor n).obj ⟨F, ‹IsTaut F›⟩).2
/-- Base case $\Delta^0[F] = F$. -/
@[simp] lemma deltaIter_zero (F : Type u ⥤ Type u) [IsTaut F] : deltaIter 0 F = F := rfl
/-- Successor step $\Delta^{n+1}[F] = \Delta[\Delta^n[F]]$. -/
@[simp] lemma deltaIter_succ (n : ℕ) (F : Type u ⥤ Type u) [IsTaut F] :
    deltaIter (n + 1) F = delta (deltaIter n F) := rfl

/-- When `A` is empty, `iteratedDiff A F` is naturally isomorphic to `F` ($D_0[F] \cong F$). -/
@[no_expose]
def iteratedDiffIsEmptyIso (A : Type u) [IsEmpty A] (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff A F ≅ F :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun x ↦ F.map (↾Equiv.sumEmpty X A) x.1
         invFun := fun y ↦ ⟨F.map (↾(Equiv.sumEmpty X A).symm) y, fun A₀ hA₀ _ ↦
           hA₀ (Set.eq_univ_of_forall fun a ↦ isEmptyElim a)⟩
         left_inv := fun x ↦ iteratedDiff_ext <|
           map_map_id F _ _ (by rintro (w | a); exacts [rfl, isEmptyElim a]) x.1
         right_inv := fun y ↦ map_map_id F _ _ (fun _ ↦ rfl) y } :
        (iteratedDiff A F).obj X ≃ F.obj X).toIso)
    fun {_ _} _ ↦ by
      ext x; exact map_map_comm F _ _ _ _ (by rintro (w | a); exacts [rfl, isEmptyElim a]) x.1

/-- Over `PUnit`, `iteratedDiff PUnit F` is isomorphic to `delta F` ($D_1[F] \cong \Delta[F]$). -/
@[no_expose]
def iteratedDiffPUnitIso (F : Type u ⥤ Type u) [IsTaut F] :
    iteratedDiff PUnit.{u + 1} F ≅ delta F := by
  have hiff (X : Type u) (x : F.obj (X ⊕ PUnit.{u + 1})) :
      x ∈ (iteratedDiffSubfunctor PUnit.{u + 1} F).obj X ↔ x ∈ (deltaSubfunctor F).obj X := by
    refine ⟨fun hx ⟨z, hz⟩ ↦ ?_, fun hx A₀ hA₀ ⟨z, hz⟩ ↦ ?_⟩
    · have hempty : (∅ : Set PUnit.{u + 1}) ≠ Set.univ := fun h ↦
        Set.notMem_empty PUnit.unit (h.symm ▸ Set.mem_univ _)
      exact hx ∅ hempty ⟨F.map (↾Sum.inl) z, (map_map_eq F Sum.inl
        (Sum.map id (Subtype.val : (∅ : Set PUnit.{u + 1}) → PUnit.{u + 1}))
        Sum.inl (fun _ ↦ rfl) z).trans hz⟩
    · have : IsEmpty ↥A₀ := ⟨fun ⟨⟨⟩, hu⟩ ↦ hA₀ (Set.eq_univ_of_forall fun ⟨⟩ ↦ hu)⟩
      exact hx ⟨F.map (↾Sum.elim id isEmptyElim) z,
        (map_map_eq F (Sum.elim id isEmptyElim) Sum.inl
          (Sum.map id (Subtype.val : A₀ → PUnit.{u + 1}))
          (by rintro (w | a); exacts [rfl, isEmptyElim a]) z).trans hz⟩
  exact NatIso.ofComponents
    (fun X ↦ ({ toFun := fun x ↦ ⟨x.1, (hiff X x.1).mp x.2⟩
                invFun := fun y ↦ ⟨y.1, (hiff X y.1).mpr y.2⟩
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } : Equiv _ _).toIso)
    fun _ ↦ rfl

/-- Canonical bijection `1 ⊕ Fin n ≃ Fin (n + 1)` lifted to `Type u`. -/
def punitSumUliftFinEquiv (n : ℕ) :
    PUnit.{u + 1} ⊕ ULift.{u} (Fin n) ≃ ULift.{u} (Fin (n + 1)) where
  toFun | Sum.inl _ => ULift.up 0 | Sum.inr i => ULift.up i.down.succ
  invFun j := Fin.cases (Sum.inl PUnit.unit) (fun i ↦ Sum.inr (ULift.up i)) j.down
  left_inv | Sum.inl ⟨⟩ => by simp | Sum.inr ⟨i⟩ => by simp
  right_inv := fun ⟨j⟩ ↦ by cases j using Fin.cases <;> simp

/-- Corollary (`\label{Cor-DeltaK}`, part 1): $\Delta^n[F] \cong D_n[F]$ for taut `F`. -/
def deltaIterIsoIteratedDiffFin :
    ∀ (n : ℕ) (F : Type u ⥤ Type u) [IsTaut F],
      deltaIter n F ≅ iteratedDiff (ULift.{u} (Fin n)) F
  | 0, F, _ => (iteratedDiffIsEmptyIso (ULift.{u} (Fin 0)) F).symm
  | n + 1, F, hF => by
      have : IsTaut ((deltaIterFunctor n).obj ⟨F, hF⟩).1 := ((deltaIterFunctor n).obj ⟨F, hF⟩).2
      exact deltaMapIso (@deltaIterIsoIteratedDiffFin n F hF) ≪≫
        (iteratedDiffPUnitIso (iteratedDiff (ULift.{u} (Fin n)) F)).symm ≪≫
        iteratedDiffIteratedIso PUnit.{u + 1} (ULift.{u} (Fin n)) F ≪≫
        iteratedDiffEquivIso (punitSumUliftFinEquiv n) F

/-- Corollary (`\label{Cor-DeltaK}`, part 2, `Section5.tex:190–192`): an element
$a \in F(X \oplus \mathrm{ULift}(\mathrm{Fin}\ n))$ belongs to $D_n[F](X)$ iff it avoids the image
of $F(\mathrm{id}_X \oplus m)$ for every proper mono $m : \mathrm{Fin}\ n_0 \to \mathrm{Fin}\ n$. -/
theorem mem_iteratedDiffSubfunctor_ulift_fin_iff_properMono (n : ℕ) (F : Type u ⥤ Type u)
    [IsTaut F] (X : Type u) (a : F.obj (X ⊕ ULift.{u} (Fin n))) :
    a ∈ (iteratedDiffSubfunctor (ULift.{u} (Fin n)) F).obj X ↔
      ∀ (n₀ : ℕ) (m : Fin n₀ → Fin n), Function.Injective m → ¬ Function.Bijective m →
        a ∉ Set.range (F.map (↾Sum.map id (fun x : ULift.{u} (Fin n₀) ↦ ULift.up (m x.down)))) := by
  constructor
  · intro ha n₀ m hm hnotbij ⟨z, hz⟩
    let m' : ULift.{u} (Fin n₀) → ULift.{u} (Fin n) := fun x ↦ ULift.up (m x.down)
    have hm'_inj : Function.Injective m' := fun _ _ h ↦ ULift.ext (hm (congrArg ULift.down h))
    have hm'_notbij : ¬ Function.Bijective m' := fun hbij ↦
      hnotbij ⟨hm, fun j ↦ let ⟨x, hx⟩ := hbij.2 (ULift.up j); ⟨x.down, congrArg ULift.down hx⟩⟩
    obtain ⟨A₀, e, hA₀, he⟩ := FiniteSurjection.properMonoFactor hm'_inj hm'_notbij
    exact ha A₀ hA₀ ⟨F.map (↾Sum.map id e) z,
      (map_map_eq F _ _ (Sum.map id m')
        (by rintro (w | x); exacts [rfl, congrArg Sum.inr (he x)]) z).trans hz⟩
  · intro hm A₀ hA₀ ⟨z, hz⟩
    let B₀ : Set (Fin n) := ULift.up ⁻¹' A₀
    have hB₀ : B₀ ≠ Set.univ :=
      FiniteSurjection.preimage_ne_univ_of_surjective Equiv.ulift.symm.surjective hA₀
    let instFin : Fintype ↥B₀ := (Set.toFinite B₀).fintype
    let eB : Fin B₀.ncard ≃ ↥B₀ := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard B₀)).symm
    let m : Fin B₀.ncard → Fin n := fun i ↦ (eB i).1
    have hm_inj : Function.Injective m := Subtype.val_injective.comp eB.injective
    have hm_range : Set.range m = B₀ := Set.ext fun j ↦
      ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2,
        fun hj ↦ ⟨eB.symm ⟨j, hj⟩, congrArg Subtype.val (eB.apply_symm_apply ⟨j, hj⟩)⟩⟩
    have hm_notbij : ¬ Function.Bijective m := fun hbij ↦ hB₀ (hm_range ▸ hbij.2.range_eq)
    refine hm B₀.ncard m hm_inj hm_notbij
      ⟨F.map (↾Sum.map id fun y : ↥A₀ ↦ ULift.up (eB.symm ⟨y.1.down, y.2⟩)) z, ?_⟩
    refine (map_map_eq F _ _ (Sum.map id (Subtype.val : A₀ → ULift.{u} (Fin n))) (fun u ↦ ?_)
      z).trans hz
    rcases u with w | y; · rfl
    exact congrArg Sum.inr (ULift.ext (congrArg Subtype.val (eB.apply_symm_apply ⟨y.1.down, y.2⟩)))
end DeltaIterAndCorDeltaK

section DeltaStarSoftSpecies
universe u

/-- Key surjection-invariance step of `\label{Prop-FunSurj}` (`Section5.tex:248–277`): for a
surjection $f : m \longrightarrow n$ in `FiniteSurjection`, $F(\mathrm{id}_A \oplus f)$ maps
$D_m[F](A)$ into $D_n[F](A)$. -/
theorem map_mem_iteratedDiff_of_surjection (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    {m n : FiniteSurjection} (f : m ⟶ n)
    (a : (iteratedDiff (FiniteSurjection.toType.{u}.obj m) F).obj A) :
    F.map (↾Sum.map id (FiniteSurjection.toType.{u}.map f)) a.1 ∈
      (iteratedDiffSubfunctor (FiniteSurjection.toType.{u}.obj n) F).obj A := by
  refine (mem_iteratedDiffSubfunctor_ulift_fin_iff_properMono n.len F A _).mpr ?_
  intro n₀ j hj hnotbij hmem
  let n₀Obj : FiniteSurjection := FiniteSurjection.mk n₀
  let g : Fin m.len → FiniteSurjection.toType.{u}.obj n := fun i ↦ ULift.up (f i)
  let φ : FiniteSurjection.toType.{u}.obj n₀Obj → FiniteSurjection.toType.{u}.obj n :=
    fun x ↦ ULift.up (j x.down)
  have hφ : Function.Injective φ := fun _ _ h ↦ ULift.ext (hj (congrArg ULift.down h))
  have hpbA := isPullback_sumMap_id_left (A := A) (FiniteSurjection.isPullback_pullbackFin.{u} g hφ)
  have : Mono (↾Sum.map (id : A → A) φ) :=
    (ofHom_mono_iff_injective _).2 (Sum.map_injective.2 ⟨Function.injective_id, hφ⟩)
  have hrange := Types.range_fst_of_isPullback (IsTaut.map_isPullback (F := F) hpbA)
  have ha' := (Set.ext_iff.mp hrange a.1).mpr hmem
  have hnotbij_ψ : ¬ Function.Bijective (FiniteSurjection.pullbackIncl g φ) := fun hbij ↦ by
    have huniv := (FiniteSurjection.range_pullbackIncl g φ).symm.trans hbij.2.range_eq
    have hpre : (f : Fin m.len → Fin n.len) ⁻¹' Set.range j = Set.univ := Set.ext fun i ↦
      ⟨fun _ ↦ Set.mem_univ _, fun _ ↦
        let ⟨x, hx⟩ := Set.eq_univ_iff_forall.mp huniv i; ⟨x.down, congrArg ULift.down hx⟩⟩
    exact FiniteSurjection.preimage_ne_univ_of_hom f
      (((FiniteSurjection.injective_not_bijective_fin_iff (n := n) (m := n₀Obj) j hj).mp
        hnotbij).2) hpre
  exact (mem_iteratedDiffSubfunctor_ulift_fin_iff_properMono m.len F A a.1).mp a.2
    (FiniteSurjection.pullbackObj g φ).len (FiniteSurjection.pullbackIncl g φ)
    (FiniteSurjection.injective_pullbackIncl g φ) hnotbij_ψ ha'

/-- Proposition: evaluating $D_n[F](A)$ across finite cardinals and
surjections defines a soft species $\Delta^*_A(F) : \mathbf{Surj} \⥤ \mathbf{Set}$. -/
def deltaStarAtObj (A : Type u) (F : Type u ⥤ Type u) [IsTaut F] : SoftSpecies.{u} where
  obj n := (iteratedDiff (FiniteSurjection.toType.{u}.obj n) F).obj A
  map f := ↾fun a ↦ ⟨F.map (↾Sum.map id (FiniteSurjection.toType.{u}.map f)) a.1,
    map_mem_iteratedDiff_of_surjection A F f a⟩
  map_id _ := by
    ext a; exact (congrArg (fun k ↦ F.map (↾k) a.1) (funext fun u ↦ by cases u <;> rfl)).trans
      (ConcreteCategory.congr_hom (F.map_id _) a.1)
  map_comp f g := by
    ext a; exact (map_map_eq F _ _ (Sum.map id (FiniteSurjection.toType.{u}.map (f ≫ g)))
      (by rintro (w | x) <;> rfl) a.1).symm
/-- Object evaluation of `deltaStarAtObj`. -/
@[simp] lemma deltaStarAtObj_obj (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    (n : FiniteSurjection) :
    (deltaStarAtObj A F).obj n = (iteratedDiff (FiniteSurjection.toType.{u}.obj n) F).obj A := rfl
/-- Morphism evaluation of `deltaStarAtObj`. -/
@[grind =] lemma deltaStarAtObj_map_val (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    {m n : FiniteSurjection} (f : m ⟶ n) (a : (deltaStarAtObj A F).obj m) :
    ((deltaStarAtObj A F).map f a).1 =
      F.map (↾Sum.map id (FiniteSurjection.toType.{u}.map f)) a.1 := rfl
/-- Isomorphism identifying `(deltaStarAtObj A F).obj n` with `(deltaIter n.len F).obj A`. -/
def deltaStarAtObjIsoDeltaIter (A : Type u) (F : Type u ⥤ Type u) [IsTaut F]
    (n : FiniteSurjection) : (deltaStarAtObj A F).obj n ≅ (deltaIter n.len F).obj A :=
  ((deltaIterIsoIteratedDiffFin n.len F).app A).symm

/-- Proposition: taking iterated differences defines a functor
$\Delta^*_A : \mathbf{Taut} \⥤ \mathbf{Set}^{\mathbf{Surj}}$ (`TautEndo (Type u) ⥤ SoftSpecies`). -/
def deltaStarAtFunctor (A : Type u) : TautEndo (Type u) ⥤ SoftSpecies.{u} where
  obj F := have : IsTaut F.1 := F.2; deltaStarAtObj A F.1
  map {F G} α :=
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2
    { app := fun n ↦ (iteratedDiffMap (FiniteSurjection.toType.{u}.obj n) α.1 α.2).app A
      naturality := fun {_ _} f ↦ by
        ext a; apply Subtype.ext
        exact NatTrans.naturality_apply α.1 (↾Sum.map id (FiniteSurjection.toType.{u}.map f)) a.1 }
  map_id F := by have : IsTaut F.1 := F.2; ext n a; rfl
  map_comp {F G H} _ _ := by
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2; have : IsTaut H.1 := H.2; ext n a; rfl
/-- Object evaluation of `deltaStarAtFunctor`. -/
lemma deltaStarAtFunctor_obj (A : Type u) (F : TautEndo (Type u)) :
    have : IsTaut F.1 := F.2; (deltaStarAtFunctor A).obj F = deltaStarAtObj A F.1 := rfl
/-- Morphism evaluation of `deltaStarAtFunctor`. -/
@[simp, grind =] lemma deltaStarAtFunctor_map_app_val (A : Type u) {F G : TautEndo (Type u)}
    (α : F ⟶ G) (n : FiniteSurjection) (a : ((deltaStarAtFunctor A).obj F).obj n) :
    (((deltaStarAtFunctor A).map α).app n a).1 =
      α.1.app (A ⊕ FiniteSurjection.toType.{u}.obj n) a.1 := rfl

/-- The iterated-difference soft-species functor $\Delta^* = \Delta^*_0$ at `PEmpty.{u + 1}`. -/
def deltaStarFunctor : TautEndo (Type u) ⥤ SoftSpecies.{u} := deltaStarAtFunctor PEmpty.{u + 1}
/-- Definitional unfolding of `deltaStarFunctor`. -/
lemma deltaStarFunctor_def : deltaStarFunctor.{u} = deltaStarAtFunctor PEmpty.{u + 1} := rfl
/-- Object evaluation of `deltaStarFunctor`. -/
lemma deltaStarFunctor_obj (F : TautEndo (Type u)) :
    have : IsTaut F.1 := F.2
    deltaStarFunctor.{u}.obj F = deltaStarAtObj PEmpty.{u + 1} F.1 := rfl
/-- Morphism evaluation of `deltaStarFunctor`. -/
@[simp, grind =] lemma deltaStarFunctor_map_app_val {F G : TautEndo (Type u)} (α : F ⟶ G)
    (n : FiniteSurjection) (a : (deltaStarFunctor.{u}.obj F).obj n) :
    ((deltaStarFunctor.{u}.map α).app n a).1 =
      α.1.app (PEmpty.{u + 1} ⊕ FiniteSurjection.toType.{u}.obj n) a.1 := rfl

private lemma map_sumElim_map_inr (F : Type u ⥤ Type u) {Y : Type u} (y : F.obj Y) :
    F.map (↾Sum.elim PEmpty.elim id) (F.map (↾(Sum.inr : Y → PEmpty.{u + 1} ⊕ Y)) y) = y :=
  map_map_id F _ _ (fun _ ↦ rfl) y
private lemma map_inr_map_sumElim (F : Type u ⥤ Type u) {Y : Type u}
    (z : F.obj (PEmpty.{u + 1} ⊕ Y)) :
    F.map (↾(Sum.inr : Y → PEmpty.{u + 1} ⊕ Y)) (F.map (↾Sum.elim PEmpty.elim id) z) = z :=
  map_map_id F _ _ (by rintro (e | x); exacts [e.elim, rfl]) z

/-- Canonical monomorphic natural transformation $\Delta^*[F] \rightarrowtail F \circ J$ exhibiting
$\Delta^*[F]$ as a subfunctor of `FiniteSurjection.toType ⋙ F.1` (`Section5.tex:1102`). -/
def deltaStarIncl (F : TautEndo (Type u)) :
    deltaStarFunctor.{u}.obj F ⟶ FiniteSurjection.toType.{u} ⋙ F.1 where
  app n := ↾fun a ↦ F.1.map (↾Sum.elim PEmpty.elim id) a.1
  naturality {_ _} _ := by
    have : IsTaut F.1 := F.2; ext a
    exact map_map_comm F.1 _ _ _ _ (by rintro (e | x); exacts [e.elim, rfl]) a.1
/-- Component evaluation of `deltaStarIncl`. -/
@[grind =] lemma deltaStarIncl_app_apply (F : TautEndo (Type u)) (n : FiniteSurjection)
    (a : (deltaStarFunctor.{u}.obj F).obj n) :
    (deltaStarIncl F).app n a = F.1.map (↾Sum.elim PEmpty.elim id) a.1 := rfl
/-- Naturality of `deltaStarIncl` with respect to morphisms in `TautEndo (Type u)`. -/
@[reassoc (attr := simp)]
lemma deltaStarFunctor_map_comp_deltaStarIncl {F G : TautEndo (Type u)} (α : F ⟶ G) :
    deltaStarFunctor.{u}.map α ≫ deltaStarIncl G =
      deltaStarIncl F ≫ whiskerLeft FiniteSurjection.toType.{u} α.1 := by
  ext n a; exact (NatTrans.naturality_apply α.1 (↾Sum.elim PEmpty.elim id) a.1).symm
/-- Each component of `deltaStarIncl F` is injective. -/
theorem injective_deltaStarIncl_app (F : TautEndo (Type u)) (n : FiniteSurjection) :
    Function.Injective ((deltaStarIncl F).app n) := by
  have : IsTaut F.1 := F.2; intro a₁ a₂ h
  exact Subtype.ext ((map_inr_map_sumElim F.1 a₁.1).symm.trans
    ((congrArg (F.1.map (↾Sum.inr)) h).trans (map_inr_map_sumElim F.1 a₂.1)))
/-- Each component of `deltaStarIncl F` is a monomorphism in `Type u`. -/
instance mono_deltaStarIncl_app (F : TautEndo (Type u)) (n : FiniteSurjection) :
    Mono ((deltaStarIncl F).app n) := (mono_iff_injective _).2 (injective_deltaStarIncl_app F n)
/-- `deltaStarIncl F` is a monomorphism in `SoftSpecies.{u}`. -/
instance mono_deltaStarIncl (F : TautEndo (Type u)) : Mono (deltaStarIncl F) :=
  NatTrans.mono_of_mono_app (deltaStarIncl F)

private lemma inr_mem_iteratedDiff_pempty_iff (F : Type u ⥤ Type u) [IsTaut F] {Y : Type u}
    (y : F.obj Y) :
    F.map (↾(Sum.inr : Y → PEmpty.{u + 1} ⊕ Y)) y ∈
      (iteratedDiffSubfunctor Y F).obj PEmpty.{u + 1} ↔
      ∀ A₀ : Set Y, A₀ ≠ Set.univ → y ∉ Set.range (F.map (↾(Subtype.val : A₀ → Y))) :=
  ⟨fun ha A₀ hA₀ ⟨z, hz⟩ ↦ ha A₀ hA₀ ⟨F.map (↾Sum.inr) z,
    (map_map_comm F Sum.inr (Sum.map id (Subtype.val : A₀ → Y))
      (Subtype.val : A₀ → Y) Sum.inr (fun _ ↦ rfl) z).trans (congrArg (F.map (↾Sum.inr)) hz)⟩,
    fun hy A₀ hA₀ ⟨z, hz⟩ ↦ hy A₀ hA₀ ⟨F.map (↾Sum.elim PEmpty.elim id) z,
      (map_map_comm F (Sum.elim PEmpty.elim id) (Subtype.val : A₀ → Y)
        (Sum.map id (Subtype.val : A₀ → Y)) (Sum.elim PEmpty.elim id)
        (by rintro (e | w); exacts [e.elim, rfl]) z).trans
        ((congrArg (F.map (↾Sum.elim PEmpty.elim id)) hz).trans (map_sumElim_map_inr F y))⟩⟩

/-- Characterization of `Set.range ((deltaStarIncl F).app n)` via proper subsets of
`FiniteSurjection.toType.obj n`. -/
theorem mem_range_deltaStarIncl_app_iff (F : TautEndo (Type u)) (n : FiniteSurjection)
    (y : F.1.obj (FiniteSurjection.toType.{u}.obj n)) :
    y ∈ Set.range ((deltaStarIncl F).app n) ↔
      ∀ A₀ : Set (FiniteSurjection.toType.{u}.obj n), A₀ ≠ Set.univ →
        y ∉ Set.range (F.1.map (↾(Subtype.val : A₀ → FiniteSurjection.toType.{u}.obj n))) := by
  have : IsTaut F.1 := F.2
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hy : F.1.map (↾Sum.inr) y = a.1 :=
      (congrArg (F.1.map (↾Sum.inr)) ha.symm).trans (map_inr_map_sumElim F.1 a.1)
    exact (inr_mem_iteratedDiff_pempty_iff F.1 y).mp (hy.symm ▸ a.2)
  · exact ⟨⟨F.1.map (↾Sum.inr) y, (inr_mem_iteratedDiff_pempty_iff F.1 y).mpr hy⟩,
      map_sumElim_map_inr F.1 y⟩

/-- Characterization of `Set.range ((deltaStarIncl F).app n)` in terms of proper monomorphisms
`Fin n₀.len → Fin n.len` (`Section5.tex:1116–1120`). -/
theorem mem_range_deltaStarIncl_app_iff_properMono (F : TautEndo (Type u)) (n : FiniteSurjection)
    (y : F.1.obj (FiniteSurjection.toType.{u}.obj n)) :
    y ∈ Set.range ((deltaStarIncl F).app n) ↔
      ∀ (n₀ : FiniteSurjection) (m : Fin n₀.len → Fin n.len),
        Function.Injective m → ¬ Function.Bijective m →
          y ∉ Set.range (F.1.map
            (↾fun x : FiniteSurjection.toType.{u}.obj n₀ ↦ ULift.up (m x.down))) := by
  have : IsTaut F.1 := F.2
  refine (mem_range_deltaStarIncl_app_iff F n y).trans
    ((inr_mem_iteratedDiff_pempty_iff F.1 y).symm.trans
      ((mem_iteratedDiffSubfunctor_ulift_fin_iff_properMono n.len F.1 PEmpty.{u + 1} _).trans
        ⟨fun hm n₀ m hminj hmnb ⟨z, hz⟩ ↦ hm n₀.len m hminj hmnb ⟨F.1.map (↾Sum.inr) z,
          (map_map_comm F.1 Sum.inr
            (Sum.map id (fun x : ULift.{u} (Fin n₀.len) ↦ ULift.up (m x.down)))
            (fun x : ULift.{u} (Fin n₀.len) ↦ ULift.up (m x.down)) Sum.inr (fun _ ↦ rfl) z).trans
            (congrArg (F.1.map (↾Sum.inr)) hz)⟩,
         fun hm n₀ m hminj hmnb ⟨z, hz⟩ ↦ hm (.mk n₀) m hminj hmnb
           ⟨F.1.map (↾Sum.elim PEmpty.elim id) z,
             (map_map_comm F.1 (Sum.elim PEmpty.elim id)
               (fun x : ULift.{u} (Fin n₀) ↦ ULift.up (m x.down))
               (Sum.map id (fun x : ULift.{u} (Fin n₀) ↦ ULift.up (m x.down)))
               (Sum.elim PEmpty.elim id) (by rintro (e | x); exacts [e.elim, rfl]) z).trans
               ((congrArg (F.1.map (↾Sum.elim PEmpty.elim id)) hz).trans
                 (map_sumElim_map_inr F.1 y))⟩⟩))

/-- Canonical lift of a soft-species morphism $u : G \longrightarrow F \circ J$ into $\Delta^*[F]$
whenever every component value of $u$ lies in `Set.range ((deltaStarIncl F).app n)`. -/
def deltaStarInclLift {G : SoftSpecies.{u}} (F : TautEndo (Type u))
    (u : G ⟶ FiniteSurjection.toType.{u} ⋙ F.1)
    (hu : ∀ (n : FiniteSurjection) (a : G.obj n), u.app n a ∈ Set.range ((deltaStarIncl F).app n)) :
    G ⟶ deltaStarFunctor.{u}.obj F where
  app n := ↾fun a ↦ ⟨F.1.map (↾Sum.inr) (u.app n a), by
    have : IsTaut F.1 := F.2
    exact (inr_mem_iteratedDiff_pempty_iff F.1 (u.app n a)).mpr
      ((mem_range_deltaStarIncl_app_iff F n (u.app n a)).mp (hu n a))⟩
  naturality {m _} f := by
    have : IsTaut F.1 := F.2; ext a; apply Subtype.ext
    exact (congrArg (F.1.map (↾Sum.inr)) (NatTrans.naturality_apply u f a)).trans
      (map_map_comm F.1 (FiniteSurjection.toType.{u}.map f) Sum.inr
        Sum.inr (Sum.map id (FiniteSurjection.toType.{u}.map f)) (fun _ ↦ rfl) (u.app m a))
/-- Lifting via `deltaStarInclLift` recovers the original morphism upon composing with
`deltaStarIncl`. -/
@[reassoc (attr := simp)]
lemma deltaStarInclLift_comp_deltaStarIncl {G : SoftSpecies.{u}} (F : TautEndo (Type u))
    (u : G ⟶ FiniteSurjection.toType.{u} ⋙ F.1)
    (hu : ∀ (n : FiniteSurjection) (a : G.obj n), u.app n a ∈ Set.range ((deltaStarIncl F).app n)) :
    deltaStarInclLift F u hu ≫ deltaStarIncl F = u := by
  ext n a; exact map_sumElim_map_inr F.1 (u.app n a)

end DeltaStarSoftSpecies
end Papers.arxiv_2407_21129
