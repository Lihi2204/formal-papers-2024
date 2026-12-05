module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Menni, Walter Tholen, "Revisiting
   Hugo Volger's paper Uber die Existenz der freien Algebren", arXiv:2412.20286 (v2),
   https://arxiv.org/abs/2412.20286v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Papers.arxiv_2412_20286.WeakPullbacks

/-!
# Howlett--Schumacher's Finite-Product Preservation Theorem

Formalizes Section 4.2 (`\label{HSLemma3}` and `\label{HSTheorem}`) of Matías Menni and Walter
Tholen, *Revisiting Hugo Volger's paper Über die Existenz der freien Algebren*
(`arXiv:2412.20286v2`), using standard Lean axioms:

- **Lemma 4.3**: In a category `E` with finite products and small colimits
  where `C ⨯ (-)` preserves small colimits for every `C : E`, colimits commute with binary and
  finite products (`hsLemma3_binary`, `hsLemma3_fin`, `hsLemma3_finite`).
- **Theorem 4.4**: For any functor `F : B ⥤ C` out of a small category `B`
  with finite products and any finite-product-preserving functor `X : B ⥤ E` into such a category
  `E`, the pointwise left Kan extension `F.lan.obj X : C ⥤ E` preserves all existing finite
  products in `C` (`hsTheorem_preservesLimit`, `hsTheorem_preservesBinaryProduct`,
  `hsTheorem_preservesTerminal`, `hsTheorem_preservesFiniteProducts`).

## Main declarations

- `Papers.arxiv_2412_20286.functorProdCat`,
  `Papers.arxiv_2412_20286.colimitProdCatComparison`,
  `Papers.arxiv_2412_20286.colimitProdCatIso`, `Papers.arxiv_2412_20286.hsLemma3_binary`
- `Papers.arxiv_2412_20286.functorPiCat`, `Papers.arxiv_2412_20286.colimitPiCatComparison`,
  `Papers.arxiv_2412_20286.hsLemma3_fin`, `Papers.arxiv_2412_20286.hsLemma3_finite`,
  `Papers.arxiv_2412_20286.colimitPiCatIso`
- `Papers.arxiv_2412_20286.hsTheorem_preservesLimit`,
  `Papers.arxiv_2412_20286.hsTheorem_preservesBinaryProduct`,
  `Papers.arxiv_2412_20286.hsTheorem_preservesTerminal`,
  `Papers.arxiv_2412_20286.hsTheorem_preservesFiniteProducts`

## Source correspondence

- `\label{HSLemma3}` (`Volger_March_2026.tex`, lines 779–789):
  `functorProdCat`, `colimitProdCatComparison`, `colimitProdCatIso`, `hsLemma3_binary`,
  `functorPiCat`, `colimitPiCatComparison`, `hsLemma3_fin`, `hsLemma3_finite`, `colimitPiCatIso`.
- `\label{HSTheorem}` (`Volger_March_2026.tex`, lines 794–797):
  `hsTheorem_preservesLimit`, `hsTheorem_preservesBinaryProduct`, `hsTheorem_preservesTerminal`,
  `hsTheorem_preservesFiniteProducts`.
-/

public section

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits

section HSLemma3

universe w v u₀ u₁ u₂ u₃ v₁ v₂ v₃

section BinaryComparison

variable {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
  {E : Type u₃} [Category.{v₃} E] [HasBinaryProducts E]

/-- Product functor `P₁ ⊗ P₂ : B₁ × B₂ ⥤ E` mapping `(b₁, b₂) ↦ P₁.obj b₁ ⨯ P₂.obj b₂`. -/
@[implicit_reducible, expose]
noncomputable def functorProdCat (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E) : B₁ × B₂ ⥤ E where
  obj p := P₁.obj p.1 ⨯ P₂.obj p.2
  map f := Limits.prod.map (P₁.map f.1) (P₂.map f.2)
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp]
theorem functorProdCat_obj (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E) (p : B₁ × B₂) :
    (functorProdCat P₁ P₂).obj p = (P₁.obj p.1 ⨯ P₂.obj p.2) := rfl

@[simp]
theorem functorProdCat_map (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E) {p q : B₁ × B₂} (f : p ⟶ q) :
    (functorProdCat P₁ P₂).map f = Limits.prod.map (P₁.map f.1) (P₂.map f.2) := rfl

/-- Canonical comparison morphism `colimit (P₁ ⊗ P₂) ⟶ colimit P₁ ⨯ colimit P₂`. -/
noncomputable def colimitProdCatComparison (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    [HasColimit P₁] [HasColimit P₂] [HasColimit (functorProdCat P₁ P₂)] :
    colimit (functorProdCat P₁ P₂) ⟶ colimit P₁ ⨯ colimit P₂ :=
  Limits.prod.lift
    (colimit.desc (functorProdCat P₁ P₂) ⟨colimit P₁,
      { app := fun b ↦ Limits.prod.fst ≫ colimit.ι P₁ b.1
        naturality := fun _ _ _ ↦ by dsimp; rw [prod.map_fst_assoc, comp_id, colimit.w] }⟩)
    (colimit.desc (functorProdCat P₁ P₂) ⟨colimit P₂,
      { app := fun b ↦ Limits.prod.snd ≫ colimit.ι P₂ b.2
        naturality := fun _ _ _ ↦ by dsimp; rw [prod.map_snd_assoc, comp_id, colimit.w] }⟩)

/-- Definitional unfolding of `colimitProdCatComparison`. -/
theorem colimitProdCatComparison_def (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    [HasColimit P₁] [HasColimit P₂] [HasColimit (functorProdCat P₁ P₂)] :
    colimitProdCatComparison P₁ P₂ =
      Limits.prod.lift
        (colimit.desc (functorProdCat P₁ P₂) ⟨colimit P₁,
          { app := fun b ↦ Limits.prod.fst ≫ colimit.ι P₁ b.1
            naturality := fun _ _ _ ↦ by dsimp; rw [prod.map_fst_assoc, comp_id, colimit.w] }⟩)
        (colimit.desc (functorProdCat P₁ P₂) ⟨colimit P₂,
          { app := fun b ↦ Limits.prod.snd ≫ colimit.ι P₂ b.2
            naturality := fun _ _ _ ↦ by dsimp; rw [prod.map_snd_assoc, comp_id, colimit.w] }⟩) :=
  by dsimp [colimitProdCatComparison]

@[reassoc]
theorem ι_colimitProdCatComparison_fst (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    [HasColimit P₁] [HasColimit P₂] [HasColimit (functorProdCat P₁ P₂)] (b : B₁ × B₂) :
    colimit.ι (functorProdCat P₁ P₂) b ≫ colimitProdCatComparison P₁ P₂ ≫ Limits.prod.fst =
      Limits.prod.fst ≫ colimit.ι P₁ b.1 := by simp [colimitProdCatComparison_def]

@[reassoc]
theorem ι_colimitProdCatComparison_snd (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    [HasColimit P₁] [HasColimit P₂] [HasColimit (functorProdCat P₁ P₂)] (b : B₁ × B₂) :
    colimit.ι (functorProdCat P₁ P₂) b ≫ colimitProdCatComparison P₁ P₂ ≫ Limits.prod.snd =
      Limits.prod.snd ≫ colimit.ι P₂ b.2 := by simp [colimitProdCatComparison_def]

@[reassoc (attr := simp)]
theorem ι_colimitProdCatComparison (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    [HasColimit P₁] [HasColimit P₂] [HasColimit (functorProdCat P₁ P₂)] (b : B₁ × B₂) :
    colimit.ι (functorProdCat P₁ P₂) b ≫ colimitProdCatComparison P₁ P₂ =
      Limits.prod.map (colimit.ι P₁ b.1) (colimit.ι P₂ b.2) := by
  ext <;> simp [ι_colimitProdCatComparison_fst, ι_colimitProdCatComparison_snd]

end BinaryComparison

private noncomputable def prodFunctorBraidingIso {E : Type u₃} [Category.{v₃} E]
    [HasBinaryProducts E] (C : E) :
    Limits.prod.functor.obj C ≅ Limits.prod.functor.flip.obj C :=
  NatIso.ofComponents (fun X ↦ Limits.prod.braiding C X)
    (fun f ↦ by dsimp; exact Limits.braid_natural (𝟙 C) f)

private lemma prodFunctorFlip_preservesColimitsOfSize {E : Type u₃} [Category.{v₃} E]
    [HasBinaryProducts E] (C : E)
    [PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)] :
    PreservesColimitsOfSize.{w, w} (Limits.prod.functor.flip.obj C) :=
  preservesColimits_of_natIso (prodFunctorBraidingIso C)

private noncomputable def curryFunctorProdCatIso {B₁ : Type w} [SmallCategory B₁]
    {B₂ : Type w} [SmallCategory B₂] {E : Type u₃} [Category.{v₃} E]
    [HasBinaryProducts E] (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E) (b₁ : B₁) :
    (Functor.curry.obj (functorProdCat P₁ P₂)).obj b₁ ≅
      P₂ ⋙ Limits.prod.functor.obj (P₁.obj b₁) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)

section BinaryFubini

variable {B₁ : Type w} [SmallCategory B₁] {B₂ : Type w} [SmallCategory B₂]
  {E : Type u₃} [Category.{v₃} E] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]

private noncomputable def curryCompColimIso (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    Functor.curry.obj (functorProdCat P₁ P₂) ⋙ colim ≅
      P₁ ⋙ Limits.prod.functor.flip.obj (colimit P₂) :=
  NatIso.ofComponents
    (fun b₁ ↦
      have _ := hPr (P₁.obj b₁)
      HasColimit.isoOfNatIso (curryFunctorProdCatIso P₁ P₂ b₁) ≪≫
        (preservesColimitIso (Limits.prod.functor.obj (P₁.obj b₁)) P₂).symm)
    (fun {b₁ b₁'} _ ↦ by
      have hι : ∀ b b₂,
          colimit.ι ((Functor.curry.obj (functorProdCat P₁ P₂)).obj b) b₂ ≫
            (HasColimit.isoOfNatIso (curryFunctorProdCatIso P₁ P₂ b)).hom ≫
            (have _ := hPr (P₁.obj b);
              (preservesColimitIso (Limits.prod.functor.obj (P₁.obj b)) P₂).inv) =
            Limits.prod.map (𝟙 (P₁.obj b)) (colimit.ι P₂ b₂) := fun b b₂ ↦ by
        have _ := hPr (P₁.obj b)
        rw [HasColimit.ι_isoOfNatIso_hom_assoc]; dsimp [curryFunctorProdCatIso]
        rw [id_comp, ι_preservesColimitIso_inv]; rfl
      apply colimit.hom_ext; intro b₂; dsimp
      rw [ι_colimMap_assoc]; simp only [assoc]; rw [hι b₁' b₂]
      slice_rhs 1 3 => rw [hι b₁ b₂]
      dsimp; simp)

/-- **Lemma 4.3 (`\label{HSLemma3}`, binary Fubini isomorphism)**:
`colimit (P₁ ⊗ P₂) ≅ colimit P₁ ⨯ colimit P₂` via Fubini and colimit preservation by
`C ⨯ (-)` and `(-) ⨯ C`. -/
noncomputable def colimitProdCatIso (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    colimit (functorProdCat P₁ P₂) ≅ colimit P₁ ⨯ colimit P₂ :=
  have _ := hPr (colimit P₂)
  let _ := prodFunctorFlip_preservesColimitsOfSize (colimit P₂)
  colimitIsoColimitCurryCompColim (functorProdCat P₁ P₂) ≪≫
    HasColimit.isoOfNatIso (curryCompColimIso P₁ P₂ hPr) ≪≫
    (preservesColimitIso (Limits.prod.functor.flip.obj (colimit P₂)) P₁).symm

@[simp]
theorem colimitProdCatIso_hom (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    (colimitProdCatIso P₁ P₂ hPr).hom = colimitProdCatComparison P₁ P₂ := by
  have _ := hPr (colimit P₂)
  let _ := prodFunctorFlip_preservesColimitsOfSize (colimit P₂)
  apply colimit.hom_ext; rintro ⟨b₁, b₂⟩
  rw [ι_colimitProdCatComparison]; dsimp [colimitProdCatIso]
  rw [colimitIsoColimitCurryCompColim_ι_hom_assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
    ι_preservesColimitIso_inv]
  dsimp [curryCompColimIso]; simp only [assoc]
  rw [HasColimit.ι_isoOfNatIso_hom_assoc]; dsimp [curryFunctorProdCatIso]
  have _ := hPr (P₁.obj b₁)
  rw [id_comp, ι_preservesColimitIso_inv_assoc]; dsimp; simp

/-- **Lemma 4.3 (`\label{HSLemma3}`, binary case)**: The canonical comparison morphism
`colimit (P₁ ⊗ P₂) ⟶ colimit P₁ ⨯ colimit P₂` is an isomorphism. -/
theorem hsLemma3_binary (P₁ : B₁ ⥤ E) (P₂ : B₂ ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    IsIso (colimitProdCatComparison P₁ P₂) := by
  rw [← colimitProdCatIso_hom P₁ P₂ hPr]; infer_instance

end BinaryFubini

section PiComparison

variable {I : Type u₀} {B : I → Type u₁} [∀ i, Category.{v} (B i)]
  {E : Type u₃} [Category.{v₃} E] [HasProductsOfShape I E]

/-- `I`-indexed product functor `⨂_{i ∈ I} Pᵢ : (∀ i, Bᵢ) ⥤ E` mapping
`b ↦ ∏ᶜ fun i ↦ (P i).obj (b i)`. -/
@[implicit_reducible, expose]
noncomputable def functorPiCat (P : ∀ i, B i ⥤ E) : (∀ i, B i) ⥤ E where
  obj b := ∏ᶜ fun i ↦ (P i).obj (b i)
  map f := Limits.Pi.map fun i ↦ (P i).map (f i)
  map_id _ := by ext i; simp
  map_comp _ _ := by ext i; simp

@[simp]
theorem functorPiCat_obj (P : ∀ i, B i ⥤ E) (b : ∀ i, B i) :
    (functorPiCat P).obj b = ∏ᶜ fun i ↦ (P i).obj (b i) := rfl

@[simp]
theorem functorPiCat_map (P : ∀ i, B i ⥤ E) {b b' : ∀ i, B i} (f : b ⟶ b') :
    (functorPiCat P).map f = Limits.Pi.map fun i ↦ (P i).map (f i) := rfl

/-- Canonical comparison morphism `colimit (⨂_{i ∈ I} Pᵢ) ⟶ ∏ᶜ_{i ∈ I} colimit Pᵢ`. -/
noncomputable def colimitPiCatComparison (P : ∀ i, B i ⥤ E)
    [HasColimit (functorPiCat P)] [∀ i, HasColimit (P i)] :
    colimit (functorPiCat P) ⟶ ∏ᶜ fun i ↦ colimit (P i) :=
  Limits.Pi.lift fun i ↦ colimit.desc (functorPiCat P) ⟨colimit (P i),
    { app := fun b ↦ Limits.Pi.π (fun j ↦ (P j).obj (b j)) i ≫ colimit.ι (P i) (b i)
      naturality := fun _ _ _ ↦ by dsimp; rw [Pi.map_π_assoc, comp_id, colimit.w] }⟩

/-- Definitional unfolding of `colimitPiCatComparison`. -/
theorem colimitPiCatComparison_def (P : ∀ i, B i ⥤ E)
    [HasColimit (functorPiCat P)] [∀ i, HasColimit (P i)] :
    colimitPiCatComparison P =
      Limits.Pi.lift fun i ↦ colimit.desc (functorPiCat P) ⟨colimit (P i),
        { app := fun b ↦ Limits.Pi.π (fun j ↦ (P j).obj (b j)) i ≫ colimit.ι (P i) (b i)
          naturality := fun _ _ _ ↦ by dsimp; rw [Pi.map_π_assoc, comp_id, colimit.w] }⟩ := by
  dsimp [colimitPiCatComparison]

@[reassoc]
theorem ι_colimitPiCatComparison_π (P : ∀ i, B i ⥤ E)
    [HasColimit (functorPiCat P)] [∀ i, HasColimit (P i)] (b : ∀ i, B i) (i : I) :
    colimit.ι (functorPiCat P) b ≫ colimitPiCatComparison P ≫
        Limits.Pi.π (fun j ↦ colimit (P j)) i =
      Limits.Pi.π (fun j ↦ (P j).obj (b j)) i ≫ colimit.ι (P i) (b i) := by
  simp [colimitPiCatComparison_def]

@[reassoc (attr := simp)]
theorem ι_colimitPiCatComparison (P : ∀ i, B i ⥤ E)
    [HasColimit (functorPiCat P)] [∀ i, HasColimit (P i)] (b : ∀ i, B i) :
    colimit.ι (functorPiCat P) b ≫ colimitPiCatComparison P =
      Limits.Pi.map fun i ↦ colimit.ι (P i) (b i) := by
  ext i; simp [ι_colimitPiCatComparison_π]

end PiComparison

private lemma heq_comp_eqToHom {C : Type*} [Category* C] {x y a b : C}
    (hx : x = a) (hy : y = b) {g : x ⟶ y} {f : a ⟶ b} (h : HEq g f) :
    g ≫ eqToHom hy = eqToHom hx ≫ f := by subst hx hy; cases eq_of_heq h; simp

private lemma map_heq_comp_eqToHom {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x y a b : C} (hx : x = a) (hy : y = b) {g : x ⟶ y} {f : a ⟶ b} (h : HEq g f) :
    F.map g ≫ eqToHom (congrArg F.obj hy) = eqToHom (congrArg F.obj hx) ≫ F.map f := by
  subst hx hy; cases eq_of_heq h; simp

private abbrev finSuccEquiv {n : ℕ} (B : Fin (n + 1) → Type w) [∀ i, SmallCategory (B i)] :
    (B 0 × ∀ i : Fin n, B i.succ) ≌ ∀ i : Fin (n + 1), B i where
  functor :=
    { obj := fun p ↦ Fin.cases (motive := B) p.1 p.2
      map := fun {p q} f i ↦
        Fin.cases (motive := fun j ↦
          Fin.cases (motive := B) p.1 p.2 j ⟶ Fin.cases (motive := B) q.1 q.2 j) f.1 f.2 i
      map_id := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      map_comp := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  inverse :=
    { obj := fun b ↦ (b 0, fun i ↦ b i.succ)
      map := fun f ↦ (f 0, fun i ↦ f i.succ)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.id_obj, prod_Hom, Functor.comp_obj, Fin.cases_zero, Fin.cases_succ,
      Functor.id_map, Iso.refl_hom, comp_id, Functor.comp_map, id_comp]; ext <;> rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso (funext (Fin.cases rfl fun _ ↦ rfl)))
    (fun {b₁ b₂} f ↦ funext fun i ↦ by
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;>
        · simp only [prod_Hom, Functor.comp_obj, Fin.cases_zero, Fin.cases_succ, Functor.id_obj,
            Functor.comp_map, eqToIso.hom, Pi.comp_apply, Functor.eqToHom_proj, Functor.id_map]
          exact heq_comp_eqToHom rfl rfl HEq.rfl)
  functor_unitIso_comp p := by
    funext i; erw [Pi.comp_apply, Pi.id_apply]; refine Fin.cases ?_ (fun _ ↦ ?_) i <;>
      · conv_lhs =>
          arg 2; simp only [NatIso.ofComponents_hom_app, eqToIso.hom, Functor.eqToHom_proj]
        erw [eqToHom_refl, comp_id]; rfl

private noncomputable def finSuccPiSplitIso {n : ℕ} {E : Type u₃} [Category.{v₃} E]
    [HasFiniteProducts E] (X : Fin (n + 1) → E) :
    X 0 ⨯ (∏ᶜ fun i : Fin n ↦ X i.succ) ≅ ∏ᶜ X where
  hom := Limits.Pi.lift (Fin.cases Limits.prod.fst
    (fun i : Fin n ↦ Limits.prod.snd ≫ Limits.Pi.π (fun j ↦ X j.succ) i))
  inv := Limits.prod.lift (Limits.Pi.π X 0)
    (Limits.Pi.lift fun i : Fin n ↦ Limits.Pi.π X i.succ)
  hom_inv_id := by apply Limits.prod.hom_ext <;> [simp; exact Limits.Pi.hom_ext _ _ (by simp)]
  inv_hom_id := Limits.Pi.hom_ext _ _ (Fin.cases (by simp) (fun _ ↦ by simp))

private noncomputable def finSuccProdPiIso {n : ℕ} {B : Fin (n + 1) → Type w}
    [∀ i, SmallCategory (B i)] {E : Type u₃} [Category.{v₃} E]
    [HasFiniteProducts E] (P : ∀ i : Fin (n + 1), B i ⥤ E) :
    (finSuccEquiv B).functor ⋙ functorPiCat P ≅
      functorProdCat (P 0) (functorPiCat (fun i : Fin n ↦ P i.succ)) :=
  NatIso.ofComponents
    (fun p ↦
      (finSuccPiSplitIso (fun i ↦ (P i).obj (Fin.cases (motive := B) p.1 p.2 i))).symm ≪≫
        Limits.prod.mapIso (eqToIso (congrArg (P 0).obj Fin.cases_zero))
          (Limits.Pi.mapIso fun j ↦ eqToIso (congrArg (P j.succ).obj (Fin.cases_succ j))))
    (fun {p q} f ↦ by
      dsimp [functorProdCat, functorPiCat, finSuccPiSplitIso, Limits.prod.mapIso]
      apply Limits.prod.hom_ext
      · erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          Limits.prod.map_fst, Limits.prod.map_fst, Limits.prod.map_fst_assoc,
          Limits.prod.lift_fst_assoc, Limits.prod.lift_fst_assoc, Limits.Pi.map_π_assoc]
        congr 1; exact map_heq_comp_eqToHom (P 0) Fin.cases_zero Fin.cases_zero HEq.rfl
      · apply Limits.Pi.hom_ext; intro j
        erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.map_snd_assoc,
          Limits.prod.map_snd_assoc, Limits.Pi.map_π, Limits.Pi.mapIso_hom_π_assoc,
          Limits.Pi.mapIso_hom_π, Limits.prod.lift_snd_assoc, Limits.prod.lift_snd_assoc,
          Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π_assoc, Limits.Pi.map_π_assoc]
        congr 1
        exact map_heq_comp_eqToHom (P j.succ) (Fin.cases_succ j) (Fin.cases_succ j) HEq.rfl)

/-- **Lemma 4.3 (`\label{HSLemma3}`, `Fin n` factors)**: For every `n : ℕ` and small categories
`B i` (`i : Fin n`), `colimitPiCatComparison P` is an isomorphism. -/
theorem hsLemma3_fin :
    ∀ {n : ℕ} {B : Fin n → Type w} [∀ i, SmallCategory (B i)]
      {E : Type u₃} [Category.{v₃} E] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]
      (P : ∀ i : Fin n, B i ⥤ E),
      (∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) →
      IsIso (colimitPiCatComparison P)
  | 0, B, _, E, _, _, _, P, _ => by
    let b₀ : ∀ i : Fin 0, B i := fun i ↦ i.elim0
    have hb₀ : IsTerminal b₀ :=
      IsTerminal.ofUniqueHom (fun _ i ↦ i.elim0) (fun _ _ ↦ funext fun i ↦ i.elim0)
    have _ := isIso_ι_of_isTerminal hb₀ (functorPiCat P)
    have hterm : ∀ F : Fin 0 → E, IsTerminal (∏ᶜ F) := fun _ ↦
      IsTerminal.ofUniqueHom (fun _ ↦ Limits.Pi.lift fun i ↦ i.elim0)
        (fun _ _ ↦ Limits.Pi.hom_ext _ _ fun i ↦ i.elim0)
    have hcomp : colimit.ι (functorPiCat P) b₀ ≫ colimitPiCatComparison P =
        ((hterm _).uniqueUpToIso (hterm _)).hom := (hterm _).hom_ext _ _
    have _ : IsIso (colimit.ι (functorPiCat P) b₀ ≫ colimitPiCatComparison P) :=
      hcomp ▸ inferInstance
    exact IsIso.of_isIso_comp_left (colimit.ι (functorPiCat P) b₀) (colimitPiCatComparison P)
  | n + 1, B, _, E, _, _, _, P, hPr => by
    let P₀ : B 0 ⥤ E := P 0
    let P' : ∀ i : Fin n, B i.succ ⥤ E := fun i ↦ P i.succ
    have _ : IsIso (colimitPiCatComparison P') := hsLemma3_fin P' hPr
    let e := (HasColimit.isoOfEquivalence (finSuccEquiv B) (finSuccProdPiIso P)).symm ≪≫
      colimitProdCatIso P₀ (functorPiCat P') hPr ≪≫
      Limits.prod.mapIso (Iso.refl (colimit P₀)) (asIso (colimitPiCatComparison P')) ≪≫
      finSuccPiSplitIso (fun i ↦ colimit (P i))
    have hcomp : colimitPiCatComparison P = e.hom := by
      apply colimit.hom_ext; intro b; apply Limits.Pi.hom_ext; intro i
      rw [assoc, ι_colimitPiCatComparison_π]; dsimp [e]; simp only [assoc]
      rw [HasColimit.ι_isoOfEquivalence_inv_assoc]
      have hmid :
          colimit.ι (functorProdCat P₀ (functorPiCat P')) ((finSuccEquiv B).inverse.obj b) ≫
            (colimitProdCatIso P₀ (functorPiCat P') hPr).hom ≫
            (Limits.prod.mapIso (Iso.refl (colimit P₀))
              (asIso (colimitPiCatComparison P'))).hom =
            Limits.prod.map (colimit.ι P₀ (b 0))
              (Limits.Pi.map fun j : Fin n ↦ colimit.ι (P' j) (b j.succ)) := by
        rw [colimitProdCatIso_hom, ι_colimitProdCatComparison_assoc]; dsimp [finSuccEquiv]; simp
      slice_rhs 3 5 => rw [hmid]
      dsimp [finSuccProdPiIso]
      dsimp [finSuccPiSplitIso, finSuccEquiv, Limits.prod.mapIso, functorPiCat]
      have heqι : ∀ {i : Fin (n + 1)} {x : B i} (hx₁ : b i = x) (hx₂ : x = b i),
          (P i).map (eqToHom hx₁) ≫ eqToHom (congrArg (P i).obj hx₂) ≫
            colimit.ι (P i) (b i) = colimit.ι (P i) (b i) := fun hx₁ _ ↦ by subst hx₁; simp
      refine Fin.cases ?_ ?_ i
      · erw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Fin.cases_zero,
          Limits.prod.map_fst, Limits.prod.map_fst_assoc, Limits.prod.lift_fst_assoc,
          Limits.Pi.map_π_assoc, eqToIso.hom, Functor.eqToHom_proj]
        congr 1; exact (heqι _ Fin.cases_zero).symm
      · intro j
        erw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Fin.cases_succ,
          Limits.prod.map_snd_assoc, Limits.Pi.map_π, Limits.prod.map_snd_assoc,
          Limits.Pi.mapIso_hom_π_assoc, Limits.prod.lift_snd_assoc,
          Limits.Pi.lift_comp_π_assoc, Limits.Pi.map_π_assoc, eqToIso.hom, Functor.eqToHom_proj]
        congr 1; exact (heqι _ (Fin.cases_succ j)).symm
    rw [hcomp]; infer_instance

@[implicit_reducible]
private def piReindexFunctor {I : Type w} {n : ℕ} (e : I ≃ Fin n)
    (B : I → Type w) [∀ i, SmallCategory (B i)] :
    (∀ i : I, B i) ⥤ (∀ k : Fin n, B (e.symm k)) where
  obj b k := b (e.symm k)
  map f k := f (e.symm k)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma piReindexFunctor_faithful {I : Type w} {n : ℕ} (e : I ≃ Fin n)
    (B : I → Type w) [∀ i, SmallCategory (B i)] : (piReindexFunctor e B).Faithful where
  map_injective {b₁ b₂ f₁ f₂} h := funext fun i ↦ by
    have hi := (e.symm_apply_apply i).symm
    have h₁ : HEq (f₁ i) (f₁ (e.symm (e i))) := by congr 1
    have h₂ : HEq (f₂ i) (f₂ (e.symm (e i))) := by congr 1
    exact eq_of_heq (h₁.trans ((heq_of_eq (congrFun h (e i))).trans h₂.symm))

private lemma piReindexFunctor_full {I : Type w} {n : ℕ} (e : I ≃ Fin n)
    (B : I → Type w) [∀ i, SmallCategory (B i)] : (piReindexFunctor e B).Full where
  map_surjective {b₁ b₂} g := by
    refine ⟨fun i ↦ cast (congrArg (fun x ↦ b₁ x ⟶ b₂ x) (e.symm_apply_apply i)) (g (e i)),
      funext fun k ↦ eq_of_heq ((cast_heq _ _).trans ?_)⟩
    congr 1; exact e.apply_symm_apply k

private lemma piReindexFunctor_essSurj {I : Type w} {n : ℕ} (e : I ≃ Fin n)
    (B : I → Type w) [∀ i, SmallCategory (B i)] : (piReindexFunctor e B).EssSurj where
  mem_essImage b' := by
    refine ⟨fun i ↦ cast (congrArg B (e.symm_apply_apply i)) (b' (e i)),
      ⟨eqToIso (funext fun k ↦ eq_of_heq ((cast_heq _ _).trans ?_))⟩⟩
    congr 1; exact e.apply_symm_apply k

private noncomputable def reindexedPiIso {I : Type w} {n : ℕ} (e : I ≃ Fin n)
    {E : Type u₃} [Category.{v₃} E] (f : I → E)
    [HasProduct f] [HasProduct (fun k : Fin n ↦ f (e.symm k))] :
    (∏ᶜ fun k : Fin n ↦ f (e.symm k)) ≅ ∏ᶜ f where
  hom := Limits.Pi.lift fun i ↦
    Limits.Pi.π (fun k ↦ f (e.symm k)) (e i) ≫ eqToHom (congrArg f (e.symm_apply_apply i))
  inv := Limits.Pi.lift fun k ↦ Limits.Pi.π f (e.symm k)
  hom_inv_id := by
    ext k; simp only [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp]
    obtain ⟨i, rfl⟩ := e.surjective k; simp
  inv_hom_id := by ext i; simp

private noncomputable def reindexFunctorPiIso {I : Type w} [Finite I] {n : ℕ} (e : I ≃ Fin n)
    {B : I → Type w} [∀ i, SmallCategory (B i)] {E : Type u₃} [Category.{v₃} E]
    [HasFiniteProducts E] (P : ∀ i : I, B i ⥤ E) :
    piReindexFunctor e B ⋙ functorPiCat (fun k ↦ P (e.symm k)) ≅ functorPiCat P :=
  NatIso.ofComponents (fun b ↦ reindexedPiIso e (fun i ↦ (P i).obj (b i))) (fun {b₁ b₂} f ↦ by
    dsimp [piReindexFunctor]; apply Limits.Pi.hom_ext; intro i
    simp only [reindexedPiIso, Category.assoc, Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π,
      Limits.Pi.map_π_assoc, Limits.Pi.map_π]
    congr 1; exact (fun {j : I} (h : j = i) ↦ by subst h; simp : ∀ {j : I} (h : j = i),
      (P j).map (f j) ≫ eqToHom (congrArg (fun x ↦ (P x).obj (b₂ x)) h) =
        eqToHom (congrArg (fun x ↦ (P x).obj (b₁ x)) h) ≫ (P i).map (f i))
      (e.symm_apply_apply i))

section PiIso

variable {I : Type w} [Finite I] {B : I → Type w} [∀ i, SmallCategory (B i)]
  {E : Type u₃} [Category.{v₃} E] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]

/-- **Lemma 4.3 (`\label{HSLemma3}`, finite-factor case)**: For finite `I : Type w`,
`colimitPiCatComparison P : colimit (⨂_{i ∈ I} Pᵢ) ⟶ ∏ᶜ_{i ∈ I} colimit Pᵢ` is an isomorphism. -/
theorem hsLemma3_finite (P : ∀ i : I, B i ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    IsIso (colimitPiCatComparison P) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let P' : ∀ k : Fin n, B (e.symm k) ⥤ E := fun k ↦ P (e.symm k)
  have _ := piReindexFunctor_faithful e B
  have _ := piReindexFunctor_full e B
  have _ := piReindexFunctor_essSurj e B
  have _ : (piReindexFunctor e B).IsEquivalence := {}
  have _ : IsIso (colimitPiCatComparison P') := hsLemma3_fin P' hPr
  let e_all := HasColimit.isoOfEquivalence (piReindexFunctor e B).asEquivalence
    (reindexFunctorPiIso e P) ≪≫ asIso (colimitPiCatComparison P') ≪≫
    reindexedPiIso e (fun i ↦ colimit (P i))
  have hcomp : colimitPiCatComparison P = e_all.hom := by
    apply colimit.hom_ext; intro b; apply Limits.Pi.hom_ext; intro i
    rw [assoc, ι_colimitPiCatComparison_π]; dsimp [e_all]; simp only [assoc]
    rw [HasColimit.ι_isoOfEquivalence_hom_assoc]
    dsimp [reindexFunctorPiIso, P', piReindexFunctor]; dsimp [reindexedPiIso]
    simp only [Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π,
      ι_colimitPiCatComparison_assoc, Limits.Pi.map_π_assoc]
    exact (fun {j : I} (h : j = i) ↦ by subst h; simp : ∀ {j : I} (h : j = i),
      Limits.Pi.π (fun x ↦ (P x).obj (b x)) i ≫ colimit.ι (P i) (b i) =
        Limits.Pi.π (fun x ↦ (P x).obj (b x)) j ≫ colimit.ι (P j) (b j) ≫
          eqToHom (congrArg (fun x ↦ colimit (P x)) h)) (e.symm_apply_apply i)
  rw [hcomp]; infer_instance

/-- **Lemma 4.3 (`\label{HSLemma3}`, bundled isomorphism)**: Canonical isomorphism
`colimit (functorPiCat P) ≅ ∏ᶜ fun i ↦ colimit (P i)` for finite `I : Type w`. -/
noncomputable def colimitPiCatIso (P : ∀ i : I, B i ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    colimit (functorPiCat P) ≅ ∏ᶜ fun i ↦ colimit (P i) :=
  have _ : IsIso (colimitPiCatComparison P) := hsLemma3_finite P hPr
  asIso (colimitPiCatComparison P)

@[simp]
theorem colimitPiCatIso_hom (P : ∀ i : I, B i ⥤ E)
    (hPr : ∀ C : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)) :
    (colimitPiCatIso P hPr).hom = colimitPiCatComparison P := by
  dsimp [colimitPiCatIso]

end PiIso

end HSLemma3

section HSTheorem

universe w u₂ u₃ v₃

private noncomputable def hsPiProjCompIsoFunctorPi
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {E : Type u₃} [Category.{v₃} E] [HasFiniteProducts E]
    (F : B ⥤ C) (X : B ⥤ E) [PreservesFiniteProducts X]
    {I : Type w} [Finite I] [HasProductsOfShape I B] (c : I → C) :
    hsPiProjFunctor F c ⋙ X ≅
      functorPiCat (fun i : I ↦ CostructuredArrow.proj F (c i) ⋙ X) :=
  NatIso.ofComponents (fun p ↦ PreservesProduct.iso X (fun i ↦ (p i).left)) (fun {p q} f ↦ by
    dsimp; apply Limits.Pi.hom_ext; intro i
    simp only [Category.assoc, Limits.Pi.map_π, Limits.piComparison_comp_π, ← X.map_comp,
      Limits.piComparison_comp_π_assoc])

private lemma preservesLimit_of_whiskerEquivalence
    {J J' : Type*} [Category* J] [Category* J']
    {C : Type u₂} [Category.{w} C] {E : Type u₃} [Category.{v₃} E]
    (e : J' ≌ J) (K : J ⥤ C) (G : C ⥤ E) [PreservesLimit (e.functor ⋙ K) G] :
    PreservesLimit K G where
  preserves hc := ⟨IsLimit.ofWhiskerEquivalence e (IsLimit.ofIsoLimit
    (isLimitOfPreserves G (IsLimit.whiskerEquivalence hc e))
    (Cone.ext (Iso.refl _) fun j ↦ by simp))⟩

section HSTheoremCommon

variable {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
  {E : Type u₃} [Category.{v₃} E] [hB : HasFiniteProducts B] [hE : HasFiniteProducts E]
  [hCol : HasColimitsOfSize.{w, w} E]
  (F : B ⥤ C) (X : B ⥤ E) [hX : PreservesFiniteProducts X]
  (hPr : ∀ Y : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj Y))

include hB hE hCol F X hX hPr

/-- **Theorem 4.4 (`\label{HSTheorem}`, general finite-product preservation)**:
Let `B` be a small category with finite products, `E` a category with finite products and small
colimits in which `C ⨯ (-)` preserves small colimits for every `C : E`, `F : B ⥤ C` an arbitrary
functor, and `X : B ⥤ E` a finite-product-preserving functor. Then `F.lan.obj X` preserves every
`I`-indexed product existing in `C` for any finite `I : Type w`. -/
theorem hsTheorem_preservesLimit {I : Type w} [Finite I] (c : I → C) [HasProduct c] :
    PreservesLimit (Discrete.functor c) (F.lan.obj X) := by
  let L : C ⥤ E := F.leftKanExtension X
  let P : ∀ i : I, CostructuredArrow F (c i) ⥤ E := fun i ↦ CostructuredArrow.proj F (c i) ⋙ X
  have _ : (hsPiFunctor F c).Final := hsPiFunctor_final F c
  let compIso : hsPiFunctor F c ⋙ CostructuredArrow.proj F (∏ᶜ c) ≅ hsPiProjFunctor F c :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
  let e₁ := F.leftKanExtensionObjIsoColimit X (∏ᶜ c)
  let e₂ := (Functor.Final.colimitIso (hsPiFunctor F c)
    (CostructuredArrow.proj F (∏ᶜ c) ⋙ X)).symm ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerRight compIso X)
  let e := e₁ ≪≫ e₂ ≪≫ HasColimit.isoOfNatIso (hsPiProjCompIsoFunctorPi F X c) ≪≫
    colimitPiCatIso P hPr ≪≫ Limits.Pi.mapIso fun i ↦ (F.leftKanExtensionObjIsoColimit X (c i)).symm
  have hcomp : Limits.piComparison L c = e.hom := by
    apply Limits.Pi.hom_ext; intro i; rw [Limits.piComparison_comp_π]; dsimp [e]
    rw [assoc, ← Iso.inv_comp_eq]; apply colimit.hom_ext; intro bz
    have hrhs : colimit.ι (CostructuredArrow.proj F (∏ᶜ c) ⋙ X) bz ≫
          e₁.inv ≫ L.map (Pi.π c i) =
        colimit.ι (P i) (CostructuredArrow.mk (bz.hom ≫ Pi.π c i)) ≫
          (F.leftKanExtensionObjIsoColimit X (c i)).inv := by
      dsimp [e₁, P]
      rw [← assoc, F.ι_leftKanExtensionObjIsoColimit_inv X (∏ᶜ c) bz, assoc,
        ← L.map_comp, F.ι_leftKanExtensionObjIsoColimit_inv X (c i)]; rfl
    have h₂ : colimit.ι (CostructuredArrow.proj F (∏ᶜ c) ⋙ X) bz ≫ e₂.hom =
        X.map (Pi.lift fun _ ↦ 𝟙 bz.left) ≫
          colimit.ι (hsPiProjFunctor F c ⋙ X) ((hsPiLeftFunctor F c).obj bz) := by
      have hw := (colimit.w (CostructuredArrow.proj F (∏ᶜ c) ⋙ X)
        ((hsPiAdjunction F c).unit.app bz)).symm
      dsimp only [Functor.id_obj, Functor.comp_obj] at hw; dsimp [e₂]
      rw [hw, assoc, ← assoc (colimit.ι _ _),
        Functor.Final.ι_colimitIso_inv (hsPiFunctor F c) _ _]; simp [compIso]
    have h₃ : colimit.ι (hsPiProjFunctor F c ⋙ X) ((hsPiLeftFunctor F c).obj bz) ≫
        (HasColimit.isoOfNatIso (hsPiProjCompIsoFunctorPi F X c)).hom =
        Limits.piComparison X (fun _ ↦ bz.left) ≫
          colimit.ι (functorPiCat P) ((hsPiLeftFunctor F c).obj bz) :=
      HasColimit.ι_isoOfNatIso_hom _ _
    have h₄ : colimit.ι (functorPiCat P) ((hsPiLeftFunctor F c).obj bz) ≫
        (colimitPiCatIso P hPr).hom = Limits.Pi.map fun j ↦
          colimit.ι (P j) (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c j)) := by
      rw [colimitPiCatIso_hom, ι_colimitPiCatComparison]; rfl
    have h₅ : (Limits.Pi.mapIso fun j ↦ (F.leftKanExtensionObjIsoColimit X (c j)).symm).hom ≫
        Limits.Pi.π (fun j ↦ L.obj (c j)) i =
        Limits.Pi.π (fun j ↦ colimit (P j)) i ≫ (F.leftKanExtensionObjIsoColimit X (c i)).inv :=
      Limits.Pi.mapIso_hom_π _ _
    rw [hrhs]; symm; simp only [assoc]
    (slice_lhs 1 2 => rw [h₂]); (slice_lhs 2 3 => rw [h₃])
    (slice_lhs 3 4 => rw [h₄]); (slice_lhs 4 5 => rw [h₅])
    dsimp [P]
    rw [Limits.Pi.map_π_assoc, ← assoc (Limits.piComparison X _), Limits.piComparison_comp_π,
      ← assoc (X.map _), ← X.map_comp, Limits.Pi.lift_comp_π, X.map_id, id_comp]
  have _ : IsIso (Limits.piComparison L c) := hcomp ▸ inferInstance
  exact PreservesProduct.of_iso_comparison L c

private lemma hsTheorem_preservesLimit_of_equiv {J : Type*} [Category* J] {I : Type w} [Finite I]
    (e : Discrete I ≌ J) (K : J ⥤ C) (c : I → C) (hiso : e.functor ⋙ K ≅ Discrete.functor c)
    [HasLimit K] : PreservesLimit K (F.lan.obj X) := by
  have _ : HasProduct c := hasLimit_of_iso hiso
  have _ := hsTheorem_preservesLimit F X hPr c
  have _ := preservesLimit_of_iso_diagram (F.lan.obj X) hiso.symm
  exact preservesLimit_of_whiskerEquivalence e K (F.lan.obj X)

/-- **Theorem 4.4 (`\label{HSTheorem}`, binary product preservation)**:
`F.lan.obj X` preserves every binary product existing in `C`. -/
theorem hsTheorem_preservesBinaryProduct (c₁ c₂ : C) [HasBinaryProduct c₁ c₂] :
    PreservesLimit (Limits.pair c₁ c₂) (F.lan.obj X) :=
  hsTheorem_preservesLimit_of_equiv F X hPr (Discrete.equivalence Equiv.ulift.{w})
    (Limits.pair c₁ c₂) (fun x ↦ (Limits.pair c₁ c₂).obj ⟨x.down⟩)
    (Discrete.natIso fun _ ↦ Iso.refl _)

/-- **Theorem 4.4 (`\label{HSTheorem}`, terminal object preservation)**:
When `C` has a terminal object, `F.lan.obj X` preserves it. -/
theorem hsTheorem_preservesTerminal [HasTerminal C] :
    PreservesLimit (Functor.empty.{0} C) (F.lan.obj X) :=
  hsTheorem_preservesLimit_of_equiv F X hPr
    (Discrete.equivalence ⟨PEmpty.elim, PEmpty.elim, fun x ↦ x.elim, fun x ↦ x.elim⟩)
    (Functor.empty.{0} C) PEmpty.elim (Functor.emptyExt _ _)

end HSTheoremCommon

/-- **Theorem 4.4 (`\label{HSTheorem}`, `PreservesFiniteProducts` form)**:
`F.lan.obj X` preserves any existing finite products in `C`. -/
theorem hsTheorem_preservesFiniteProducts
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C] {E : Type u₃} [Category.{v₃} E]
    [HasFiniteProducts B] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]
    (F : B ⥤ C) (X : B ⥤ E) [PreservesFiniteProducts X]
    (hPr : ∀ Y : E, PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj Y)) :
    PreservesFiniteProducts (F.lan.obj X) where
  preserves _ :=
    ⟨fun {K} ↦
      ⟨fun {c} hc ↦
        have _ : HasLimit K := ⟨⟨c, hc⟩⟩
        have _ := hsTheorem_preservesLimit_of_equiv F X hPr
          (Discrete.equivalence Equiv.ulift.{w})
          K (fun x ↦ K.obj ⟨x.down⟩) (Discrete.natIso fun _ ↦ Iso.refl _)
        PreservesLimit.preserves hc⟩⟩

end HSTheorem

end Papers.arxiv_2412_20286
