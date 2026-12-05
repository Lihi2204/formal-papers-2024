module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.MonoidAndVertexUnion
public import PaperLib.AlgebraicTopology.SimplicialObject.Decalage
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.SingleObj

/-!
# Categorical Décalage and Nerve/Outcome Splittings

Formalizes Section 4.1 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.deltaZModIsoDecalageNerveSingleObj`: canonical isomorphism
  $\Delta_{\mathbb{Z}_m} \cong \mathrm{Dec}^0(N\mathbb{Z}_m)$.
- `Papers.arxiv_2412_10963.DecCat`, `Papers.arxiv_2412_10963.decCatFunctor`,
  `Papers.arxiv_2412_10963.nerveDecCatIso`, `Papers.arxiv_2412_10963.decCatNerveNatIso`,
  `Papers.arxiv_2412_10963.nat_card_decCat_hom`: categorical décalage
  $\mathrm{Dec}^0(\mathcal{C})$, natural isomorphism
  $N \circ \mathrm{Dec}^0 \cong \mathrm{Dec}^0 \circ N$, and Hom-cardinality for groupoids.
- `Papers.arxiv_2412_10963.decCatSingleObjEquivCodiscrete`,
  `Papers.arxiv_2412_10963.decCatSingleObjIsoCodiscrete`,
  `Papers.arxiv_2412_10963.nerveCodiscreteIsoDelta`,
  `Papers.arxiv_2412_10963.nerveDecCatSingleObjIsoDelta`,
  `Papers.arxiv_2412_10963.decCatCodiscreteEquiv`,
  `Papers.arxiv_2412_10963.nerveDecCatCodiscreteIso`,
  `Papers.arxiv_2412_10963.decalageDeltaSSetIso`,
  `Papers.arxiv_2412_10963.decalageDeltaZModIso`,
  `Papers.arxiv_2412_10963.decalageDeltaZModCompositeIso_eq`: codiscrete categories and the
  five-step splitting
  $\mathrm{Dec}^0(\Delta_{\mathbb{Z}_m}) \cong \bigsqcup_a \Delta_{\mathbb{Z}_m}$.

## Source correspondence

- Section 4.1 of `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite

universe v u

private lemma opp_simplex_cases {P : SimplexCategoryᵒᵖ → Prop}
    (h : ∀ n : ℕ, P (op ⦋n⦌)) (q : SimplexCategoryᵒᵖ) : P q := by
  induction q using Opposite.rec with
  | op q => induction q using SimplexCategory.rec with | _ n => exact h n

private lemma simplexHom_ext {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ u : Fin (m + 1), (f.toOrderHom u : ℕ) = (g.toOrderHom u : ℕ)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext (h u)))

/-! ### 1. Décalage on Simplicial Sets and
$\Delta_{\mathbb{Z}_m} \cong \mathrm{Dec}^0(N\mathbb{Z}_m)$ -/

private def deltaZModToNerveSingleObjFun (m n : ℕ) (a : (deltaZMod m) _⦋n⦌) :
    ComposableArrows (SingleObj (Multiplicative (ZMod m))) (n + 1) where
  obj _ := SingleObj.star (Multiplicative (ZMod m))
  map {u v} _ := Multiplicative.ofAdd (Fin.cases (0 : ZMod m) a v - Fin.cases (0 : ZMod m) a u)
  map_id _ := by simp only [sub_self, ofAdd_zero]; rfl
  map_comp _ _ := by rw [SingleObj.comp_as_mul, ← ofAdd_add, sub_add_sub_cancel]

private def nerveSingleObjToDeltaZModFun (m n : ℕ)
    (F : ComposableArrows (SingleObj (Multiplicative (ZMod m))) (n + 1)) :
    (deltaZMod m) _⦋n⦌ :=
  fun j ↦ (F.map (homOfLE (Fin.zero_le j.succ))).toAdd

private lemma deltaZModToNerveSingleObjFun_left_inv (m n : ℕ) (a : (deltaZMod m) _⦋n⦌) :
    nerveSingleObjToDeltaZModFun m n (deltaZModToNerveSingleObjFun m n a) = a :=
  funext fun j ↦ sub_zero (a j)

private lemma deltaZModToNerveSingleObjFun_right_inv (m n : ℕ)
    (F : ComposableArrows (SingleObj (Multiplicative (ZMod m))) (n + 1)) :
    deltaZModToNerveSingleObjFun m n (nerveSingleObjToDeltaZModFun m n F) = F := by
  refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
  simp only [ComposableArrows.map', deltaZModToNerveSingleObjFun, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  cases i with
  | zero =>
    change Multiplicative.ofAdd
        ((F.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))).toAdd - 0) =
      F.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))
    rw [sub_zero, ofAdd_toAdd]
  | succ k =>
    let u : Fin (n + 2) := ⟨k + 1, by omega⟩
    let v : Fin (n + 2) := ⟨k + 2, by omega⟩
    have huv : u ≤ v := Fin.mk_le_mk.2 (Nat.le_succ (k + 1))
    have hcomp : homOfLE (Fin.zero_le v) = homOfLE (Fin.zero_le u) ≫ homOfLE huv := rfl
    have hadd : (F.map (homOfLE (Fin.zero_le v))).toAdd =
        (F.map (homOfLE huv)).toAdd + (F.map (homOfLE (Fin.zero_le u))).toAdd := by
      rw [hcomp, F.map_comp, SingleObj.comp_as_mul, toAdd_mul]
    change Multiplicative.ofAdd
        ((F.map (homOfLE (Fin.zero_le v))).toAdd - (F.map (homOfLE (Fin.zero_le u))).toAdd) =
      F.map (homOfLE huv)
    rw [hadd, add_sub_cancel_right, ofAdd_toAdd]

/-- Canonical isomorphism $\Delta_{\mathbb{Z}_m} \cong \mathrm{Dec}^0(N\mathbb{Z}_m)$ sending
$(a_0, a_1, \dots, a_n)$ to $(a_0, a_1 - a_0, \dots, a_n - a_{n-1})$ in
`SingleObj (Multiplicative (ZMod m))`. -/
def deltaZModIsoDecalageNerveSingleObj (m : ℕ) :
    deltaZMod m ≅
      (SimplicialObject.decalage (Type 0)).obj (nerve (SingleObj (Multiplicative (ZMod m)))) :=
  (NatIso.ofComponents
    (fun k ↦
      { hom := ↾nerveSingleObjToDeltaZModFun m k.unop.len
        inv := ↾deltaZModToNerveSingleObjFun m k.unop.len
        hom_inv_id := ConcreteCategory.hom_ext _ _ (deltaZModToNerveSingleObjFun_right_inv m _)
        inv_hom_id := ConcreteCategory.hom_ext _ _ (deltaZModToNerveSingleObjFun_left_inv m _) })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl)).symm

@[simp, grind =] theorem deltaZModIsoDecalageNerveSingleObj_inv_app_apply (m n : ℕ)
    (F : ((SimplicialObject.decalage (Type 0)).obj
      (nerve (SingleObj (Multiplicative (ZMod m))))) _⦋n⦌) (j : Fin (n + 1)) :
    ((deltaZModIsoDecalageNerveSingleObj m).inv.app (op ⦋n⦌) F) j =
      (F.map (homOfLE (Fin.zero_le j.succ))).toAdd := by rfl

@[simp, grind =] theorem deltaZModIsoDecalageNerveSingleObj_hom_app_map'_zero (m n : ℕ)
    (a : (deltaZMod m) _⦋n⦌) :
    (ComposableArrows.map' (n := n + 1)
      ((deltaZModIsoDecalageNerveSingleObj m).hom.app (op ⦋n⦌) a) 0 1) =
      Multiplicative.ofAdd (a 0) := by
  change Multiplicative.ofAdd (a 0 - 0) = Multiplicative.ofAdd (a 0); rw [sub_zero]

@[simp, grind =] theorem deltaZModIsoDecalageNerveSingleObj_hom_app_map'_succ (m n : ℕ)
    (a : (deltaZMod m) _⦋n⦌) (j : Fin n) :
    (ComposableArrows.map' (n := n + 1)
      ((deltaZModIsoDecalageNerveSingleObj m).hom.app (op ⦋n⦌) a) (j.val + 1) (j.val + 2)) =
      Multiplicative.ofAdd (a j.succ - a j.castSucc) := by rfl

/-! ### 2. Categorical Décalage $\mathrm{Dec}^0(\mathcal{C})$ and
$\mathrm{Dec}^0 \circ N \cong N \circ \mathrm{Dec}^0$ -/

/-- Categorical décalage $\mathrm{Dec}^0(\mathcal{C}) = \bigsqcup_{A \in \mathcal{C}}
(A / \mathcal{C})$, whose objects are morphisms $f \colon A \to B$ and
whose morphisms $(f, g) \colon f \to f \gg g$ are commuting triangles. -/
abbrev DecCat (C : Type u) [Category.{v} C] : Type (max u v) :=
  Σ A : C, CategoryTheory.Under A

theorem decCat_def (C : Type u) [Category.{v} C] :
    DecCat C = (Σ A : C, CategoryTheory.Under A) := rfl

namespace DecCat

/-- Construct an object of `DecCat C` from a morphism `f : A ⟶ B` in `C`. -/
@[expose] def mk {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) : DecCat C := ⟨A, Under.mk f⟩

@[simp] theorem mk_fst {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) : (mk f).1 = A := rfl
@[simp] theorem mk_snd_right {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    (mk f).2.right = B := rfl
@[simp] theorem mk_snd_hom {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    (mk f).2.hom = f := rfl

/-- Construct the morphism $(f, g) \colon f \to f \gg g$ in `DecCat C` from
$A \xrightarrow{f} B \xrightarrow{g} D$. -/
def homMk {C : Type u} [Category.{v} C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    mk f ⟶ mk (f ≫ g) := Sigma.SigmaHom.mk (Under.homMk g rfl)

/-- Any morphism `x ⟶ y` in `DecCat C` forces `x.1 = y.1`. -/
theorem hom_fst_eq {C : Type u} [Category.{v} C] {x y : DecCat C} (φ : x ⟶ y) : x.1 = y.1 := by
  cases φ; rfl

/-- Underlying morphism `x.2.right ⟶ y.2.right` in `C` of a morphism `x ⟶ y` in `DecCat C`. -/
def homRight {C : Type u} [Category.{v} C] : ∀ {x y : DecCat C}, (x ⟶ y) → (x.2.right ⟶ y.2.right)
  | _, _, Sigma.SigmaHom.mk ψ => ψ.right

@[simp] theorem homRight_id {C : Type u} [Category.{v} C] (x : DecCat C) :
    homRight (𝟙 x) = 𝟙 x.2.right := by rcases x with ⟨_, _⟩; rfl
@[simp] theorem homRight_comp {C : Type u} [Category.{v} C] {x y z : DecCat C}
    (φ : x ⟶ y) (ψ : y ⟶ z) : homRight (φ ≫ ψ) = homRight φ ≫ homRight ψ := by
  cases φ; cases ψ; rfl
@[simp] theorem homRight_homMk {C : Type u} [Category.{v} C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    homRight (homMk f g) = g := by rfl

/-- Composite arrow `x.1 ⟶ y.2.right` obtained from `x.2.hom` and `φ : x ⟶ y` in `DecCat C`. -/
def homFromZero {C : Type u} [Category.{v} C] : ∀ {x y : DecCat C}, (x ⟶ y) → (x.1 ⟶ y.2.right)
  | ⟨_, U⟩, _, Sigma.SigmaHom.mk ψ => U.hom ≫ ψ.right

@[simp] theorem homFromZero_id {C : Type u} [Category.{v} C] (x : DecCat C) :
    homFromZero (𝟙 x) = x.2.hom := by rcases x with ⟨_, _⟩; exact Category.comp_id _

theorem homFromZero_comp_homRight {C : Type u} [Category.{v} C] {x y z : DecCat C}
    (φ : x ⟶ y) (ψ : y ⟶ z) : homFromZero φ ≫ homRight ψ = homFromZero (φ ≫ ψ) := by
  cases φ; cases ψ; exact Category.assoc _ _ _

theorem homFromZero_eq {C : Type u} [Category.{v} C] {x y : DecCat C} (φ : x ⟶ y) :
    homFromZero φ = eqToHom (hom_fst_eq φ) ≫ y.2.hom := by cases φ with | mk ψ => simp [homFromZero]

end DecCat

/-- Functorial action $\mathrm{Dec}^0(F) \colon \mathrm{Dec}^0(\mathcal{C}) \to
\mathrm{Dec}^0(\mathcal{D})$ induced by a functor $F \colon \mathcal{C} \to \mathcal{D}$. -/
@[expose] def decCatMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    DecCat C ⥤ DecCat D := Sigma.desc fun A ↦ Under.post F ⋙ Sigma.incl (F.obj A)

@[simp] theorem decCatMap_obj {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (A : C) (f : Under A) : (decCatMap F).obj ⟨A, f⟩ = ⟨F.obj A, Under.mk (F.map f.hom)⟩ := rfl

@[simp] theorem decCatMap_map_mk {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {A : C} {f g : Under A} (ψ : f ⟶ g) :
    (decCatMap F).map (Sigma.SigmaHom.mk ψ : (⟨A, f⟩ : DecCat C) ⟶ ⟨A, g⟩) =
      Sigma.SigmaHom.mk (Under.homMk (F.map ψ.right) (by simp [← F.map_comp])) := rfl

private lemma decCat_hom_ext_of_eq {C : Type u} [Category.{v} C] {a' b' a b : DecCat C}
    (ha : a' = a) (hb : b' = b) (ψ : a' ⟶ b') (φ : a ⟶ b)
    (hright : DecCat.homRight ψ =
      eqToHom (congrArg (fun x : DecCat C ↦ x.2.right) ha) ≫ DecCat.homRight φ ≫
        eqToHom (congrArg (fun x : DecCat C ↦ x.2.right) hb).symm) :
    ψ = eqToHom ha ≫ φ ≫ eqToHom hb.symm := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hright ⊢
  cases ψ; cases φ; congr 1; exact Under.UnderMorphism.ext hright

theorem decCatMap_id (C : Type u) [Category.{v} C] : decCatMap (𝟭 C) = 𝟭 (DecCat C) := by
  have hobj : ∀ x : DecCat C, (decCatMap (𝟭 C)).obj x = (𝟭 (DecCat C)).obj x := by
    rintro ⟨A, ⟨⟨⟩, _, _⟩⟩; rfl
  refine CategoryTheory.Functor.ext hobj fun _ _ φ ↦ ?_
  cases φ with | @mk _ X Y ψ =>
    rcases X with ⟨⟨⟨⟩⟩, _, _⟩; rcases Y with ⟨⟨⟨⟩⟩, _, _⟩
    refine decCat_hom_ext_of_eq rfl rfl _ _ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

theorem decCatMap_comp {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (F : C ⥤ D) (G : D ⥤ E) : decCatMap (F ⋙ G) = decCatMap F ⋙ decCatMap G := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y φ ↦ ?_
  cases φ with | mk ψ =>
    refine decCat_hom_ext_of_eq rfl rfl _ _ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Categorical décalage as an endofunctor $\mathrm{Dec}^0 \colon \mathbf{Cat} \to \mathbf{Cat}$
on small categories. -/
def decCatFunctor : Cat.{0, 0} ⥤ Cat.{0, 0} where
  obj C := Cat.of (DecCat C)
  map F := (decCatMap F.toFunctor).toCatHom
  map_id C := Cat.ext (decCatMap_id C)
  map_comp F G := Cat.ext (decCatMap_comp F.toFunctor G.toFunctor)

private lemma decCat_obj_eqToHom {C : Type u} [Category.{v} C] {A B : C} (hA : A = B)
    (U : Under B) : (⟨A, Under.mk (eqToHom hA ≫ U.hom)⟩ : DecCat C) = ⟨B, U⟩ := by
  subst hA; rw [eqToHom_refl, Category.id_comp]; rcases U with ⟨⟨⟩, _, _⟩; rfl

private def decalageNerveToNerveDecCat {C : Type 0} [Category.{0} C] {n : ℕ}
    (G : ComposableArrows C (n + 1)) : ComposableArrows (DecCat C) n where
  obj i := ⟨G.obj 0, Under.mk (G.map (homOfLE (Fin.zero_le i.succ)))⟩
  map {i j} hij := Sigma.SigmaHom.mk (Under.homMk
    (G.map (homOfLE (Fin.succ_le_succ_iff.mpr (leOfHom hij)))) (by dsimp; rw [← G.map_comp]; rfl))
  map_id i := by congr 1; ext; exact G.map_id i.succ
  map_comp _ _ := by congr 1; ext; exact G.map_comp _ _

private def nerveDecCatToDecalageNerve {C : Type 0} [Category.{0} C] {n : ℕ}
    (F : ComposableArrows (DecCat C) n) : ComposableArrows C (n + 1) where
  obj | ⟨0, _⟩ => (F.obj 0).1 | ⟨i + 1, _⟩ => (F.obj ⟨i, by omega⟩).2.right
  map {u v} huv := match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 (F.obj 0).1
    | ⟨0, _⟩, ⟨j + 1, _⟩ => DecCat.homFromZero (F.map (homOfLE (Fin.zero_le ⟨j, by omega⟩)))
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => absurd (leOfHom huv) (by simp)
    | ⟨i + 1, _⟩, ⟨j + 1, _⟩ => DecCat.homRight (F.map (homOfLE (Fin.mk_le_mk.2
        (by have hle : i + 1 ≤ j + 1 := leOfHom huv; omega) :
        (⟨i, by omega⟩ : Fin (n + 1)) ≤ ⟨j, by omega⟩)))
  map_id u := by
    rcases u with ⟨_ | i, hu⟩
    · rfl
    · change DecCat.homRight (F.map (𝟙 _)) = _; rw [F.map_id, DecCat.homRight_id]
  map_comp {u v w} huv hvw := by
    rcases u with ⟨_ | i, _⟩ <;> rcases v with ⟨_ | j, _⟩ <;> rcases w with ⟨_ | k, _⟩
    all_goals first
      | exact (Category.id_comp _).symm
      | exact absurd (Fin.le_def.1 (leOfHom huv)) (by dsimp; omega)
      | exact absurd (Fin.le_def.1 (leOfHom hvw)) (by dsimp; omega)
      | (change DecCat.homFromZero (F.map _) =
          DecCat.homFromZero (F.map _) ≫ DecCat.homRight (F.map _)
         rw [DecCat.homFromZero_comp_homRight, ← F.map_comp]; rfl)
      | (change DecCat.homRight (F.map _) = DecCat.homRight (F.map _) ≫ DecCat.homRight (F.map _)
         rw [← DecCat.homRight_comp, ← F.map_comp]; rfl)

private lemma decalageNerveToNerveDecCat_left_inv {C : Type 0} [Category.{0} C] {n : ℕ}
    (G : ComposableArrows C (n + 1)) :
    nerveDecCatToDecalageNerve (decalageNerveToNerveDecCat G) = G := by
  refine ComposableArrows.ext (fun u ↦ by rcases u with ⟨_ | i, hu⟩ <;> rfl) fun i _ ↦ ?_
  simp only [ComposableArrows.map']
  cases i with
  | zero =>
    change DecCat.homFromZero ((decalageNerveToNerveDecCat G).map (𝟙 0)) =
      eqToHom rfl ≫ G.map (homOfLE (Fin.zero_le (1 : Fin (n + 2)))) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id, DecCat.homFromZero_id]; rfl
  | succ k =>
    change G.map (homOfLE _) = eqToHom rfl ≫ G.map (homOfLE _) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma decalageNerveToNerveDecCat_right_inv {C : Type 0} [Category.{0} C] {n : ℕ}
    (F : ComposableArrows (DecCat C) n) :
    decalageNerveToNerveDecCat (nerveDecCatToDecalageNerve F) = F := by
  have hobj : ∀ i : Fin (n + 1),
      (decalageNerveToNerveDecCat (nerveDecCatToDecalageNerve F)).obj i = F.obj i := fun i ↦ by
    change ⟨(F.obj 0).1, Under.mk (DecCat.homFromZero (F.map (homOfLE (Fin.zero_le i))))⟩ =
      F.obj i
    rw [DecCat.homFromZero_eq]; exact decCat_obj_eqToHom _ (F.obj i).2
  refine ComposableArrows.ext hobj fun i hi ↦
    decCat_hom_ext_of_eq (hobj ⟨i, by omega⟩) (hobj ⟨i + 1, by omega⟩) _ _ ?_
  change DecCat.homRight (F.map' i (i + 1)) =
    eqToHom rfl ≫ DecCat.homRight (F.map' i (i + 1)) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Canonical isomorphism $N(\mathrm{Dec}^0(\mathcal{C})) \cong \mathrm{Dec}^0(N\mathcal{C})$
identifying $(f_1, f_2), \dots, (f_n \circ \dots \circ f_1, f_{n+1})$
in $N(\mathrm{Dec}^0(\mathcal{C}))$ with $f_1 \to f_2 \to \dots \to f_{n+1}$ in
$\mathrm{Dec}^0(N\mathcal{C})$. -/
def nerveDecCatIso (C : Type 0) [Category.{0} C] :
    nerve (DecCat C) ≅ (SimplicialObject.decalage (Type 0)).obj (nerve C) :=
  (NatIso.ofComponents
    (fun _ ↦
      { hom := ↾decalageNerveToNerveDecCat
        inv := ↾nerveDecCatToDecalageNerve
        hom_inv_id := ConcreteCategory.hom_ext _ _ decalageNerveToNerveDecCat_left_inv
        inv_hom_id := ConcreteCategory.hom_ext _ _ decalageNerveToNerveDecCat_right_inv })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ by
      refine decCat_hom_ext_of_eq rfl rfl _ _ ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])).symm

@[simp] theorem nerveDecCatIso_hom_app_obj_zero (C : Type 0) [Category.{0} C] {n : ℕ}
    (F : (nerve (DecCat C)) _⦋n⦌) : ((nerveDecCatIso C).hom.app (op ⦋n⦌) F).obj 0 = (F.obj 0).1 :=
  by rfl
@[simp] theorem nerveDecCatIso_hom_app_obj_succ (C : Type 0) [Category.{0} C] {n : ℕ}
    (F : (nerve (DecCat C)) _⦋n⦌) (i : Fin (n + 1)) :
    ((nerveDecCatIso C).hom.app (op ⦋n⦌) F).obj i.succ = (F.obj i).2.right := by rfl

@[simp] theorem nerveDecCatIso_hom_app_map'_zero (C : Type 0) [Category.{0} C] {n : ℕ}
    (F : (nerve (DecCat C)) _⦋n⦌) :
    (ComposableArrows.map' (n := n + 1) ((nerveDecCatIso C).hom.app (op ⦋n⦌) F) 0 1) =
      eqToHom (nerveDecCatIso_hom_app_obj_zero C F) ≫ (F.obj 0).2.hom ≫
        eqToHom (nerveDecCatIso_hom_app_obj_succ C F 0).symm := by
  change DecCat.homFromZero (F.map (𝟙 0)) = eqToHom rfl ≫ (F.obj 0).2.hom ≫ eqToHom rfl
  simp [F.map_id]

@[simp] theorem nerveDecCatIso_hom_app_map'_succ (C : Type 0) [Category.{0} C] {n : ℕ}
    (F : (nerve (DecCat C)) _⦋n⦌) (i : ℕ) (hi : i < n) :
    (ComposableArrows.map' (n := n + 1)
      ((nerveDecCatIso C).hom.app (op ⦋n⦌) F) (i + 1) (i + 2)) =
      eqToHom (nerveDecCatIso_hom_app_obj_succ C F ⟨i, by omega⟩) ≫
        DecCat.homRight (F.map' i (i + 1)) ≫
        eqToHom (nerveDecCatIso_hom_app_obj_succ C F ⟨i + 1, by omega⟩).symm := by
  change DecCat.homRight (F.map' i (i + 1)) =
    eqToHom rfl ≫ DecCat.homRight (F.map' i (i + 1)) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

@[simp] theorem nerveDecCatIso_inv_app_obj (C : Type 0) [Category.{0} C] {n : ℕ}
    (G : ((SimplicialObject.decalage (Type 0)).obj (nerve C)) _⦋n⦌) (i : Fin (n + 1)) :
    ((nerveDecCatIso C).inv.app (op ⦋n⦌) G).obj i =
      ⟨G.obj 0, Under.mk (G.map (homOfLE (Fin.zero_le i.succ)))⟩ := by rfl

@[simp] theorem nerveDecCatIso_inv_app_map'_succ (C : Type 0) [Category.{0} C] {n : ℕ}
    (G : ((SimplicialObject.decalage (Type 0)).obj (nerve C)) _⦋n⦌) (i : ℕ) (hi : i < n) :
    ((nerveDecCatIso C).inv.app (op ⦋n⦌) G).map' i (i + 1) =
      eqToHom (nerveDecCatIso_inv_app_obj C G ⟨i, by omega⟩) ≫
        Sigma.SigmaHom.mk (Under.homMk
          (U := Under.mk (G.map (homOfLE (Fin.zero_le (⟨i, by omega⟩ : Fin (n + 1)).succ))))
          (V := Under.mk (G.map (homOfLE (Fin.zero_le (⟨i + 1, by omega⟩ : Fin (n + 1)).succ))))
          (ComposableArrows.map' (n := n + 1) G (i + 1) (i + 2))
          (by let G' : ComposableArrows C (n + 1) := G; exact (G'.map_comp _ _).symm)) ≫
        eqToHom (nerveDecCatIso_inv_app_obj C G ⟨i + 1, by omega⟩).symm := by
  refine decCat_hom_ext_of_eq (nerveDecCatIso_inv_app_obj C G ⟨i, by omega⟩)
    (nerveDecCatIso_inv_app_obj C G ⟨i + 1, by omega⟩) _ _ ?_
  change ComposableArrows.map' (n := n + 1) G (i + 1) (i + 2) =
    eqToHom rfl ≫ ComposableArrows.map' (n := n + 1) G (i + 1) (i + 2) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Naturality of `nerveDecCatIso` in `C : Cat.{0, 0}`:
$N \circ \mathrm{Dec}^0 \cong \mathrm{Dec}^0 \circ N$. -/
def decCatNerveNatIso :
    decCatFunctor ⋙ nerveFunctor ≅ nerveFunctor ⋙ SimplicialObject.decalage (Type 0) :=
  (NatIso.ofComponents (fun C ↦ (nerveDecCatIso C).symm) fun _ ↦ by
    refine SSet.hom_ext (opp_simplex_cases fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ decCat_hom_ext_of_eq rfl rfl _ _ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]).symm

/-- Morphisms in `DecCat C` between objects with distinct domains are empty. -/
theorem isEmpty_hom_decCat_of_ne {C : Type u} [Category.{v} C] {f g : DecCat C}
    (h : f.1 ≠ g.1) : IsEmpty (f ⟶ g) := ⟨fun φ ↦ h (DecCat.hom_fst_eq φ)⟩

/-- When `C` is a groupoid, there is at most one morphism between any two objects of `DecCat C`. -/
theorem subsingleton_hom_decCat_of_isGroupoid {C : Type u} [Category.{v} C] [IsGroupoid C]
    (f g : DecCat C) : Subsingleton (f ⟶ g) :=
  ⟨fun φ₁ φ₂ ↦ by
    cases φ₁ with | @mk _ U _ ψ₁ => cases φ₂ with | mk ψ₂ =>
      congr 1; ext; exact (cancel_epi U.hom).mp (ψ₁.w.trans ψ₂.w.symm)⟩

/-- When `C` is a groupoid, any two objects of `DecCat C` with the same domain admit a morphism
between them. -/
theorem nonempty_hom_decCat_of_eq_of_isGroupoid {C : Type u} [Category.{v} C] [IsGroupoid C]
    {f g : DecCat C} (h : f.1 = g.1) : Nonempty (f ⟶ g) := by
  rcases f with ⟨A, U⟩; rcases g with ⟨B, V⟩; dsimp at h; subst h
  exact ⟨Sigma.SigmaHom.mk (Under.homMk (inv U.hom ≫ V.hom) (by simp))⟩

/-- Hom-set cardinality in $\mathrm{Dec}^0(\mathcal{C})$ for a groupoid $\mathcal{C}$:
$|\mathrm{Dec}^0(\mathcal{C})(f, g)|$ is $1$ if $f$ and $g$ have the same domain and $0$
otherwise. -/
theorem nat_card_decCat_hom {C : Type u} [Category.{v} C] [IsGroupoid C]
    (f g : DecCat C) [Decidable (f.1 = g.1)] :
    Nat.card (f ⟶ g) = if f.1 = g.1 then 1 else 0 := by
  split_ifs with h
  · have := nonempty_hom_decCat_of_eq_of_isGroupoid h
    have := subsingleton_hom_decCat_of_isGroupoid f g; exact Nat.card_unique
  · have := isEmpty_hom_decCat_of_ne h; exact Nat.card_of_isEmpty

/-! ### 3. Codiscrete Category $\mathcal{C}_G$ and Décalage Splittings -/

/-- For a group $G$, $\mathrm{Dec}^0(G)$ (`DecCat (SingleObj G)`) is equivalent to the
codiscrete category $\mathcal{C}_G$ (`Codiscrete G`). -/
noncomputable def decCatSingleObjEquivCodiscrete (G : Type) [Group G] :
    DecCat (SingleObj G) ≌ Codiscrete G where
  functor := { obj := fun x ↦ Codiscrete.mk x.2.hom, map := fun _ ↦ default }
  inverse :=
    { obj := fun x ↦ ⟨SingleObj.star G, Under.mk (x.as : SingleObj.star G ⟶ SingleObj.star G)⟩
      map := fun {x y} _ ↦ Sigma.SigmaHom.mk (Under.homMk
        (inv (x.as : SingleObj.star G ⟶ SingleObj.star G) ≫
          (y.as : SingleObj.star G ⟶ SingleObj.star G))
        (by dsimp; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]))
      map_id := fun _ ↦ (subsingleton_hom_decCat_of_isGroupoid _ _).elim _ _
      map_comp := fun _ _ ↦ (subsingleton_hom_decCat_of_isGroupoid _ _).elim _ _ }
  unitIso := NatIso.ofComponents
    (fun ⟨⟨⟩, U⟩ ↦ Sigma.incl (SingleObj.star G) |>.mapIso
      (Under.isoMk (eqToIso rfl : U.right ≅ SingleObj.star G) (Category.comp_id _)))
    (fun _ ↦ (subsingleton_hom_decCat_of_isGroupoid _ _).elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Codiscrete.iso _ _) (fun _ ↦ Subsingleton.elim _ _)

/-- Genuine `Cat` isomorphism $\mathrm{Dec}^0(G) \cong \mathcal{C}_G$
between the categorical décalage of the one-object groupoid $G$ and `Codiscrete G`. -/
noncomputable def decCatSingleObjIsoCodiscrete (G : Type) [Group G] :
    Cat.of (DecCat (SingleObj G)) ≅ Cat.of (Codiscrete G) where
  hom := (decCatSingleObjEquivCodiscrete G).functor.toCatHom
  inv := (decCatSingleObjEquivCodiscrete G).inverse.toCatHom
  hom_inv_id := Cat.ext (CategoryTheory.Functor.ext
    (fun ⟨A, U⟩ ↦ by
      rcases A with ⟨⟩; rcases U with ⟨⟨⟨⟩⟩, ⟨⟩, _⟩; rfl)
    (fun _ _ _ ↦ (subsingleton_hom_decCat_of_isGroupoid _ _).elim _ _))
  inv_hom_id := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))

/-- Isomorphism $N(\mathcal{C}_G) \cong \Delta_G$ between the nerve of
the codiscrete category on $G$ and the outcome simplicial set $\Delta_G$. -/
def nerveCodiscreteIsoDelta (G : Type) : nerve (Codiscrete G) ≅ deltaSSet G :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := ↾fun F j ↦ (F.obj j).as
        inv := ↾fun a ↦ Codiscrete.functor a
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ by ext _; rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

@[simp, grind =] theorem nerveCodiscreteIsoDelta_hom_app_apply (G : Type) {n : ℕ}
    (F : (nerve (Codiscrete G)) _⦋n⦌) (j : Fin (n + 1)) :
    ((nerveCodiscreteIsoDelta G).hom.app (op ⦋n⦌) F) j = (F.obj j).as := by rfl

@[simp, grind =] theorem nerveCodiscreteIsoDelta_inv_app_apply (G : Type) {n : ℕ}
    (a : (deltaSSet G) _⦋n⦌) :
    ((nerveCodiscreteIsoDelta G).inv.app (op ⦋n⦌) a) = Codiscrete.functor a := by rfl

/-- Isomorphism $N(\mathrm{Dec}^0(G)) \cong \Delta_G$ between the nerve
of $\mathrm{Dec}^0(G)$ and the outcome simplicial set $\Delta_G$. -/
noncomputable def nerveDecCatSingleObjIsoDelta (G : Type) [Group G] :
    nerve (DecCat (SingleObj G)) ≅ deltaSSet G :=
  nerveFunctor.mapIso (decCatSingleObjIsoCodiscrete G) ≪≫ nerveCodiscreteIsoDelta G

private lemma decCat_codiscrete_hom_subsingleton {G : Type} (x y : DecCat (Codiscrete G)) :
    Subsingleton (x ⟶ y) :=
  ⟨fun φ₁ φ₂ ↦ by
    cases φ₁; cases φ₂; congr 1; exact Under.UnderMorphism.ext (Subsingleton.elim _ _)⟩

private lemma sigma_codiscrete_hom_subsingleton {G : Type} (x y : Σ _ : G, Codiscrete G) :
    Subsingleton (x ⟶ y) := ⟨fun φ₁ φ₂ ↦ by cases φ₁; cases φ₂; rfl⟩

/-- Categorical splitting: $\mathrm{Dec}^0(\mathcal{C}_G) \simeq
\bigsqcup_{x \in G} \mathcal{C}_G$. -/
def decCatCodiscreteEquiv (G : Type) : DecCat (Codiscrete G) ≌ Σ _ : G, Codiscrete G where
  functor :=
    { obj := fun x ↦ ⟨x.1.as, x.2.right⟩
      map := fun φ ↦ by cases φ with | mk ψ => exact Sigma.SigmaHom.mk ψ.right
      map_id := fun ⟨_, _⟩ ↦ rfl
      map_comp := fun φ ψ ↦ by cases φ; cases ψ; rfl }
  inverse :=
    { obj := fun x ↦ ⟨Codiscrete.mk x.1, Under.mk (default : Codiscrete.mk x.1 ⟶ x.2)⟩
      map := fun φ ↦ by
        cases φ with | mk h => exact Sigma.SigmaHom.mk (Under.homMk h (Subsingleton.elim _ _))
      map_id := fun _ ↦ (decCat_codiscrete_hom_subsingleton _ _).elim _ _
      map_comp := fun _ _ ↦ (decCat_codiscrete_hom_subsingleton _ _).elim _ _ }
  unitIso := NatIso.ofComponents
    (fun x ↦ (Sigma.incl x.1).mapIso (Under.isoMk (Iso.refl x.2.right) (Subsingleton.elim _ _)))
    (fun _ ↦ (decCat_codiscrete_hom_subsingleton _ _).elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (sigma_codiscrete_hom_subsingleton _ _).elim _ _)

/-- Isomorphism in `Cat` underlying `decCatCodiscreteEquiv G`. -/
def decCatCodiscreteIsoSigma (G : Type) :
    Cat.of (DecCat (Codiscrete G)) ≅ Cat.of (Σ _ : G, Codiscrete G) where
  hom := (decCatCodiscreteEquiv G).functor.toCatHom
  inv := (decCatCodiscreteEquiv G).inverse.toCatHom
  hom_inv_id := Cat.ext (CategoryTheory.Functor.ext
    (fun ⟨x, U⟩ ↦ by
      rcases x with ⟨x⟩; rcases U with ⟨⟨⟨⟩⟩, _, hom⟩
      refine Sigma.ext rfl (heq_of_eq ?_); rw [Subsingleton.elim hom default]; rfl)
    (fun _ _ _ ↦ (decCat_codiscrete_hom_subsingleton _ _).elim _ _))
  inv_hom_id := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ (sigma_codiscrete_hom_subsingleton _ _).elim _ _)

private lemma sigma_fst_eq_zero {ι : Type} {C : ι → Type} [∀ i, Category.{0} (C i)] {n : ℕ}
    (F : Fin (n + 1) ⥤ Σ i, C i) (j : Fin (n + 1)) : (F.obj j).1 = (F.obj 0).1 := by
  have h := F.map (homOfLE (Fin.zero_le j))
  rcases h0 : F.obj 0 with ⟨a, b⟩; rcases hj : F.obj j with ⟨c, d⟩
  rw [h0, hj] at h; cases h; rfl

private def sigmaLiftHom {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {i : ι} :
    ∀ {x y : Σ k, C k} (hx : x.1 = i) (hy : y.1 = i), (x ⟶ y) →
      ((hx ▸ x.2 : C i) ⟶ (hy ▸ y.2 : C i))
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, Sigma.SigmaHom.mk f => f

private lemma sigmaLiftHom_id {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {i : ι} :
    ∀ {x : Σ k, C k} (hx : x.1 = i), sigmaLiftHom hx hx (𝟙 x) = 𝟙 (hx ▸ x.2 : C i)
  | ⟨_, _⟩, rfl => rfl

private lemma sigmaLiftHom_comp {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {i : ι}
    {x y z : Σ k, C k} (hx : x.1 = i) (hy : y.1 = i) (hz : z.1 = i) (φ : x ⟶ y) (ψ : y ⟶ z) :
    sigmaLiftHom hx hz (φ ≫ ψ) = sigmaLiftHom hx hy φ ≫ sigmaLiftHom hy hz ψ := by
  cases φ; cases ψ; dsimp at hx hy hz; subst hx; rfl

private lemma sigma_incl_obj_eq {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {i : ι}
    (x : Σ k, C k) (hx : x.1 = i) : (Sigma.incl i).obj (hx ▸ x.2 : C i) = x := by
  cases x; dsimp at hx; subst hx; rfl

private lemma incl_map_sigmaLiftHom {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {i : ι} :
    ∀ {x y : Σ k, C k} (hx : x.1 = i) (hy : y.1 = i) (φ : x ⟶ y),
      (Sigma.incl i).map (sigmaLiftHom hx hy φ) =
        eqToHom (sigma_incl_obj_eq x hx) ≫ φ ≫ eqToHom (sigma_incl_obj_eq y hy).symm
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, Sigma.SigmaHom.mk _ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private def sigmaNerveToNerveSigma {ι : Type} {C : ι → Type} [∀ i, Category.{0} (C i)] {n : ℕ}
    (x : Σ i : ι, ComposableArrows (C i) n) : ComposableArrows (Σ i, C i) n :=
  x.2 ⋙ Sigma.incl x.1

private def nerveSigmaToSigmaNerve {ι : Type} {C : ι → Type} [∀ i, Category.{0} (C i)] {n : ℕ}
    (F : ComposableArrows (Σ i, C i) n) : Σ i : ι, ComposableArrows (C i) n where
  fst := (F.obj 0).1
  snd :=
    { obj := fun j ↦ sigma_fst_eq_zero F j ▸ (F.obj j).2
      map := fun hjk ↦ sigmaLiftHom (sigma_fst_eq_zero F _) (sigma_fst_eq_zero F _) (F.map hjk)
      map_id := fun j ↦ by rw [F.map_id, sigmaLiftHom_id]
      map_comp := fun hjk hkl ↦ by rw [F.map_comp, sigmaLiftHom_comp] }

private lemma sigmaNerveToNerveSigma_left_inv {ι : Type} {C : ι → Type}
    [∀ i, Category.{0} (C i)] {n : ℕ} (x : Σ i : ι, ComposableArrows (C i) n) :
    nerveSigmaToSigmaNerve (sigmaNerveToNerveSigma x) = x := by
  rcases x with ⟨i, G⟩; refine Sigma.ext rfl (heq_of_eq ?_)
  dsimp only [nerveSigmaToSigmaNerve, sigmaNerveToNerveSigma, Sigma.incl]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private lemma sigmaNerveToNerveSigma_right_inv {ι : Type} {C : ι → Type}
    [∀ i, Category.{0} (C i)] {n : ℕ} (F : ComposableArrows (Σ i, C i) n) :
    sigmaNerveToNerveSigma (nerveSigmaToSigmaNerve F) = F :=
  CategoryTheory.Functor.ext (fun j ↦ Sigma.ext (sigma_fst_eq_zero F j).symm (eqRec_heq _ _))
    fun j k hjk ↦ incl_map_sigmaLiftHom (sigma_fst_eq_zero F j) (sigma_fst_eq_zero F k) (F.map hjk)

/-- Canonical isomorphism $N\left(\bigsqcup_{i \in \iota} \mathcal{C}_i\right) \cong
\bigsqcup_{i \in \iota} N(\mathcal{C}_i)$ commuting the nerve functor with indexed disjoint
unions of categories. -/
def nerveSigmaIso {ι : Type} (C : ι → Type) [∀ i, Category.{0} (C i)] :
    nerve (Σ i, C i) ≅ sigmaSSet (fun i ↦ nerve (C i)) :=
  (NatIso.ofComponents
    (fun _ ↦
      { hom := ↾sigmaNerveToNerveSigma
        inv := ↾nerveSigmaToSigmaNerve
        hom_inv_id := ConcreteCategory.hom_ext _ _ sigmaNerveToNerveSigma_left_inv
        inv_hom_id := ConcreteCategory.hom_ext _ _ sigmaNerveToNerveSigma_right_inv })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)).symm

/-- Nerve splitting:
$N(\mathrm{Dec}^0(\mathcal{C}_G)) \cong \bigsqcup_{x \in G} N(\mathcal{C}_G)$. -/
def nerveDecCatCodiscreteIso (G : Type) :
    nerve (DecCat (Codiscrete G)) ≅ sigmaSSet (fun _ : G ↦ nerve (Codiscrete G)) :=
  nerveFunctor.mapIso (decCatCodiscreteIsoSigma G) ≪≫ nerveSigmaIso (fun _ : G ↦ Codiscrete G)

private def sigmaSSetMapIso {ι : Type} {Y Z : ι → SSet.{0}} (e : ∀ i, Y i ≅ Z i) :
    sigmaSSet Y ≅ sigmaSSet Z :=
  NatIso.ofComponents
    (fun k ↦
      { hom := ↾fun x ↦ (⟨x.1, (e x.1).hom.app k x.2⟩ : (sigmaSSet Z).obj k)
        inv := ↾fun x ↦ (⟨x.1, (e x.1).inv.app k x.2⟩ : (sigmaSSet Y).obj k)
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨i, y⟩ ↦ by
          change (⟨i, ((e i).hom.app k ≫ (e i).inv.app k) y⟩ : Σ i, (Y i).obj k) = ⟨i, y⟩; simp
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦ by
          change (⟨i, ((e i).inv.app k ≫ (e i).hom.app k) z⟩ : Σ i, (Z i).obj k) = ⟨i, z⟩; simp })
    (fun f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      refine Sigma.ext rfl (heq_of_eq ?_); exact NatTrans.naturality_apply (e x.1).hom f x.2)

/-- General outcome-space décalage splitting $\mathrm{Dec}^0(\Delta_U) \cong
\bigsqcup_{u \in U} \Delta_U$ sending $(a_0, a_1, \dots, a_{n+1})$ to
$\langle a_0, (a_1, \dots, a_{n+1})\rangle$. -/
def decalageDeltaSSetIso (U : Type) :
    (SimplicialObject.decalage (Type 0)).obj (deltaSSet U) ≅
      sigmaSSet (fun _ : U ↦ deltaSSet U) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := ↾fun a ↦ ⟨a 0, fun j ↦ a j.succ⟩
        inv := ↾fun ⟨u, b⟩ ↦ Fin.cases u b
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun a ↦ funext fun t ↦ by
          cases t using Fin.cases <;> rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

@[simp, grind =] theorem decalageDeltaSSetIso_hom_app_apply (U : Type) {n : ℕ}
    (a : ((SimplicialObject.decalage (Type 0)).obj (deltaSSet U)) _⦋n⦌) :
    (decalageDeltaSSetIso U).hom.app (op ⦋n⦌) a = ⟨a 0, fun j ↦ a j.succ⟩ := by rfl

@[simp, grind =] theorem decalageDeltaSSetIso_inv_app_apply (U : Type) {n : ℕ}
    (u : U) (b : (deltaSSet U) _⦋n⦌) :
    (decalageDeltaSSetIso U).inv.app (op ⦋n⦌) ⟨u, b⟩ = Fin.cases u b := by rfl

/-- Explicit outcome-space décalage splitting:
$\gamma \colon \mathrm{Dec}^0(\Delta_{\mathbb{Z}_m}) \xrightarrow{\cong}
\bigsqcup_{a \in \mathbb{Z}_m} \Delta_{\mathbb{Z}_m}$ sending
$(a_0, a_1, \dots, a_{n+1})$ to $\langle a_0, (a_1, \dots, a_{n+1})\rangle$. -/
def decalageDeltaZModIso (m : ℕ) :
    (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) ≅
      sigmaSSet (fun _ : ZMod m ↦ deltaZMod m) := decalageDeltaSSetIso (ZMod m)

@[simp, grind =] theorem decalageDeltaZModIso_hom_app_apply (m n : ℕ)
    (a : ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m)) _⦋n⦌) :
    (decalageDeltaZModIso m).hom.app (op ⦋n⦌) a = ⟨a 0, fun j ↦ a j.succ⟩ := by rfl

@[simp, grind =] theorem decalageDeltaZModIso_inv_app_apply (m n : ℕ)
    (a₀ : ZMod m) (b : (deltaZMod m) _⦋n⦌) :
    (decalageDeltaZModIso m).inv.app (op ⦋n⦌) ⟨a₀, b⟩ = Fin.cases a₀ b := by rfl

/-- Five-step composite isomorphism:
$\mathrm{Dec}^0(\Delta_{\mathbb{Z}_m}) \cong \mathrm{Dec}^0(N\mathcal{C}_{\mathbb{Z}_m}) \cong
N(\mathrm{Dec}^0(\mathcal{C}_{\mathbb{Z}_m})) \cong
N(\bigsqcup_a \mathcal{C}_{\mathbb{Z}_m}) = \bigsqcup_a N(\mathcal{C}_{\mathbb{Z}_m}) \cong
\bigsqcup_a \Delta_{\mathbb{Z}_m}$. -/
def decalageDeltaZModCompositeIso (m : ℕ) :
    (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) ≅
      sigmaSSet (fun _ : ZMod m ↦ deltaZMod m) :=
  (SimplicialObject.decalage (Type 0)).mapIso (nerveCodiscreteIsoDelta (ZMod m)).symm ≪≫
    (nerveDecCatIso (Codiscrete (ZMod m))).symm ≪≫
    nerveDecCatCodiscreteIso (ZMod m) ≪≫
    sigmaSSetMapIso (fun _ ↦ nerveCodiscreteIsoDelta (ZMod m))

/-- The five-step nerve composite isomorphism agrees with the explicit
splitting `decalageDeltaZModIso m`. -/
theorem decalageDeltaZModCompositeIso_eq (m : ℕ) :
    decalageDeltaZModCompositeIso m = decalageDeltaZModIso m := by
  refine Iso.ext (SSet.hom_ext (opp_simplex_cases fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ ?_))
  refine Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))

end Papers.arxiv_2412_10963
