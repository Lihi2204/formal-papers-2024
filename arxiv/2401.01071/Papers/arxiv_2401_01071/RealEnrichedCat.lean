module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalFunctor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Category.Preord
public import Papers.arxiv_2401_01071.SquareIdempotentSubquantale

import Mathlib.Order.CompleteLatticeIntervals

/-!
# Real-Enriched Categories, Topological Construct Structure, and Preorder Adjunctions

This module formalizes $[0, 1]$-categories over a triangular norm $T$, crisp preorders and
Lawvere's generalized metric spaces, concrete reflectivity/coreflectivity and initial/final closure
for topological functors, the topological construct structure on $[0, 1]\text{-}\mathbf{Cat}$, and
the reflection and coreflection adjunctions between $\mathbf{POrd}$ and
$[0, 1]\text{-}\mathbf{Cat}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.RealCat`, `Papers.arxiv_2401_01071.RealFunctor`,
  `Papers.arxiv_2401_01071.realCatForget`, `Papers.arxiv_2401_01071.preordToRealCat`,
  `Papers.arxiv_2401_01071.GenMetricSpace`, `Papers.arxiv_2401_01071.realCatProductEquivGMet`.
- `Papers.arxiv_2401_01071.IsConcretelyReflective`,
  `Papers.arxiv_2401_01071.IsConcretelyCoreflective`,
  `Papers.arxiv_2401_01071.IsStableSubconstruct`,
  `Papers.arxiv_2401_01071.isStableSubconstruct_iff`.
- `Papers.arxiv_2401_01071.instIsTopologicalFunctorRealCatForget`,
  `Papers.arxiv_2401_01071.realCatInitialLift`, `Papers.arxiv_2401_01071.realCatFinalLift`,
  `Papers.arxiv_2401_01071.preordCoreflectAdjunction`,
  `Papers.arxiv_2401_01071.preordReflectAdjunction`.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Definition 2.3 & Example 2.4(1)–(2) (lines 215–251): `RealCat`, `RealFunctor`, `realCatForget`,
  `preorderRealCat`, `preordToRealCat`, `preordToRealCatFullyFaithful`, `GenMetricSpace`,
  `unitIntervalNegLogOrderIso`, `realCatProductEquivGMet`.
- Section 3, Example 3.1 & Proposition 3.2 (`\label{icfc}`, lines 327–382):
  `IsConcretelyReflective`, `IsConcretelyCoreflective`, `IsStableSubconstruct`, `IsInitiallyClosed`,
  `IsFinallyClosed`, `isStableSubconstruct_iff`, `instIsTopologicalFunctorRealCatForget`,
  `realCatInitialLift`, `realCatFinalLift`, `preordCoreflectAdjunction`, `preordReflectAdjunction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory PaperLib.CategoryTheory unitInterval
open scoped ENNReal

@[simp] private lemma unitInterval_bot_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma unitInterval_top_eq_one : (⊤ : I) = 1 := rfl

section RealCatBasic
universe u

/-- A real-enriched category ($[0, 1]$-category) over a triangular norm $T$ on $[0, 1]$. -/
structure RealCat (T : TNorm) where
  /-- Underlying object set of the $[0, 1]$-category. -/
  carrier : Type u
  /-- Enrichment hom-value $r(x, y) \in [0, 1]$ between objects. -/
  homVal : carrier → carrier → I
  /-- Reflexivity law $r(x, x) = 1$. -/
  refl' : ∀ x : carrier, homVal x x = 1
  /-- Composition law $T(r(y, z), r(x, y)) \le r(x, z)$. -/
  trans' : ∀ x y z : carrier, T (homVal y z) (homVal x y) ≤ homVal x z

namespace RealCat
variable {T : TNorm}
instance instCoeSort : CoeSort (RealCat.{u} T) (Type u) := ⟨RealCat.carrier⟩
@[simp, grind =] lemma refl (A : RealCat.{u} T) (x : A.carrier) : A.homVal x x = 1 := A.refl' x
lemma trans (A : RealCat.{u} T) (x y z : A.carrier) :
    T (A.homVal y z) (A.homVal x y) ≤ A.homVal x z := A.trans' x y z
lemma trans_left (A : RealCat.{u} T) (x y z : A.carrier) :
    T (A.homVal x y) (A.homVal y z) ≤ A.homVal x z := by rw [T.comm]; exact A.trans x y z
/-- A $[0, 1]$-category $(X, r)$ is symmetric if $r(x, y) = r(y, x)$ for all $x, y \in X$. -/
def IsSymmetric (A : RealCat.{u} T) : Prop := ∀ x y : A.carrier, A.homVal x y = A.homVal y x
lemma isSymmetric_def (A : RealCat.{u} T) :
    A.IsSymmetric = ∀ x y : A.carrier, A.homVal x y = A.homVal y x := rfl
@[simp, grind =] lemma isSymmetric_iff {A : RealCat.{u} T} :
    A.IsSymmetric ↔ ∀ x y : A.carrier, A.homVal x y = A.homVal y x := Iff.rfl
lemma ext_of_carrier_eq {A B : RealCat.{u} T} (h : A.carrier = B.carrier)
    (hAB : ∀ x y : A.carrier, A.homVal x y ≤ B.homVal (h ▸ x) (h ▸ y))
    (hBA : ∀ x y : B.carrier, B.homVal x y ≤ A.homVal (h.symm ▸ x) (h.symm ▸ y)) : A = B := by
  cases A; cases B; cases h; congr; funext x y; exact le_antisymm (hAB x y) (hBA x y)
lemma mk_eq_mk {X : Type u} {r₁ r₂ : X → X → I}
    {hr₁ : ∀ x, r₁ x x = 1} {ht₁ : ∀ x y z, T (r₁ y z) (r₁ x y) ≤ r₁ x z}
    {hr₂ : ∀ x, r₂ x x = 1} {ht₂ : ∀ x y z, T (r₂ y z) (r₂ x y) ≤ r₂ x z}
    (h : ∀ x y, r₁ x y = r₂ x y) :
    (⟨X, r₁, hr₁, ht₁⟩ : RealCat.{u} T) = ⟨X, r₂, hr₂, ht₂⟩ := by
  congr; funext x y; exact h x y
end RealCat

/-- A $[0, 1]$-functor between $[0, 1]$-categories $(X, r)$ and $(Y, s)$. -/
@[ext]
structure RealFunctor {T : TNorm} (A B : RealCat.{u} T) where
  /-- Underlying function on objects. -/
  toFun : A.carrier → B.carrier
  /-- Enrichment monotonicity $r(x_1, x_2) \le s(f(x_1), f(x_2))$. -/
  map_le' : ∀ x₁ x₂ : A.carrier, A.homVal x₁ x₂ ≤ B.homVal (toFun x₁) (toFun x₂)

namespace RealFunctor
variable {T : TNorm} {A B C : RealCat.{u} T}
instance instFunLike : FunLike (RealFunctor A B) A.carrier B.carrier where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
@[simp, grind =] lemma toFun_eq_coe (f : RealFunctor A B) : f.toFun = ⇑f := rfl
lemma map_le (f : RealFunctor A B) (x₁ x₂ : A.carrier) :
    A.homVal x₁ x₂ ≤ B.homVal (f x₁) (f x₂) := f.map_le' x₁ x₂
/-- Identity $[0, 1]$-functor on $(X, r)$. -/
protected def id (A : RealCat.{u} T) : RealFunctor A A := ⟨_root_.id, fun _ _ ↦ by exact le_rfl⟩
/-- Composition of $[0, 1]$-functors. -/
protected def comp (g : RealFunctor B C) (f : RealFunctor A B) : RealFunctor A C :=
  ⟨fun x ↦ g (f x), fun x₁ x₂ ↦ by exact (f.map_le x₁ x₂).trans (g.map_le (f x₁) (f x₂))⟩
end RealFunctor

/-- Category instance on `RealCat.{u} T` ($[0, 1]\text{-}\mathbf{Cat}$). -/
instance instCategoryRealCat (T : TNorm) : Category.{u} (RealCat.{u} T) where
  Hom A B := RealFunctor A B
  id A := RealFunctor.id A
  comp f g := g.comp f
instance instConcreteCategoryRealCat (T : TNorm) :
    ConcreteCategory (RealCat.{u} T) (fun A B ↦ RealFunctor A B) := { hom := id, ofHom := id }

namespace RealCat
variable {T : TNorm} {A B : RealCat.{u} T}
@[ext] lemma hom_ext {f g : A ⟶ B} (h : ∀ x : A.carrier, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h
lemma hom_map_le (f : A ⟶ B) (x₁ x₂ : A.carrier) :
    A.homVal x₁ x₂ ≤ B.homVal (f x₁) (f x₂) := RealFunctor.map_le f x₁ x₂
end RealCat

/-- Forgetful functor $[0, 1]\text{-}\mathbf{Cat} \to \mathbf{Set}$ (`Type u`). -/
def realCatForget (T : TNorm) : RealCat.{u} T ⥤ Type u :=
  { obj := RealCat.carrier, map := fun f ↦ ↾(RealFunctor.toFun f) }
@[simp, grind =] lemma realCatForget_obj (T : TNorm) (A : RealCat.{u} T) :
    (realCatForget.{u} T).obj A = A.carrier := rfl
@[grind =] lemma realCatForget_map_apply {T : TNorm} {A B : RealCat.{u} T}
    (f : A ⟶ B) (x : A.carrier) : (realCatForget.{u} T).map f x = f x := rfl
instance instFaithfulRealCatForget (T : TNorm) : (realCatForget.{u} T).Faithful :=
  ⟨fun h ↦ RealCat.hom_ext fun x ↦ ConcreteCategory.congr_hom h x⟩

/-- Characteristic $\{0, 1\}$-valued enrichment $r_\le(x, y)$ of a preorder $(X, \le)$. -/
noncomputable def preorderHomVal (X : Type u) [Preorder X] (x y : X) : I := by
  classical exact if x ≤ y then 1 else 0
@[simp, grind =] lemma preorderHomVal_eq_one_iff {X : Type u} [Preorder X] {x y : X} :
    preorderHomVal X x y = 1 ↔ x ≤ y := by classical simp [preorderHomVal]
@[simp, grind =] lemma preorderHomVal_eq_zero_iff {X : Type u} [Preorder X] {x y : X} :
    preorderHomVal X x y = 0 ↔ ¬ x ≤ y := by classical simp [preorderHomVal]
lemma preorderHomVal_zero_or_one (X : Type u) [Preorder X] (x y : X) :
    preorderHomVal X x y = 0 ∨ preorderHomVal X x y = 1 := by
  classical exact if h : x ≤ y then Or.inr (preorderHomVal_eq_one_iff.mpr h)
    else Or.inl (preorderHomVal_eq_zero_iff.mpr h)

/-- The $[0, 1]$-category $(X, r_\le)$ associated to a preordered set $(X, \le)$. -/
noncomputable def preorderRealCat (T : TNorm) (X : Type u) [Preorder X] : RealCat.{u} T where
  carrier := X
  homVal := preorderHomVal X
  refl' _ := by exact preorderHomVal_eq_one_iff.mpr le_rfl
  trans' x y z := by
    by_cases hxy : x ≤ y
    · by_cases hyz : y ≤ z
      · rw [preorderHomVal_eq_one_iff.mpr (hxy.trans hyz)]; exact le_one'
      · rw [preorderHomVal_eq_zero_iff.mpr hyz, T.zero_left]; exact nonneg'
    · rw [preorderHomVal_eq_zero_iff.mpr hxy, T.zero_right]; exact nonneg'

@[simp, grind =] lemma preorderRealCat_carrier (T : TNorm) (X : Type u) [Preorder X] :
    (preorderRealCat.{u} T X).carrier = X := rfl
@[simp, grind =] lemma preorderRealCat_homVal (T : TNorm) (X : Type u) [Preorder X] (x y : X) :
    (preorderRealCat.{u} T X).homVal x y = preorderHomVal X x y := rfl

/-- Full embedding functor $\pi : \mathbf{POrd} \to [0, 1]\text{-}\mathbf{Cat}$. -/
noncomputable def preordToRealCat (T : TNorm) : Preord.{u} ⥤ RealCat.{u} T where
  obj X := preorderRealCat T X
  map {X Y} f := ⟨fun x : X ↦ (f x : Y), fun x₁ x₂ ↦ by
    let x₁' : X := x₁; let x₂' : X := x₂
    change preorderHomVal X x₁' x₂' ≤ preorderHomVal Y (f x₁') (f x₂')
    by_cases h : x₁' ≤ x₂'
    · rw [preorderHomVal_eq_one_iff.mpr (f.hom.monotone h)]; exact le_one'
    · rw [preorderHomVal_eq_zero_iff.mpr h]; exact nonneg'⟩

@[simp, grind =] lemma preordToRealCat_obj (T : TNorm) (X : Preord.{u}) :
    (preordToRealCat.{u} T).obj X = preorderRealCat T X := rfl

/-- The embedding $\pi : \mathbf{POrd} \to [0, 1]\text{-}\mathbf{Cat}$ is fully faithful. -/
noncomputable def preordToRealCatFullyFaithful (T : TNorm) :
    (preordToRealCat.{u} T).FullyFaithful where
  preimage {X Y} g := ConcreteCategory.ofHom (C := Preord.{u}) ⟨fun x : X ↦ (g x : Y),
    fun x₁ x₂ hx ↦ by
      have hle := RealCat.hom_map_le g x₁ x₂
      change preorderHomVal X x₁ x₂ ≤ preorderHomVal Y _ _ at hle
      rw [preorderHomVal_eq_one_iff.mpr hx] at hle
      exact preorderHomVal_eq_one_iff.mp (le_antisymm le_one' hle)⟩
  map_preimage _ := by rfl
  preimage_map _ := by ext x; rfl

instance instFullPreordToRealCat (T : TNorm) : (preordToRealCat.{u} T).Full :=
  (preordToRealCatFullyFaithful T).full
instance instFaithfulPreordToRealCat (T : TNorm) : (preordToRealCat.{u} T).Faithful :=
  (preordToRealCatFullyFaithful T).faithful

/-- Commutation of $\pi : \mathbf{POrd} \to [0, 1]\text{-}\mathbf{Cat}$ with forgetful functors. -/
theorem preordToRealCat_comp_forget (T : TNorm) :
    preordToRealCat.{u} T ⋙ realCatForget.{u} T = forget Preord.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A generalized metric space in Lawvere's sense over $[0, \infty]$. -/
structure GenMetricSpace where
  /-- Underlying point set. -/
  carrier : Type u
  /-- Generalized distance valued in $[0, \infty]$. -/
  dist : carrier → carrier → ℝ≥0∞
  /-- Zero self-distance $d(x, x) = 0$. -/
  dist_self : ∀ x : carrier, dist x x = 0
  /-- Directed triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
  dist_triangle : ∀ x y z : carrier, dist x z ≤ dist x y + dist y z

attribute [simp, grind =] GenMetricSpace.dist_self
instance : CoeSort GenMetricSpace.{u} (Type u) := ⟨GenMetricSpace.carrier⟩

/-- A non-expansive map between generalized metric spaces. -/
@[ext]
structure GenMetricHom (X Y : GenMetricSpace.{u}) where
  /-- Underlying map on points. -/
  toFun : X.carrier → Y.carrier
  /-- Non-expansiveness $d_2(f(x), f(y)) \le d_1(x, y)$. -/
  dist_map_le' : ∀ x y : X.carrier, Y.dist (toFun x) (toFun y) ≤ X.dist x y

instance {X Y : GenMetricSpace.{u}} : FunLike (GenMetricHom X Y) X.carrier Y.carrier where
  coe := GenMetricHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category instance on `GenMetricSpace.{u}` ($\mathbf{GMet}$). -/
instance instCategoryGenMetricSpace : Category.{u} GenMetricSpace.{u} where
  Hom X Y := GenMetricHom X Y
  id _ := ⟨_root_.id, fun _ _ ↦ by exact le_rfl⟩
  comp f g := ⟨fun x ↦ g (f x), fun x₁ x₂ ↦
    (g.dist_map_le' (f x₁) (f x₂)).trans (f.dist_map_le' x₁ x₂)⟩

instance instConcreteCategoryGenMetricSpace :
    ConcreteCategory GenMetricSpace.{u} (fun X Y ↦ GenMetricHom X Y) := { hom := id, ofHom := id }
/-- Forgetful functor $\mathbf{GMet} \to \mathbf{Set}$ (`Type u`). -/
def genMetricForget : GenMetricSpace.{u} ⥤ Type u :=
  { obj := GenMetricSpace.carrier, map := fun f ↦ ↾(GenMetricHom.toFun f) }
instance instFaithfulGenMetricForget : genMetricForget.{u}.Faithful :=
  ⟨fun h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ConcreteCategory.congr_hom h x⟩
/-- Guarded negative logarithm $[0, 1] \to [0, \infty]$ ($0 \mapsto \infty$). -/
noncomputable def unitIntervalNegLog (x : I) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal (-Real.log (x : ℝ))
/-- Guarded negative exponential $[0, \infty] \to [0, 1]$ ($\infty \mapsto 0$). -/
noncomputable def ennrealNegExp (d : ℝ≥0∞) : I :=
  if d = ⊤ then 0
  else ⟨Real.exp (-d.toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

@[simp] lemma unitIntervalNegLog_zero : unitIntervalNegLog 0 = ⊤ := by simp [unitIntervalNegLog]
@[simp] lemma unitIntervalNegLog_one : unitIntervalNegLog 1 = 0 := by simp [unitIntervalNegLog]
@[simp] lemma ennrealNegExp_top : ennrealNegExp ⊤ = 0 := by simp [ennrealNegExp]
lemma unitIntervalNegLog_of_ne_zero {x : I} (hx : x ≠ 0) :
    unitIntervalNegLog x = ENNReal.ofReal (-Real.log (x : ℝ)) := by simp [unitIntervalNegLog, hx]
@[simp] lemma ennrealNegExp_zero : ennrealNegExp 0 = 1 := by
  simp only [ennrealNegExp, ENNReal.zero_ne_top, ↓reduceIte]; ext; simp

private lemma neg_log_nonneg_of_unitInterval (x : I) : 0 ≤ -Real.log (x : ℝ) :=
  neg_nonneg.mpr (Real.log_nonpos (nonneg x) (le_one x))
private lemma coe_pos_of_ne_zero {x : I} (hx : x ≠ 0) : 0 < (x : ℝ) :=
  unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx)

@[simp, grind =]
lemma ennrealNegExp_unitIntervalNegLog (x : I) : ennrealNegExp (unitIntervalNegLog x) = x := by
  by_cases hx : x = 0; · subst hx; simp
  rw [unitIntervalNegLog_of_ne_zero hx]
  simp only [ennrealNegExp, ENNReal.ofReal_ne_top, ↓reduceIte]
  ext; simp [ENNReal.toReal_ofReal (neg_log_nonneg_of_unitInterval x),
    Real.exp_log (coe_pos_of_ne_zero hx)]

@[simp, grind =]
lemma unitIntervalNegLog_ennrealNegExp (d : ℝ≥0∞) : unitIntervalNegLog (ennrealNegExp d) = d := by
  by_cases hd : d = ⊤; · subst hd; simp
  simp only [ennrealNegExp, hd, ↓reduceIte]
  have hne : (⟨Real.exp (-d.toReal), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩ : I) ≠ 0 :=
    fun h0 ↦ (Real.exp_pos (-d.toReal)).ne' (congrArg Subtype.val h0)
  rw [unitIntervalNegLog_of_ne_zero hne]; simp [Real.log_exp, ENNReal.ofReal_toReal hd]

@[simp] lemma unitIntervalNegLog_le_iff {x y : I} :
    unitIntervalNegLog y ≤ unitIntervalNegLog x ↔ x ≤ y := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0
  · subst hy; have hnle : ¬ x ≤ 0 := fun h ↦ hx (le_antisymm h nonneg')
    simp [unitIntervalNegLog_of_ne_zero hx, hnle]
  · rw [unitIntervalNegLog_of_ne_zero hx, unitIntervalNegLog_of_ne_zero hy,
      ENNReal.ofReal_le_ofReal_iff (neg_log_nonneg_of_unitInterval x), neg_le_neg_iff,
      Real.log_le_log_iff (coe_pos_of_ne_zero hx) (coe_pos_of_ne_zero hy), Subtype.coe_le_coe]

lemma unitIntervalNegLog_mul (x y : I) :
    unitIntervalNegLog (x * y) = unitIntervalNegLog x + unitIntervalNegLog y := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  rw [unitIntervalNegLog_of_ne_zero (mul_ne_zero hx hy), unitIntervalNegLog_of_ne_zero hx,
    unitIntervalNegLog_of_ne_zero hy, ← ENNReal.ofReal_add
      (neg_log_nonneg_of_unitInterval x) (neg_log_nonneg_of_unitInterval y)]
  congr 1; change -Real.log ((x : ℝ) * (y : ℝ)) = -Real.log (x : ℝ) + -Real.log (y : ℝ)
  rw [Real.log_mul (coe_pos_of_ne_zero hx).ne' (coe_pos_of_ne_zero hy).ne']; ring

/-- Order-isomorphism $([0, 1], \le) \simeq ([0, \infty]^{\mathrm{op}}, \le)$ via $-\ln$. -/
noncomputable def unitIntervalNegLogOrderIso : I ≃o (ℝ≥0∞)ᵒᵈ :=
  { toFun := fun x ↦ OrderDual.toDual (unitIntervalNegLog x)
    invFun := fun d ↦ ennrealNegExp (OrderDual.ofDual d)
    left_inv := ennrealNegExp_unitIntervalNegLog
    right_inv := fun _ ↦ congrArg OrderDual.toDual (unitIntervalNegLog_ennrealNegExp _)
    map_rel_iff' := unitIntervalNegLog_le_iff }

/-- Concrete functor $[0, 1]\text{-}\mathbf{Cat} \to \mathbf{GMet}$ for the product t-norm. -/
noncomputable def realCatProductToGMet : RealCat.{u} TNorm.product ⥤ GenMetricSpace.{u} where
  obj A := ⟨A.carrier, fun x y ↦ unitIntervalNegLog (A.homVal x y), fun _ ↦ by simp, fun x y z ↦ by
    have htr := unitIntervalNegLog_le_iff.mpr (A.trans x y z)
    rwa [TNorm.product_apply, unitIntervalNegLog_mul, add_comm] at htr⟩
  map f := ⟨RealFunctor.toFun f, fun x y ↦ unitIntervalNegLog_le_iff.mpr (RealCat.hom_map_le f x y)⟩

/-- Inverse functor $\mathbf{GMet} \to [0, 1]\text{-}\mathbf{Cat}$ for the product t-norm. -/
noncomputable def gMetToRealCatProduct : GenMetricSpace.{u} ⥤ RealCat.{u} TNorm.product where
  obj X := ⟨X.carrier, fun x y ↦ ennrealNegExp (X.dist x y), fun _ ↦ by simp, fun x y z ↦ by
    rw [TNorm.product_apply, ← unitIntervalNegLog_le_iff, unitIntervalNegLog_mul,
      unitIntervalNegLog_ennrealNegExp, unitIntervalNegLog_ennrealNegExp,
      unitIntervalNegLog_ennrealNegExp, add_comm]; exact X.dist_triangle x y z⟩
  map f := ⟨GenMetricHom.toFun f, fun x y ↦ by
    rw [← unitIntervalNegLog_le_iff, unitIntervalNegLog_ennrealNegExp,
      unitIntervalNegLog_ennrealNegExp]; exact f.dist_map_le' x y⟩

theorem realCatProductToGMet_comp_inv :
    realCatProductToGMet.{u} ⋙ gMetToRealCatProduct.{u} = 𝟭 (RealCat.{u} TNorm.product) :=
  CategoryTheory.Functor.ext (fun A ↦ by
    cases A; exact RealCat.mk_eq_mk fun _ _ ↦ ennrealNegExp_unitIntervalNegLog _) fun _ _ _ ↦ by
    apply (realCatForget.{u} TNorm.product).map_injective
    simp only [Functor.map_comp, eqToHom_map]; rfl

theorem gMetToRealCatProduct_comp_inv :
    gMetToRealCatProduct.{u} ⋙ realCatProductToGMet.{u} = 𝟭 GenMetricSpace.{u} :=
  CategoryTheory.Functor.ext (fun X ↦ by
    cases X; dsimp [realCatProductToGMet, gMetToRealCatProduct]
    congr; funext _ _; exact unitIntervalNegLog_ennrealNegExp _) fun _ _ _ ↦ by
    apply genMetricForget.{u}.map_injective; simp only [Functor.map_comp, eqToHom_map]; rfl

/-- Categorical equivalence $[0, 1]\text{-}\mathbf{Cat} \simeq \mathbf{GMet}$ for `TNorm.product`.
-/
noncomputable def realCatProductEquivGMet : RealCat.{u} TNorm.product ≌ GenMetricSpace.{u} :=
  { functor := realCatProductToGMet, inverse := gMetToRealCatProduct
    unitIso := eqToIso realCatProductToGMet_comp_inv.symm
    counitIso := eqToIso gMetToRealCatProduct_comp_inv
    functor_unitIso_comp := fun _ ↦ by
      apply genMetricForget.{u}.map_injective
      simp only [Functor.map_comp, eqToIso.hom, eqToHom_app, eqToHom_map]; rfl }

end RealCatBasic

/-! ### Section 3: Concrete reflectivity, coreflectivity, stability, and initial/final closure -/

section TopologicalSubconstructs

universe w v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] {X : Type u₂} [Category.{v₂} X]

/-- Concrete reflectivity of a full subconstruct `P` of `(B, U)`. -/
def IsConcretelyReflective (U : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ Y : B, ∃ (A : B) (_ : P A) (r : Y ⟶ A) (e : U.obj Y = U.obj A),
    U.map r = eqToHom e ∧ ∀ ⦃Z : B⦄, P Z → ∀ f : Y ⟶ Z, ∃! f' : A ⟶ Z, r ≫ f' = f

/-- Concrete coreflectivity of a full subconstruct `P` of `(B, U)`. -/
def IsConcretelyCoreflective (U : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ Y : B, ∃ (A : B) (_ : P A) (c : A ⟶ Y) (e : U.obj A = U.obj Y),
    U.map c = eqToHom e ∧ ∀ ⦃Z : B⦄, P Z → ∀ f : Z ⟶ Y, ∃! f' : Z ⟶ A, f' ≫ c = f

/-- A full subconstruct `P` of `(B, U)` is stable if it is concretely reflective and coreflective.
-/
def IsStableSubconstruct (U : B ⥤ X) (P : ObjectProperty B) : Prop :=
  IsConcretelyReflective U P ∧ IsConcretelyCoreflective U P

lemma isStableSubconstruct_def (U : B ⥤ X) (P : ObjectProperty B) :
    IsStableSubconstruct U P = (IsConcretelyReflective U P ∧ IsConcretelyCoreflective U P) := rfl

/-- Initiality of a source `a : ∀ i : ι, A₀ ⟶ Bᵢ i` with respect to `U`. -/
def IsInitialSource (U : B ⥤ X) {ι : Sort w} {A₀ : B} {Bᵢ : ι → B} (a : ∀ i : ι, A₀ ⟶ Bᵢ i) :
    Prop := IsInitialSourceLift U (fun i ↦ U.map (a i)) A₀ rfl a

/-- Finality of a sink `b : ∀ i : ι, Bᵢ i ⟶ A₀` with respect to `U`. -/
def IsFinalSink (U : B ⥤ X) {ι : Sort w} {A₀ : B} {Bᵢ : ι → B} (b : ∀ i : ι, Bᵢ i ⟶ A₀) : Prop :=
  IsFinalTargetLift U (fun i ↦ U.map (b i)) A₀ rfl b

lemma isInitialSource_of_lift {U : B ⥤ X} {ι : Sort w} {x : X} {Bᵢ : ι → B}
    {f : ∀ i : ι, x ⟶ U.obj (Bᵢ i)} {A₀ : B} {e : U.obj A₀ = x} {a : ∀ i : ι, A₀ ⟶ Bᵢ i}
    (h : IsInitialSourceLift U f A₀ e a) : IsInitialSource U a :=
  (isInitialSourceLift_iff ..).mpr
    ⟨(isSourceLifting_iff ..).mpr fun _ ↦ by simp, fun _ g ↦ h.exists_lift_iff g⟩
lemma isFinalSink_of_lift {U : B ⥤ X} {ι : Sort w} {x : X} {Bᵢ : ι → B}
    {g : ∀ i : ι, U.obj (Bᵢ i) ⟶ x} {A₀ : B} {e : U.obj A₀ = x} {b : ∀ i : ι, Bᵢ i ⟶ A₀}
    (h : IsFinalTargetLift U g A₀ e b) : IsFinalSink U b :=
  (isFinalTargetLift_iff ..).mpr
    ⟨(isSinkLifting_iff ..).mpr fun _ ↦ by simp, fun _ k ↦ h.exists_lift_iff k⟩

/-- Initial closure of a full subconstruct `P` in `(B, U)`. -/
def IsInitiallyClosed (U : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ ⦃ι : Type (max u₁ v₁)⦄ {A₀ : B} {Bᵢ : ι → B} (a : ∀ i : ι, A₀ ⟶ Bᵢ i),
    IsInitialSource U a → (∀ i : ι, P (Bᵢ i)) → P A₀
/-- Final closure of a full subconstruct `P` in `(B, U)`. -/
def IsFinallyClosed (U : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ ⦃ι : Type (max u₁ v₁)⦄ {A₀ : B} {Bᵢ : ι → B} (b : ∀ i : ι, Bᵢ i ⟶ A₀),
    IsFinalSink U b → (∀ i : ι, P (Bᵢ i)) → P A₀

lemma IsInitiallyClosed.mem_of_isInitialSource {U : B ⥤ X} {P : ObjectProperty B}
    (hP : IsInitiallyClosed U P) {ι : Sort w} {A₀ : B} {Bᵢ : ι → B}
    (a : ∀ i : ι, A₀ ⟶ Bᵢ i) (ha : IsInitialSource U a) (hB : ∀ i : ι, P (Bᵢ i)) : P A₀ :=
  hP (Bᵢ := fun q : { q : Σ Z : B, A₀ ⟶ Z // ∃ i : ι, (⟨Bᵢ i, a i⟩ : Σ Z : B, A₀ ⟶ Z) = q } ↦
    q.1.1) (fun q ↦ q.1.2) ((isInitialSourceLift_iff ..).mpr
      ⟨(isSourceLifting_iff ..).mpr fun _ ↦ by simp, fun _ g ↦ (ha.exists_lift_iff g).trans
        ⟨fun h ⟨_, ⟨i, rfl⟩⟩ ↦ h i, fun h i ↦ h ⟨⟨Bᵢ i, a i⟩, ⟨i, rfl⟩⟩⟩⟩)
    fun ⟨_, ⟨i, rfl⟩⟩ ↦ hB i

lemma IsFinallyClosed.mem_of_isFinalSink {U : B ⥤ X} {P : ObjectProperty B}
    (hP : IsFinallyClosed U P) {ι : Sort w} {A₀ : B} {Bᵢ : ι → B}
    (b : ∀ i : ι, Bᵢ i ⟶ A₀) (hb : IsFinalSink U b) (hB : ∀ i : ι, P (Bᵢ i)) : P A₀ :=
  hP (Bᵢ := fun q : { q : Σ Z : B, Z ⟶ A₀ // ∃ i : ι, (⟨Bᵢ i, b i⟩ : Σ Z : B, Z ⟶ A₀) = q } ↦
    q.1.1) (fun q ↦ q.1.2) ((isFinalTargetLift_iff ..).mpr
      ⟨(isSinkLifting_iff ..).mpr fun _ ↦ by simp, fun _ h ↦ (hb.exists_lift_iff h).trans
        ⟨fun hw ⟨_, ⟨i, rfl⟩⟩ ↦ hw i, fun hw i ↦ hw ⟨⟨Bᵢ i, b i⟩, ⟨i, rfl⟩⟩⟩⟩)
    fun ⟨_, ⟨i, rfl⟩⟩ ↦ hB i

/-- For a topological functor `U`, `P` is concretely reflective iff `P` is initially closed. -/
theorem isConcretelyReflective_iff (U : B ⥤ X) [IsTopologicalFunctor U] (P : ObjectProperty B) :
    IsConcretelyReflective U P ↔ IsInitiallyClosed U P := by
  constructor
  · intro hRefl ι A₀ Bᵢ a ha hB
    obtain ⟨A, hPA, r, e, hr, hUniv⟩ := hRefl A₀
    let a' (i : ι) : A ⟶ Bᵢ i := (hUniv (hB i) (a i)).choose
    have ha' (i : ι) : r ≫ a' i = a i := (hUniv (hB i) (a i)).choose_spec.1
    obtain ⟨k, hk⟩ := ha.exists_lift (eqToHom e.symm) fun i ↦ ⟨a' i, by
      rw [← ha' i, Functor.map_comp, hr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩
    let F₀ : Fibre U (U.obj A₀) := ⟨A₀, rfl⟩; let F₁ : Fibre U (U.obj A₀) := ⟨A, e.symm⟩
    have hEq : A₀ = A := congrArg (fun z : Fibre U (U.obj A₀) ↦ z.1)
      (le_antisymm ((Fibre.le_iff U).mpr ⟨r, by simpa using hr⟩ : F₀ ≤ F₁)
        ((Fibre.le_iff U).mpr ⟨k, by simpa using hk⟩ : F₁ ≤ F₀))
    exact hEq ▸ hPA
  · intro hInit Y
    let J : Type (max u₁ v₁) := { q : Σ Z : B, Y ⟶ Z // P q.1 }
    obtain ⟨A, eA, a, hLift⟩ :=
      IsTopologicalFunctor.exists_initialSourceLift_sort U (fun q : J ↦ U.map q.1.2)
    obtain ⟨r, hr⟩ := hLift.exists_lift (eqToHom eA.symm) fun q ↦
      ⟨q.1.2, by rw [hLift.map_eq q, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩
    refine ⟨A, hInit.mem_of_isInitialSource a (isInitialSource_of_lift hLift) (fun q ↦ q.2),
      r, eA.symm, hr, fun Z hZ f ↦ ⟨a ⟨⟨Z, f⟩, hZ⟩, ?_, fun f'' hf'' ↦ ?_⟩⟩
    · apply U.map_injective; rw [Functor.map_comp, hr, hLift.map_eq ⟨⟨Z, f⟩, hZ⟩,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · apply U.map_injective; have hmap : U.map r ≫ U.map f'' = U.map f := by
        rw [← Functor.map_comp, hf'']
      rw [hr] at hmap; have hmap' := congrArg (eqToHom eA ≫ ·) hmap
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hmap'
      exact hmap'.trans (hLift.map_eq ⟨⟨Z, f⟩, hZ⟩).symm

/-- For a topological functor `U`, `P` is concretely coreflective iff `P` is finally closed. -/
theorem isConcretelyCoreflective_iff (U : B ⥤ X) [IsTopologicalFunctor U] (P : ObjectProperty B) :
    IsConcretelyCoreflective U P ↔ IsFinallyClosed U P := by
  constructor
  · intro hCorefl ι A₀ Bᵢ b hb hB
    obtain ⟨A, hPA, c, e, hc, hUniv⟩ := hCorefl A₀
    let b' (i : ι) : Bᵢ i ⟶ A := (hUniv (hB i) (b i)).choose
    have hb' (i : ι) : b' i ≫ c = b i := (hUniv (hB i) (b i)).choose_spec.1
    obtain ⟨k, hk⟩ := hb.exists_lift (eqToHom e.symm) fun i ↦ ⟨b' i, by
      rw [← hb' i, Functor.map_comp, hc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]⟩
    let F₀ : Fibre U (U.obj A₀) := ⟨A₀, rfl⟩; let F₁ : Fibre U (U.obj A₀) := ⟨A, e⟩
    have hEq : A = A₀ := congrArg (fun z : Fibre U (U.obj A₀) ↦ z.1)
      (le_antisymm ((Fibre.le_iff U).mpr ⟨c, by simpa using hc⟩ : F₁ ≤ F₀)
        ((Fibre.le_iff U).mpr ⟨k, by simpa using hk⟩ : F₀ ≤ F₁))
    exact hEq ▸ hPA
  · intro hFin Y
    let J : Type (max u₁ v₁) := { q : Σ Z : B, Z ⟶ Y // P q.1 }
    obtain ⟨A, eA, b, hLift⟩ :=
      (IsTopologicalFunctor.exists_unique_finalTargetLift_sort U (fun q : J ↦ U.map q.1.2)).1
    obtain ⟨c, hc⟩ := hLift.exists_lift (eqToHom eA) fun q ↦
      ⟨q.1.2, by rw [hLift.map_eq q, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
    refine ⟨A, hFin.mem_of_isFinalSink b (isFinalSink_of_lift hLift) (fun q ↦ q.2),
      c, eA, hc, fun Z hZ f ↦ ⟨b ⟨⟨Z, f⟩, hZ⟩, ?_, fun f'' hf'' ↦ ?_⟩⟩
    · apply U.map_injective; rw [Functor.map_comp, hc, hLift.map_eq ⟨⟨Z, f⟩, hZ⟩,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · apply U.map_injective; have hmap : U.map f'' ≫ U.map c = U.map f := by
        rw [← Functor.map_comp, hf'']
      rw [hc] at hmap; have hmap' := congrArg (· ≫ eqToHom eA.symm) hmap
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hmap'
      exact hmap'.trans (hLift.map_eq ⟨⟨Z, f⟩, hZ⟩).symm

/-- For any full subconstruct `P` of `(B, U)` with `U` topological, `P` is stable iff `P` is both
initially closed and finally closed in `B`. -/
theorem isStableSubconstruct_iff (U : B ⥤ X) [IsTopologicalFunctor U] (P : ObjectProperty B) :
    IsStableSubconstruct U P ↔ IsInitiallyClosed U P ∧ IsFinallyClosed U P :=
  and_congr (isConcretelyReflective_iff U P) (isConcretelyCoreflective_iff U P)

lemma IsConcretelyReflective.isClosedUnderIsomorphisms {U : B ⥤ X} [IsTopologicalFunctor U]
    {P : ObjectProperty B} (h : IsConcretelyReflective U P) : P.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hY := by
    refine ((isConcretelyReflective_iff U P).mp h).mem_of_isInitialSource
      (fun _ : PUnit.{1} ↦ e.inv) ((isInitialSourceLift_iff ..).mpr
        ⟨(isSourceLifting_iff ..).mpr fun _ ↦ by simp, fun _ _ ↦ ⟨fun ⟨k, hk⟩ _ ↦
          ⟨k ≫ e.inv, by rw [Functor.map_comp, hk]⟩, fun hw ↦ ?_⟩⟩) (fun _ ↦ hY)
    obtain ⟨w, hw⟩ := hw PUnit.unit
    exact ⟨w ≫ e.hom, by rw [Functor.map_comp, hw, Category.assoc, ← U.map_comp e.inv e.hom,
      e.inv_hom_id, U.map_id, Category.comp_id]⟩

lemma IsStableSubconstruct.isClosedUnderIsomorphisms {U : B ⥤ X} [IsTopologicalFunctor U]
    {P : ObjectProperty B} (h : IsStableSubconstruct U P) : P.IsClosedUnderIsomorphisms :=
  h.1.isClosedUnderIsomorphisms

section

variable {U : B ⥤ X} {P : ObjectProperty B}

/-- Chosen reflection object in `P.FullSubcategory` for `Y : B`. -/
noncomputable def IsConcretelyReflective.reflObj (h : IsConcretelyReflective U P) (Y : B) :
    P.FullSubcategory := ⟨(h Y).choose, (h Y).choose_spec.choose⟩
/-- Reflection unit morphism `Y ⟶ (h.reflObj Y).obj`. -/
noncomputable def IsConcretelyReflective.reflUnit (h : IsConcretelyReflective U P) (Y : B) :
    Y ⟶ (h.reflObj Y).obj := (h Y).choose_spec.choose_spec.choose
/-- Universal reflection lift `(h.reflObj Y).obj ⟶ Z` for `Z` satisfying `P`. -/
noncomputable def IsConcretelyReflective.reflLift (h : IsConcretelyReflective U P) (Y : B) {Z : B}
    (hZ : P Z) (f : Y ⟶ Z) : (h.reflObj Y).obj ⟶ Z :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose
lemma IsConcretelyReflective.reflLift_fac (h : IsConcretelyReflective U P) (Y : B) {Z : B}
    (hZ : P Z) (f : Y ⟶ Z) : h.reflUnit Y ≫ h.reflLift Y hZ f = f :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose_spec.1
lemma IsConcretelyReflective.reflLift_unique (h : IsConcretelyReflective U P) (Y : B) {Z : B}
    (hZ : P Z) (f : Y ⟶ Z) (g : (h.reflObj Y).obj ⟶ Z) (hg : h.reflUnit Y ≫ g = f) :
    g = h.reflLift Y hZ f :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose_spec.2 g hg

/-- Categorical `Reflective (ObjectProperty.ιOfLE hsub)` induced by `IsConcretelyReflective`. -/
@[instance_reducible]
noncomputable def IsConcretelyReflective.reflectiveOfLE {P₁ P₂ : ObjectProperty B}
    (h : IsConcretelyReflective U P₁) (hsub : P₁ ≤ P₂) : Reflective (ObjectProperty.ιOfLE hsub) :=
  { L :=
      { obj := fun Y ↦ h.reflObj Y.obj
        map := fun {Y₁ Y₂} f ↦ ObjectProperty.homMk
          (h.reflLift Y₁.obj (h.reflObj Y₂.obj).property (P₂.ι.map f ≫ h.reflUnit Y₂.obj))
        map_id := fun Y ↦ P₁.hom_ext
          (h.reflLift_unique Y.obj (h.reflObj Y.obj).property _ (𝟙 _) (by simp)).symm
        map_comp := fun {Y₁ Y₂ Y₃} f g ↦ P₁.hom_ext (h.reflLift_unique Y₁.obj
          (h.reflObj Y₃.obj).property _ _ (by
            dsimp; rw [← Category.assoc, h.reflLift_fac, Category.assoc, h.reflLift_fac,
              Category.assoc])).symm }
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun Y Z ↦
          { toFun := fun g ↦ ObjectProperty.homMk (h.reflUnit Y.obj ≫ P₁.ι.map g)
            invFun := fun f ↦ ObjectProperty.homMk (h.reflLift Y.obj Z.property (P₂.ι.map f))
            left_inv := fun g ↦ P₁.hom_ext
              (h.reflLift_unique Y.obj Z.property _ (P₁.ι.map g) rfl).symm
            right_inv := fun f ↦ P₂.hom_ext (h.reflLift_fac Y.obj Z.property (P₂.ι.map f)) }
        homEquiv_naturality_left_symm := fun {Y₁ Y₂ Z} f g ↦ P₁.hom_ext (h.reflLift_unique Y₁.obj
          Z.property _ _ (by
            dsimp; rw [← Category.assoc, h.reflLift_fac, Category.assoc, h.reflLift_fac])).symm
        homEquiv_naturality_right := fun _ _ ↦ by apply P₂.hom_ext; dsimp; rw [Category.assoc] } }

/-- Categorical `Reflective P.ι` structure induced by `IsConcretelyReflective U P`. -/
@[instance_reducible]
noncomputable def IsConcretelyReflective.reflective (h : IsConcretelyReflective U P) :
    Reflective P.ι :=
  { L :=
      { obj := h.reflObj
        map := fun {Y₁ Y₂} f ↦ ObjectProperty.homMk
          (h.reflLift Y₁ (h.reflObj Y₂).property (f ≫ h.reflUnit Y₂))
        map_id := fun Y ↦ P.hom_ext
          (h.reflLift_unique Y (h.reflObj Y).property _ (𝟙 _) (by simp)).symm
        map_comp := fun {Y₁ Y₂ Y₃} f g ↦ P.hom_ext (h.reflLift_unique Y₁ (h.reflObj Y₃).property
          _ _ (by dsimp; rw [← Category.assoc, h.reflLift_fac, Category.assoc, h.reflLift_fac,
            Category.assoc])).symm }
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun Y Z ↦
          { toFun := fun g ↦ h.reflUnit Y ≫ P.ι.map g
            invFun := fun f ↦ ObjectProperty.homMk (h.reflLift Y Z.property f)
            left_inv := fun g ↦ P.hom_ext (h.reflLift_unique Y Z.property _ (P.ι.map g) rfl).symm
            right_inv := fun f ↦ h.reflLift_fac Y Z.property f }
        homEquiv_naturality_left_symm := fun {Y₁ Y₂ Z} f g ↦ P.hom_ext (h.reflLift_unique Y₁
          Z.property _ _ (by
            dsimp; rw [← Category.assoc, h.reflLift_fac, Category.assoc, h.reflLift_fac])).symm
        homEquiv_naturality_right := fun _ _ ↦ by dsimp; rw [Category.assoc] } }

/-- Chosen coreflection object in `P.FullSubcategory` for `Y : B`. -/
noncomputable def IsConcretelyCoreflective.coreflObj (h : IsConcretelyCoreflective U P) (Y : B) :
    P.FullSubcategory := ⟨(h Y).choose, (h Y).choose_spec.choose⟩
/-- Coreflection counit morphism `(h.coreflObj Y).obj ⟶ Y`. -/
noncomputable def IsConcretelyCoreflective.coreflCounit (h : IsConcretelyCoreflective U P) (Y : B) :
    (h.coreflObj Y).obj ⟶ Y := (h Y).choose_spec.choose_spec.choose
/-- Universal coreflection lift `Z ⟶ (h.coreflObj Y).obj` for `Z` satisfying `P`. -/
noncomputable def IsConcretelyCoreflective.coreflLift (h : IsConcretelyCoreflective U P) (Y : B)
    {Z : B} (hZ : P Z) (f : Z ⟶ Y) : Z ⟶ (h.coreflObj Y).obj :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose
lemma IsConcretelyCoreflective.coreflLift_fac (h : IsConcretelyCoreflective U P) (Y : B) {Z : B}
    (hZ : P Z) (f : Z ⟶ Y) : h.coreflLift Y hZ f ≫ h.coreflCounit Y = f :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose_spec.1
lemma IsConcretelyCoreflective.coreflLift_unique (h : IsConcretelyCoreflective U P) (Y : B)
    {Z : B} (hZ : P Z) (f : Z ⟶ Y) (g : Z ⟶ (h.coreflObj Y).obj)
    (hg : g ≫ h.coreflCounit Y = f) : g = h.coreflLift Y hZ f :=
  ((h Y).choose_spec.choose_spec.choose_spec.choose_spec.2 hZ f).choose_spec.2 g hg

/-- Categorical `Coreflective (ObjectProperty.ιOfLE hsub)` induced by `IsConcretelyCoreflective`. -/
@[instance_reducible]
noncomputable def IsConcretelyCoreflective.coreflectiveOfLE {P₁ P₂ : ObjectProperty B}
    (h : IsConcretelyCoreflective U P₁) (hsub : P₁ ≤ P₂) :
    Coreflective (ObjectProperty.ιOfLE hsub) :=
  { R :=
      { obj := fun Y ↦ h.coreflObj Y.obj
        map := fun {Y₁ Y₂} f ↦ ObjectProperty.homMk
          (h.coreflLift Y₂.obj (h.coreflObj Y₁.obj).property (h.coreflCounit Y₁.obj ≫ P₂.ι.map f))
        map_id := fun Y ↦ P₁.hom_ext
          (h.coreflLift_unique Y.obj (h.coreflObj Y.obj).property _ (𝟙 _) (by simp)).symm
        map_comp := fun {Y₁ Y₂ Y₃} f g ↦ P₁.hom_ext (h.coreflLift_unique Y₃.obj
          (h.coreflObj Y₁.obj).property _ _ (by
            dsimp; rw [Category.assoc, h.coreflLift_fac, ← Category.assoc, h.coreflLift_fac,
              Category.assoc])).symm }
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun Z Y ↦
          { toFun := fun f ↦ ObjectProperty.homMk (h.coreflLift Y.obj Z.property (P₂.ι.map f))
            invFun := fun g ↦ ObjectProperty.homMk (P₁.ι.map g ≫ h.coreflCounit Y.obj)
            left_inv := fun f ↦ P₂.hom_ext (h.coreflLift_fac Y.obj Z.property (P₂.ι.map f))
            right_inv := fun g ↦ P₁.hom_ext
              (h.coreflLift_unique Y.obj Z.property _ (P₁.ι.map g) rfl).symm }
        homEquiv_naturality_left_symm := fun _ _ ↦ by apply P₂.hom_ext; dsimp; rw [Category.assoc]
        homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ P₁.hom_ext (h.coreflLift_unique Y₂.obj
          Z.property _ _ (by
            dsimp; rw [Category.assoc, h.coreflLift_fac, ← Category.assoc,
              h.coreflLift_fac])).symm } }

/-- Categorical `Coreflective P.ι` structure induced by `IsConcretelyCoreflective U P`. -/
@[instance_reducible]
noncomputable def IsConcretelyCoreflective.coreflective (h : IsConcretelyCoreflective U P) :
    Coreflective P.ι :=
  { R :=
      { obj := h.coreflObj
        map := fun {Y₁ Y₂} f ↦ ObjectProperty.homMk
          (h.coreflLift Y₂ (h.coreflObj Y₁).property (h.coreflCounit Y₁ ≫ f))
        map_id := fun Y ↦ P.hom_ext
          (h.coreflLift_unique Y (h.coreflObj Y).property _ (𝟙 _) (by simp)).symm
        map_comp := fun {Y₁ Y₂ Y₃} f g ↦ P.hom_ext (h.coreflLift_unique Y₃
          (h.coreflObj Y₁).property _ _ (by
            dsimp; rw [Category.assoc, h.coreflLift_fac, ← Category.assoc, h.coreflLift_fac,
              Category.assoc])).symm }
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun Z Y ↦
          { toFun := fun f ↦ ObjectProperty.homMk (h.coreflLift Y Z.property f)
            invFun := fun g ↦ P.ι.map g ≫ h.coreflCounit Y
            left_inv := fun f ↦ h.coreflLift_fac Y Z.property f
            right_inv := fun g ↦ P.hom_ext
              (h.coreflLift_unique Y Z.property _ (P.ι.map g) rfl).symm }
        homEquiv_naturality_left_symm := fun _ _ ↦ by dsimp; rw [Category.assoc]
        homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ P.hom_ext (h.coreflLift_unique Y₂
          Z.property _ _ (by
            dsimp; rw [Category.assoc, h.coreflLift_fac, ← Category.assoc,
              h.coreflLift_fac])).symm } }
end
end TopologicalSubconstructs

section RealCatTopologicalAndPreord
universe w u

/-- Explicit initial-lift $[0, 1]$-category $(X, d_{\mathrm{in}})$. -/
noncomputable def realCatInitialLift {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, X → (Y i).carrier) : RealCat.{u} T where
  carrier := X
  homVal x y := ⨅ i : ι, (Y i).homVal (f i x) (f i y)
  refl' _ := by exact le_antisymm le_one' (le_iInf fun i ↦ by rw [(Y i).refl])
  trans' x y z := by
    exact le_iInf fun i ↦ (T.mono (iInf_le _ i) (iInf_le _ i)).trans
      ((Y i).trans (f i x) (f i y) (f i z))
@[simp, grind =] lemma realCatInitialLift_homVal {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, X → (Y i).carrier) (x y : X) :
    (realCatInitialLift f).homVal x y = ⨅ i : ι, (Y i).homVal (f i x) (f i y) := rfl
/-- Canonical `[0, 1]`-functor `realCatInitialLift f ⟶ Y i` for the `i`-th leg of a source. -/
noncomputable def realCatInitialLiftHom {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, X → (Y i).carrier) (i : ι) : realCatInitialLift f ⟶ Y i :=
  ⟨f i, fun x₁ x₂ ↦ by exact iInf_le (fun j ↦ (Y j).homVal (f j x₁) (f j x₂)) i⟩

lemma isInitialSourceLift_realCatInitialLift {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, X ⟶ (realCatForget.{u} T).obj (Y i)) :
    IsInitialSourceLift (realCatForget.{u} T) f (realCatInitialLift (fun i x ↦ f i x)) rfl
      (realCatInitialLiftHom (fun i x ↦ f i x)) := by
  refine (isInitialSourceLift_iff ..).mpr
    ⟨(isSourceLifting_iff ..).mpr fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl,
      fun C g ↦ ⟨fun ⟨h, hh⟩ i ↦
        ⟨h ≫ realCatInitialLiftHom (fun j x ↦ f j x) i, by rw [Functor.map_comp, hh]⟩, fun hw ↦
        ⟨⟨fun c ↦ g c, fun c₁ c₂ ↦ le_iInf fun i ↦ ?_⟩, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩⟩
  obtain ⟨w, hwi⟩ := hw i
  have hgx : ∀ c, w c = f i (g c) := fun c ↦ ConcreteCategory.congr_hom hwi c
  simpa only [hgx] using RealCat.hom_map_le w c₁ c₂

private lemma eqToHom_type_apply {α β : Type u} (e : α = β) (x : α) :
    (eqToHom e : α ⟶ β) x = e ▸ x := by cases e; rfl
private lemma homVal_le_of_map_eqToHom {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B)
    (he : A.carrier = B.carrier) (hm : (realCatForget.{u} T).map f = eqToHom he)
    (x y : A.carrier) : A.homVal x y ≤ B.homVal (he ▸ x) (he ▸ y) := by
  have hx : f x = he ▸ x := (ConcreteCategory.congr_hom hm x).trans (eqToHom_type_apply he x)
  have hy : f y = he ▸ y := (ConcreteCategory.congr_hom hm y).trans (eqToHom_type_apply he y)
  have hle := RealCat.hom_map_le f x y; rwa [hx, hy] at hle

/-- The forgetful functor $[0, 1]\text{-}\mathbf{Cat} \to \mathbf{Set}$ is topological. -/
instance instIsTopologicalFunctorRealCatForget (T : TNorm) :
    IsTopologicalFunctor (realCatForget.{u} T) where
  toFaithful := inferInstance
  exists_unique_initialSourceLift _ _ _ f := ⟨⟨realCatInitialLift (fun i x ↦ f i x), rfl,
    realCatInitialLiftHom (fun i x ↦ f i x), isInitialSourceLift_realCatInitialLift f⟩,
    fun _ _ e₁ e₂ _ _ h₁ h₂ ↦ RealCat.ext_of_carrier_eq (e₁.trans e₂.symm)
      (homVal_le_of_map_eqToHom _ _ (IsInitialSourceLift.map_isoOfIsInitialSourceLift_hom h₁ h₂))
      (homVal_le_of_map_eqToHom _ _ (IsInitialSourceLift.map_isoOfIsInitialSourceLift_inv h₁ h₂))⟩

lemma isInitialSource_realCat_of_iInf_le {T : TNorm} {ι : Sort w} {A₀ : RealCat.{u} T}
    {Bᵢ : ι → RealCat.{u} T} (a : ∀ i : ι, A₀ ⟶ Bᵢ i)
    (hle : ∀ x y : A₀.carrier, (⨅ i : ι, (Bᵢ i).homVal (a i x) (a i y)) ≤ A₀.homVal x y) :
    IsInitialSource (realCatForget.{u} T) a := by
  refine (isInitialSourceLift_iff ..).mpr
    ⟨(isSourceLifting_iff ..).mpr fun _ ↦ (Category.id_comp _).symm,
      fun C g ↦ ⟨fun ⟨k, hk⟩ i ↦ ⟨k ≫ a i, by rw [Functor.map_comp, hk]⟩, fun hw ↦ ⟨⟨fun c ↦ g c,
        fun c₁ c₂ ↦ (le_iInf fun i ↦ ?_).trans (hle (g c₁) (g c₂))⟩,
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩⟩
  obtain ⟨w, hwi⟩ := hw i
  have hgx : ∀ c, w c = a i (g c) := fun c ↦ ConcreteCategory.congr_hom hwi c
  simpa only [hgx] using RealCat.hom_map_le w c₁ c₂

lemma isFinalSink_realCat_of_le {T : TNorm} {ι : Sort w} {A₀ : RealCat.{u} T}
    {Bᵢ : ι → RealCat.{u} T} (b : ∀ i : ι, Bᵢ i ⟶ A₀)
    (hle : ∀ s : A₀.carrier → A₀.carrier → I,
      (∀ z, s z z = 1) → (∀ u v w, T (s v w) (s u v) ≤ s u w) →
      (∀ i x₁ x₂, (Bᵢ i).homVal x₁ x₂ ≤ s (b i x₁) (b i x₂)) →
      ∀ x y, A₀.homVal x y ≤ s x y) :
    IsFinalSink (realCatForget.{u} T) b := by
  refine (isFinalTargetLift_iff ..).mpr
    ⟨(isSinkLifting_iff ..).mpr fun _ ↦ (Category.comp_id _).symm,
      fun C h ↦ ⟨fun ⟨k, hk⟩ i ↦ ⟨b i ≫ k, by rw [Functor.map_comp, hk]⟩, fun hw ↦ ⟨⟨fun x ↦ h x,
        hle (fun u v ↦ C.homVal (h u) (h v)) (fun z ↦ C.refl (h z))
          (fun u v w ↦ C.trans (h u) (h v) (h w)) fun i x₁ x₂ ↦ ?_⟩,
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩⟩
  obtain ⟨w, hwi⟩ := hw i
  have hwx : ∀ z, w z = h (b i z) := fun z ↦ ConcreteCategory.congr_hom hwi z
  simpa only [hwx] using RealCat.hom_map_le w x₁ x₂

/-- Admissibility of a `[0, 1]`-category enrichment `s` on `X` for a structured sink `f`. -/
def IsSinkAdmissible {T : TNorm} {ι : Sort w} {X : Type u} {Y : ι → RealCat.{u} T}
    (f : ∀ i : ι, (Y i).carrier → X) (s : X → X → I) : Prop :=
  (∀ z, s z z = 1) ∧ (∀ u v w, T (s v w) (s u v) ≤ s u w) ∧
    (∀ i x₁ x₂, (Y i).homVal x₁ x₂ ≤ s (f i x₁) (f i x₂))

/-- Explicit final-lift $[0, 1]$-category $(X, d_{\mathrm{fin}})$ of a structured sink. -/
noncomputable def realCatFinalLift {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, (Y i).carrier → X) : RealCat.{u} T where
  carrier := X
  homVal x y := sInf { v : I | ∃ s : X → X → I, IsSinkAdmissible f s ∧ v = s x y }
  refl' x := by refine le_antisymm le_one' (le_sInf ?_); rintro _ ⟨s, hs, rfl⟩; rw [hs.1 x]
  trans' x y z := by
    refine le_sInf ?_; rintro _ ⟨s, hs, rfl⟩
    have hyz : sInf { v : I | ∃ s', IsSinkAdmissible f s' ∧ v = s' y z } ≤ s y z :=
      sInf_le ⟨s, hs, rfl⟩
    have hxy : sInf { v : I | ∃ s', IsSinkAdmissible f s' ∧ v = s' x y } ≤ s x y :=
      sInf_le ⟨s, hs, rfl⟩
    exact (T.mono hyz hxy).trans (hs.2.1 x y z)

/-- Canonical `[0, 1]`-functor `Y i ⟶ realCatFinalLift f` for the `i`-th leg of a sink. -/
noncomputable def realCatFinalLiftHom {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (f : ∀ i : ι, (Y i).carrier → X) (i : ι) : Y i ⟶ realCatFinalLift f :=
  ⟨f i, fun x₁ x₂ ↦ by refine le_sInf ?_; rintro _ ⟨s, hs, rfl⟩; exact hs.2.2 i x₁ x₂⟩

lemma isFinalTargetLift_realCatFinalLift {T : TNorm} {ι : Sort w} {X : Type u}
    {Y : ι → RealCat.{u} T} (g : ∀ i : ι, (realCatForget.{u} T).obj (Y i) ⟶ X) :
    IsFinalTargetLift (realCatForget.{u} T) g (realCatFinalLift (fun i x ↦ g i x)) rfl
      (realCatFinalLiftHom (fun i x ↦ g i x)) :=
  (isFinalTargetLift_iff ..).mpr
    ⟨(isSinkLifting_iff ..).mpr fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl,
      fun _ h ↦ (isFinalSink_realCat_of_le (realCatFinalLiftHom (fun i x ↦ g i x))
        fun s h1 h2 h3 _ _ ↦ sInf_le ⟨s, ⟨h1, h2, h3⟩, rfl⟩).exists_lift_iff h⟩

/-- Carrier type synonym equipping `A.carrier` with $x \le_{\rho(r)} y \iff r(x, y) = 1$. -/
def CoreflectPreord {T : TNorm} (A : RealCat.{u} T) : Type u := A.carrier

instance instPreorderCoreflectPreord {T : TNorm} (A : RealCat.{u} T) :
    Preorder (CoreflectPreord A) where
  le x y := A.homVal x y = 1
  le_refl x := by exact A.refl x
  le_trans x y z hxy hyz := by
    have htr := A.trans x y z; rw [hxy, hyz, T.one_left] at htr; exact le_antisymm le_one' htr

/-- Concrete coreflector $\rho : [0, 1]\text{-}\mathbf{Cat} \to \mathbf{POrd}$. -/
def realCatCoreflectPreord (T : TNorm) : RealCat.{u} T ⥤ Preord.{u} where
  obj A := Preord.of (CoreflectPreord A)
  map {A B} f := Preord.ofHom ⟨fun x : CoreflectPreord A ↦ (f x : CoreflectPreord B),
    fun x y hxy ↦ by
      have hle := RealCat.hom_map_le f x y
      change A.homVal x y = 1 at hxy; rw [hxy] at hle; exact le_antisymm le_one' hle⟩

@[simp, grind =] lemma realCatCoreflectPreord_le_iff {T : TNorm} (A : RealCat.{u} T)
    (x y : CoreflectPreord A) : x ≤ y ↔ A.homVal x y = 1 := Iff.rfl

/-- Coreflection adjunction $\pi \dashv \rho$ between $\mathbf{POrd}$ and `[0, 1]-Cat`. -/
noncomputable def preordCoreflectAdjunction (T : TNorm) :
    preordToRealCat.{u} T ⊣ realCatCoreflectPreord.{u} T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P A ↦
        { toFun := fun f ↦ Preord.ofHom (X := P) (Y := CoreflectPreord A)
            ⟨fun x : P ↦ (f x : CoreflectPreord A), fun x y hxy ↦ by
              have hle := RealCat.hom_map_le f x y
              change preorderHomVal P x y ≤ A.homVal (f x) (f y) at hle
              rw [preorderHomVal_eq_one_iff.mpr hxy] at hle; exact le_antisymm le_one' hle⟩
          invFun := fun g ↦ ⟨fun x : P ↦ (g x : A.carrier), fun x y ↦ by
            let x' : P := x; let y' : P := y
            change preorderHomVal P x' y' ≤ A.homVal (g x') (g y')
            by_cases hxy : x' ≤ y'
            · have hg : A.homVal (g x') (g y') = 1 := g.hom.monotone hxy
              rw [hg]; exact le_one'
            · rw [preorderHomVal_eq_zero_iff.mpr hxy]; exact nonneg'⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext x; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext x; rfl }

/-- Carrier type synonym equipping `A.carrier` with the transitive closure of $r(x, y) \neq 0$. -/
def ReflectPreord {T : TNorm} (A : RealCat.{u} T) : Type u := A.carrier

instance instPreorderReflectPreord {T : TNorm} (A : RealCat.{u} T) :
    Preorder (ReflectPreord A) where
  le := Relation.TransGen (fun x y : A.carrier ↦ A.homVal x y ≠ 0)
  le_refl x := by
    let x' : A.carrier := x; exact Relation.TransGen.single (by rw [A.refl x']; exact one_ne_zero)
  le_trans _ _ _ hxy hyz := by exact hxy.trans hyz

/-- Concrete reflector $\sigma : [0, 1]\text{-}\mathbf{Cat} \to \mathbf{POrd}$. -/
def realCatReflectPreord (T : TNorm) : RealCat.{u} T ⥤ Preord.{u} where
  obj A := Preord.of (ReflectPreord A)
  map {A B} f := Preord.ofHom ⟨fun x : ReflectPreord A ↦ (f x : ReflectPreord B), fun x y hxy ↦ by
    change Relation.TransGen _ x y at hxy; induction hxy with
    | single h =>
      exact Relation.TransGen.single fun h0 ↦
        h (le_antisymm (h0 ▸ RealCat.hom_map_le f _ _) nonneg')
    | tail _ hbc ih =>
      exact ih.tail fun h0 ↦ hbc (le_antisymm (h0 ▸ RealCat.hom_map_le f _ _) nonneg')⟩

@[simp, grind =] lemma realCatReflectPreord_le_iff {T : TNorm} (A : RealCat.{u} T)
    (x y : ReflectPreord A) :
    x ≤ y ↔ Relation.TransGen (fun u v : A.carrier ↦ A.homVal u v ≠ 0) x y := Iff.rfl

lemma realCatReflectPreord_le_iff_reflTransGen {T : TNorm} (A : RealCat.{u} T)
    (x y : ReflectPreord A) :
    x ≤ y ↔ Relation.ReflTransGen (fun u v : A.carrier ↦ A.homVal u v ≠ 0) x y := by
  let x' : A.carrier := x
  refine (realCatReflectPreord_le_iff A x y).trans ⟨fun h ↦
    Relation.reflTransGen_iff_eq_or_transGen.mpr (Or.inr h), fun h ↦ ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
  · exact Relation.TransGen.single (by rw [A.refl x']; exact one_ne_zero)
  · exact htr

/-- Reflection adjunction $\sigma \dashv \pi$ between `[0, 1]-Cat` and $\mathbf{POrd}$. -/
noncomputable def preordReflectAdjunction (T : TNorm) :
    realCatReflectPreord.{u} T ⊣ preordToRealCat.{u} T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A P ↦
        { toFun := fun g ↦ ⟨fun x : A.carrier ↦ g (x : ReflectPreord A), fun x y ↦ by
            change A.homVal x y ≤ preorderHomVal P (g (x : ReflectPreord A))
              (g (y : ReflectPreord A))
            by_cases hxy : g (x : ReflectPreord A) ≤ g (y : ReflectPreord A)
            · rw [preorderHomVal_eq_one_iff.mpr hxy]; exact le_one'
            · by_contra hne; have h0 : A.homVal x y ≠ 0 := fun h0 ↦ hne (h0 ▸ nonneg')
              exact hxy (g.hom.monotone (Relation.TransGen.single h0))⟩
          invFun := fun f ↦ Preord.ofHom (X := ReflectPreord A) (Y := P)
            ⟨fun x : ReflectPreord A ↦ (f x : P), fun x y hxy ↦ by
              have hstep : ∀ u v : A.carrier, A.homVal u v ≠ 0 →
                  (let fu : P := f u; let fv : P := f v; fu ≤ fv) := fun u v huv ↦ by
                let fu : P := f u; let fv : P := f v; by_contra hnle
                have hle := RealCat.hom_map_le f u v
                change A.homVal u v ≤ preorderHomVal P fu fv at hle
                rw [preorderHomVal_eq_zero_iff.mpr hnle] at hle
                exact huv (le_antisymm hle nonneg')
              change Relation.TransGen _ x y at hxy; induction hxy with
              | single h => exact hstep _ _ h
              | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)⟩
          left_inv := fun _ ↦ by ext x; rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext x; rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Full subconstruct of $\{0, 1\}$-valued $[0, 1]$-categories ($\mathbf{POrd}$). -/
def preordSubconstruct (T : TNorm) : ObjectProperty (RealCat.{u} T) :=
  fun A ↦ ∀ x y : A.carrier, A.homVal x y = 0 ∨ A.homVal x y = 1
@[simp, grind =] lemma preordSubconstruct_iff {T : TNorm} {A : RealCat.{u} T} :
    preordSubconstruct.{u} T A ↔ ∀ x y : A.carrier, A.homVal x y = 0 ∨ A.homVal x y = 1 :=
  Iff.rfl
lemma preordSubconstruct_preorderRealCat (T : TNorm) (X : Type u) [Preorder X] :
    preordSubconstruct.{u} T (preorderRealCat.{u} T X) :=
  fun x y ↦ preorderHomVal_zero_or_one X x y

lemma eq_preordToRealCat_coreflect_of_preordSubconstruct {T : TNorm} {A : RealCat.{u} T}
    (hA : preordSubconstruct.{u} T A) :
    (preordToRealCat.{u} T).obj ((realCatCoreflectPreord.{u} T).obj A) = A := by
  refine RealCat.ext_of_carrier_eq rfl (fun x y ↦ ?_) (fun x y ↦ ?_)
  · let x' : CoreflectPreord A := x; let y' : CoreflectPreord A := y
    change preorderHomVal (CoreflectPreord A) x' y' ≤ A.homVal x y
    by_cases h1 : x' ≤ y'
    · change A.homVal x y = 1 at h1; rw [h1]; exact le_one'
    · rw [preorderHomVal_eq_zero_iff.mpr h1]; exact nonneg'
  · let x' : CoreflectPreord A := x; let y' : CoreflectPreord A := y
    change A.homVal x y ≤ preorderHomVal (CoreflectPreord A) x' y'
    rcases hA x y with h0 | h1
    · rw [h0]; exact nonneg'
    · rw [h1, preorderHomVal_eq_one_iff.mpr h1]

end RealCatTopologicalAndPreord

end Papers.arxiv_2401_01071
