module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Dexue Zhang, "The bounded ideal
   monad on the category of quasi-metric spaces and its algebras", arXiv:2410.04674,
   https://arxiv.org/abs/2410.04674v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Directed

/-!
# Extended Quasi-Metric Spaces, the Category `qMet`, Yoneda Limits, and Formal Balls

This module formalizes the foundational definitions of Section 2 of Kai Wang and Dexue Zhang,
*"The bounded ideal monad on the category of quasi-metric spaces and its algebras"*
(`arXiv:2410.04674`):

- Extended `[0, ∞]`-valued $T_0$ quasi-metric spaces (`QuasiMetricSpace`, `qdist`) and opposite
  quasi-metric spaces (`OpQuasiMetric`).
- Specialization / underlying partial order `SpecOrder X` (`x ⊑ y ↔ qdist x y = 0`).
- Canonical internal-hom quasi-metrics `dL` and `dR` on `ℝ≥0∞`.
- Non-expansive maps (`IsNonExpansive`, `NonExpansiveMap`), isometric maps (`IsIsometric`), the
  category `QMet` of quasi-metric spaces and non-expansive maps, and the pointwise hom-set partial
  order.
- Power quasi-metric spaces `(PowerQMet X, powerDist)` (`ρ_X`).
- Directed index sets (`IsDirectedIndex`), forward Cauchy nets (`IsForwardCauchy`), Yoneda limits
  (`IsYonedaLimit`), Yoneda completeness (`IsYonedaComplete`), and Yoneda continuity
  (`IsYonedaContinuous`).
- Formal balls `FormalBall X` (`X × ℝ≥0`) ordered by `(x, r) ⊑ (y, s) ↔ qdist x y + s ≤ r`
  (the subtraction-free form of $d(x, y) \le r - s$ for finite radii $r, s \in [0, \infty)$).

## Main declarations

* `Papers.arxiv_2410_04674.QuasiMetricSpace`, `Papers.arxiv_2410_04674.qdist`
* `Papers.arxiv_2410_04674.SpecOrder`, `Papers.arxiv_2410_04674.ENNRealL`,
  `Papers.arxiv_2410_04674.ENNRealR`, `Papers.arxiv_2410_04674.dL`,
  `Papers.arxiv_2410_04674.dR`
* `Papers.arxiv_2410_04674.IsNonExpansive`, `Papers.arxiv_2410_04674.IsIsometric`,
  `Papers.arxiv_2410_04674.NonExpansiveMap`, `Papers.arxiv_2410_04674.QMet`
* `Papers.arxiv_2410_04674.PowerQMet`, `Papers.arxiv_2410_04674.powerDist`
* `Papers.arxiv_2410_04674.IsForwardCauchy`, `Papers.arxiv_2410_04674.IsYonedaLimit`,
  `Papers.arxiv_2410_04674.IsYonedaComplete`, `Papers.arxiv_2410_04674.IsYonedaContinuous`
* `Papers.arxiv_2410_04674.FormalBall`

## Source correspondence

* `main.tex`, Section 2 (lines 97–146):
  - Quasi-metric spaces and specialization order (lines 101–106)
  - Example 2.1 (`\label{internal hom}`, lines 111–115): `dL`, `dR`, `ENNRealL`, `ENNRealR`
  - Non-expansive and isometric maps, category `qMet`, hom-set order, power space `([0, ∞]^X, ρ_X)`
    (lines 118–126)
  - Forward Cauchy nets, Yoneda limits, Yoneda completeness, Yoneda continuity (lines 128–136)
  - Formal balls `(B X, ⊑)` (lines 139–144)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u v w

/-! ### Extended `[0, ∞]`-Valued Quasi-Metric Spaces -/

/-- An extended `[0, ∞]`-valued $T_0$ quasi-metric space `(X, qdist)` in the sense of Lawvere and
Wang–Zhang: a reflexive distance `qdist : X → X → ℝ≥0∞` satisfying the oriented triangle
inequality `qdist x z ≤ qdist x y + qdist y z` and $T_0$ separation
`qdist x y = 0 → qdist y x = 0 → x = y`. -/
class QuasiMetricSpace (X : Type u) where
  /-- Extended directed distance $d(x, y) \in [0, \infty]$. -/
  qdist : X → X → ℝ≥0∞
  /-- Zero self-distance $d(x, x) = 0$. -/
  qdist_self : ∀ x : X, qdist x x = 0
  /-- Oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
  qdist_triangle : ∀ x y z : X, qdist x z ≤ qdist x y + qdist y z
  /-- Mutual zero-distance separation: $d(x, y) = 0$ and $d(y, x) = 0$ imply $x = y$. -/
  eq_of_qdist_eq_zero : ∀ {x y : X}, qdist x y = 0 → qdist y x = 0 → x = y

/-- Extended directed distance $d(x, y) \in [0, \infty]$ on a `QuasiMetricSpace`. -/
@[expose] def qdist {X : Type u} [QuasiMetricSpace X] (x y : X) : ℝ≥0∞ :=
  QuasiMetricSpace.qdist x y

@[simp, grind =]
theorem qdist_self {X : Type u} [QuasiMetricSpace X] (x : X) : qdist x x = 0 :=
  QuasiMetricSpace.qdist_self x

theorem qdist_triangle {X : Type u} [QuasiMetricSpace X] (x y z : X) :
    qdist x z ≤ qdist x y + qdist y z :=
  QuasiMetricSpace.qdist_triangle x y z

theorem eq_of_qdist_eq_zero {X : Type u} [QuasiMetricSpace X] {x y : X}
    (hxy : qdist x y = 0) (hyx : qdist y x = 0) : x = y :=
  QuasiMetricSpace.eq_of_qdist_eq_zero hxy hyx

@[simp, grind =]
theorem qdist_eq_zero_and_eq_zero_iff {X : Type u} [QuasiMetricSpace X] {x y : X} :
    qdist x y = 0 ∧ qdist y x = 0 ↔ x = y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ eq_of_qdist_eq_zero h₁ h₂, fun h ↦ h ▸ ⟨qdist_self x, qdist_self x⟩⟩

/-- Opposite type wrapper carrying the reversed quasi-metric $d^{\mathrm{op}}(x, y) = d(y, x)$. -/
structure OpQuasiMetric (X : Type u) where
  /-- Underlying point of `X`. -/
  unop : X

/-- Wrap an element of `X` in `OpQuasiMetric X`. -/
@[expose] def toOp {X : Type u} (x : X) : OpQuasiMetric X := ⟨x⟩

@[simp]
theorem unop_toOp {X : Type u} (x : X) : (toOp x).unop = x := by rfl

@[simp]
theorem toOp_unop {X : Type u} (x : OpQuasiMetric X) : toOp x.unop = x := by rfl

/-- Opposite quasi-metric space structure $(X, d^{\mathrm{op}})$ with
$d^{\mathrm{op}}(x, y) = d(y, x)$. -/
instance instQuasiMetricSpaceOp {X : Type u} [QuasiMetricSpace X] :
    QuasiMetricSpace (OpQuasiMetric X) where
  qdist x y := qdist y.unop x.unop
  qdist_self x := qdist_self x.unop
  qdist_triangle x y z := by
    simpa [add_comm] using qdist_triangle z.unop y.unop x.unop
  eq_of_qdist_eq_zero {x y} hxy hyx := by
    cases x
    cases y
    congr
    exact eq_of_qdist_eq_zero hyx hxy

@[simp, grind =]
theorem qdist_op {X : Type u} [QuasiMetricSpace X] (x y : OpQuasiMetric X) :
    qdist x y = qdist y.unop x.unop := by rfl

/-- Subtype quasi-metric space inherited by restricting `qdist` to `S : Set X`. -/
instance instQuasiMetricSpaceSubtype {X : Type u} [QuasiMetricSpace X] (S : Set X) :
    QuasiMetricSpace S where
  qdist x y := qdist (x : X) (y : X)
  qdist_self x := qdist_self (x : X)
  qdist_triangle x y z := qdist_triangle (x : X) (y : X) (z : X)
  eq_of_qdist_eq_zero hxy hyx := Subtype.ext (eq_of_qdist_eq_zero hxy hyx)

@[simp, grind =]
theorem qdist_subtype {X : Type u} [QuasiMetricSpace X] {S : Set X} (x y : S) :
    qdist x y = qdist (x : X) (y : X) := by rfl

/-- The singleton quasi-metric space `PUnit`. -/
instance instQuasiMetricSpacePUnit : QuasiMetricSpace PUnit where
  qdist _ _ := 0
  qdist_self _ := rfl
  qdist_triangle _ _ _ := by simp
  eq_of_qdist_eq_zero _ _ := Subsingleton.elim _ _

theorem qdist_punit (x y : PUnit) : qdist x y = 0 := by rfl

/-! ### Specialization (Underlying) Partial Order -/

/-- Type wrapper equipping a quasi-metric space `(X, d)` with its underlying specialization order
$x \sqsubseteq y \iff d(x, y) = 0$ (main.tex, line 105). -/
structure SpecOrder (X : Type u) where
  /-- Underlying point of `X`. -/
  ofSpec : X

/-- Send `x : X` to `SpecOrder X`. -/
@[expose] def toSpec {X : Type u} (x : X) : SpecOrder X := ⟨x⟩

@[simp]
theorem ofSpec_toSpec {X : Type u} (x : X) : (toSpec x).ofSpec = x := by rfl

@[simp]
theorem toSpec_ofSpec {X : Type u} (x : SpecOrder X) : toSpec x.ofSpec = x := by rfl

/-- Underlying specialization partial order on `SpecOrder X`:
`x ≤ y ↔ qdist x.ofSpec y.ofSpec = 0`. -/
instance instPartialOrderSpecOrder {X : Type u} [QuasiMetricSpace X] :
    PartialOrder (SpecOrder X) where
  le x y := qdist x.ofSpec y.ofSpec = 0
  le_refl x := qdist_self x.ofSpec
  le_trans x y z hxy hyz := by
    have h := qdist_triangle x.ofSpec y.ofSpec z.ofSpec
    rw [hxy, hyz, add_zero] at h
    exact nonpos_iff_eq_zero.mp h
  le_antisymm x y hxy hyx := by
    cases x
    cases y
    congr
    exact eq_of_qdist_eq_zero hxy hyx

@[simp, grind =]
theorem specOrder_le_iff {X : Type u} [QuasiMetricSpace X] {x y : SpecOrder X} :
    x ≤ y ↔ qdist x.ofSpec y.ofSpec = 0 := Iff.rfl

/-- Direct specialization-order predicate `specLE x y` ($x \sqsubseteq y \iff d(x, y) = 0$). -/
def specLE {X : Type u} [QuasiMetricSpace X] (x y : X) : Prop :=
  qdist x y = 0

@[simp, grind =]
theorem specLE_iff {X : Type u} [QuasiMetricSpace X] {x y : X} :
    specLE x y ↔ qdist x y = 0 := Iff.rfl

/-! ### Example 2.1: Internal Hom Quasi-Metrics `d_L` and `d_R` on `[0, ∞]` -/

/-- Left internal-hom quasi-metric $d_L(a, b) = b \ominus a$ on $[0, \infty]$
(Example 2.1). Note that on `ℝ≥0∞`, subtraction `b - a` is already
truncated subtraction (with `∞ - ∞ = 0` and `b - ∞ = 0`). -/
def dL (a b : ℝ≥0∞) : ℝ≥0∞ := b - a

/-- Right quasi-metric $d_R(a, b) = a \ominus b$ on $[0, \infty]$
(Example 2.1). -/
def dR (a b : ℝ≥0∞) : ℝ≥0∞ := a - b

@[simp, grind =]
theorem dL_apply (a b : ℝ≥0∞) : dL a b = b - a := by rfl

@[simp, grind =]
theorem dR_apply (a b : ℝ≥0∞) : dR a b = a - b := by rfl

/-- Opposite relation $d_R(a, b) = d_L(b, a)$ (Example 2.1). -/
theorem dR_eq_dL_swap (a b : ℝ≥0∞) : dR a b = dL b a := by rfl

/-- Carrier wrapper equipping `[0, ∞]` with `d_L(a, b) = b - a`. -/
structure ENNRealL where
  /-- Underlying value in `ℝ≥0∞`. -/
  val : ℝ≥0∞

/-- Carrier wrapper equipping `[0, ∞]` with `d_R(a, b) = a - b`. -/
structure ENNRealR where
  /-- Underlying value in `ℝ≥0∞`. -/
  val : ℝ≥0∞

@[ext]
theorem ENNRealL.ext {a b : ENNRealL} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

@[ext]
theorem ENNRealR.ext {a b : ENNRealR} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

/-- Example 2.1: `([0, ∞], d_L)` is a quasi-metric space. -/
instance instQuasiMetricSpaceENNRealL : QuasiMetricSpace ENNRealL where
  qdist a b := b.val - a.val
  qdist_self a := tsub_self a.val
  qdist_triangle a b c := by
    calc
      c.val - a.val ≤ (c.val - b.val) + (b.val - a.val) := tsub_le_tsub_add_tsub
      _ = (b.val - a.val) + (c.val - b.val) := add_comm _ _
  eq_of_qdist_eq_zero hab hba :=
    ENNRealL.ext (le_antisymm (tsub_eq_zero_iff_le.mp hba) (tsub_eq_zero_iff_le.mp hab))

/-- Example 2.1: `([0, ∞], d_R)` is a quasi-metric space. -/
instance instQuasiMetricSpaceENNRealR : QuasiMetricSpace ENNRealR where
  qdist a b := a.val - b.val
  qdist_self a := tsub_self a.val
  qdist_triangle _ _ _ := tsub_le_tsub_add_tsub
  eq_of_qdist_eq_zero hab hba :=
    ENNRealR.ext (le_antisymm (tsub_eq_zero_iff_le.mp hab) (tsub_eq_zero_iff_le.mp hba))

@[simp, grind =]
theorem qdist_ennrealL (a b : ENNRealL) : qdist a b = b.val - a.val := by rfl

@[simp, grind =]
theorem qdist_ennrealR (a b : ENNRealR) : qdist a b = a.val - b.val := by rfl

/-- Example 2.1: `qdist` on `ENNRealL` equals `dL`. -/
theorem qdist_ennrealL_eq_dL (a b : ENNRealL) : qdist a b = dL a.val b.val := by simp

/-- Example 2.1: `qdist` on `ENNRealR` equals `dR`. -/
theorem qdist_ennrealR_eq_dR (a b : ENNRealR) : qdist a b = dR a.val b.val := by simp

/-- Example 2.1: the underlying specialization order of `([0, ∞], d_L)` is
the reverse order `≥` on `[0, ∞]`. -/
theorem specLE_ennrealL_iff {a b : ENNRealL} : specLE a b ↔ b.val ≤ a.val := by
  simp [tsub_eq_zero_iff_le]

/-- Example 2.1: the underlying specialization order of `([0, ∞], d_R)` is
the usual order `≤` on `[0, ∞]`. -/
theorem specLE_ennrealR_iff {a b : ENNRealR} : specLE a b ↔ a.val ≤ b.val := by
  simp [tsub_eq_zero_iff_le]

/-! ### Non-Expansive Maps, Isometric Maps, and the Category `qMet` -/

/-- A map `f : X → Y` between quasi-metric spaces is *non-expansive* if
`qdist (f x) (f y) ≤ qdist x y` for all `x, y : X` (main.tex, line 118). -/
@[expose] def IsNonExpansive {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : X → Y) : Prop :=
  ∀ x y : X, qdist (f x) (f y) ≤ qdist x y

@[simp, grind =]
theorem isNonExpansive_iff {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {f : X → Y} : IsNonExpansive f ↔ ∀ x y : X, qdist (f x) (f y) ≤ qdist x y := Iff.rfl

/-- A map `f : X → Y` between quasi-metric spaces is *isometric* if
`qdist (f x) (f y) = qdist x y` for all `x, y : X` (main.tex, line 120). -/
@[expose] def IsIsometric {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : X → Y) : Prop :=
  ∀ x y : X, qdist (f x) (f y) = qdist x y

@[simp, grind =]
theorem isIsometric_iff {X : Type u} {Y : Type v} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {f : X → Y} : IsIsometric f ↔ ∀ x y : X, qdist (f x) (f y) = qdist x y := Iff.rfl

theorem IsIsometric.isNonExpansive {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f : X → Y} (hf : IsIsometric f) :
    IsNonExpansive f :=
  fun x y ↦ (hf x y).le

theorem IsIsometric.injective {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f : X → Y} (hf : IsIsometric f) :
    Function.Injective f := by
  intro x y hxy
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [← hf x y, hxy, qdist_self]
  · rw [← hf y x, hxy, qdist_self]

/-- Every non-expansive map preserves the specialization order `specLE` (main.tex, line 123). -/
theorem IsNonExpansive.map_specLE {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f : X → Y} (hf : IsNonExpansive f)
    {x y : X} (hxy : specLE x y) : specLE (f x) (f y) := by
  rw [specLE_iff] at hxy ⊢
  exact nonpos_iff_eq_zero.mp ((hf x y).trans (le_of_eq hxy))

/-- Bundled non-expansive map between quasi-metric spaces. -/
structure NonExpansiveMap (X : Type u) (Y : Type v)
    [QuasiMetricSpace X] [QuasiMetricSpace Y] where
  /-- Underlying function `X → Y`. -/
  toFun : X → Y
  /-- Non-expansiveness `qdist (toFun x) (toFun y) ≤ qdist x y`. -/
  nonExpansive' : IsNonExpansive toFun

instance instFunLikeNonExpansiveMap (X : Type u) (Y : Type v)
    [QuasiMetricSpace X] [QuasiMetricSpace Y] :
    FunLike (NonExpansiveMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem NonExpansiveMap.coe_mk {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : X → Y) (hf : IsNonExpansive f) :
    ⇑(NonExpansiveMap.mk f hf) = f := by rfl

@[ext]
theorem NonExpansiveMap.ext {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f g : NonExpansiveMap X Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem NonExpansiveMap.nonExpansive {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    IsNonExpansive f := f.nonExpansive'

theorem NonExpansiveMap.qdist_le {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x y : X) :
    qdist (f x) (f y) ≤ qdist x y :=
  f.nonExpansive' x y

/-- Identity non-expansive map on `X`. -/
@[expose] def NonExpansiveMap.id (X : Type u) [QuasiMetricSpace X] : NonExpansiveMap X X where
  toFun x := x
  nonExpansive' _ _ := le_rfl

@[simp]
theorem NonExpansiveMap.id_apply {X : Type u} [QuasiMetricSpace X] (x : X) :
    NonExpansiveMap.id X x = x := by rfl

/-- Composition of non-expansive maps. -/
@[expose] def NonExpansiveMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    (g : NonExpansiveMap Y Z) (f : NonExpansiveMap X Y) : NonExpansiveMap X Z where
  toFun x := g (f x)
  nonExpansive' x y := (g.qdist_le (f x) (f y)).trans (f.qdist_le x y)

@[simp]
theorem NonExpansiveMap.comp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    (g : NonExpansiveMap Y Z) (f : NonExpansiveMap X Y) (x : X) :
    g.comp f x = g (f x) := by rfl

/-- Pointwise specialization partial order on `NonExpansiveMap X Y`:
`f ≤ g ↔ ∀ x, qdist (f x) (g x) = 0` (main.tex, line 123). -/
instance instPartialOrderNonExpansiveMap {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] : PartialOrder (NonExpansiveMap X Y) where
  le f g := ∀ x : X, qdist (f x) (g x) = 0
  le_refl f x := qdist_self (f x)
  le_trans f g h hfg hgh x := by
    have htri := qdist_triangle (f x) (g x) (h x)
    rw [hfg x, hgh x, add_zero] at htri
    exact nonpos_iff_eq_zero.mp htri
  le_antisymm f g hfg hgf :=
    NonExpansiveMap.ext fun x ↦ eq_of_qdist_eq_zero (hfg x) (hgf x)

@[simp, grind =]
theorem NonExpansiveMap.le_iff {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f g : NonExpansiveMap X Y} :
    f ≤ g ↔ ∀ x : X, qdist (f x) (g x) = 0 := Iff.rfl

/-- Composition of non-expansive maps is monotone in both arguments with respect to the hom-set
specialization order, making `QMet` a locally ordered category (main.tex, line 123). -/
theorem NonExpansiveMap.comp_mono {X : Type u} {Y : Type v} {Z : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] [QuasiMetricSpace Z]
    {g₁ g₂ : NonExpansiveMap Y Z} {f₁ f₂ : NonExpansiveMap X Y}
    (hg : g₁ ≤ g₂) (hf : f₁ ≤ f₂) :
    g₁.comp f₁ ≤ g₂.comp f₂ := by
  intro x
  have h1 : qdist (g₁ (f₁ x)) (g₁ (f₂ x)) = 0 :=
    nonpos_iff_eq_zero.mp ((g₁.qdist_le (f₁ x) (f₂ x)).trans (hf x).le)
  have h2 : qdist (g₁ (f₂ x)) (g₂ (f₂ x)) = 0 := hg (f₂ x)
  have htri := qdist_triangle (g₁ (f₁ x)) (g₁ (f₂ x)) (g₂ (f₂ x))
  rw [h1, h2, add_zero] at htri
  exact nonpos_iff_eq_zero.mp htri

/-- Bundled isometric equivalence between quasi-metric spaces. -/
structure QuasiMetricIso (X : Type u) (Y : Type v)
    [QuasiMetricSpace X] [QuasiMetricSpace Y] extends X ≃ Y where
  /-- Distance preservation `qdist (toFun x) (toFun y) = qdist x y`. -/
  map_qdist' : ∀ x y : X, qdist (toFun x) (toFun y) = qdist x y

instance instEquivLikeQuasiMetricIso (X : Type u) (Y : Type v)
    [QuasiMetricSpace X] [QuasiMetricSpace Y] :
    EquivLike (QuasiMetricIso X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr
    exact Equiv.ext (congrFun h)

@[simp]
theorem QuasiMetricIso.coe_toEquiv {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    ⇑e.toEquiv = ⇑e := by rfl

@[simp]
theorem QuasiMetricIso.map_qdist {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) (x y : X) :
    qdist (e x) (e y) = qdist x y := e.map_qdist' x y

theorem QuasiMetricIso.isIsometric {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    IsIsometric e := e.map_qdist

/-- Symmetric inverse of a `QuasiMetricIso`. -/
@[expose] def QuasiMetricIso.symm {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (e : QuasiMetricIso X Y) :
    QuasiMetricIso Y X where
  toEquiv := e.toEquiv.symm
  map_qdist' x y := by
    have h := e.map_qdist (e.toEquiv.symm x) (e.toEquiv.symm y)
    have hx : e (e.toEquiv.symm x) = x := e.toEquiv.apply_symm_apply x
    have hy : e (e.toEquiv.symm y) = y := e.toEquiv.apply_symm_apply y
    rw [hx, hy] at h
    exact h.symm

/-- Bundled object of the category `qMet` of quasi-metric spaces and non-expansive maps. -/
structure QMet : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Quasi-metric space structure on `carrier`. -/
  [str : QuasiMetricSpace carrier]

instance instQuasiMetricSpaceQMetCarrier (X : QMet.{u}) : QuasiMetricSpace X.carrier :=
  X.str

instance instCoeSortQMet : CoeSort QMet.{u} (Type u) := ⟨QMet.carrier⟩

/-- Construct an object of `QMet` from a type equipped with `QuasiMetricSpace`. -/
@[expose] def QMet.of (X : Type u) [QuasiMetricSpace X] : QMet.{u} := ⟨X⟩

@[simp]
theorem QMet.coe_of (X : Type u) [QuasiMetricSpace X] : (QMet.of X : Type u) = X := by rfl

/-- Category structure on `QMet` with `NonExpansiveMap` morphisms. -/
instance instCategoryQMet : Category.{u, u + 1} QMet.{u} where
  Hom X Y := NonExpansiveMap X Y
  id X := NonExpansiveMap.id X
  comp f g := g.comp f

/-- Cast a `QMet` morphism to its underlying `NonExpansiveMap`. -/
@[expose] def QMet.homToMap {X Y : QMet.{u}} (f : X ⟶ Y) : NonExpansiveMap X Y := f

/-- Package a `NonExpansiveMap` as a morphism in `QMet`. -/
@[expose] def QMet.ofHom {X Y : QMet.{u}} (f : NonExpansiveMap X Y) : X ⟶ Y := f

@[simp]
theorem QMet.homToMap_id (X : QMet.{u}) : QMet.homToMap (𝟙 X) = NonExpansiveMap.id X := by rfl

@[simp]
theorem QMet.homToMap_comp {X Y Z : QMet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    QMet.homToMap (f ≫ g) = (QMet.homToMap g).comp (QMet.homToMap f) := by rfl

@[simp]
theorem QMet.homToMap_ofHom {X Y : QMet.{u}} (f : NonExpansiveMap X Y) :
    QMet.homToMap (QMet.ofHom f) = f := by rfl

theorem QMet.homToMap_injective {X Y : QMet.{u}} :
    Function.Injective (QMet.homToMap (X := X) (Y := Y)) :=
  fun _ _ h ↦ h

theorem QMet.hom_ext {X Y : QMet.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, QMet.homToMap f x = QMet.homToMap g x) : f = g :=
  QMet.homToMap_injective (NonExpansiveMap.ext h)

/-- Two quasi-metric spaces connected by a `QuasiMetricIso` are isomorphic in `QMet`. -/
def QuasiMetricIso.toQMetIso {X Y : Type u} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (e : QuasiMetricIso X Y) : QMet.of X ≅ QMet.of Y where
  hom := QMet.ofHom ⟨e, e.isIsometric.isNonExpansive⟩
  inv := QMet.ofHom ⟨e.symm, e.symm.isIsometric.isNonExpansive⟩
  hom_inv_id := NonExpansiveMap.ext fun x ↦ e.toEquiv.symm_apply_apply x
  inv_hom_id := NonExpansiveMap.ext fun y ↦ e.toEquiv.apply_symm_apply y

/-- Example 2.1: `([0, ∞], d_R)` is isometric to the opposite
quasi-metric space `([0, ∞], d_L^op)` (`d_R(a, b) = d_L^op(a, b)`, main.tex line 114). -/
def ennrealROpIso : QuasiMetricIso ENNRealR (OpQuasiMetric ENNRealL) where
  toFun a := toOp ⟨a.val⟩
  invFun a := ⟨a.unop.val⟩
  left_inv a := by cases a; rfl
  right_inv a := by
    cases a with
    | mk u =>
      cases u
      rfl
  map_qdist' _ _ := rfl

/-- Underlying-order functor `QMet ⥤ PartOrd` sending each quasi-metric space `(X, d)` to its
specialization poset `(X, ⊑)` and each non-expansive map to the induced order-preserving map
(main.tex, line 123). -/
def specOrderFunctor : QMet.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of (SpecOrder X)
  map f := PartOrd.ofHom
    { toFun := fun x ↦ toSpec (QMet.homToMap f x.ofSpec)
      monotone' := fun _ _ hxy ↦ (QMet.homToMap f).nonExpansive.map_specLE hxy }
  map_id X := by
    ext x
    cases x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-! ### Power Space `([0, ∞]^X, ρ_X)` -/

/-- The supremum quasi-metric $\rho_X(\lambda, \mu) = \sup_{x \in X} (\mu(x) \ominus \lambda(x))$
on $[0, \infty]^X$ (main.tex, line 126). -/
@[expose] noncomputable def powerDist {X : Type u} (f g : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x : X, (g x - f x)

@[simp, grind =]
theorem powerDist_apply {X : Type u} (f g : X → ℝ≥0∞) :
    powerDist f g = ⨆ x : X, (g x - f x) := by rfl

/-- Carrier wrapper for the $X$-power `([0, ∞]^X, ρ_X)` of `([0, ∞], d_L)`. -/
structure PowerQMet (X : Type u) where
  /-- Underlying function `X → ℝ≥0∞`. -/
  toFun : X → ℝ≥0∞

instance instFunLikePowerQMet (X : Type u) : FunLike (PowerQMet X) X ℝ≥0∞ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem PowerQMet.ext {X : Type u} {f g : PowerQMet X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `(PowerQMet X, powerDist)` is a quasi-metric space (main.tex, lines 125–126). -/
noncomputable instance instQuasiMetricSpacePowerQMet (X : Type u) :
    QuasiMetricSpace (PowerQMet X) where
  qdist f g := powerDist f g
  qdist_self f := by simp [powerDist]
  qdist_triangle f g h := by
    simp only [powerDist_apply]
    refine iSup_le fun x ↦ ?_
    calc
      h x - f x ≤ (h x - g x) + (g x - f x) := tsub_le_tsub_add_tsub
      _ = (g x - f x) + (h x - g x) := add_comm _ _
      _ ≤ (⨆ y : X, (g y - f y)) + ⨆ y : X, (h y - g y) :=
        add_le_add (le_iSup (fun y : X ↦ g y - f y) x) (le_iSup (fun y : X ↦ h y - g y) x)
  eq_of_qdist_eq_zero {f g} hfg hgf := by
    simp only [powerDist_apply] at hfg hgf
    ext x
    have h₁ : g x - f x = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup (fun y : X ↦ g y - f y) x).trans (le_of_eq hfg))
    have h₂ : f x - g x = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup (fun y : X ↦ f y - g y) x).trans (le_of_eq hgf))
    exact le_antisymm (tsub_eq_zero_iff_le.mp h₂) (tsub_eq_zero_iff_le.mp h₁)

@[simp, grind =]
theorem qdist_powerQMet {X : Type u} (f g : PowerQMet X) :
    qdist f g = ⨆ x : X, (g x - f x) := by rfl

/-- Underlying specialization order of `([0, ∞]^X, ρ_X)`:
`λ ⊑ μ ↔ ∀ x, μ x ≤ λ x` (main.tex, line 126). -/
theorem specLE_powerQMet_iff {X : Type u} {f g : PowerQMet X} :
    specLE f g ↔ ∀ x : X, g x ≤ f x := by
  rw [specLE_iff, qdist_powerQMet, ← nonpos_iff_eq_zero, iSup_le_iff]
  simp [tsub_eq_zero_iff_le]

/-! ### Forward Cauchy Nets, Yoneda Limits, and Yoneda Completeness -/

/-- A preorder `D` is a *directed index set* (for a net) if it is nonempty and upward-directed
(`IsDirected D (· ≤ ·)`). -/
class IsDirectedIndex (D : Type v) [Preorder D] : Prop where
  /-- Index set is nonempty. -/
  nonempty : Nonempty D
  /-- Every two indices admit an upper bound. -/
  directed : ∀ i j : D, ∃ k : D, i ≤ k ∧ j ≤ k

instance instNonemptyOfIsDirectedIndex (D : Type v) [Preorder D] [h : IsDirectedIndex D] :
    Nonempty D := h.nonempty

instance instIsDirectedOfIsDirectedIndex (D : Type v) [Preorder D] [h : IsDirectedIndex D] :
    IsDirected D (· ≤ ·) := ⟨h.directed⟩

@[simp]
theorem isDirectedIndex_iff (D : Type v) [Preorder D] :
    IsDirectedIndex D ↔ Nonempty D ∧ IsDirected D (· ≤ ·) :=
  ⟨fun h ↦ ⟨h.nonempty, ⟨h.directed⟩⟩, fun ⟨hne, hdir⟩ ↦ ⟨hne, hdir.directed⟩⟩

/-- A net `x : D → X` in a quasi-metric space `(X, d)` is *forward Cauchy* if
$\inf_{i \in D} \sup_{k \ge j \ge i} d(x_j, x_k) = 0$ (main.tex, lines 130–131). -/
def IsForwardCauchy {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    (x : D → X) : Prop :=
  (⨅ i : D, ⨆ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), qdist (x j) (x k)) = 0

@[simp, grind =]
theorem isForwardCauchy_iff {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    {x : D → X} :
    IsForwardCauchy x ↔
      (⨅ i : D, ⨆ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), qdist (x j) (x k)) = 0 := Iff.rfl

/-- An element `b : X` is a *Yoneda limit* of a net `x : D → X` if for all `y : X`,
$d(b, y) = \inf_{i \in D} \sup_{j \ge i} d(x_j, y)$ (main.tex, lines 132–133). -/
def IsYonedaLimit {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    (x : D → X) (b : X) : Prop :=
  ∀ y : X, qdist b y = ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist (x j) y

@[simp, grind =]
theorem isYonedaLimit_iff {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    {x : D → X} {b : X} :
    IsYonedaLimit x b ↔ ∀ y : X, qdist b y = ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist (x j) y :=
  Iff.rfl

theorem IsYonedaLimit.qdist_eq {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    {x : D → X} {b : X} (hb : IsYonedaLimit x b) (y : X) :
    qdist b y = ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist (x j) y := hb y

/-- Uniqueness of Yoneda limits in a $T_0$ quasi-metric space. -/
theorem IsYonedaLimit.unique {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    {x : D → X} {b₁ b₂ : X} (hb₁ : IsYonedaLimit x b₁) (hb₂ : IsYonedaLimit x b₂) :
    b₁ = b₂ := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [hb₁.qdist_eq b₂, ← hb₂.qdist_eq b₂, qdist_self]
  · rw [hb₂.qdist_eq b₁, ← hb₁.qdist_eq b₁, qdist_self]

/-- Non-expansive maps carry forward Cauchy nets to forward Cauchy nets. -/
theorem IsForwardCauchy.map {X : Type u} {Y : Type w} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    {D : Type v} [Preorder D] {x : D → X} (hx : IsForwardCauchy x)
    {f : X → Y} (hf : IsNonExpansive f) :
    IsForwardCauchy (f ∘ x) := by
  rw [isForwardCauchy_iff, ← nonpos_iff_eq_zero, ← hx]
  refine iInf_mono fun i ↦ iSup₂_mono fun j _ ↦ iSup₂_mono fun k _ ↦ hf (x j) (x k)

/-- A quasi-metric space `(X, d)` is *Yoneda complete* if every forward Cauchy net `x : D → X`
indexed by a directed preorder `D : Type u` admits a Yoneda limit in `X` (main.tex, line 136). -/
def IsYonedaComplete (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X),
    IsForwardCauchy x → ∃ b : X, IsYonedaLimit x b

@[simp, grind =]
theorem isYonedaComplete_iff {X : Type u} [QuasiMetricSpace X] :
    IsYonedaComplete X ↔
      ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X),
        IsForwardCauchy x → ∃ b : X, IsYonedaLimit x b := Iff.rfl

theorem IsYonedaComplete.exists_limit {X : Type u} [QuasiMetricSpace X] (h : IsYonedaComplete X)
    {D : Type u} [Preorder D] [IsDirectedIndex D] (x : D → X) (hx : IsForwardCauchy x) :
    ∃ b : X, IsYonedaLimit x b := h x hx

/-- A non-expansive map `f : X → Y` is *Yoneda continuous* if it is non-expansive and preserves
Yoneda limits of forward Cauchy nets (main.tex, line 136). -/
def IsYonedaContinuous {X : Type u} {Y : Type w} [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (f : X → Y) : Prop :=
  IsNonExpansive f ∧
    ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X) (b : X),
      IsForwardCauchy x → IsYonedaLimit x b → IsYonedaLimit (f ∘ x) (f b)

@[simp, grind =]
theorem isYonedaContinuous_iff {X : Type u} {Y : Type w}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f : X → Y} :
    IsYonedaContinuous f ↔
      IsNonExpansive f ∧
        ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X) (b : X),
          IsForwardCauchy x → IsYonedaLimit x b → IsYonedaLimit (f ∘ x) (f b) := Iff.rfl

/-! ### Formal Balls `(B X, ⊑)` -/

/-- A *formal ball* of a quasi-metric space `(X, d)` is a pair `(x, r)` with center `x : X` and
finite nonnegative radius `r : ℝ≥0` ($r \in [0, \infty)$; main.tex, line 139). -/
@[ext]
structure FormalBall (X : Type u) where
  /-- Center $x \in X$ of the formal ball. -/
  center : X
  /-- Finite radius $r \in [0, \infty)$ of the formal ball. -/
  radius : ℝ≥0

/-- Partial order $\sqsubseteq$ on `FormalBall X` given by
$(x, r) \sqsubseteq (y, s) \iff d(x, y) + s \le r$ (equivalent to $d(x, y) \le r - s$ in
$\mathbb{R} \cup \{\infty\}$ since $r, s < \infty$; main.tex, lines 140–141). -/
instance instPartialOrderFormalBall {X : Type u} [QuasiMetricSpace X] :
    PartialOrder (FormalBall X) where
  le p q := qdist p.center q.center + (q.radius : ℝ≥0∞) ≤ (p.radius : ℝ≥0∞)
  le_refl p := by simp
  le_trans a b c hab hbc := by
    have htri : qdist a.center c.center + (c.radius : ℝ≥0∞) ≤
        qdist a.center b.center + (qdist b.center c.center + (c.radius : ℝ≥0∞)) := by
      rw [← add_assoc]
      exact add_le_add_left (qdist_triangle a.center b.center c.center) _
    exact htri.trans ((add_le_add_right hbc _).trans hab)
  le_antisymm a b hab hba := by
    have hr_le : b.radius ≤ a.radius := by
      have h : (b.radius : ℝ≥0∞) ≤ (a.radius : ℝ≥0∞) :=
        le_trans le_add_self hab
      exact_mod_cast h
    have hs_le : a.radius ≤ b.radius := by
      have h : (a.radius : ℝ≥0∞) ≤ (b.radius : ℝ≥0∞) :=
        le_trans le_add_self hba
      exact_mod_cast h
    have hr_eq : a.radius = b.radius := le_antisymm hs_le hr_le
    have hd_ab : qdist a.center b.center = 0 := by
      rw [hr_eq] at hab
      have hfin : ((b.radius : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have h0 : qdist a.center b.center + (b.radius : ℝ≥0∞) ≤ 0 + (b.radius : ℝ≥0∞) := by
        simpa using hab
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hfin).mp h0)
    have hd_ba : qdist b.center a.center = 0 := by
      rw [← hr_eq] at hba
      have hfin : ((a.radius : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have h0 : qdist b.center a.center + (a.radius : ℝ≥0∞) ≤ 0 + (a.radius : ℝ≥0∞) := by
        simpa using hba
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hfin).mp h0)
    exact FormalBall.ext (eq_of_qdist_eq_zero hd_ab hd_ba) hr_eq

@[simp, grind =]
theorem FormalBall.le_iff {X : Type u} [QuasiMetricSpace X] {p q : FormalBall X} :
    p ≤ q ↔ qdist p.center q.center + (q.radius : ℝ≥0∞) ≤ (p.radius : ℝ≥0∞) := Iff.rfl

/-- Real-subtraction form of the formal-ball order: `(x, r) ≤ (y, s)` iff `qdist x y` is finite and
`(qdist x y).toReal ≤ (r : ℝ) - (s : ℝ)` (main.tex, line 140). -/
theorem FormalBall.le_iff_real {X : Type u} [QuasiMetricSpace X] {p q : FormalBall X} :
    p ≤ q ↔ qdist p.center q.center < ⊤ ∧
      (qdist p.center q.center).toReal ≤ (p.radius : ℝ) - (q.radius : ℝ) := by
  rw [FormalBall.le_iff]
  constructor
  · intro h
    have hlt : qdist p.center q.center < ⊤ :=
      lt_of_le_of_lt (le_self_add.trans h) ENNReal.coe_lt_top
    refine ⟨hlt, ?_⟩
    have htoReal := ENNReal.toReal_mono ENNReal.coe_ne_top h
    rw [ENNReal.toReal_add hlt.ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.coe_toReal] at htoReal
    linarith
  · rintro ⟨hlt, hreal⟩
    have hle_real : (qdist p.center q.center).toReal + (q.radius : ℝ) ≤ (p.radius : ℝ) := by
      linarith
    have hofReal := ENNReal.ofReal_le_ofReal hle_real
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg q.radius.coe_nonneg,
      ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal] at hofReal
    exact hofReal

theorem FormalBall.radius_anti {X : Type u} [QuasiMetricSpace X] {p q : FormalBall X}
    (h : p ≤ q) : q.radius ≤ p.radius := by
  have h' : (q.radius : ℝ≥0∞) ≤ (p.radius : ℝ≥0∞) :=
    le_add_self.trans h
  exact_mod_cast h'

end Papers.arxiv_2410_04674
