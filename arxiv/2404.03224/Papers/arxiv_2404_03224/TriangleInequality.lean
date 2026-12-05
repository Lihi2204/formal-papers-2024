module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott and Gioele Zardini,
"Diagrammatic Negative Information", arXiv:2404.03224 (v2), https://arxiv.org/abs/2404.03224.
Original paper copyright (c) 2024 V. Abbott, G. Zardini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Enriched.LocallyPreordered
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_03224.Nategory
public import Papers.arxiv_2404_03224.PreorderNorphism
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Triangle Inequality, Generalized Inexact Composition, and Derived Nategories

This module formalizes the diagrammatic derivation of norphisms from categorical triangle
inequalities (all declarations reside in `namespace Papers.«arxiv-2404.03224»`, proved under
standard Lean axioms):

1. **Subadditive cost structures** (`SubadditiveLength`, `SubadditiveLength.zero_le_len_id`,
   `SubadditiveLength.len_comp_comp_le`): categorical length functions valued in an ordered
   commutative additive group `G` satisfying `len (f ≫ g) ≤ len f + len g`.
2. **Diagrammatic rearrangement on hom-set functions** (`exactValCompLeft`, `exactValCompRight`,
   `le_iff_comp_element`, `exactValCompRight_len_le`, `exactValCompLeft_len_le`): left and right
   precomposition on `(a ⟶ c) → G`, global-element pointwise characterization, and rearranged
   triangle inequalities with `WithInitial.identHom` factorizations.
3. **Negated cost and `G`-valued inexact composition** (`negLen`, `inexactNegLenRight`,
   `inexactNegLenLeft`, `inexactNegLenRight_le_exactValCompRight`,
   `inexactNegLenLeft_le_exactValCompLeft`): generalized `G`-valued equivariance inequalities and
   `WithInitial.identHom` factorizations.
4. **Monotone postcomposition into `Bool` and derived nategories** (`comp_orderHom_le`,
   `orderHom_comp_inexactNegLenRight_le`, `orderHom_comp_inexactNegLenLeft_le`, `geNegThreshold`,
   `gtNegThreshold`, `TriangleNategoryCat`, `StrictTriangleNategoryCat`): transport along
   `θ : G →o Bool`, threshold-shift identities, and non-strict (`L.len h ≤ μ`) and strict
   (`L.len h < μ`) derived nategories.
5. **Multi-object `ℝ`-valued detour benchmark** (`RealDetourCat`, `realDetourLength`): strict
   triangle inequality, non-trivial ban/compatibility propagation, and strict left and right
   inexactness on distinct real locations `0`, `3`, and `1`.
6. **Caption sign-discrepancy counterexamples** (`not_monotone_leNegThreshold`,
   `not_equiv_right_leNegThreshold`): witnesses that `(≤ -μ)` is non-monotone on `ℝ` and fails
   right equivariance on `RealDetourCat`.

## Source correspondence

Formalizes Section 4 and Section 4.1 of `arXiv:2404.03224v2`:
- `fig:triangle`: `SubadditiveLength`, `exactValCompLeft`, `exactValCompRight`,
  `le_iff_comp_element`, `exactValCompRight_len_le`, `exactValCompLeft_len_le`,
  `exactValCompRight_len_identHom_comp`, `exactValCompLeft_len_identHom_comp`.
- `fig:inexact-R`: `negLen`, `inexactNegLenRight`, `inexactNegLenLeft`,
  `inexactNegLenRight_le_exactValCompRight`, `inexactNegLenLeft_le_exactValCompLeft`,
  `inexactNegLenRight_identHom_comp`, `inexactNegLenLeft_identHom_comp` (using the general
  codomain `g : b ⟶ c` matching `C(a, c) → ℝ`).
- `fig:inexact-2`: `comp_orderHom_le`, `orderHom_comp_inexactNegLenRight_le`,
  `orderHom_comp_inexactNegLenLeft_le`, `geNegThreshold`, `gtNegThreshold`,
  `geNegThreshold_comp_inexactNegLenRight`, `geNegThreshold_comp_inexactNegLenLeft`,
  `gtNegThreshold_comp_inexactNegLenRight`, `gtNegThreshold_comp_inexactNegLenLeft`,
  `TriangleNategoryCat`, `StrictTriangleNategoryCat`, `RealDetourCat`, `realDetourLength`.
-/

public section

universe w v u

namespace Papers.arxiv_2404_03224

open CategoryTheory

/-! ### 1. Subadditive Cost and Length Structures -/

section SubadditiveLength

/-- A subadditive cost or length assignment on a category `C` valued in an ordered commutative
additive group `G`, satisfying `len (f ≫ g) ≤ len f + len g`. -/
structure SubadditiveLength (C : Type u) [Category.{v} C] (G : Type w)
    [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] where
  /-- Length or cost assigned to a morphism `f : a ⟶ b`. -/
  len : ∀ {a b : C}, (a ⟶ b) → G
  /-- Categorical triangle inequality: `len (f ≫ g) ≤ len f + len g`. -/
  triangle : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), len (f ≫ g) ≤ len f + len g

variable {C : Type u} [Category.{v} C] {G : Type w}
  [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Every identity morphism in a category with a `SubadditiveLength` has nonnegative length. -/
theorem SubadditiveLength.zero_le_len_id (L : SubadditiveLength C G) (a : C) :
    0 ≤ L.len (𝟙 a) := by
  have h := L.triangle (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  simpa using add_le_add_left h (-L.len (𝟙 a))

/-- Three-step triangle inequality for a composite `f ≫ g ≫ h`. -/
theorem SubadditiveLength.len_comp_comp_le (L : SubadditiveLength C G) {a b c d : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    L.len (f ≫ g ≫ h) ≤ L.len f + L.len g + L.len h :=
  (L.triangle f (g ≫ h)).trans
    ((add_le_add_right (L.triangle g h) (L.len f)).trans_eq (add_assoc _ _ _).symm)

end SubadditiveLength

/-! ### 2. Diagrammatic Rearrangement on Hom-Set Functions -/

section ExactValComp

variable {C : Type u} [Category.{v} C]

/-- Exact left precomposition of `f : a ⟶ b` with `φ : (a ⟶ c) → G`, sending `g ↦ φ (f ≫ g)`. -/
def exactValCompLeft {G : Type w} {a b c : C} (f : a ⟶ b) (φ : (a ⟶ c) → G) : (b ⟶ c) → G :=
  fun g ↦ φ (f ≫ g)

/-- Unfolding equation for `exactValCompLeft`. -/
theorem exactValCompLeft_def {G : Type w} {a b c : C} (f : a ⟶ b) (φ : (a ⟶ c) → G) :
    exactValCompLeft f φ = fun g ↦ φ (f ≫ g) := (rfl)

@[simp, grind =]
theorem exactValCompLeft_apply {G : Type w} {a b c : C} (f : a ⟶ b) (φ : (a ⟶ c) → G)
    (g : b ⟶ c) : exactValCompLeft f φ g = φ (f ≫ g) := (rfl)

/-- Exact right precomposition of `φ : (a ⟶ c) → G` with `g : b ⟶ c`, sending `f ↦ φ (f ≫ g)`. -/
def exactValCompRight {G : Type w} {a b c : C} (φ : (a ⟶ c) → G) (g : b ⟶ c) : (a ⟶ b) → G :=
  fun f ↦ φ (f ≫ g)

/-- Unfolding equation for `exactValCompRight`. -/
theorem exactValCompRight_def {G : Type w} {a b c : C} (φ : (a ⟶ c) → G) (g : b ⟶ c) :
    exactValCompRight φ g = fun f ↦ φ (f ≫ g) := (rfl)

@[simp, grind =]
theorem exactValCompRight_apply {G : Type w} {a b c : C} (φ : (a ⟶ c) → G) (g : b ⟶ c)
    (f : a ⟶ b) : exactValCompRight φ g f = φ (f ≫ g) := (rfl)

/-- Left precomposition with `𝟙 a` acts as the identity on `G`-valued hom-set functions. -/
@[simp, grind =]
theorem exactValCompLeft_id {G : Type w} {a c : C} (φ : (a ⟶ c) → G) :
    exactValCompLeft (𝟙 a) φ = φ := by
  funext g; simp

/-- Right precomposition with `𝟙 c` acts as the identity on `G`-valued hom-set functions. -/
@[simp, grind =]
theorem exactValCompRight_id {G : Type w} {a c : C} (φ : (a ⟶ c) → G) :
    exactValCompRight φ (𝟙 c) = φ := by
  funext f; simp

/-- Contravariant functoriality of `exactValCompLeft` along a composite `f₁ ≫ f₂`. -/
@[grind =]
theorem exactValCompLeft_comp {G : Type w} {a b c d : C} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (φ : (a ⟶ d) → G) :
    exactValCompLeft (f₁ ≫ f₂) φ = exactValCompLeft f₂ (exactValCompLeft f₁ φ) := by
  funext g; simp [Category.assoc]

/-- Contravariant functoriality of `exactValCompRight` along a composite `g₁ ≫ g₂`. -/
@[grind =]
theorem exactValCompRight_comp {G : Type w} {a b c d : C} (φ : (a ⟶ d) → G)
    (g₁ : b ⟶ c) (g₂ : c ⟶ d) :
    exactValCompRight φ (g₁ ≫ g₂) = exactValCompRight (exactValCompRight φ g₂) g₁ := by
  funext f; simp [Category.assoc]

/-- Bimodule commutativity: `exactValCompLeft` and `exactValCompRight` commute on `G`-valued
hom-set functions. -/
theorem exactValCompRight_exactValCompLeft {G : Type w} {a b c d : C} (f : a ⟶ b)
    (φ : (a ⟶ d) → G) (h : c ⟶ d) :
    exactValCompRight (exactValCompLeft f φ) h = exactValCompLeft f (exactValCompRight φ h) := by
  funext g; simp [Category.assoc]

/-- `exactValCompLeft` is monotone with respect to the pointwise order on hom-set functions. -/
theorem exactValCompLeft_mono {G : Type w} [Preorder G] {a b c : C} (f : a ⟶ b)
    {φ₁ φ₂ : (a ⟶ c) → G} (h : φ₁ ≤ φ₂) :
    exactValCompLeft f φ₁ ≤ exactValCompLeft f φ₂ :=
  fun g ↦ h (f ≫ g)

/-- `exactValCompRight` is monotone with respect to the pointwise order on hom-set functions. -/
theorem exactValCompRight_mono {G : Type w} [Preorder G] {a b c : C} (g : b ⟶ c)
    {φ₁ φ₂ : (a ⟶ c) → G} (h : φ₁ ≤ φ₂) :
    exactValCompRight φ₁ g ≤ exactValCompRight φ₂ g :=
  fun f ↦ h (f ≫ g)

/-- Pointwise inequality `φ ≤ ψ` on `(a ⟶ b) → G` holds iff `φ ∘ x ≤ ψ ∘ x` holds for every
global element `x : PUnit → (a ⟶ b)`. -/
theorem le_iff_comp_element {G : Type w} [Preorder G] {a b : C} (φ ψ : (a ⟶ b) → G) :
    φ ≤ ψ ↔ ∀ x : PUnit → (a ⟶ b), φ ∘ x ≤ ψ ∘ x :=
  ⟨fun h x u ↦ h (x u), fun h f ↦ h (fun _ ↦ f) PUnit.unit⟩

variable {G : Type w} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Right-rearranged triangle inequality on `(a ⟶ b) → G`. -/
theorem exactValCompRight_len_le (L : SubadditiveLength C G) {a b c : C} (g : b ⟶ c) :
    exactValCompRight (L.len (a := a) (b := c)) g ≤ fun f ↦ L.len f + L.len g :=
  fun f ↦ L.triangle f g

/-- Left-rearranged triangle inequality on `(b ⟶ c) → G`. -/
theorem exactValCompLeft_len_le (L : SubadditiveLength C G) {a b c : C} (f : a ⟶ b) :
    exactValCompLeft f (L.len (a := a) (b := c)) ≤ fun g ↦ L.len f + L.len g :=
  fun g ↦ L.triangle f g

section

attribute [local instance 1001] Preorder.smallCategory

/-- Diagrammatic factorization of `exactValCompRight_len_le` in `WithInitial ((a ⟶ b) → G)`. -/
theorem exactValCompRight_len_identHom_comp (L : SubadditiveLength C G) {a b c : C} (g : b ⟶ c) :
    WithInitial.identHom (exactValCompRight (L.len (a := a) (b := c)) g) ≫
        WithInitial.incl.map (homOfLE (exactValCompRight_len_le L g)) =
      WithInitial.identHom (fun f : a ⟶ b ↦ L.len f + L.len g) :=
  WithInitial.identHom_comp_homOfLE (exactValCompRight_len_le L g)

/-- Diagrammatic factorization of `exactValCompLeft_len_le` in `WithInitial ((b ⟶ c) → G)`. -/
theorem exactValCompLeft_len_identHom_comp (L : SubadditiveLength C G) {a b c : C} (f : a ⟶ b) :
    WithInitial.identHom (exactValCompLeft f (L.len (a := a) (b := c))) ≫
        WithInitial.incl.map (homOfLE (exactValCompLeft_len_le L f)) =
      WithInitial.identHom (fun g : b ⟶ c ↦ L.len f + L.len g) :=
  WithInitial.identHom_comp_homOfLE (exactValCompLeft_len_le L f)

end

end ExactValComp

/-! ### 3. Negated Cost and Generalized `G`-Valued Inexact Composition -/

section NegatedCostInexact

variable {C : Type u} [Category.{v} C] {G : Type w}
  [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Negated length function `f ↦ -L.len f` on the hom-set `a ⟶ b`. -/
def negLen (L : SubadditiveLength C G) (a b : C) : (a ⟶ b) → G := fun f ↦ -L.len f

/-- Unfolding equation for `negLen`. -/
theorem negLen_def (L : SubadditiveLength C G) (a b : C) :
    negLen L a b = fun f ↦ -L.len f := (rfl)

@[simp, grind =]
theorem negLen_apply (L : SubadditiveLength C G) (a b : C) (f : a ⟶ b) :
    negLen L a b f = -L.len f := (rfl)

/-- Generalized `G`-valued right inexact composition `f ↦ -L.len f - L.len g`. -/
def inexactNegLenRight (L : SubadditiveLength C G) (a : C) {b c : C} (g : b ⟶ c) : (a ⟶ b) → G :=
  fun f ↦ -L.len f - L.len g

/-- Unfolding equation for `inexactNegLenRight`. -/
theorem inexactNegLenRight_def (L : SubadditiveLength C G) (a : C) {b c : C} (g : b ⟶ c) :
    inexactNegLenRight L a g = fun f ↦ -L.len f - L.len g := (rfl)

@[simp, grind =]
theorem inexactNegLenRight_apply (L : SubadditiveLength C G) (a : C) {b c : C}
    (g : b ⟶ c) (f : a ⟶ b) : inexactNegLenRight L a g f = -L.len f - L.len g := (rfl)

/-- Generalized `G`-valued left inexact composition `g ↦ -L.len g - L.len f`. -/
def inexactNegLenLeft (L : SubadditiveLength C G) {a b : C} (f : a ⟶ b) (c : C) : (b ⟶ c) → G :=
  fun g ↦ -L.len g - L.len f

/-- Unfolding equation for `inexactNegLenLeft`. -/
theorem inexactNegLenLeft_def (L : SubadditiveLength C G) {a b : C} (f : a ⟶ b) (c : C) :
    inexactNegLenLeft L f c = fun g ↦ -L.len g - L.len f := (rfl)

@[simp, grind =]
theorem inexactNegLenLeft_apply (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) (g : b ⟶ c) : inexactNegLenLeft L f c g = -L.len g - L.len f := (rfl)

/-- Generalized `G`-valued right equivariance inequality on `(a ⟶ b) → G`. -/
theorem inexactNegLenRight_le_exactValCompRight (L : SubadditiveLength C G) (a : C)
    {b c : C} (g : b ⟶ c) :
    inexactNegLenRight L a g ≤ exactValCompRight (negLen L a c) g := by
  intro f
  have h := neg_le_neg (L.triangle f g)
  rw [neg_add] at h
  simpa [inexactNegLenRight_apply, exactValCompRight_apply, negLen_apply, sub_eq_add_neg] using h

/-- Generalized `G`-valued left equivariance inequality on `(b ⟶ c) → G`. -/
theorem inexactNegLenLeft_le_exactValCompLeft (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) :
    inexactNegLenLeft L f c ≤ exactValCompLeft f (negLen L a c) := by
  intro g
  have h := neg_le_neg (L.triangle f g)
  rw [neg_add, add_comm] at h
  simpa [inexactNegLenLeft_apply, exactValCompLeft_apply, negLen_apply, sub_eq_add_neg] using h

section

attribute [local instance 1001] Preorder.smallCategory

/-- Diagrammatic factorization of `inexactNegLenRight_le_exactValCompRight` in
`WithInitial ((a ⟶ b) → G)`. -/
theorem inexactNegLenRight_identHom_comp (L : SubadditiveLength C G) (a : C)
    {b c : C} (g : b ⟶ c) :
    WithInitial.identHom (inexactNegLenRight L a g) ≫
        WithInitial.incl.map (homOfLE (inexactNegLenRight_le_exactValCompRight L a g)) =
      WithInitial.identHom (exactValCompRight (negLen L a c) g) :=
  WithInitial.identHom_comp_homOfLE (inexactNegLenRight_le_exactValCompRight L a g)

/-- Diagrammatic factorization of `inexactNegLenLeft_le_exactValCompLeft` in
`WithInitial ((b ⟶ c) → G)`. -/
theorem inexactNegLenLeft_identHom_comp (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) :
    WithInitial.identHom (inexactNegLenLeft L f c) ≫
        WithInitial.incl.map (homOfLE (inexactNegLenLeft_le_exactValCompLeft L f c)) =
      WithInitial.identHom (exactValCompLeft f (negLen L a c)) :=
  WithInitial.identHom_comp_homOfLE (inexactNegLenLeft_le_exactValCompLeft L f c)

end

end NegatedCostInexact

/-! ### 4. Monotone Postcomposition into `Bool` and Derived Nategories -/

section MonotoneThresholdsAndNategories

variable {C : Type u} [Category.{v} C]

/-- Postcomposition with any monotone map `θ : G →o Bool` preserves pointwise inequalities. -/
theorem comp_orderHom_le {G : Type w} [Preorder G] {a b : C} (θ : G →o Bool)
    {φ₁ φ₂ : (a ⟶ b) → G} (h : φ₁ ≤ φ₂) :
    (fun f ↦ θ (φ₁ f)) ≤ (fun f ↦ θ (φ₂ f)) :=
  fun f ↦ θ.monotone (h f)

variable {G : Type w} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Monotone postcomposition of `inexactNegLenRight L a g` by `θ : G →o Bool` yields right
Boolean equivariance against `exactNorCompRight`. -/
theorem orderHom_comp_inexactNegLenRight_le (L : SubadditiveLength C G) (a : C)
    {b c : C} (g : b ⟶ c) (θ : G →o Bool) :
    (fun f ↦ θ (inexactNegLenRight L a g f)) ≤
      exactNorCompRight (fun h ↦ θ (negLen L a c h)) g :=
  comp_orderHom_le θ (inexactNegLenRight_le_exactValCompRight L a g)

/-- Monotone postcomposition of `inexactNegLenLeft L f c` by `θ : G →o Bool` yields left
Boolean equivariance against `exactNorCompLeft`. -/
theorem orderHom_comp_inexactNegLenLeft_le (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) (θ : G →o Bool) :
    (fun g ↦ θ (inexactNegLenLeft L f c g)) ≤
      exactNorCompLeft f (fun h ↦ θ (negLen L a c h)) :=
  comp_orderHom_le θ (inexactNegLenLeft_le_exactValCompLeft L f c)

/-- Canonical monotone threshold morphism `H →o Bool` sending `x ↦ decide (-μ ≤ x)`. Composing with
`negLen` bans morphisms of length `≤ μ`. -/
noncomputable def geNegThreshold {H : Type w} [Neg H] [Preorder H] (μ : H) : H →o Bool where
  toFun x := @decide (-μ ≤ x) (Classical.propDecidable _)
  monotone' _ _ hxy :=
    Bool.le_iff_imp.mpr fun hx ↦
      @decide_eq_true _ (Classical.propDecidable _)
        (le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hx) hxy)

/-- Unfolding equation for `geNegThreshold`. -/
theorem geNegThreshold_def {H : Type w} [Neg H] [Preorder H] (μ : H) :
    geNegThreshold μ =
      ⟨fun x ↦ @decide (-μ ≤ x) (Classical.propDecidable _),
        fun _ _ hxy ↦ Bool.le_iff_imp.mpr fun hx ↦
          @decide_eq_true _ (Classical.propDecidable _)
            (le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hx) hxy)⟩ := (rfl)

@[simp, grind =]
theorem geNegThreshold_apply_eq_true_iff {H : Type w} [Neg H] [Preorder H] (μ x : H) :
    geNegThreshold μ x = true ↔ -μ ≤ x :=
  @decide_eq_true_iff (-μ ≤ x) (Classical.propDecidable _)

@[simp, grind =]
theorem geNegThreshold_apply_eq_false_iff {H : Type w} [Neg H] [Preorder H] (μ x : H) :
    geNegThreshold μ x = false ↔ ¬ (-μ ≤ x) :=
  @decide_eq_false_iff_not (-μ ≤ x) (Classical.propDecidable _)

/-- Evaluating `geNegThreshold μ` on `negLen L a b h` returns `true` iff `L.len h ≤ μ`. -/
@[grind =]
theorem geNegThreshold_negLen_eq_true_iff (L : SubadditiveLength C G) {a b : C}
    (μ : G) (h : a ⟶ b) : geNegThreshold μ (negLen L a b h) = true ↔ L.len h ≤ μ := by
  simp

/-- Canonical strict monotone threshold morphism `H →o Bool` sending `x ↦ decide (-μ < x)`.
Composing with `negLen` bans morphisms of length `< μ`. -/
noncomputable def gtNegThreshold {H : Type w} [Neg H] [Preorder H] (μ : H) : H →o Bool where
  toFun x := @decide (-μ < x) (Classical.propDecidable _)
  monotone' _ _ hxy :=
    Bool.le_iff_imp.mpr fun hx ↦
      @decide_eq_true _ (Classical.propDecidable _)
        (lt_of_lt_of_le (@of_decide_eq_true _ (Classical.propDecidable _) hx) hxy)

/-- Unfolding equation for `gtNegThreshold`. -/
theorem gtNegThreshold_def {H : Type w} [Neg H] [Preorder H] (μ : H) :
    gtNegThreshold μ =
      ⟨fun x ↦ @decide (-μ < x) (Classical.propDecidable _),
        fun _ _ hxy ↦ Bool.le_iff_imp.mpr fun hx ↦
          @decide_eq_true _ (Classical.propDecidable _)
            (lt_of_lt_of_le (@of_decide_eq_true _ (Classical.propDecidable _) hx) hxy)⟩ := (rfl)

@[simp, grind =]
theorem gtNegThreshold_apply_eq_true_iff {H : Type w} [Neg H] [Preorder H] (μ x : H) :
    gtNegThreshold μ x = true ↔ -μ < x :=
  @decide_eq_true_iff (-μ < x) (Classical.propDecidable _)

@[simp, grind =]
theorem gtNegThreshold_apply_eq_false_iff {H : Type w} [Neg H] [Preorder H] (μ x : H) :
    gtNegThreshold μ x = false ↔ ¬ (-μ < x) :=
  @decide_eq_false_iff_not (-μ < x) (Classical.propDecidable _)

/-- Evaluating `gtNegThreshold μ` on `negLen L a b h` returns `true` iff `L.len h < μ`. -/
@[grind =]
theorem gtNegThreshold_negLen_eq_true_iff (L : SubadditiveLength C G) {a b : C}
    (μ : G) (h : a ⟶ b) : gtNegThreshold μ (negLen L a b h) = true ↔ L.len h < μ := by
  simp

/-- Right threshold-shift identity for `geNegThreshold`: shifts `μ` to `μ - L.len g`. -/
theorem geNegThreshold_comp_inexactNegLenRight (L : SubadditiveLength C G) (a : C)
    {b c : C} (g : b ⟶ c) (μ : G) :
    (fun f ↦ geNegThreshold μ (inexactNegLenRight L a g f)) =
      (fun f ↦ geNegThreshold (μ - L.len g) (negLen L a b f)) := by
  funext f; apply Bool.eq_iff_iff.mpr
  simp only [geNegThreshold_apply_eq_true_iff, inexactNegLenRight_apply, negLen_apply]
  rw [le_sub_iff_add_le, neg_sub, sub_eq_add_neg, add_comm (-μ)]

/-- Left threshold-shift identity for `geNegThreshold`: shifts `μ` to `μ - L.len f`. -/
theorem geNegThreshold_comp_inexactNegLenLeft (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) (μ : G) :
    (fun g ↦ geNegThreshold μ (inexactNegLenLeft L f c g)) =
      (fun g ↦ geNegThreshold (μ - L.len f) (negLen L b c g)) := by
  funext g; apply Bool.eq_iff_iff.mpr
  simp only [geNegThreshold_apply_eq_true_iff, inexactNegLenLeft_apply, negLen_apply]
  rw [le_sub_iff_add_le, neg_sub, sub_eq_add_neg, add_comm (-μ)]

/-- Right threshold-shift identity for `gtNegThreshold`: shifts strict `μ` to `μ - L.len g`. -/
theorem gtNegThreshold_comp_inexactNegLenRight (L : SubadditiveLength C G) (a : C)
    {b c : C} (g : b ⟶ c) (μ : G) :
    (fun f ↦ gtNegThreshold μ (inexactNegLenRight L a g f)) =
      (fun f ↦ gtNegThreshold (μ - L.len g) (negLen L a b f)) := by
  funext f; apply Bool.eq_iff_iff.mpr
  simp only [gtNegThreshold_apply_eq_true_iff, inexactNegLenRight_apply, negLen_apply]
  rw [lt_sub_iff_add_lt, neg_sub, sub_eq_add_neg, add_comm (-μ)]

/-- Left threshold-shift identity for `gtNegThreshold`: shifts strict `μ` to `μ - L.len f`. -/
theorem gtNegThreshold_comp_inexactNegLenLeft (L : SubadditiveLength C G) {a b : C}
    (f : a ⟶ b) (c : C) (μ : G) :
    (fun g ↦ gtNegThreshold μ (inexactNegLenLeft L f c g)) =
      (fun g ↦ gtNegThreshold (μ - L.len f) (negLen L b c g)) := by
  funext g; apply Bool.eq_iff_iff.mpr
  simp only [gtNegThreshold_apply_eq_true_iff, inexactNegLenLeft_apply, negLen_apply]
  rw [lt_sub_iff_add_lt, neg_sub, sub_eq_add_neg, add_comm (-μ)]

/-- Type wrapper equipping `C` with the derived non-strict triangle-inequality `Nategory`
structure from `L : SubadditiveLength C G`, where `μ : G` bans morphisms `h` with `L.len h ≤ μ`. -/
structure TriangleNategoryCat (_L : SubadditiveLength C G) : Type u where
  /-- Views an object of `C` as an object of `TriangleNategoryCat L`. -/
  of ::
  /-- Underlying object in `C`. -/
  as : C

/-- `TriangleNategoryCat L` inherits the category structure of `C`. -/
instance instCategoryTriangleNategoryCat (L : SubadditiveLength C G) :
    Category.{v} (TriangleNategoryCat L) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Canonical `Nategory` structure on `TriangleNategoryCat L` derived by postcomposing the
`G`-valued equivariance inequalities with `geNegThreshold`. -/
noncomputable instance instNategoryTriangleNategoryCat (L : SubadditiveLength C G) :
    Nategory.{w} (TriangleNategoryCat L) where
  Nom _ _ := G
  incompat {a b} μ h := geNegThreshold μ (negLen L a.as b.as h)
  norCompLeft {a b _} f μ := μ - L.len (a := a.as) (b := b.as) f
  norCompRight {_ b c} μ g := μ - L.len (a := b.as) (b := c.as) g
  equiv_left {a b c} f μ g hg := by
    have hle := orderHom_comp_inexactNegLenLeft_le L (a := a.as) (b := b.as) f c.as
      (geNegThreshold μ)
    rw [geNegThreshold_comp_inexactNegLenLeft] at hle
    exact Bool.le_iff_imp.mp (hle g) hg
  equiv_right {a b c} μ g f hf := by
    have hle := orderHom_comp_inexactNegLenRight_le L a.as (b := b.as) (c := c.as) g
      (geNegThreshold μ)
    rw [geNegThreshold_comp_inexactNegLenRight] at hle
    exact Bool.le_iff_imp.mp (hle f) hf

@[simp, grind =]
theorem triangleNategoryCat_incompat_apply (L : SubadditiveLength C G)
    {a b : TriangleNategoryCat L} (μ : G) (h : a ⟶ b) :
    Nategory.incompat (C := TriangleNategoryCat L) μ h =
      geNegThreshold μ (negLen L a.as b.as h) := (rfl)

/-- In `TriangleNategoryCat L`, norphism `μ : G` bans `h` iff `L.len h ≤ μ`. -/
@[grind =]
theorem triangleNategoryCat_incompat_eq_true_iff (L : SubadditiveLength C G)
    {a b : TriangleNategoryCat L} (μ : G) (h : a ⟶ b) :
    Nategory.incompat (C := TriangleNategoryCat L) μ h = true ↔
      L.len (a := a.as) (b := b.as) h ≤ μ := by
  simp

@[simp, grind =]
theorem triangleNategoryCat_norCompLeft (L : SubadditiveLength C G)
    {a b c : TriangleNategoryCat L} (f : a ⟶ b) (μ : G) :
    Nategory.norCompLeft (C := TriangleNategoryCat L) (c := c) f μ =
      μ - L.len (a := a.as) (b := b.as) f := (rfl)

@[simp, grind =]
theorem triangleNategoryCat_norCompRight (L : SubadditiveLength C G)
    {a b c : TriangleNategoryCat L} (μ : G) (g : b ⟶ c) :
    Nategory.norCompRight (C := TriangleNategoryCat L) (a := a) μ g =
      μ - L.len (a := b.as) (b := c.as) g := (rfl)

/-- Type wrapper equipping `C` with the strict lower-bound `Nategory` structure from
`L : SubadditiveLength C G`, where `μ : G` bans morphisms `h` with `L.len h < μ`, matching
admissible-heuristic pruning. -/
structure StrictTriangleNategoryCat (_L : SubadditiveLength C G) : Type u where
  /-- Views an object of `C` as an object of `StrictTriangleNategoryCat L`. -/
  of ::
  /-- Underlying object in `C`. -/
  as : C

/-- `StrictTriangleNategoryCat L` inherits the category structure of `C`. -/
instance instCategoryStrictTriangleNategoryCat (L : SubadditiveLength C G) :
    Category.{v} (StrictTriangleNategoryCat L) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Canonical `Nategory` structure on `StrictTriangleNategoryCat L` derived by postcomposing the
`G`-valued equivariance inequalities with `gtNegThreshold`. -/
noncomputable instance instNategoryStrictTriangleNategoryCat (L : SubadditiveLength C G) :
    Nategory.{w} (StrictTriangleNategoryCat L) where
  Nom _ _ := G
  incompat {a b} μ h := gtNegThreshold μ (negLen L a.as b.as h)
  norCompLeft {a b _} f μ := μ - L.len (a := a.as) (b := b.as) f
  norCompRight {_ b c} μ g := μ - L.len (a := b.as) (b := c.as) g
  equiv_left {a b c} f μ g hg := by
    have hle := orderHom_comp_inexactNegLenLeft_le L (a := a.as) (b := b.as) f c.as
      (gtNegThreshold μ)
    rw [gtNegThreshold_comp_inexactNegLenLeft] at hle
    exact Bool.le_iff_imp.mp (hle g) hg
  equiv_right {a b c} μ g f hf := by
    have hle := orderHom_comp_inexactNegLenRight_le L a.as (b := b.as) (c := c.as) g
      (gtNegThreshold μ)
    rw [gtNegThreshold_comp_inexactNegLenRight] at hle
    exact Bool.le_iff_imp.mp (hle f) hf

@[simp, grind =]
theorem strictTriangleNategoryCat_incompat_apply (L : SubadditiveLength C G)
    {a b : StrictTriangleNategoryCat L} (μ : G) (h : a ⟶ b) :
    Nategory.incompat (C := StrictTriangleNategoryCat L) μ h =
      gtNegThreshold μ (negLen L a.as b.as h) := (rfl)

/-- In `StrictTriangleNategoryCat L`, norphism `μ : G` bans `h` iff `L.len h < μ`. -/
@[grind =]
theorem strictTriangleNategoryCat_incompat_eq_true_iff (L : SubadditiveLength C G)
    {a b : StrictTriangleNategoryCat L} (μ : G) (h : a ⟶ b) :
    Nategory.incompat (C := StrictTriangleNategoryCat L) μ h = true ↔
      L.len (a := a.as) (b := b.as) h < μ := by
  simp

@[simp, grind =]
theorem strictTriangleNategoryCat_norCompLeft (L : SubadditiveLength C G)
    {a b c : StrictTriangleNategoryCat L} (f : a ⟶ b) (μ : G) :
    Nategory.norCompLeft (C := StrictTriangleNategoryCat L) (c := c) f μ =
      μ - L.len (a := a.as) (b := b.as) f := (rfl)

@[simp, grind =]
theorem strictTriangleNategoryCat_norCompRight (L : SubadditiveLength C G)
    {a b c : StrictTriangleNategoryCat L} (μ : G) (g : b ⟶ c) :
    Nategory.norCompRight (C := StrictTriangleNategoryCat L) (a := a) μ g =
      μ - L.len (a := b.as) (b := c.as) g := (rfl)

end MonotoneThresholdsAndNategories

/-! ### 5. Concrete Multi-Object `ℝ`-Valued Detour Benchmark -/

section RealDetourBenchmark

/-- Multi-object category whose objects are real locations `ℝ` and whose morphisms `a ⟶ b` are
nonnegative detour slacks `s : NNReal`, composed by addition. -/
structure RealDetourCat : Type where
  /-- Views a real coordinate as an object of `RealDetourCat`. -/
  of ::
  /-- Underlying real coordinate. -/
  val : ℝ

/-- Category structure on `RealDetourCat` with hom-type `NNReal`, identity `0`, and additive
composition `s₁ + s₂`. -/
instance instCategoryRealDetourCat : Category.{0} RealDetourCat where
  Hom _ _ := NNReal
  id _ := (0 : NNReal)
  comp s₁ s₂ := s₁ + s₂
  id_comp s := zero_add s
  comp_id s := add_zero s
  assoc s₁ s₂ s₃ := add_assoc s₁ s₂ s₃

@[simp, grind =]
theorem RealDetourCat.coe_comp {a b c : RealDetourCat} (s₁ : a ⟶ b) (s₂ : b ⟶ c) :
    ((s₁ ≫ s₂ : NNReal) : ℝ) = ((s₁ : NNReal) : ℝ) + ((s₂ : NNReal) : ℝ) :=
  NNReal.coe_add s₁ s₂

/-- Euclidean detour length on `RealDetourCat`: `len (s : a ⟶ b) = |b.val - a.val| + (s : ℝ)`. -/
def realDetourLength : SubadditiveLength RealDetourCat ℝ where
  len {a b} (s : a ⟶ b) := |b.val - a.val| + ((s : NNReal) : ℝ)
  triangle {a b c} (s₁ : a ⟶ b) (s₂ : b ⟶ c) := by
    have habs : |c.val - a.val| ≤ |c.val - b.val| + |b.val - a.val| :=
      abs_sub_le c.val b.val a.val
    rw [RealDetourCat.coe_comp]
    linarith

@[simp, grind =]
theorem realDetourLength_len_apply {a b : RealDetourCat} (s : a ⟶ b) :
    realDetourLength.len s = |b.val - a.val| + ((s : NNReal) : ℝ) := (rfl)

/-- Strict triangle inequality witness on distinct objects `0`, `3`, and `1` of `RealDetourCat`:
`L(0 ≫ 0) = 1 < 3 + 2 = L(0) + L(0)`. -/
theorem realDetourLength_strict_triangle :
    let a := RealDetourCat.of 0
    let b := RealDetourCat.of 3
    let c := RealDetourCat.of 1
    let f : a ⟶ b := (0 : NNReal)
    let g : b ⟶ c := (0 : NNReal)
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      realDetourLength.len (f ≫ g) = 1 ∧ realDetourLength.len f = 3 ∧
      realDetourLength.len g = 2 ∧
      realDetourLength.len (f ≫ g) < realDetourLength.len f + realDetourLength.len g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg RealDetourCat.val h; norm_num at this
  · intro h; have := congrArg RealDetourCat.val h; norm_num at this
  · intro h; have := congrArg RealDetourCat.val h; norm_num at this
  · simp
  · simp
  · simp; norm_num
  · simp; norm_num

/-- Non-trivial ban and compatibility witness in `TriangleNategoryCat realDetourLength` on
`0 ⟶ 3 ⟶ 1` with `μ = 6` and `g = (0 : 3 ⟶ 1)`: `norCompRight 6 g = 4` bans `(0 : 0 ⟶ 3)` of
length `3 ≤ 4` while leaving `(2 : 0 ⟶ 3)` of length `5 ≰ 4` unbanned. -/
theorem realDetour_ban_and_compat_benchmark :
    let a : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 0⟩
    let b : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 3⟩
    let c : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 1⟩
    let f₀ : a ⟶ b := (0 : NNReal)
    let f₂ : a ⟶ b := (2 : NNReal)
    let g : b ⟶ c := (0 : NNReal)
    Nategory.norCompRight (C := TriangleNategoryCat realDetourLength) (a := a) (6 : ℝ) g =
        (4 : ℝ) ∧
      Nategory.incompat (C := TriangleNategoryCat realDetourLength)
          (Nategory.norCompRight (C := TriangleNategoryCat realDetourLength) (a := a) (6 : ℝ) g)
          f₀ = true ∧
      Nategory.incompat (C := TriangleNategoryCat realDetourLength)
          (Nategory.norCompRight (C := TriangleNategoryCat realDetourLength) (a := a) (6 : ℝ) g)
          f₂ = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num

/-- Right strict-inexactness witness in `TriangleNategoryCat realDetourLength` for `μ = 2` and
`g = (0 : 3 ⟶ 1)`: `curriedIncompat (norCompRight 2 g) < exactNorCompRight (curriedIncompat 2) g`,
separated at `f = (0 : 0 ⟶ 3)`. -/
theorem realDetour_curriedIncompat_norCompRight_lt :
    let a : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 0⟩
    let b : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 3⟩
    let c : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 1⟩
    let g : b ⟶ c := (0 : NNReal)
    curriedIncompat
        (Nategory.norCompRight (C := TriangleNategoryCat realDetourLength) (a := a) (2 : ℝ) g) <
      exactNorCompRight
        (curriedIncompat (C := TriangleNategoryCat realDetourLength) (a := a) (b := c) (2 : ℝ))
        g := by
  intro a b c g
  let f : a ⟶ b := (0 : NNReal)
  refine lt_of_le_of_ne (curriedIncompat_norCompRight_le (2 : ℝ) g) fun heq ↦ ?_
  have hval := congrFun heq f
  have hlhs : curriedIncompat (Nategory.norCompRight (C := TriangleNategoryCat realDetourLength)
      (a := a) (2 : ℝ) g) f = false := by
    simp [a, b, c, f, g]; norm_num
  have hrhs : exactNorCompRight
      (curriedIncompat (C := TriangleNategoryCat realDetourLength) (a := a) (b := c) (2 : ℝ))
      g f = true := by
    simp only [exactNorCompRight_apply, curriedIncompat_apply, triangleNategoryCat_incompat_apply,
      negLen_apply, realDetourLength_len_apply, geNegThreshold_apply_eq_true_iff, neg_le_neg_iff]
    change |((1 : ℝ) - 0)| + (((0 : NNReal) + 0 : NNReal) : ℝ) ≤ 2
    norm_num
  rw [hlhs, hrhs] at hval
  exact Bool.false_ne_true hval

/-- Left strict-inexactness witness in `TriangleNategoryCat realDetourLength` for `μ = 2` and
`f = (0 : 0 ⟶ 3)`: `curriedIncompat (norCompLeft f 2) < exactNorCompLeft f (curriedIncompat 2)`,
separated at `g = (0 : 3 ⟶ 1)`. -/
theorem realDetour_curriedIncompat_norCompLeft_lt :
    let a : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 0⟩
    let b : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 3⟩
    let c : TriangleNategoryCat realDetourLength := ⟨RealDetourCat.of 1⟩
    let f : a ⟶ b := (0 : NNReal)
    curriedIncompat
        (Nategory.norCompLeft (C := TriangleNategoryCat realDetourLength) (c := c) f (2 : ℝ)) <
      exactNorCompLeft f
        (curriedIncompat (C := TriangleNategoryCat realDetourLength)
          (a := a) (b := c) (2 : ℝ)) := by
  intro a b c f
  let g : b ⟶ c := (0 : NNReal)
  refine lt_of_le_of_ne (curriedIncompat_norCompLeft_le f (2 : ℝ)) fun heq ↦ ?_
  have hval := congrFun heq g
  have hlhs : curriedIncompat (Nategory.norCompLeft (C := TriangleNategoryCat realDetourLength)
      (c := c) f (2 : ℝ)) g = false := by
    simp [a, b, c, f, g]; norm_num
  have hrhs : exactNorCompLeft f
      (curriedIncompat (C := TriangleNategoryCat realDetourLength) (a := a) (b := c) (2 : ℝ))
      g = true := by
    simp only [exactNorCompLeft_apply, curriedIncompat_apply, triangleNategoryCat_incompat_apply,
      negLen_apply, realDetourLength_len_apply, geNegThreshold_apply_eq_true_iff, neg_le_neg_iff]
    change |((1 : ℝ) - 0)| + (((0 : NNReal) + 0 : NNReal) : ℝ) ≤ 2
    norm_num
  rw [hlhs, hrhs] at hval
  exact Bool.false_ne_true hval

end RealDetourBenchmark

/-! ### 6. Reversed-Threshold Sign-Discrepancy Counterexamples -/

section SignDiscrepancyCounterexamples

/-- The reversed threshold predicate `x ↦ decide (x ≤ -μ)` on `ℝ` is not monotonic non-decreasing
for any `μ : ℝ`, evaluating to `true` at `-μ` and to `false` at `-μ + 1`. -/
theorem not_monotone_leNegThreshold (μ : ℝ) :
    ¬ Monotone (fun x : ℝ ↦ @decide (x ≤ -μ) (Classical.propDecidable _)) := by
  intro hmono
  have hle := hmono (show (-μ : ℝ) ≤ -μ + 1 by linarith)
  have htrue : @decide ((-μ : ℝ) ≤ -μ) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) (le_refl (-μ))
  have hcontra : (-μ + 1 : ℝ) ≤ -μ :=
    @of_decide_eq_true _ (Classical.propDecidable _) (Bool.le_iff_imp.mp hle htrue)
  linarith

/-- Replacing `geNegThreshold` (`≥ -μ`) with `x ↦ decide (x ≤ -μ)` fails right equivariance on
`RealDetourCat` with `realDetourLength` and threshold shift `μ ↦ μ - L.len g`. -/
theorem not_equiv_right_leNegThreshold :
    ¬ ∀ {a b c : RealDetourCat} (μ : ℝ) (g : b ⟶ c) (f : a ⟶ b),
        @decide (negLen realDetourLength a b f ≤ -(μ - realDetourLength.len g))
            (Classical.propDecidable _) = true →
          @decide (negLen realDetourLength a c (f ≫ g) ≤ -μ)
            (Classical.propDecidable _) = true := by
  intro hequiv
  let a := RealDetourCat.of 0
  let b := RealDetourCat.of 3
  let c := RealDetourCat.of 1
  let f : a ⟶ b := (0 : NNReal)
  let g : b ⟶ c := (0 : NNReal)
  have hprem :
      @decide (negLen realDetourLength a b f ≤ -((5 : ℝ) - realDetourLength.len g))
          (Classical.propDecidable _) = true := by
    apply @decide_eq_true _ (Classical.propDecidable _)
    simp [a, b, c, f, g]; norm_num
  have hconcl : (-realDetourLength.len (f ≫ g) : ℝ) ≤ -(5 : ℝ) :=
    @of_decide_eq_true _ (Classical.propDecidable _) (hequiv (5 : ℝ) g f hprem)
  rw [realDetourLength_len_apply] at hconcl
  change -(|(1 : ℝ) - 0| + (((0 : NNReal) + 0 : NNReal) : ℝ)) ≤ -5 at hconcl
  norm_num at hconcl

end SignDiscrepancyCounterexamples

end Papers.arxiv_2404_03224
