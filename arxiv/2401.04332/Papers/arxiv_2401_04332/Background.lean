module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin,
   "Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital
   Images", arXiv:2401.04332 (v1), https://arxiv.org/abs/2401.04332v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04332.Defs
public import PaperLib.AlgebraicTopology.PersistentHomology.Landscape
public import PaperLib.AlgebraicTopology.PersistentHomology.StarFiltration

/-!
# Multiparameter Persistence Categories, Extended Pseudometrics, and Stability

Background categories, extended pseudometrics, multiparameter homological stability, and star
filtrations for Jiaxing He, Bingzhe Hou, Tieru Wu, and Yue Xin, *Mix-GENEO: A Flexible Filtration
for Multiparameter Persistent Homology Detects Digital Images* (`arXiv:2401.04332v1`), formalized
under standard Lean axioms.

## Main declarations

- `MultiparameterFiltration`, `MultiparameterModule`, `multiparameterHomologyFunctor`: categories
  `Top^{K^n}` and `M^{K^n}` (`KParam = ℕ`, `ℤ`, `ℝ`) and singular homology functor `H`.
- `IsExtendedPseudometric`, `IsExtendedMetric`: extended (pseudo)metric laws in `ℝ≥0∞`, proved for
  `diagInterleavingDist`, `multiparameterLandscapeSupDist`, and `multiparameterLandscapeDist ⊤`.
- `sublevelHom`, `sublevelHomToNatTrans`, `filtrationSupNorm`, `homeomorphFiltrationDist`,
  `IsHomologyStableAt`, `IsHomologyStable`: sublevel maps `hom(γ^X, γ^Y)`, supremum norm `‖γ‖`,
  homeomorphism filtration pseudometric `d_∞`, and homological stability.
- `diagInterleavingDist_isHomologyStable`,
  `multiparameterLandscapeDist_top_le_diagInterleavingDist`,
  `multiparameterLandscapeDist_top_isHomologyStable`: homological stability of `d_I`, `d_λ^{(∞)}`.
- `lowerStar`, `upperStar`, `lowerStarBirthTime`, `lowerStarPrefix`, `upperStarPrefix`: lower-star
  and upper-star partitions, unique extremal vertices, birth times, and sorted filtrations.

## Source correspondence

- `sn-article_Mix.tex` (`arXiv:2401.04332v1`), Section 2
  ("Background", lines 258–386):
  - Lines 262–303 (incl. Example 1, lines 278–283): `MultiparameterFiltration`,
    `MultiparameterModule`, `multiparameterFiltration_map_trans`,
    `multiparameterFiltration_naturality`, `multiparameterModule_map_trans`,
    `multiparameterModule_naturality`, `multiparameterHomologyFunctor`,
    `multiparameterHomologyFunctor_map_id`, `multiparameterHomologyFunctor_map_comp`,
    `multiparameterHomologyFunctor_naturality`,
    `multiparameterHomologyFunctor_map_comp_transition`,
    `multiparameterHomologyFunctor_obj_sublevelFiltration`,
    `multiparameterHomologyFunctor_map_sublevelHomeomorphIso_hom_inv`.
  - Lines 305–310: `IsExtendedPseudometric`, `isExtendedPseudometric_iff_unconditional`,
    `IsExtendedMetric`, `diagInterleavingDist_isExtendedPseudometric`,
    `multiparameterLandscapeSupDist_isExtendedPseudometric`,
    `multiparameterLandscapeDist_top_isExtendedPseudometric`.
  - Lines 312–335: `sublevelHom`, `sublevelHomToNatTrans`, `filtrationSupNorm`,
    `filtrationSupNorm_of_isEmpty`, `filtrationSupNorm_eq_ofReal_ciSup`,
    `homeomorphFiltrationDist`, `homeomorphFiltrationDist_self`, `homeomorphFiltrationDist_symm`,
    `homeomorphFiltrationDist_triangle`, `homeomorphFiltrationDist_isExtendedPseudometric`,
    `IsHomologyStableAt`, `IsHomologyStable`.
  - Lines 349–351 (Theorem 1): `diagInterleavingDist_isHomologyStableAt`,
    `diagInterleavingDist_isHomologyStable`.
  - Lines 368–373 (Theorem 2): `multiparameterLandscapeSupDist_le_diagInterleavingDist`,
    `multiparameterLandscapeDist_top_le_diagInterleavingDist`,
    `multiparameterLandscapeDist_top_isHomologyStable`.
  - Lines 375–385 (Definition 3): `vertexStar`, `lowerStar`, `upperStar`, `lowerStar_partition`,
    `upperStar_partition`, `existsUnique_mem_lowerStar`, `existsUnique_mem_upperStar`,
    `lowerStarBirthTime`, `lowerStarBirthTime_eq_of_mem_lowerStar`, `lowerStarPrefix`,
    `upperStarPrefix`, `lowerStarPrefixDiagram`, `upperStarPrefixDiagram`,
    `lowerStarPrefix_filtration`, `upperStarPrefix_filtration`.

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2401_04332
open scoped NNReal ENNReal
open CategoryTheory PaperLib PaperLib.CategoryTheory
universe u v

/-! ### Categories `Top^{K^n}`, `M^{K^n}`, and singular homology functor -/

/-- Category `Top^{K^n}` of `n`-parameter topological filtrations `(X, π)` indexed by the product
preorder `Fin n → KParam` (specializing to `KParam = ℕ`, `ℤ`, and `ℝ`). -/
abbrev MultiparameterFiltration (KParam : Type v) [Preorder KParam] (n : ℕ) :=
  Preorder.Diagram (Fin n → KParam) TopCat.{u}
/-- Category `M^{K^n}` of `n`-parameter persistence `R`-modules `(M, τ)` indexed by the product
preorder `Fin n → KParam` (specializing to `KParam = ℕ`, `ℤ`, and `ℝ`). -/
abbrev MultiparameterModule (KParam : Type v) [Preorder KParam] (n : ℕ) (R : Type u) [Ring R] :=
  Preorder.Diagram (Fin n → KParam) (ModuleCat.{u} R)

section MultiparameterCategories
variable {KParam : Type v} [Preorder KParam] {n : ℕ} {R : Type u} [Ring R]
attribute [-instance] CategoryTheory.pi in
/-- Transition-map commutativity `π_{a,c} = π_{a,b} ≫ π_{b,c}` in `MultiparameterFiltration`. -/
theorem multiparameterFiltration_map_trans (X : MultiparameterFiltration.{u, v} KParam n)
    {a b c : Fin n → KParam} (hab : a ≤ b) (hbc : b ≤ c) :
    X.map (homOfLE (hab.trans hbc)) = X.map (homOfLE hab) ≫ X.map (homOfLE hbc) := by
  rw [← X.map_comp, homOfLE_comp]
attribute [-instance] CategoryTheory.pi in
/-- Naturality square `π_{a,b} ≫ f_b = f_a ≫ π̃_{a,b}` in `MultiparameterFiltration`. -/
theorem multiparameterFiltration_naturality {X Y : MultiparameterFiltration.{u, v} KParam n}
    (f : X ⟶ Y) {a b : Fin n → KParam} (hab : a ≤ b) :
    X.map (homOfLE hab) ≫ f.app b = f.app a ≫ Y.map (homOfLE hab) := f.naturality (homOfLE hab)
attribute [-instance] CategoryTheory.pi in
/-- Transition-map commutativity `τ_{a,c} = τ_{a,b} ≫ τ_{b,c}` in `MultiparameterModule`. -/
theorem multiparameterModule_map_trans (M : MultiparameterModule KParam n R)
    {a b c : Fin n → KParam} (hab : a ≤ b) (hbc : b ≤ c) :
    M.map (homOfLE (hab.trans hbc)) = M.map (homOfLE hab) ≫ M.map (homOfLE hbc) := by
  rw [← M.map_comp, homOfLE_comp]
attribute [-instance] CategoryTheory.pi in
/-- Naturality square `τ_{a,b} ≫ h_b = h_a ≫ τ̃_{a,b}` in `MultiparameterModule`. -/
theorem multiparameterModule_naturality {M N : MultiparameterModule KParam n R} (h : M ⟶ N)
    {a b : Fin n → KParam} (hab : a ≤ b) :
    M.map (homOfLE hab) ≫ h.app b = h.app a ≫ N.map (homOfLE hab) := h.naturality (homOfLE hab)
end MultiparameterCategories

attribute [-instance] CategoryTheory.pi in
/-- Degree-`m` singular homology functor `H : Top^{K^n} ⥤ M^{K^n}` with coefficients in `R`,
defined by right-whiskering singular homology along `Fin n → KParam`. -/
@[expose] noncomputable def multiparameterHomologyFunctor (KParam : Type v) [Preorder KParam]
    (n : ℕ) (R : Type u) [Ring R] (m : ℕ) :
    MultiparameterFiltration.{u, v} KParam n ⥤ MultiparameterModule KParam n R :=
  (Functor.whiskeringRight (Fin n → KParam) TopCat.{u} (ModuleCat.{u} R)).obj
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R))
attribute [-instance] CategoryTheory.pi in
lemma multiparameterHomologyFunctor_def (KParam : Type v) [Preorder KParam] (n : ℕ)
    (R : Type u) [Ring R] (m : ℕ) :
    multiparameterHomologyFunctor.{u, v} KParam n R m =
      (Functor.whiskeringRight (Fin n → KParam) TopCat.{u} (ModuleCat.{u} R)).obj
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
          (ModuleCat.of R R)) := by rfl

section HomologyFunctorLaws
variable (KParam : Type v) [Preorder KParam] (n : ℕ) (R : Type u) [Ring R] (m : ℕ)

attribute [-instance] CategoryTheory.pi in
@[simp, grind =] lemma multiparameterHomologyFunctor_obj_obj
    (X : MultiparameterFiltration.{u, v} KParam n) (a : Fin n → KParam) :
    ((multiparameterHomologyFunctor KParam n R m).obj X).obj a =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj
        (X.obj a) := by rfl
attribute [-instance] CategoryTheory.pi in
@[simp] lemma multiparameterHomologyFunctor_obj_map
    (X : MultiparameterFiltration.{u, v} KParam n) {a b : Fin n → KParam} (hab : a ⟶ b) :
    ((multiparameterHomologyFunctor KParam n R m).obj X).map hab =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
        (X.map hab) := by rfl
attribute [-instance] CategoryTheory.pi in
@[simp, grind =] lemma multiparameterHomologyFunctor_map_app
    {X Y : MultiparameterFiltration.{u, v} KParam n} (f : X ⟶ Y) (a : Fin n → KParam) :
    ((multiparameterHomologyFunctor KParam n R m).map f).app a =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
        (f.app a) := by rfl
/-- Identity functoriality `𝟙_* = 𝟙` of `multiparameterHomologyFunctor`. -/
theorem multiparameterHomologyFunctor_map_id (X : MultiparameterFiltration.{u, v} KParam n) :
    (multiparameterHomologyFunctor KParam n R m).map (𝟙 X) =
      𝟙 ((multiparameterHomologyFunctor KParam n R m).obj X) :=
  (multiparameterHomologyFunctor KParam n R m).map_id X
/-- Composition functoriality `(f ≫ g)_* = f_* ≫ g_*` of `multiparameterHomologyFunctor`. -/
theorem multiparameterHomologyFunctor_map_comp {X Y Z : MultiparameterFiltration.{u, v} KParam n}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (multiparameterHomologyFunctor KParam n R m).map (f ≫ g) =
      (multiparameterHomologyFunctor KParam n R m).map f ≫
        (multiparameterHomologyFunctor KParam n R m).map g :=
  (multiparameterHomologyFunctor KParam n R m).map_comp f g
attribute [-instance] CategoryTheory.pi in
/-- Naturality `f_{a,*} ≫ π̃_{a,b,*} = π_{a,b,*} ≫ f_{b,*}` of induced homology morphisms. -/
theorem multiparameterHomologyFunctor_naturality {X Y : MultiparameterFiltration.{u, v} KParam n}
    (f : X ⟶ Y) {a b : Fin n → KParam} (hab : a ≤ b) :
    ((multiparameterHomologyFunctor KParam n R m).map f).app a ≫
        ((multiparameterHomologyFunctor KParam n R m).obj Y).map (homOfLE hab) =
      ((multiparameterHomologyFunctor KParam n R m).obj X).map (homOfLE hab) ≫
        ((multiparameterHomologyFunctor KParam n R m).map f).app b :=
  (((multiparameterHomologyFunctor KParam n R m).map f).naturality (homOfLE hab)).symm
attribute [-instance] CategoryTheory.pi in
/-- Functoriality `(f_a ≫ π̃_{a,b})_* = f_{a,*} ≫ π̃_{a,b,*}` along transition maps. -/
theorem multiparameterHomologyFunctor_map_comp_transition
    {X Y : MultiparameterFiltration.{u, v} KParam n} (f : X ⟶ Y) {a b : Fin n → KParam}
    (hab : a ≤ b) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
        (f.app a ≫ Y.map (homOfLE hab)) =
      ((multiparameterHomologyFunctor KParam n R m).map f).app a ≫
        ((multiparameterHomologyFunctor KParam n R m).obj Y).map (homOfLE hab) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
    (ModuleCat.of R R)).map_comp (f.app a) (Y.map (homOfLE hab))
/-- On sublevel filtrations `𝒮(γ)`, `multiparameterHomologyFunctor` agrees with
`sublevelPersistenceModule`. -/
@[simp] theorem multiparameterHomologyFunctor_obj_sublevelFiltration {X : Type u}
    [TopologicalSpace X] (γ : X → Fin n → KParam) :
    (multiparameterHomologyFunctor KParam n R m).obj (sublevelFiltration γ) =
      sublevelPersistenceModule R m γ := by rfl
attribute [-instance] CategoryTheory.pi in
/-- Induced homology isomorphism on homeomorphic sublevel filtrations: `(sublevelHomeomorphIso)`
maps to mutual inverses in `MultiparameterModule`. -/
theorem multiparameterHomologyFunctor_map_sublevelHomeomorphIso_hom_inv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (γ : X → Fin n → KParam) (ι : X ≃ₜ Y) :
    (multiparameterHomologyFunctor KParam n R m).map (sublevelHomeomorphIso γ ι).hom ≫
      (multiparameterHomologyFunctor KParam n R m).map (sublevelHomeomorphIso γ ι).inv =
        𝟙 (sublevelPersistenceModule R m γ) := by
  rw [← (multiparameterHomologyFunctor KParam n R m).map_comp, Iso.hom_inv_id,
    (multiparameterHomologyFunctor KParam n R m).map_id]; rfl
end HomologyFunctorLaws
/-! ### Extended pseudometrics and extended metrics -/
section ExtendedPseudometrics
/-- An extended pseudometric on `α` is a `[0, ∞]`-valued distance satisfying zero self-distance,
symmetry, and the triangle inequality whenever `d x y < ⊤` and `d y z < ⊤`. -/
def IsExtendedPseudometric {α : Type*} (d : α → α → ℝ≥0∞) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x y < ⊤ → d y z < ⊤ → d x z ≤ d x y + d y z
lemma isExtendedPseudometric_def {α : Type*} (d : α → α → ℝ≥0∞) :
    IsExtendedPseudometric d = ((∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x y < ⊤ → d y z < ⊤ → d x z ≤ d x y + d y z) := by rfl
@[simp, grind =] lemma isExtendedPseudometric_iff {α : Type*} {d : α → α → ℝ≥0∞} :
    IsExtendedPseudometric d ↔ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x y < ⊤ → d y z < ⊤ → d x z ≤ d x y + d y z := by rfl
/-- Self-distance vanishes for any `IsExtendedPseudometric`. -/
theorem IsExtendedPseudometric.self {α : Type*} {d : α → α → ℝ≥0∞}
    (hd : IsExtendedPseudometric d) (x : α) : d x x = 0 := hd.1 x
/-- Symmetry holds for any `IsExtendedPseudometric`. -/
theorem IsExtendedPseudometric.symm {α : Type*} {d : α → α → ℝ≥0∞}
    (hd : IsExtendedPseudometric d) (x y : α) : d x y = d y x := hd.2.1 x y
/-- Unconditional triangle inequality in `ℝ≥0∞` for any `IsExtendedPseudometric`. -/
theorem IsExtendedPseudometric.triangle {α : Type*} {d : α → α → ℝ≥0∞}
    (hd : IsExtendedPseudometric d) (x y z : α) : d x z ≤ d x y + d y z := by
  by_cases hxy : d x y = ⊤; · simp [hxy]
  by_cases hyz : d y z = ⊤; · simp [hyz]
  exact hd.2.2 x y z (lt_top_iff_ne_top.mpr hxy) (lt_top_iff_ne_top.mpr hyz)
/-- Equivalence of `IsExtendedPseudometric` with the unconditional triangle inequality. -/
theorem isExtendedPseudometric_iff_unconditional {α : Type*} {d : α → α → ℝ≥0∞} :
    IsExtendedPseudometric d ↔
      (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z :=
  ⟨fun hd ↦ ⟨hd.self, hd.symm, hd.triangle⟩,
    fun ⟨h0, hsymm, htri⟩ ↦ ⟨h0, hsymm, fun x y z _ _ ↦ htri x y z⟩⟩
/-- An extended metric on `α` is an extended pseudometric satisfying `d x y ≠ 0` for `x ≠ y`. -/
def IsExtendedMetric {α : Type*} (d : α → α → ℝ≥0∞) : Prop :=
  IsExtendedPseudometric d ∧ ∀ x y, x ≠ y → d x y ≠ 0
lemma isExtendedMetric_def {α : Type*} (d : α → α → ℝ≥0∞) :
    IsExtendedMetric d = (IsExtendedPseudometric d ∧ ∀ x y, x ≠ y → d x y ≠ 0) := by rfl
@[simp, grind =] lemma isExtendedMetric_iff {α : Type*} {d : α → α → ℝ≥0∞} :
    IsExtendedMetric d ↔ IsExtendedPseudometric d ∧ ∀ x y, x ≠ y → d x y ≠ 0 := by rfl
/-- Separation property `d x y = 0 → x = y` of an `IsExtendedMetric`. -/
theorem IsExtendedMetric.eq_of_dist_eq_zero {α : Type*} {d : α → α → ℝ≥0∞}
    (hd : IsExtendedMetric d) {x y : α} (h0 : d x y = 0) : x = y :=
  by_contra fun hne ↦ hd.2 x y hne h0
/-- Every `EMetricSpace` distance `edist` satisfies `IsExtendedMetric`. -/
theorem edist_isExtendedMetric (α : Type*) [EMetricSpace α] : IsExtendedMetric (@edist α _) :=
  ⟨isExtendedPseudometric_iff_unconditional.mpr ⟨edist_self, edist_comm, edist_triangle⟩,
    fun _ _ hne h0 ↦ hne (edist_eq_zero.mp h0)⟩
/-- Diagonal interleaving distance `d_I` on `MultiparameterModule ℝ n R` is an extended
pseudometric. -/
theorem diagInterleavingDist_isExtendedPseudometric (R : Type u) [Ring R] (n : ℕ) :
    IsExtendedPseudometric (diagInterleavingDist (ι := Fin n) (C := ModuleCat.{u} R)) :=
  isExtendedPseudometric_iff_unconditional.mpr ⟨diagInterleavingDist_self,
    fun M N ↦ interleavingDist_comm _ _ M N, fun L M N ↦ interleavingDist_triangle _ _ L M N⟩
/-- Supremum landscape distance on `MultiparameterModule ℝ n R` is an extended pseudometric. -/
theorem multiparameterLandscapeSupDist_isExtendedPseudometric (R : Type u) [Ring R] (n : ℕ) :
    IsExtendedPseudometric (multiparameterLandscapeSupDist (K := R) (ι := Fin n)) :=
  isExtendedPseudometric_iff_unconditional.mpr ⟨multiparameterLandscapeSupDist_self,
    multiparameterLandscapeSupDist_comm, multiparameterLandscapeSupDist_triangle⟩
/-- Over a division ring `K`, `d_λ^{(∞)}` on `MultiparameterModule ℝ n K` is an extended
pseudometric. -/
theorem multiparameterLandscapeDist_top_isExtendedPseudometric (K : Type u) [DivisionRing K]
    (n : ℕ) : IsExtendedPseudometric (multiparameterLandscapeDist (K := K) (n := n) ⊤) := by
  have heq : multiparameterLandscapeDist (K := K) (n := n) ⊤ =
      multiparameterLandscapeSupDist (K := K) (ι := Fin n) := by
    ext M N; exact multiparameterLandscapeDist_top_eq_supDist M N
  exact heq ▸ multiparameterLandscapeSupDist_isExtendedPseudometric K n
end ExtendedPseudometrics

/-! ### Sublevel morphisms, filtration supremum norm, and `d_∞` -/

section SublevelHom
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Set `hom(γ^X, γ^Y)` of continuous maps `f : C(X, Y)` satisfying `γ^Y (f p) ≤ γ^X p`. -/
def sublevelHom (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) : Set C(X, Y) :=
  {f | ∀ p : X, γY (f p) ≤ γX p}
lemma sublevelHom_def (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) :
    sublevelHom γX γY = {f | ∀ p : X, γY (f p) ≤ γX p} := by rfl
@[simp, grind =] lemma mem_sublevelHom_iff {γX : X → Fin n → ℝ} {γY : Y → Fin n → ℝ}
    {f : C(X, Y)} : f ∈ sublevelHom γX γY ↔ ∀ p : X, γY (f p) ≤ γX p := by rfl
attribute [-instance] CategoryTheory.pi in
/-- Natural transformation `𝒮(γ^X) ⟶ 𝒮(γ^Y)` induced by `f ∈ sublevelHom γX γY`. -/
def sublevelHomToNatTrans {γX : X → Fin n → ℝ} {γY : Y → Fin n → ℝ} (f : C(X, Y))
    (hf : f ∈ sublevelHom γX γY) : sublevelFiltration γX ⟶ sublevelFiltration γY where
  app t := TopCat.ofHom ⟨fun x ↦ ⟨f x.1, (hf x.1).trans x.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  naturality {_ _} _ := by ext x; exact Subtype.ext rfl
attribute [-instance] CategoryTheory.pi in
@[simp, grind =] lemma sublevelHomToNatTrans_app_apply_coe {γX : X → Fin n → ℝ}
    {γY : Y → Fin n → ℝ} (f : C(X, Y)) (hf : f ∈ sublevelHom γX γY) (t : Fin n → ℝ)
    (x : {p : X | γX p ≤ t}) :
    Subtype.val ((sublevelHomToNatTrans f hf).app t x) = f x.1 := by rfl
end SublevelHom

section FiltrationSupNorm
variable {X : Type u} {n : ℕ}

/-- Extended supremum norm `‖γ‖ = sup_{p ∈ X} ‖γ(p)‖_∞ ∈ [0, ∞]` of `γ : X → Fin n → ℝ`. -/
noncomputable def filtrationSupNorm (γ : X → Fin n → ℝ) : ℝ≥0∞ := ⨆ p : X, ENNReal.ofReal ‖γ p‖
lemma filtrationSupNorm_def (γ : X → Fin n → ℝ) :
    filtrationSupNorm γ = ⨆ p : X, ENNReal.ofReal ‖γ p‖ := by rfl
/-- On an empty space `X`, `filtrationSupNorm γ = 0`. -/
@[simp] theorem filtrationSupNorm_of_isEmpty [IsEmpty X] (γ : X → Fin n → ℝ) :
    filtrationSupNorm γ = 0 := by simp [filtrationSupNorm_def]
/-- On a nonempty space `X` where `p ↦ ‖γ p‖` is bounded above, `filtrationSupNorm γ` equals
`ENNReal.ofReal (⨆ p : X, ‖γ p‖)`. -/
theorem filtrationSupNorm_eq_ofReal_ciSup [Nonempty X] {γ : X → Fin n → ℝ}
    (hbdd : BddAbove (Set.range fun p : X ↦ ‖γ p‖)) :
    filtrationSupNorm γ = ENNReal.ofReal (⨆ p : X, ‖γ p‖) := by
  rw [filtrationSupNorm_def]
  refine le_antisymm (iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd p)) ?_
  by_contra! hlt; obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  rw [← ENNReal.ofReal_coe_nnreal] at hc2
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg c)).mp hc2)
  refine not_le_of_gt hc1 ?_; rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal hp.le).trans (le_iSup (fun q : X ↦ ENNReal.ofReal ‖γ q‖) p)
/-- Coordinatewise bound `ENNReal.ofReal |γ p j| ≤ filtrationSupNorm γ`. -/
theorem ofReal_abs_apply_le_filtrationSupNorm (γ : X → Fin n → ℝ) (p : X) (j : Fin n) :
    ENNReal.ofReal |γ p j| ≤ filtrationSupNorm γ := by
  rw [filtrationSupNorm_def]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup (fun q : X ↦ ENNReal.ofReal ‖γ q‖) p)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (γ p) j
/-- Subadditivity `‖γ₁ + γ₂‖ ≤ ‖γ₁‖ + ‖γ₂‖` of `filtrationSupNorm`. -/
theorem filtrationSupNorm_add_le (γ₁ γ₂ : X → Fin n → ℝ) :
    filtrationSupNorm (γ₁ + γ₂) ≤ filtrationSupNorm γ₁ + filtrationSupNorm γ₂ := by
  rw [filtrationSupNorm_def]
  refine iSup_le fun p ↦ (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup (fun q : X ↦ ENNReal.ofReal ‖γ₁ q‖) p)
    (le_iSup (fun q : X ↦ ENNReal.ofReal ‖γ₂ q‖) p)
end FiltrationSupNorm

section HomeomorphFiltrationDist
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- Reindexing `γ` along a homeomorphism `h : X ≃ₜ Y` preserves `filtrationSupNorm`. -/
theorem filtrationSupNorm_comp_homeomorph (γ : Y → Fin n → ℝ) (h : X ≃ₜ Y) :
    filtrationSupNorm (fun p ↦ γ (h p)) = filtrationSupNorm γ := by
  rw [filtrationSupNorm_def, filtrationSupNorm_def]
  exact le_antisymm (iSup_le fun p ↦ le_iSup (fun y ↦ ENNReal.ofReal ‖γ y‖) (h p))
    (iSup_le fun y ↦ by simpa using le_iSup (fun p : X ↦ ENNReal.ofReal ‖γ (h p)‖) (h.symm y))
/-- Homeomorphism filtration distance `d_∞(γ^X, γ^Y) = inf_{h : X ≃ₜ Y} ‖γ^X - γ^Y ∘ h‖`. -/
noncomputable def homeomorphFiltrationDist (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ h : X ≃ₜ Y, filtrationSupNorm (fun p ↦ γX p - γY (h p))
lemma homeomorphFiltrationDist_def (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) :
    homeomorphFiltrationDist γX γY =
      ⨅ h : X ≃ₜ Y, filtrationSupNorm (fun p ↦ γX p - γY (h p)) := by rfl
/-- Self-distance `d_∞(γ^X, γ^X) = 0`, witnessed by `Homeomorph.refl X`. -/
@[simp] theorem homeomorphFiltrationDist_self (γX : X → Fin n → ℝ) :
    homeomorphFiltrationDist γX γX = 0 :=
  nonpos_iff_eq_zero.mp <| (iInf_le (fun h : X ≃ₜ X ↦ filtrationSupNorm (fun p ↦ γX p - γX (h p)))
    (Homeomorph.refl X)).trans_eq (by simp [filtrationSupNorm_def])
private lemma homeomorphFiltrationDist_symm_le (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) :
    homeomorphFiltrationDist γX γY ≤ homeomorphFiltrationDist γY γX := by
  rw [homeomorphFiltrationDist_def γY γX]; refine le_iInf fun h : Y ≃ₜ X ↦
    (iInf_le (fun g : X ≃ₜ Y ↦ filtrationSupNorm (fun p ↦ γX p - γY (g p))) h.symm).trans_eq ?_
  rw [← filtrationSupNorm_comp_homeomorph (fun p : X ↦ γX p - γY (h.symm p)) h]
  simp only [filtrationSupNorm_def, Homeomorph.symm_apply_apply, norm_sub_rev]
/-- Symmetry `d_∞(γ^X, γ^Y) = d_∞(γ^Y, γ^X)` of `homeomorphFiltrationDist`. -/
theorem homeomorphFiltrationDist_symm (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ) :
    homeomorphFiltrationDist γX γY = homeomorphFiltrationDist γY γX :=
  le_antisymm (homeomorphFiltrationDist_symm_le γX γY) (homeomorphFiltrationDist_symm_le γY γX)
/-- Triangle inequality `d_∞(γ^X, γ^Z) ≤ d_∞(γ^X, γ^Y) + d_∞(γ^Y, γ^Z)` across homeomorphisms. -/
theorem homeomorphFiltrationDist_triangle (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ)
    (γZ : Z → Fin n → ℝ) : homeomorphFiltrationDist γX γZ ≤
      homeomorphFiltrationDist γX γY + homeomorphFiltrationDist γY γZ := by
  rw [homeomorphFiltrationDist_def γX γY, homeomorphFiltrationDist_def γY γZ, ENNReal.iInf_add]
  refine le_iInf fun h₁ : X ≃ₜ Y ↦ ?_; rw [ENNReal.add_iInf]; refine le_iInf fun h₂ : Y ≃ₜ Z ↦ ?_
  refine (iInf_le (fun h : X ≃ₜ Z ↦ filtrationSupNorm (fun p ↦ γX p - γZ (h p)))
    (h₁.trans h₂)).trans ?_
  have hdecomp : (fun p : X ↦ γX p - γZ ((h₁.trans h₂) p)) =
      (fun p : X ↦ γX p - γY (h₁ p)) + (fun p : X ↦ γY (h₁ p) - γZ (h₂ (h₁ p))) := by
    ext p j; simp [Homeomorph.trans_apply]
  rw [hdecomp]; exact (filtrationSupNorm_add_le _ _).trans_eq
    (congrArg _ (filtrationSupNorm_comp_homeomorph (fun y : Y ↦ γY y - γZ (h₂ y)) h₁))
end HomeomorphFiltrationDist

/-- On a fixed topological space `X`, `homeomorphFiltrationDist` is an extended pseudometric. -/
theorem homeomorphFiltrationDist_isExtendedPseudometric (X : Type u) [TopologicalSpace X]
    (n : ℕ) : IsExtendedPseudometric (@homeomorphFiltrationDist X X _ _ n) :=
  isExtendedPseudometric_iff_unconditional.mpr ⟨homeomorphFiltrationDist_self,
    homeomorphFiltrationDist_symm, homeomorphFiltrationDist_triangle⟩

/-! ### Homological stability of interleaving and multiparameter landscape distances -/

section HomologyStability
/-- Homological `i`-stability `d(H_i(γ^X), H_i(γ^Y)) ≤ d_∞(γ^X, γ^Y)` on
`MultiparameterModule ℝ n R`. -/
def IsHomologyStableAt (R : Type u) [Ring R] (n i : ℕ)
    (d : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞) : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (γX : X → Fin n → ℝ)
    (γY : Y → Fin n → ℝ),
    d (sublevelPersistenceModule R i γX) (sublevelPersistenceModule R i γY) ≤
      homeomorphFiltrationDist γX γY
lemma isHomologyStableAt_def (R : Type u) [Ring R] (n i : ℕ)
    (d : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞) :
    IsHomologyStableAt R n i d = ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      (γX : X → Fin n → ℝ) (γY : Y → Fin n → ℝ),
      d (sublevelPersistenceModule R i γX) (sublevelPersistenceModule R i γY) ≤
        homeomorphFiltrationDist γX γY := by rfl
/-- Homological stability of `d` across all homological degrees `i : ℕ`. -/
def IsHomologyStable (R : Type u) [Ring R] (n : ℕ)
    (d : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞) : Prop :=
  ∀ i : ℕ, IsHomologyStableAt R n i d
lemma isHomologyStable_def (R : Type u) [Ring R] (n : ℕ)
    (d : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞) :
    IsHomologyStable R n d = ∀ i : ℕ, IsHomologyStableAt R n i d := by rfl
@[simp, grind =] lemma isHomologyStable_iff {R : Type u} [Ring R] {n : ℕ}
    {d : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞} :
    IsHomologyStable R n d ↔ ∀ i : ℕ, IsHomologyStableAt R n i d := by rfl
/-- Monotonicity of `IsHomologyStable` under pointwise comparison of persistence distances. -/
theorem IsHomologyStable.mono {R : Type u} [Ring R] {n : ℕ}
    {d₁ d₂ : MultiparameterModule ℝ n R → MultiparameterModule ℝ n R → ℝ≥0∞}
    (hle : ∀ M N, d₁ M N ≤ d₂ M N) (hd₂ : IsHomologyStable R n d₂) : IsHomologyStable R n d₁ :=
  fun i X Y _ _ γX γY ↦ (hle _ _).trans (hd₂ i X Y γX γY)
/-- Degree-`i` homological stability `d_I(H_i(γ^X), H_i(γ^Y)) ≤ d_∞(γ^X, γ^Y)` of `d_I`. -/
theorem diagInterleavingDist_isHomologyStableAt (R : Type u) [Ring R] (n i : ℕ) :
    IsHomologyStableAt R n i (diagInterleavingDist (ι := Fin n) (C := ModuleCat.{u} R)) := by
  intro X Y _ _ γX γY; rw [homeomorphFiltrationDist_def]; refine le_iInf fun h : X ≃ₜ Y ↦ ?_
  rw [← diagInterleavingDist_sublevelPersistenceModule_comp_homeomorph R i γX γY h]
  by_cases htop : filtrationSupNorm (fun p ↦ γX p - γY (h p)) = ⊤; · exact htop ▸ le_top
  lift filtrationSupNorm (fun p ↦ γX p - γY (h p)) to ℝ≥0 using htop with c hc
  refine AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le
    (ModuleCat.{u} R) (ModuleCat.of R R) i (ε := c) fun p j ↦ ?_
  have hbound : ENNReal.ofReal |γX p j - γY (h p) j| ≤ ENNReal.ofReal (c : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, hc]
    exact ofReal_abs_apply_le_filtrationSupNorm (fun q ↦ γX q - γY (h q)) p j
  exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg c)).mp hbound
/-- Homological stability of `d_I` across all homological degrees `i ≥ 0`. -/
theorem diagInterleavingDist_isHomologyStable (R : Type u) [Ring R] (n : ℕ) :
    IsHomologyStable R n (diagInterleavingDist (ι := Fin n) (C := ModuleCat.{u} R)) :=
  diagInterleavingDist_isHomologyStableAt R n
/-- Over a division ring `K`, `multiparameterLandscapeSupDist` is bounded by `d_I`. -/
theorem multiparameterLandscapeSupDist_le_diagInterleavingDist {K : Type u} [DivisionRing K]
    {n : ℕ} (M N : MultiparameterModule ℝ n K) :
    multiparameterLandscapeSupDist M N ≤ diagInterleavingDist M N :=
  CategoryTheory.multiparameterLandscapeSupDist_le_diagInterleavingDist M N
/-- Over a division ring `K`, `d_λ^{(∞)}(M, N)` is bounded above by `d_I(M, N)`. -/
theorem multiparameterLandscapeDist_top_le_diagInterleavingDist {K : Type u} [DivisionRing K]
    {n : ℕ} (M N : MultiparameterModule ℝ n K) :
    multiparameterLandscapeDist ⊤ M N ≤ diagInterleavingDist M N :=
  CategoryTheory.multiparameterLandscapeDist_top_le_diagInterleavingDist M N
/-- Over a division ring `K`, `d_λ^{(∞)}` is homologically stable across all degrees `i ≥ 0`. -/
theorem multiparameterLandscapeDist_top_isHomologyStable (K : Type u) [DivisionRing K] (n : ℕ) :
    IsHomologyStable K n (multiparameterLandscapeDist (K := K) (n := n) ⊤) :=
  (diagInterleavingDist_isHomologyStable K n).mono
    multiparameterLandscapeDist_top_le_diagInterleavingDist
/-- Non-vacuity witness on `Set.Icc (0 : ℝ) 1`: for the zero 2-parameter filtration and its
diagonal shift by `c : ℝ≥0`, `homeomorphFiltrationDist` equals `c`. -/
theorem homeomorphFiltrationDist_const_unitInterval (c : ℝ≥0) :
    homeomorphFiltrationDist (fun _ : Set.Icc (0 : ℝ) 1 ↦ (0 : Fin 2 → ℝ))
      (fun _ : Set.Icc (0 : ℝ) 1 ↦ Preorder.diagShiftRay (Fin 2) c) = (c : ℝ≥0∞) := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hnorm : ‖-(Preorder.diagShiftRay (Fin 2) c)‖ = (c : ℝ) := by
    rw [norm_neg]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg c)).mpr fun _ ↦ by simp)
      (by simpa using norm_le_pi_norm (Preorder.diagShiftRay (Fin 2) c) 0)
  have hsup : filtrationSupNorm (fun _ : Set.Icc (0 : ℝ) 1 ↦
      (0 : Fin 2 → ℝ) - Preorder.diagShiftRay (Fin 2) c) = (c : ℝ≥0∞) := by
    rw [filtrationSupNorm_def]; simp only [zero_sub, hnorm, ENNReal.ofReal_coe_nnreal]
    exact le_antisymm (iSup_le fun _ ↦ le_rfl)
      (le_iSup (fun _ : Set.Icc (0 : ℝ) 1 ↦ (c : ℝ≥0∞)) x₀)
  rw [homeomorphFiltrationDist_def]; simp only [hsup]
  exact le_antisymm (iInf_le _ (Homeomorph.refl _)) (le_iInf fun _ ↦ le_rfl)
end HomologyStability

/-! ### Lower-star and upper-star simplicial filtrations -/

section StarFiltrations
variable {V : Type u}

/-- Open vertex star `St u = {σ ∈ K | u ∈ σ}` of a vertex `u` in `K`. -/
abbrev vertexStar (K : PreAbstractSimplicialComplex V) (u : V) : Set (Finset V) := K.vertexStar u
/-- Lower star `St⁻ u = {σ ∈ St u | ∀ v ∈ σ, h v ≤ h u}` for a height function `h : V → ℝ`. -/
abbrev lowerStar (K : PreAbstractSimplicialComplex V) (h : V → ℝ) (u : V) : Set (Finset V) :=
  K.lowerStar h u
/-- Upper star `St⁺ u = {σ ∈ St u | ∀ v ∈ σ, h u ≤ h v}` for a height function `h : V → ℝ`. -/
abbrev upperStar (K : PreAbstractSimplicialComplex V) (h : V → ℝ) (u : V) : Set (Finset V) :=
  K.upperStar h u
/-- Under `Set.InjOn h K.vertices`, the lower stars partition `K.faces` into disjoint sets. -/
theorem lowerStar_partition {K : PreAbstractSimplicialComplex V} {h : V → ℝ}
    (hinj : Set.InjOn h K.vertices) : (⋃ u : V, lowerStar K h u) = K.faces ∧
      Pairwise (fun u w : V ↦ Disjoint (lowerStar K h u) (lowerStar K h w)) :=
  ⟨K.iUnion_lowerStar_eq_faces h, PreAbstractSimplicialComplex.pairwise_disjoint_lowerStar hinj⟩
/-- Under `Set.InjOn h K.vertices`, the upper stars partition `K.faces` into disjoint sets. -/
theorem upperStar_partition {K : PreAbstractSimplicialComplex V} {h : V → ℝ}
    (hinj : Set.InjOn h K.vertices) : (⋃ u : V, upperStar K h u) = K.faces ∧
      Pairwise (fun u w : V ↦ Disjoint (upperStar K h u) (upperStar K h w)) :=
  ⟨K.iUnion_upperStar_eq_faces h, PreAbstractSimplicialComplex.pairwise_disjoint_upperStar hinj⟩
/-- Under `Set.InjOn h K.vertices`, every `σ ∈ K` belongs to a unique `lowerStar K h u`. -/
theorem existsUnique_mem_lowerStar {K : PreAbstractSimplicialComplex V} {h : V → ℝ}
    (hinj : Set.InjOn h K.vertices) {σ : Finset V} (hσ : σ ∈ K) : ∃! u : V, σ ∈ lowerStar K h u :=
  PreAbstractSimplicialComplex.existsUnique_mem_lowerStar hinj hσ
/-- Under `Set.InjOn h K.vertices`, every `σ ∈ K` belongs to a unique `upperStar K h u`. -/
theorem existsUnique_mem_upperStar {K : PreAbstractSimplicialComplex V} {h : V → ℝ}
    (hinj : Set.InjOn h K.vertices) {σ : Finset V} (hσ : σ ∈ K) : ∃! u : V, σ ∈ upperStar K h u :=
  PreAbstractSimplicialComplex.existsUnique_mem_upperStar hinj hσ
/-- Birth time `h(σ) = max_{v ∈ σ} h(v)` of `σ ∈ K` in the lower-star filtration of `h`. -/
noncomputable def lowerStarBirthTime (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    {σ : Finset V} (hσ : σ ∈ K) : ℝ := σ.sup' (K.nonempty_of_mem hσ) h
lemma lowerStarBirthTime_def (K : PreAbstractSimplicialComplex V) (h : V → ℝ) {σ : Finset V}
    (hσ : σ ∈ K) : lowerStarBirthTime K h hσ = σ.sup' (K.nonempty_of_mem hσ) h := by rfl
/-- Whenever `σ ∈ lowerStar K h u`, `lowerStarBirthTime` equals `h u` and is the least threshold
at which `σ` enters `K.lowerStarSublevel h`. -/
theorem lowerStarBirthTime_eq_of_mem_lowerStar {K : PreAbstractSimplicialComplex V} {h : V → ℝ}
    {u : V} {σ : Finset V} (hσu : σ ∈ lowerStar K h u) :
    lowerStarBirthTime K h (PreAbstractSimplicialComplex.mem_lowerStar_iff.mp hσu).1 = h u ∧
      IsLeast {a : ℝ | σ ∈ K.lowerStarSublevel h a} (h u) := by
  rcases PreAbstractSimplicialComplex.mem_lowerStar_iff.mp hσu with ⟨_, huσ, hle⟩
  exact ⟨le_antisymm (Finset.sup'_le _ _ hle) (Finset.le_sup' h huσ),
    PreAbstractSimplicialComplex.isLeast_mem_lowerStarSublevel_of_mem_lowerStar hσu⟩

variable {m : ℕ} (K : PreAbstractSimplicialComplex V) (h : V → ℝ) (u : Fin m → V)
/-- Sorted increasing lower-star subcomplex `K^i = ⋃_{j < i} St⁻(u^j)`. -/
noncomputable abbrev lowerStarPrefix (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u)
    (i : Fin (m + 1)) : PreAbstractSimplicialComplex V := K.lowerStarPrefix h u hu hrange i
/-- Sorted decreasing upper-star subcomplex `K^i = ⋃_{j < i} St⁺(u^j)`. -/
noncomputable abbrev upperStarPrefix (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u)
    (i : Fin (m + 1)) : PreAbstractSimplicialComplex V := K.upperStarPrefix h u hu hrange i
/-- Filtration diagram `Fin (m + 1) ⥤ PreAbstractSimplicialComplex V` for `lowerStarPrefix`. -/
noncomputable def lowerStarPrefixDiagram (hu : StrictMono (h ∘ u))
    (hrange : K.vertices ⊆ Set.range u) :
    Preorder.Diagram (Fin (m + 1)) (PreAbstractSimplicialComplex V) :=
  { obj i := lowerStarPrefix K h u hu hrange i,
    map hij := homOfLE (K.lowerStarPrefix_mono h u hu hrange hij.le) }
/-- Filtration diagram `Fin (m + 1) ⥤ PreAbstractSimplicialComplex V` for `upperStarPrefix`. -/
noncomputable def upperStarPrefixDiagram (hu : StrictAnti (h ∘ u))
    (hrange : K.vertices ⊆ Set.range u) :
    Preorder.Diagram (Fin (m + 1)) (PreAbstractSimplicialComplex V) :=
  { obj i := upperStarPrefix K h u hu hrange i,
    map hij := homOfLE (K.upperStarPrefix_mono h u hu hrange hij.le) }
/-- Filtration laws and vertex-span characterization for `lowerStarPrefix`. -/
theorem lowerStarPrefix_filtration (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    lowerStarPrefix K h u hu hrange 0 = ⊥ ∧ lowerStarPrefix K h u hu hrange (Fin.last m) = K ∧
      (∀ {i₁ i₂ : Fin (m + 1)}, i₁ ≤ i₂ →
        lowerStarPrefix K h u hu hrange i₁ ≤ lowerStarPrefix K h u hu hrange i₂) ∧
      ∀ (i : Fin (m + 1)) (σ : Finset V), σ ∈ lowerStarPrefix K h u hu hrange i ↔
        σ ∈ K.faces ∧ ∀ v ∈ σ, ∃ j : Fin m, j.1 < i.1 ∧ u j = v :=
  ⟨K.lowerStarPrefix_zero h u hu hrange, K.lowerStarPrefix_last h u hu hrange,
    fun hi ↦ K.lowerStarPrefix_mono h u hu hrange hi,
    fun _ _ ↦ PreAbstractSimplicialComplex.mem_lowerStarPrefix_iff_forall⟩
/-- Filtration laws and vertex-span characterization for `upperStarPrefix`. -/
theorem upperStarPrefix_filtration (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    upperStarPrefix K h u hu hrange 0 = ⊥ ∧ upperStarPrefix K h u hu hrange (Fin.last m) = K ∧
      (∀ {i₁ i₂ : Fin (m + 1)}, i₁ ≤ i₂ →
        upperStarPrefix K h u hu hrange i₁ ≤ upperStarPrefix K h u hu hrange i₂) ∧
      ∀ (i : Fin (m + 1)) (σ : Finset V), σ ∈ upperStarPrefix K h u hu hrange i ↔
        σ ∈ K.faces ∧ ∀ v ∈ σ, ∃ j : Fin m, j.1 < i.1 ∧ u j = v :=
  ⟨K.upperStarPrefix_zero h u hu hrange, K.upperStarPrefix_last h u hu hrange,
    fun hi ↦ K.upperStarPrefix_mono h u hu hrange hi,
    fun _ _ ↦ PreAbstractSimplicialComplex.mem_upperStarPrefix_iff_forall⟩
end StarFiltrations

end Papers.arxiv_2401_04332
