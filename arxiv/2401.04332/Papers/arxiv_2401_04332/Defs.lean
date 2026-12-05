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

public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Perception Pairs, GENEOs, and Mix-GENEO Multifiltrations

Foundational definitions for Jiaxing He, Bingzhe Hou, Tieru Wu, and Yue Xin,
*Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital Images*
(`arXiv:2401.04332v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_04332.BoundedFun`: canonical Banach space `lp (fun _ : X ↦ ℝ) ⊤` of bounded
  real-valued functions on `X` equipped with the supremum norm `D_Φ(φ₁, φ₂) = ‖φ₁ - φ₂‖`.
- `Papers.arxiv_2401_04332.compHomeomorph`: linear isometric equivalence `φ ↦ φ ∘ g` induced by
  a homeomorphism `g : X ≃ₜ Y`.
- `Papers.arxiv_2401_04332.IsPreservingHomeomorph`,
  `Papers.arxiv_2401_04332.preservingHomeomorphSubgroup`: `Φ`-preserving homeomorphisms and the
  subgroup `Homeo_Φ(X) ≤ (X ≃ₜ X)`.
- `Papers.arxiv_2401_04332.PerceptionPair`, `Papers.arxiv_2401_04332.LinearPerceptionPair`:
  perception pairs `(Φ, G)` with `G ≤ Homeo_Φ(X)` and linear perception pairs.
- `Papers.arxiv_2401_04332.GENEO`, `Papers.arxiv_2401_04332.LinearGENEO`: Group Equivariant
  Non-Expansive Operators and linear GENEOs.
- `Papers.arxiv_2401_04332.MultiGENEO`, `Papers.arxiv_2401_04332.DGENEO`,
  `Papers.arxiv_2401_04332.MultiDGENEO`, `Papers.arxiv_2401_04332.MixCoord`,
  `Papers.arxiv_2401_04332.MixGENEO`: multi-GENEO, multi-DGENEO, and mix-GENEO operators and
  their multiparameter sublevel filtrations and persistent homology modules.
- `Papers.arxiv_2401_04332.sublevelHomeomorphIso`,
  `Papers.arxiv_2401_04332.sublevelPersistenceModule`,
  `Papers.arxiv_2401_04332.sublevelPersistenceModuleHomeomorphIso`: functorial isomorphism of
  multiparameter sublevel filtrations and persistent singular homology induced by a homeomorphism.

## Source correspondence

- `sn-article_Mix.tex` (`arXiv:2401.04332v1`), Section 1.2
  (lines 215–242, Definition 1 and Definition 2 ) and Section 2 (lines 278–283,
  Example 1).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_04332

open scoped NNReal ENNReal
open CategoryTheory PaperLib PaperLib.CategoryTheory

universe u v

/-! ### Bounded functions and homeomorphism composition -/

/-- The canonical Banach space `ℓ^∞(X, ℝ)` of bounded functions `X → ℝ` equipped with the
supremum distance `dist φ₁ φ₂ = ‖φ₁ - φ₂‖`. -/
abbrev BoundedFun (X : Type u) : Type u := lp (fun _ : X ↦ ℝ) ⊤

/-- Construct an element of `BoundedFun X` from a uniform pointwise bound `|f x| ≤ C`. -/
def boundedFunOfBounded {X : Type u} (f : X → ℝ) (C : ℝ) (hf : ∀ x : X, |f x| ≤ C) :
    BoundedFun X :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; simpa only [Real.norm_eq_abs] using hf x⟩⟩

lemma boundedFunOfBounded_def {X : Type u} (f : X → ℝ) (C : ℝ) (hf : ∀ x : X, |f x| ≤ C) :
    boundedFunOfBounded f C hf =
      ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; simpa only [Real.norm_eq_abs] using hf x⟩⟩ := by
  rfl

@[simp, grind =]
lemma boundedFunOfBounded_apply {X : Type u} (f : X → ℝ) (C : ℝ) (hf : ∀ x : X, |f x| ≤ C)
    (x : X) : boundedFunOfBounded f C hf x = f x := by
  rfl

/-- Pointwise absolute-value bound `|φ x| ≤ ‖φ‖` for `φ : BoundedFun X`. -/
lemma abs_apply_le_norm {X : Type u} (φ : BoundedFun X) (x : X) : |φ x| ≤ ‖φ‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) φ x

/-- Pointwise difference bound `|φ₁ x - φ₂ x| ≤ dist φ₁ φ₂` for `φ₁, φ₂ : BoundedFun X`. -/
lemma abs_sub_apply_le_dist {X : Type u} (φ₁ φ₂ : BoundedFun X) (x : X) :
    |φ₁ x - φ₂ x| ≤ dist φ₁ φ₂ := by
  rw [dist_eq_norm]
  exact abs_apply_le_norm (φ₁ - φ₂) x

/-- Supremum-norm bound criterion for `BoundedFun X`. -/
lemma norm_boundedFun_le_iff {X : Type u} {φ : BoundedFun X} {C : ℝ} (hC : 0 ≤ C) :
    ‖φ‖ ≤ C ↔ ∀ x : X, |φ x| ≤ C := by
  constructor
  · intro h x
    exact (abs_apply_le_norm φ x).trans h
  · intro h
    refine lp.norm_le_of_forall_le hC fun x ↦ ?_
    simpa only [Real.norm_eq_abs] using h x

/-- Canonical linear isometric embedding of `BoundedContinuousFunction X ℝ` into `BoundedFun X`. -/
noncomputable def boundedFunOfBCF (X : Type u) [TopologicalSpace X] :
    BoundedContinuousFunction X ℝ →ₗᵢ[ℝ] BoundedFun X where
  toLinearMap :=
    { toFun := fun f ↦ boundedFunOfBounded f ‖f‖ fun x ↦ by
        simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f x
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  norm_map' f := by
    let g : BoundedFun X := boundedFunOfBounded f ‖f‖ fun y ↦ by
      simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f y
    change ‖g‖ = ‖f‖
    apply le_antisymm
    · rw [norm_boundedFun_le_iff (norm_nonneg f)]
      intro x
      simpa only [g, boundedFunOfBounded_apply, Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm f x
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun x ↦ ?_
      simpa only [g, boundedFunOfBounded_apply, Real.norm_eq_abs] using abs_apply_le_norm g x

@[simp, grind =]
lemma boundedFunOfBCF_apply {X : Type u} [TopologicalSpace X]
    (f : BoundedContinuousFunction X ℝ) (x : X) :
    boundedFunOfBCF X f x = f x := by
  rfl

/-- Canonical linear map sending a compactly supported continuous function `f` on `X` to its
bounded function representative in `BoundedFun X`. -/
noncomputable def boundedFunOfCompactSupport (X : Type u) [TopologicalSpace X] :
    CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] BoundedFun X where
  toFun f := boundedFunOfBCF X f.toBoundedContinuousFunction
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp, grind =]
lemma boundedFunOfCompactSupport_apply {X : Type u} [TopologicalSpace X]
    (f : CompactlySupportedContinuousMap X ℝ) (x : X) :
    boundedFunOfCompactSupport X f x = f x := by
  rfl

/-- Precomposition `φ ↦ φ ∘ g` with a homeomorphism `g : X ≃ₜ Y` as a linear isometric equivalence
`BoundedFun Y ≃ₗᵢ[ℝ] BoundedFun X`. -/
noncomputable def compHomeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (g : X ≃ₜ Y) : BoundedFun Y ≃ₗᵢ[ℝ] BoundedFun X where
  toFun φ := boundedFunOfBounded (fun x ↦ φ (g x)) ‖φ‖ fun x ↦ abs_apply_le_norm φ (g x)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun ψ := boundedFunOfBounded (fun y ↦ ψ (g.symm y)) ‖ψ‖ fun y ↦
    abs_apply_le_norm ψ (g.symm y)
  left_inv φ := by ext y; simp
  right_inv ψ := by ext x; simp
  norm_map' φ := by
    apply le_antisymm
    · rw [norm_boundedFun_le_iff (norm_nonneg φ)]
      intro x
      exact abs_apply_le_norm φ (g x)
    · rw [norm_boundedFun_le_iff (norm_nonneg _)]
      intro y
      have h := abs_apply_le_norm
        (boundedFunOfBounded (fun x ↦ φ (g x)) ‖φ‖ fun x ↦ abs_apply_le_norm φ (g x)) (g.symm y)
      simpa using h

@[simp, grind =]
lemma compHomeomorph_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (φ : BoundedFun Y) (x : X) :
    compHomeomorph g φ x = φ (g x) := by
  rfl

@[simp]
lemma compHomeomorph_symm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) : (compHomeomorph g).symm = compHomeomorph g.symm := by
  ext ψ y
  rfl

@[simp]
lemma compHomeomorph_refl {X : Type u} [TopologicalSpace X] (φ : BoundedFun X) :
    compHomeomorph (Homeomorph.refl X) φ = φ := by
  ext x
  rfl

@[simp]
lemma compHomeomorph_one {X : Type u} [TopologicalSpace X] (φ : BoundedFun X) :
    compHomeomorph (1 : X ≃ₜ X) φ = φ := by
  ext x
  rfl

lemma compHomeomorph_mul {X : Type u} [TopologicalSpace X] (g₁ g₂ : X ≃ₜ X)
    (φ : BoundedFun X) :
    compHomeomorph (g₁ * g₂) φ = compHomeomorph g₂ (compHomeomorph g₁ φ) := by
  ext x
  rfl

/-! ### Perception pairs and orbit-infimum distance -/

/-- A homeomorphism `g : X ≃ₜ X` is `Φ`-preserving if `φ ∘ g ∈ Φ` and `φ ∘ g⁻¹ ∈ Φ` for every
`φ ∈ Φ`. -/
def IsPreservingHomeomorph {X : Type u} [TopologicalSpace X] (Φ : Set (BoundedFun X))
    (g : X ≃ₜ X) : Prop :=
  ∀ φ ∈ Φ, compHomeomorph g φ ∈ Φ ∧ compHomeomorph g⁻¹ φ ∈ Φ

lemma isPreservingHomeomorph_def {X : Type u} [TopologicalSpace X] (Φ : Set (BoundedFun X))
    (g : X ≃ₜ X) :
    IsPreservingHomeomorph Φ g =
      (∀ φ ∈ Φ, compHomeomorph g φ ∈ Φ ∧ compHomeomorph g⁻¹ φ ∈ Φ) := by rfl

@[simp, grind =]
lemma isPreservingHomeomorph_iff {X : Type u} [TopologicalSpace X] {Φ : Set (BoundedFun X)}
    {g : X ≃ₜ X} :
    IsPreservingHomeomorph Φ g ↔
      ∀ φ ∈ Φ, compHomeomorph g φ ∈ Φ ∧ compHomeomorph g⁻¹ φ ∈ Φ := by rfl

/-- The subgroup `Homeo_Φ(X)` of all `Φ`-preserving homeomorphisms on `X`. -/
def preservingHomeomorphSubgroup {X : Type u} [TopologicalSpace X] (Φ : Set (BoundedFun X)) :
    Subgroup (X ≃ₜ X) where
  carrier := {g | IsPreservingHomeomorph Φ g}
  mul_mem' {g₁ g₂} hg₁ hg₂ φ hφ := by
    refine ⟨?_, ?_⟩
    · rw [compHomeomorph_mul]
      exact (hg₂ _ (hg₁ φ hφ).1).1
    · rw [mul_inv_rev, compHomeomorph_mul]
      exact (hg₁ _ (hg₂ φ hφ).2).2
  one_mem' φ hφ := by simp [hφ]
  inv_mem' {g} hg φ hφ := by simpa only [inv_inv, and_comm] using hg φ hφ

@[simp, grind =]
lemma mem_preservingHomeomorphSubgroup_iff {X : Type u} [TopologicalSpace X]
    {Φ : Set (BoundedFun X)} {g : X ≃ₜ X} :
    g ∈ preservingHomeomorphSubgroup Φ ↔ IsPreservingHomeomorph Φ g := by rfl

/-- A perception pair `(Φ, G)` on a topological space `X` consists of a subset `Φ` of bounded
functions `X → ℝ` (carrying the induced `L^∞` metric topology) and a subgroup `G` of
`Homeo_Φ(X)`. -/
@[ext]
structure PerceptionPair (X : Type u) [TopologicalSpace X] where
  /-- Space `Φ` of admissible bounded functions `X → ℝ`. -/
  carrier : Set (BoundedFun X)
  /-- Symmetry group `G ≤ Homeo(X)`. -/
  group : Subgroup (X ≃ₜ X)
  /-- Every `g ∈ G` preserves `Φ` under precomposition by `g` and `g⁻¹`. -/
  group_le_preserving : group ≤ preservingHomeomorphSubgroup carrier

/-- Coercion of `P : PerceptionPair X` to the subtype `↥P.carrier`, which automatically inherits
Mathlib's `MetricSpace` (`dist φ₁ φ₂ = ‖φ₁.1 - φ₂.1‖`) and topological space structures. -/
instance instCoeSortPerceptionPair {X : Type u} [TopologicalSpace X] :
    CoeSort (PerceptionPair X) (Type u) :=
  ⟨fun P ↦ ↥P.carrier⟩

/-- Right precomposition `φ ↦ φ ∘ g` on a perception pair `P` by `g : P.group`. -/
noncomputable def PerceptionPair.act {X : Type u} [TopologicalSpace X] (P : PerceptionPair X)
    (φ : P) (g : P.group) : P :=
  ⟨compHomeomorph g.1 φ.1,
    (isPreservingHomeomorph_iff.mp
      (mem_preservingHomeomorphSubgroup_iff.mp (P.group_le_preserving g.2)) φ.1 φ.2).1⟩

lemma PerceptionPair.act_def {X : Type u} [TopologicalSpace X] (P : PerceptionPair X)
    (φ : P) (g : P.group) :
    P.act φ g = ⟨compHomeomorph g.1 φ.1,
      (isPreservingHomeomorph_iff.mp
        (mem_preservingHomeomorphSubgroup_iff.mp (P.group_le_preserving g.2)) φ.1 φ.2).1⟩ := by
  rfl

@[simp, grind =]
lemma PerceptionPair.coe_act {X : Type u} [TopologicalSpace X] (P : PerceptionPair X)
    (φ : P) (g : P.group) :
    (P.act φ g : BoundedFun X) = compHomeomorph g.1 φ.1 := by rfl

@[grind =]
lemma PerceptionPair.act_apply {X : Type u} [TopologicalSpace X] (P : PerceptionPair X)
    (φ : P) (g : P.group) (x : X) :
    (P.act φ g : BoundedFun X) x = (φ : BoundedFun X) (g.1 x) := by rfl

@[simp]
lemma PerceptionPair.act_one {X : Type u} [TopologicalSpace X] (P : PerceptionPair X) (φ : P) :
    P.act φ 1 = φ := by
  ext x; rfl

/-- Extended-nonnegative-real `G`-orbit infimum pseudometric
`inf_{g ∈ G} ‖φ₁ - φ₂ ∘ g‖_∞` on a perception pair `P`. -/
noncomputable def PerceptionPair.orbitInfDist {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) : ℝ≥0∞ :=
  ⨅ g : P.group, ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖

lemma PerceptionPair.orbitInfDist_def {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    P.orbitInfDist φ₁ φ₂ =
      ⨅ g : P.group, ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by rfl

/-- Real-valued `G`-orbit infimum pseudometric `inf_{g ∈ G} ‖φ₁ - φ₂ ∘ g‖_∞` on `P`. -/
noncomputable def PerceptionPair.orbitInfDistReal {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) : ℝ :=
  ⨅ g : P.group, ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖

lemma PerceptionPair.orbitInfDistReal_def {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    P.orbitInfDistReal φ₁ φ₂ =
      ⨅ g : P.group, ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by rfl

/-- Nonnegativity of `PerceptionPair.orbitInfDistReal`. -/
theorem PerceptionPair.orbitInfDistReal_nonneg {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    0 ≤ P.orbitInfDistReal φ₁ φ₂ := by
  rw [orbitInfDistReal_def]
  exact Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- Upper bound `inf_{g ∈ G} ‖φ₁ - φ₂ ∘ g‖_∞ ≤ D_Φ(φ₁, φ₂)` in `ℝ`, witnessed by `1 ∈ G`. -/
theorem PerceptionPair.orbitInfDistReal_le_dist {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    P.orbitInfDistReal φ₁ φ₂ ≤ dist φ₁ φ₂ := by
  rw [orbitInfDistReal_def, Subtype.dist_eq, dist_eq_norm]
  have hbdd : BddBelow (Set.range fun g : P.group ↦
      ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact norm_nonneg _⟩
  simpa using ciInf_le hbdd (1 : P.group)

/-- Upper bound `inf_{g ∈ G} ‖φ₁ - φ₂ ∘ g‖_∞ ≤ D_Φ(φ₁, φ₂)` in `ℝ≥0∞`. -/
theorem PerceptionPair.orbitInfDist_le_edist {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    P.orbitInfDist φ₁ φ₂ ≤ ENNReal.ofReal (dist φ₁ φ₂) := by
  rw [orbitInfDist_def, Subtype.dist_eq, dist_eq_norm]
  simpa using iInf_le (fun g : P.group ↦
    ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖) (1 : P.group)

/-- Compatibility between `orbitInfDist` and `orbitInfDistReal`. -/
theorem PerceptionPair.orbitInfDist_eq_ofReal {X : Type u} [TopologicalSpace X]
    (P : PerceptionPair X) (φ₁ φ₂ : P) :
    P.orbitInfDist φ₁ φ₂ = ENNReal.ofReal (P.orbitInfDistReal φ₁ φ₂) := by
  rw [orbitInfDist_def, orbitInfDistReal_def]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεReal : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (⨅ g : P.group,
        ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖) hεReal)
    refine (iInf_le _ g).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (Real.iInf_nonneg fun _ ↦ norm_nonneg _)
      (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal hg.le
  · refine le_iInf fun g ↦ ENNReal.ofReal_le_ofReal ?_
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ g

/-- A linear perception pair on `X` is a submodule `Φ` of `BoundedFun X` together with a subgroup
`G ≤ Homeo_Φ(X)`. -/
@[ext]
structure LinearPerceptionPair (X : Type u) [TopologicalSpace X] where
  /-- Linear subspace `Φ ≤ BoundedFun X`. -/
  submodule : Submodule ℝ (BoundedFun X)
  /-- Symmetry group `G ≤ Homeo(X)`. -/
  group : Subgroup (X ≃ₜ X)
  /-- Every `g ∈ G` preserves `Φ` under precomposition by `g` and `g⁻¹`. -/
  group_le_preserving : group ≤ preservingHomeomorphSubgroup (submodule : Set (BoundedFun X))

/-- Underlying `PerceptionPair` of a `LinearPerceptionPair`. -/
noncomputable abbrev LinearPerceptionPair.toPerceptionPair {X : Type u} [TopologicalSpace X]
    (P : LinearPerceptionPair X) : PerceptionPair X where
  carrier := P.submodule
  group := P.group
  group_le_preserving := P.group_le_preserving

/-! ### Group Equivariant Non-Expansive Operators -/

/-- A map `F : P → Q` between perception pairs is group equivariant with respect to a group
homomorphism `T : P.group →* Q.group` if `F(φ ∘ g) = F(φ) ∘ T(g)` for all `φ ∈ P` and `g ∈ G`. -/
def IsGroupEquivariant {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) (F : P → Q) : Prop :=
  ∀ (φ : P) (g : P.group), F (P.act φ g) = Q.act (F φ) (T g)

@[simp, grind =]
lemma isGroupEquivariant_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group} {F : P → Q} :
    IsGroupEquivariant P Q T F ↔
      ∀ (φ : P) (g : P.group), F (P.act φ g) = Q.act (F φ) (T g) := by rfl

/-- A Group Equivariant Non-Expansive Operator (`GENEO`) from `(Φ, G)` to `(Ψ, H)` associated with
a group homomorphism `T : G →* H`. -/
@[ext]
structure GENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) where
  /-- Underlying operator `Φ → Ψ`. -/
  toFun : P → Q
  /-- Group equivariance `F(φ ∘ g) = F(φ) ∘ T(g)`. -/
  equivariant' : IsGroupEquivariant P Q T toFun
  /-- Non-expansiveness `D_Ψ(F(φ₁), F(φ₂)) ≤ D_Φ(φ₁, φ₂)`. -/
  nonExpansive' : ∀ φ₁ φ₂ : P, dist (toFun φ₁) (toFun φ₂) ≤ dist φ₁ φ₂

/-- Function-like coercion of a `GENEO` to a map `P → Q`. -/
instance instDFunLikeGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) :
    DFunLike (GENEO P Q T) P (fun _ ↦ Q) where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

@[simp]
lemma GENEO.toFun_eq_coe {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group} (F : GENEO P Q T) :
    F.toFun = ⇑F := by rfl

/-- Equivariance `F (P.act φ g) = Q.act (F φ) (T g)` of a `GENEO`. -/
theorem GENEO.map_act {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : GENEO P Q T) (φ : P) (g : P.group) :
    F (P.act φ g) = Q.act (F φ) (T g) :=
  F.equivariant' φ g

/-- Non-expansiveness `dist (F φ₁) (F φ₂) ≤ dist φ₁ φ₂` of a `GENEO`. -/
theorem GENEO.dist_le {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : GENEO P Q T) (φ₁ φ₂ : P) :
    dist (F φ₁) (F φ₂) ≤ dist φ₁ φ₂ :=
  F.nonExpansive' φ₁ φ₂

/-- Pointwise non-expansiveness `|(F φ₁) y - (F φ₂) y| ≤ dist φ₁ φ₂` of a `GENEO`. -/
theorem GENEO.abs_sub_apply_le {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : GENEO P Q T) (φ₁ φ₂ : P) (y : Y) :
    |((F φ₁ : BoundedFun Y) y) - ((F φ₂ : BoundedFun Y) y)| ≤ dist φ₁ φ₂ :=
  (abs_sub_apply_le_dist (F φ₁ : BoundedFun Y) (F φ₂ : BoundedFun Y) y).trans (F.dist_le φ₁ φ₂)

/-- The identity operator `I : P → P` is a `GENEO` associated with `MonoidHom.id P.group`. -/
def GENEO.id {X : Type u} [TopologicalSpace X] (P : PerceptionPair X) :
    GENEO P P (MonoidHom.id P.group) where
  toFun := _root_.id
  equivariant' _ _ := rfl
  nonExpansive' _ _ := le_rfl

@[simp, grind =]
lemma GENEO.id_apply {X : Type u} [TopologicalSpace X] (P : PerceptionPair X) (φ : P) :
    GENEO.id P φ = φ := by rfl

/-- A linear `GENEO` between linear perception pairs `(Φ, G)` and `(Ψ, H)` associated with
`T : G →* H`. -/
@[ext]
structure LinearGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : LinearPerceptionPair X) (Q : LinearPerceptionPair Y) (T : P.group →* Q.group) where
  /-- Underlying `ℝ`-linear map `Φ →ₗ[ℝ] Ψ`. -/
  toLinearMap : P.submodule →ₗ[ℝ] Q.submodule
  /-- Group equivariance `F(φ ∘ g) = F(φ) ∘ T(g)`. -/
  equivariant' : IsGroupEquivariant P.toPerceptionPair Q.toPerceptionPair T
    (fun φ ↦ ⟨(toLinearMap ⟨φ.1, φ.2⟩).1, (toLinearMap ⟨φ.1, φ.2⟩).2⟩)
  /-- Operator norm / non-expansiveness bound `‖F(φ)‖ ≤ ‖φ‖`. -/
  norm_le' : ∀ φ : P.submodule, ‖(toLinearMap φ : BoundedFun Y)‖ ≤ ‖(φ : BoundedFun X)‖

/-- Coercion of a `LinearGENEO` to a `GENEO`. -/
def LinearGENEO.toGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : LinearPerceptionPair X} {Q : LinearPerceptionPair Y} {T : P.group →* Q.group}
    (F : LinearGENEO P Q T) : GENEO P.toPerceptionPair Q.toPerceptionPair T where
  toFun φ := ⟨(F.toLinearMap ⟨φ.1, φ.2⟩).1, (F.toLinearMap ⟨φ.1, φ.2⟩).2⟩
  equivariant' := F.equivariant'
  nonExpansive' φ₁ φ₂ := by
    let ψ₁ : P.submodule := ⟨φ₁.1, φ₁.2⟩
    let ψ₂ : P.submodule := ⟨φ₂.1, φ₂.2⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : (F.toLinearMap ψ₁ : BoundedFun Y) - (F.toLinearMap ψ₂ : BoundedFun Y) =
        (F.toLinearMap (ψ₁ - ψ₂) : BoundedFun Y) := by
      rw [map_sub, Submodule.coe_sub]
    change ‖(F.toLinearMap ψ₁ : BoundedFun Y) - (F.toLinearMap ψ₂ : BoundedFun Y)‖ ≤
      ‖(ψ₁ : BoundedFun X) - (ψ₂ : BoundedFun X)‖
    rw [hsub, ← Submodule.coe_sub]
    exact F.norm_le' (ψ₁ - ψ₂)

@[grind =]
lemma LinearGENEO.coe_toGENEO_apply {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : LinearPerceptionPair X} {Q : LinearPerceptionPair Y}
    {T : P.group →* Q.group} (F : LinearGENEO P Q T) (φ : P.toPerceptionPair) :
    ((F.toGENEO) φ).1 = (F.toLinearMap ⟨φ.1, φ.2⟩ : BoundedFun Y) := by rfl

@[grind =]
lemma LinearGENEO.toGENEO_apply {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : LinearPerceptionPair X} {Q : LinearPerceptionPair Y}
    {T : P.group →* Q.group} (F : LinearGENEO P Q T) (φ : P.toPerceptionPair) :
    (F.toGENEO) φ = ⟨(F.toLinearMap ⟨φ.1, φ.2⟩).1, (F.toLinearMap ⟨φ.1, φ.2⟩).2⟩ := by rfl

/-! ### Multi-GENEO, Multi-DGENEO, and Mix-GENEO -/

/-- An `n`-parameter multi-GENEO `F = (F^1, …, F^n)` consists of `n` GENEOs from `P` to `Q`
associated with `T`. -/
abbrev MultiGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) :=
  Fin n → GENEO P Q T

/-- Multiparameter filtration map `Y → (Fin n → ℝ)` induced by a `MultiGENEO` `F` at `φ`. -/
def MultiGENEO.eval {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : MultiGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) : ℝ :=
  (F i φ : BoundedFun Y) y

lemma MultiGENEO.eval_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : MultiGENEO n P Q T) (φ : P) :
    F.eval φ = fun y i ↦ (F i φ : BoundedFun Y) y := by rfl

@[simp, grind =]
lemma MultiGENEO.eval_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : MultiGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) :
    F.eval φ y i = (F i φ : BoundedFun Y) y := by rfl

/-- Difference of two GENEOs (`DGENEO`), representing `L(φ) = F^1(φ) - F^2(φ)`. -/
@[ext]
structure DGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) where
  /-- First GENEO component `F^1`. -/
  fst : GENEO P Q T
  /-- Second GENEO component `F^2`. -/
  snd : GENEO P Q T

/-- Bounded function `L(φ) = F^1(φ) - F^2(φ)` produced by a `DGENEO`. -/
noncomputable def DGENEO.evalBoundedFun {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : DGENEO P Q T) (φ : P) : BoundedFun Y :=
  (L.fst φ : BoundedFun Y) - (L.snd φ : BoundedFun Y)

@[simp, grind =]
lemma DGENEO.evalBoundedFun_apply {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : DGENEO P Q T) (φ : P) (y : Y) :
    L.evalBoundedFun φ y = (L.fst φ : BoundedFun Y) y - (L.snd φ : BoundedFun Y) y := by rfl

/-- An `n`-parameter multi-DGENEO `L = (L^1, …, L^n)` consists of `n` DGENEOs from `P` to `Q`
associated with `T`. -/
abbrev MultiDGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) :=
  Fin n → DGENEO P Q T

/-- Multiparameter filtration map `Y → (Fin n → ℝ)` induced by a `MultiDGENEO` `L` at `φ`. -/
noncomputable def MultiDGENEO.eval {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} (L : MultiDGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) : ℝ :=
  (L i).evalBoundedFun φ y

lemma MultiDGENEO.eval_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : MultiDGENEO n P Q T) (φ : P) :
    L.eval φ = fun y i ↦ (L i).evalBoundedFun φ y := by rfl

@[simp, grind =]
lemma MultiDGENEO.eval_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : MultiDGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) :
    L.eval φ y i = (L i).evalBoundedFun φ y := by rfl

/-- Single coordinate of a mix-GENEO, chosen either as a single `GENEO` `F^i` or as a `DGENEO`
`L^i = F^{1,i} - F^{2,i}`. -/
inductive MixCoord {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group)
  /-- Coordinate given by a single `GENEO`. -/
  | geneo (F : GENEO P Q T)
  /-- Coordinate given by the difference `DGENEO` of two `GENEO`s. -/
  | dgeneo (L : DGENEO P Q T)

/-- Bounded function on `Y` produced by a `MixCoord` at `φ`. -/
noncomputable def MixCoord.evalBoundedFun {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (c : MixCoord P Q T) (φ : P) : BoundedFun Y :=
  match c with
  | .geneo F => (F φ : BoundedFun Y)
  | .dgeneo L => L.evalBoundedFun φ

@[simp, grind =]
lemma MixCoord.evalBoundedFun_geneo {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : GENEO P Q T) (φ : P) :
    (MixCoord.geneo F).evalBoundedFun φ = (F φ : BoundedFun Y) := by rfl

@[simp, grind =]
lemma MixCoord.evalBoundedFun_dgeneo {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : DGENEO P Q T) (φ : P) :
    (MixCoord.dgeneo L).evalBoundedFun φ = L.evalBoundedFun φ := by rfl

/-- An `n`-parameter mix-GENEO `M = (M^1, …, M^n)` chooses each coordinate `γ_i` to be either a
`GENEO` or a `DGENEO`. -/
abbrev MixGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group) :=
  Fin n → MixCoord P Q T

/-- Multiparameter filtration map `Y → (Fin n → ℝ)` induced by a `MixGENEO` `M` at `φ`. -/
noncomputable def MixGENEO.eval {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (M : MixGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) : ℝ :=
  (M i).evalBoundedFun φ y

lemma MixGENEO.eval_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (M : MixGENEO n P Q T) (φ : P) :
    M.eval φ = fun y i ↦ (M i).evalBoundedFun φ y := by rfl

@[simp, grind =]
lemma MixGENEO.eval_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (M : MixGENEO n P Q T) (φ : P) (y : Y) (i : Fin n) :
    M.eval φ y i = (M i).evalBoundedFun φ y := by rfl

/-- Canonical embedding of a `MultiGENEO` as a `MixGENEO`. -/
def MultiGENEO.toMixGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : MultiGENEO n P Q T) : MixGENEO n P Q T :=
  fun i ↦ MixCoord.geneo (F i)

@[simp, grind =]
lemma MultiGENEO.toMixGENEO_eval {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (F : MultiGENEO n P Q T) (φ : P) :
    F.toMixGENEO.eval φ = F.eval φ := by rfl

/-- Canonical embedding of a `MultiDGENEO` as a `MixGENEO`. -/
def MultiDGENEO.toMixGENEO {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
    (L : MultiDGENEO n P Q T) : MixGENEO n P Q T :=
  fun i ↦ MixCoord.dgeneo (L i)

@[simp, grind =]
lemma MultiDGENEO.toMixGENEO_eval {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} (L : MultiDGENEO n P Q T) (φ : P) :
    L.toMixGENEO.eval φ = L.eval φ := by rfl

/-! ### Multiparameter sublevel filtrations, persistent homology, and homeomorphism invariance -/

/-- Multiparameter sublevel filtration `𝒮(γ) : P ⥤ TopCat` of a function `γ : X → P`, defined on
the canonical thin poset category `Preorder.Diagram P TopCat`. -/
abbrev sublevelFiltration {X : Type u} [TopologicalSpace X] {P : Type*} [Preorder P]
    (γ : X → P) : Preorder.Diagram P TopCat.{u} :=
  TauCeti.sublevelFunctor γ

/-- Multiparameter sublevel persistent singular homology module `V(γ) : P ⥤ ModuleCat K` in
homological degree `m : ℕ` with coefficients in a ring `K`. -/
noncomputable abbrev sublevelPersistenceModule (K : Type u) [Ring K] (m : ℕ)
    {X : Type u} [TopologicalSpace X] {P : Type*} [Preorder P] (γ : X → P) :
    Preorder.Diagram P (ModuleCat.{u} K) :=
  AlgebraicTopology.sublevelPersistentHomologyFunctor γ (ModuleCat.{u} K) (ModuleCat.of K K) m

/-- Homeomorphism between sublevel sets `{x : X | γ x ≤ t}` and `{y : Y | γ (ι.symm y) ≤ t}`
induced by a homeomorphism `ι : X ≃ₜ Y`. -/
def sublevelLevelHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Type*} [Preorder P] (γ : X → P) (ι : X ≃ₜ Y) (t : P) :
    {x : X | γ x ≤ t} ≃ₜ {y : Y | γ (ι.symm y) ≤ t} where
  toFun x := ⟨ι x.1, by change γ (ι.symm (ι x.1)) ≤ t; rw [Homeomorph.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨ι.symm y.1, y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
lemma sublevelLevelHomeomorph_apply_coe {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Type*} [Preorder P] (γ : X → P) (ι : X ≃ₜ Y) (t : P) (x : {x : X | γ x ≤ t}) :
    ((sublevelLevelHomeomorph γ ι t x) : Y) = ι x.1 := by rfl

@[simp, grind =]
lemma sublevelLevelHomeomorph_symm_apply_coe {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Type*} [Preorder P] (γ : X → P) (ι : X ≃ₜ Y) (t : P)
    (y : {y : Y | γ (ι.symm y) ≤ t}) :
    ((sublevelLevelHomeomorph γ ι t).symm y : X) = ι.symm y.1 := by rfl

/-- Natural isomorphism `𝒮(γ) ≅ 𝒮(γ ∘ ι⁻¹)` in `Top^{P}` induced by a homeomorphism
`ι : X ≃ₜ Y`. -/
def sublevelHomeomorphIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Type*} [Preorder P] (γ : X → P) (ι : X ≃ₜ Y) :
    sublevelFiltration γ ≅ sublevelFiltration (fun y ↦ γ (ι.symm y)) :=
  NatIso.ofComponents
    (fun t ↦ TopCat.isoOfHomeo (sublevelLevelHomeomorph γ ι t))
    (fun {_ _} _ ↦ by
      ext x
      exact Subtype.ext rfl)

/-- Natural isomorphism `V(γ) ≅ V(γ ∘ ι⁻¹)` of multiparameter sublevel persistent singular
homology modules induced by a homeomorphism `ι : X ≃ₜ Y`. -/
noncomputable def sublevelPersistenceModuleHomeomorphIso (K : Type u) [Ring K] (m : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {P : Type*} [Preorder P]
    (γ : X → P) (ι : X ≃ₜ Y) :
    sublevelPersistenceModule K m γ ≅ sublevelPersistenceModule K m (fun y ↦ γ (ι.symm y)) :=
  ((Functor.whiskeringRight P TopCat.{u} (ModuleCat.{u} K)).obj
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) m).obj
      (ModuleCat.of K K))).mapIso (sublevelHomeomorphIso γ ι)

/-- Natural isomorphism `V(γ ∘ h) ≅ V(γ)` induced by precomposing a filtration function
`γ : Y → P` with a homeomorphism `h : X ≃ₜ Y`. -/
noncomputable def sublevelPersistenceModuleCompHomeomorphIso (K : Type u) [Ring K] (m : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {P : Type*} [Preorder P]
    (γ : Y → P) (h : X ≃ₜ Y) :
    sublevelPersistenceModule K m (fun x ↦ γ (h x)) ≅ sublevelPersistenceModule K m γ :=
  (sublevelPersistenceModuleHomeomorphIso K m (fun x ↦ γ (h x)) h).trans
    (eqToIso (by congr 1; ext y; simp))

/-- Precomposing the second filtration function with a homeomorphism `h : X ≃ₜ Y` preserves the
diagonal interleaving distance of multiparameter sublevel persistent homology. -/
theorem diagInterleavingDist_sublevelPersistenceModule_comp_homeomorph
    (K : Type u) [Ring K] (m : ℕ) {ι : Type*}
    {W X Y : Type u} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (γ₁ : W → ι → ℝ) (γ₂ : Y → ι → ℝ) (h : X ≃ₜ Y) :
    diagInterleavingDist (sublevelPersistenceModule K m γ₁)
      (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x))) =
    diagInterleavingDist (sublevelPersistenceModule K m γ₁)
      (sublevelPersistenceModule K m γ₂) := by
  have hiso := sublevelPersistenceModuleCompHomeomorphIso K m γ₂ h
  apply le_antisymm
  · calc
      diagInterleavingDist (sublevelPersistenceModule K m γ₁)
          (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x)))
        ≤ diagInterleavingDist (sublevelPersistenceModule K m γ₁)
            (sublevelPersistenceModule K m γ₂) +
          diagInterleavingDist (sublevelPersistenceModule K m γ₂)
            (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x))) :=
        interleavingDist_triangle _ _ _ _ _
      _ = diagInterleavingDist (sublevelPersistenceModule K m γ₁)
            (sublevelPersistenceModule K m γ₂) := by
        rw [diagInterleavingDist_def (sublevelPersistenceModule K m γ₂),
          interleavingDist_eq_zero_of_iso _ _ hiso.symm, add_zero]
  · calc
      diagInterleavingDist (sublevelPersistenceModule K m γ₁)
          (sublevelPersistenceModule K m γ₂)
        ≤ diagInterleavingDist (sublevelPersistenceModule K m γ₁)
            (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x))) +
          diagInterleavingDist (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x)))
            (sublevelPersistenceModule K m γ₂) :=
        interleavingDist_triangle _ _ _ _ _
      _ = diagInterleavingDist (sublevelPersistenceModule K m γ₁)
            (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x))) := by
        rw [diagInterleavingDist_def (sublevelPersistenceModule K m (fun x ↦ γ₂ (h x))),
          interleavingDist_eq_zero_of_iso _ _ hiso, add_zero]

end Papers.arxiv_2401_04332
