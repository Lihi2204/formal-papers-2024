module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Poursanidis, Patrick Link, Jochen
   Schmid, Uwe Teicher, "Incorporating Shape Knowledge into Regression Models",
   arXiv:2409.17084 (v1), https://arxiv.org/abs/2409.17084v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology

/-!
# Linear-in-Parameters Shape Constraints and Differential Characterizations

This module formalizes the linear-in-parameters regression ansatz, induced convex hypothesis
space, coordinate partial derivatives, qualitative functional shape predicates, and algebraic
semi-infinite programming (SIP) constraint functions together with their exact differential
equivalences on convex domains with nonempty interior under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_17084.linearModel`, `Papers.arxiv_2409_17084.hypothesisSpace`,
  `Papers.arxiv_2409_17084.convex_hypothesisSpace`: linear-in-parameters regression model
  $\widehat{y}_w(x) = \langle w, \phi(x) \rangle$ and convexity of the hypothesis space.
- `Papers.arxiv_2409_17084.coordBasis`, `Papers.arxiv_2409_17084.partialDeriv`,
  `Papers.arxiv_2409_17084.partialDeriv2`,
  `Papers.arxiv_2409_17084.partialDeriv_linearModel`,
  `Papers.arxiv_2409_17084.partialDeriv2_linearModel`: coordinate partial derivatives and
  linearity through inner-product regression models.
- `Papers.arxiv_2409_17084.IsLowerBoundedOn`, `Papers.arxiv_2409_17084.IsUpperBoundedOn`,
  `Papers.arxiv_2409_17084.IsCoordMonoIncOn`, `Papers.arxiv_2409_17084.IsCoordMonoDecOn`,
  `Papers.arxiv_2409_17084.IsCoordConvexOn`, `Papers.arxiv_2409_17084.IsCoordConcaveOn`,
  `Papers.arxiv_2409_17084.affineParamConstraint`,
  `Papers.arxiv_2409_17084.lowerBoundConstraint`,
  `Papers.arxiv_2409_17084.upperBoundConstraint`,
  `Papers.arxiv_2409_17084.monoIncConstraint`, `Papers.arxiv_2409_17084.monoDecConstraint`,
  `Papers.arxiv_2409_17084.coordConvexConstraint`,
  `Papers.arxiv_2409_17084.coordConcaveConstraint`: qualitative shape predicates and
  affine-in-parameters SIP constraints.
- `Papers.arxiv_2409_17084.isLowerBoundedOn_linearModel_iff`,
  `Papers.arxiv_2409_17084.isUpperBoundedOn_linearModel_iff`,
  `Papers.arxiv_2409_17084.isCoordMonoIncOn_linearModel_iff`,
  `Papers.arxiv_2409_17084.isCoordMonoDecOn_linearModel_iff`,
  `Papers.arxiv_2409_17084.isCoordConvexOn_linearModel_iff`,
  `Papers.arxiv_2409_17084.isCoordConcaveOn_linearModel_iff`: exact equivalences between
  qualitative shape constraints and pointwise SIP inequalities on convex domains with nonempty
  interior.

## Source correspondence

Anchored to `author.tex` (`arXiv:2409.17084v1`):

- `\label{sec:methods}`, `\label{eq:shape-constrained-regression}`:
  linear-in-parameters model ansatz, hypothesis space, coordinate monotonicity and convexity
  constraints, affine-in-parameters constraint representation, and differential equivalence
  criteria.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimization

/-- A semi-infinite optimization program with decision space `X`, constraint index type `Idx`,
base domain `baseSet`, active index set `indexSet`, objective `obj`, and inequality constraints
`constraint x u ≤ 0`. -/
structure SemiInfiniteProgram (X Idx : Type*) where
  /-- Base feasible domain of decision variables. -/
  baseSet : Set X
  /-- Index set of semi-infinite inequality constraints. -/
  indexSet : Set Idx
  /-- Objective function to be minimized. -/
  obj : X → ℝ
  /-- Constraint function `constraint x u ≤ 0` for `u ∈ indexSet`. -/
  constraint : X → Idx → ℝ

namespace SemiInfiniteProgram

variable {X Idx : Type*}

/-- Feasible set of `P` subject to the subset `S` of constraints. -/
def feasibleOn (P : SemiInfiniteProgram X Idx) (S : Set Idx) : Set X :=
  {x ∈ P.baseSet | ∀ u ∈ S, P.constraint x u ≤ 0}

/-- Full feasible set of `P` over `P.indexSet`. -/
def feasibleSet (P : SemiInfiniteProgram X Idx) : Set X :=
  P.feasibleOn P.indexSet

/-- Feasibility predicate for `P`. -/
def IsFeasible (P : SemiInfiniteProgram X Idx) (x : X) : Prop :=
  x ∈ P.feasibleSet

/-- Global optimality of `x` on the constraint subset `S`. -/
def IsOptimalOn (P : SemiInfiniteProgram X Idx) (S : Set Idx) (x : X) : Prop :=
  x ∈ P.feasibleOn S ∧ IsMinOn P.obj (P.feasibleOn S) x

/-- Global optimality of `x` for `P`. -/
def IsOptimal (P : SemiInfiniteProgram X Idx) (x : X) : Prop :=
  P.IsOptimalOn P.indexSet x

@[simp]
theorem mem_feasibleOn_iff {P : SemiInfiniteProgram X Idx} {S : Set Idx} {x : X} :
    x ∈ P.feasibleOn S ↔ x ∈ P.baseSet ∧ ∀ u ∈ S, P.constraint x u ≤ 0 := Iff.rfl

@[simp]
theorem mem_feasibleSet_iff {P : SemiInfiniteProgram X Idx} {x : X} :
    x ∈ P.feasibleSet ↔ x ∈ P.baseSet ∧ ∀ u ∈ P.indexSet, P.constraint x u ≤ 0 := Iff.rfl

@[simp]
theorem feasibleOn_empty (P : SemiInfiniteProgram X Idx) :
    P.feasibleOn ∅ = P.baseSet := by
  ext x; simp [feasibleOn]

theorem feasibleOn_subset_baseSet (P : SemiInfiniteProgram X Idx) (S : Set Idx) :
    P.feasibleOn S ⊆ P.baseSet := fun _ hx ↦ hx.1

theorem feasibleOn_anti {P : SemiInfiniteProgram X Idx} {S₁ S₂ : Set Idx} (hS : S₁ ⊆ S₂) :
    P.feasibleOn S₂ ⊆ P.feasibleOn S₁ := fun _ hx ↦ ⟨hx.1, fun u hu ↦ hx.2 u (hS hu)⟩

theorem isOptimalOn_iff {P : SemiInfiniteProgram X Idx} {S : Set Idx} {x : X} :
    P.IsOptimalOn S x ↔ x ∈ P.feasibleOn S ∧ IsMinOn P.obj (P.feasibleOn S) x := Iff.rfl

theorem isOptimal_iff {P : SemiInfiniteProgram X Idx} {x : X} :
    P.IsOptimal x ↔ x ∈ P.feasibleSet ∧ IsMinOn P.obj P.feasibleSet x := Iff.rfl

theorem obj_le_of_isOptimalOn {P : SemiInfiniteProgram X Idx} {S : Set Idx} {x y : X}
    (hx : P.IsOptimalOn S x) (hy : y ∈ P.feasibleOn S) : P.obj x ≤ P.obj y :=
  isMinOn_iff.1 hx.2 y hy

theorem obj_le_of_isOptimal {P : SemiInfiniteProgram X Idx} {x y : X}
    (hx : P.IsOptimal x) (hy : y ∈ P.feasibleSet) : P.obj x ≤ P.obj y :=
  P.obj_le_of_isOptimalOn hx hy

theorem obj_le_of_isOptimalOn_of_subset {P : SemiInfiniteProgram X Idx} {S₁ S₂ : Set Idx}
    {x y : X} (hS : S₁ ⊆ S₂) (hx : P.IsOptimalOn S₁ x) (hy : y ∈ P.feasibleOn S₂) :
    P.obj x ≤ P.obj y :=
  P.obj_le_of_isOptimalOn hx (P.feasibleOn_anti hS hy)

theorem isOptimalOn_of_subset {P : SemiInfiniteProgram X Idx} {S₁ S₂ : Set Idx} {x : X}
    (hS : S₁ ⊆ S₂) (hx : P.IsOptimalOn S₁ x) (hx₂ : x ∈ P.feasibleOn S₂) :
    P.IsOptimalOn S₂ x :=
  ⟨hx₂, isMinOn_iff.2 fun _ hy ↦ P.obj_le_of_isOptimalOn hx (P.feasibleOn_anti hS hy)⟩

theorem convex_feasibleOn [AddCommMonoid X] [Module ℝ X] {P : SemiInfiniteProgram X Idx}
    {S : Set Idx} (hW : Convex ℝ P.baseSet)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) :
    Convex ℝ (P.feasibleOn S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hW hx.1 hy.1 ha hb hab, fun u hu ↦ ?_⟩
  have hconv := (hg u hu).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 u hu))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 u hu)))

theorem exists_isOptimal_of_isCompact [TopologicalSpace X] {P : SemiInfiniteProgram X Idx}
    (hcomp : IsCompact P.baseSet) (hobj : ContinuousOn P.obj P.baseSet)
    (hg : ∀ u ∈ P.indexSet, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet)
    (hne : P.feasibleSet.Nonempty) : ∃ x, P.IsOptimal x := by
  have : CompactSpace P.baseSet := isCompact_iff_compactSpace.mp hcomp
  let F : Set P.baseSet := ⋂ u ∈ P.indexSet,
    (P.baseSet.domRestrict fun x ↦ P.constraint x u) ⁻¹' Set.Iic 0
  have hF_closed : IsClosed F :=
    isClosed_biInter fun u hu ↦ isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp
      (hg u hu))
  have hF_img : ((↑) : P.baseSet → X) '' F = P.feasibleSet := by
    ext x
    constructor
    · rintro ⟨⟨x, hxW⟩, hxF, rfl⟩
      refine ⟨hxW, fun u hu ↦ ?_⟩
      simp only [F, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Set.domRestrict_apply] at hxF
      exact hxF u hu
    · rintro ⟨hxW, hxg⟩
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      simp only [F, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Set.domRestrict_apply]
      exact hxg
  have hfeas_comp : IsCompact P.feasibleSet := by
    rw [← hF_img]
    exact hF_closed.isCompact.image continuous_subtype_val
  obtain ⟨x, hx, hmin⟩ := hfeas_comp.exists_isMinOn hne
    (hobj.mono (P.feasibleOn_subset_baseSet P.indexSet))
  exact ⟨x, hx, hmin⟩

end SemiInfiniteProgram

end Optimization

namespace Papers.arxiv_2409_17084

/-! ### 1. Linear-in-Parameters Regression Model and Hypothesis Space -/

section LinearModel

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Linear-in-parameters regression model $\widehat{y}_w(x) = \langle w, \phi(x) \rangle$ on
`EuclideanSpace ℝ (Fin d)` parameterized by $w \in \mathrm{EuclideanSpace}\;\mathbb{R}\;\iota$. -/
noncomputable def linearModel (w : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ w (φ x)

theorem linearModel_def (w : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    linearModel w φ = fun x ↦ inner ℝ w (φ x) := rfl

@[simp, grind =]
theorem linearModel_apply (w : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel w φ x = inner ℝ w (φ x) := rfl

theorem linearModel_add (w₁ w₂ : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel (w₁ + w₂) φ x = linearModel w₁ φ x + linearModel w₂ φ x :=
  inner_add_left w₁ w₂ (φ x)

theorem linearModel_smul (a : ℝ) (w : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel (a • w) φ x = a * linearModel w φ x := real_inner_smul_left w (φ x) a

theorem linearModel_zero (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : linearModel 0 φ x = 0 := inner_zero_left (φ x)

theorem linearModel_sub (w₁ w₂ : EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel (w₁ - w₂) φ x = linearModel w₁ φ x - linearModel w₂ φ x :=
  inner_sub_left w₁ w₂ (φ x)

/-- Hypothesis space $\{\widehat{y}_w : w \in W\}$ of linear-in-parameters regression functions. -/
noncomputable def hypothesisSpace (W : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  (fun w ↦ linearModel w φ) '' W

theorem hypothesisSpace_def (W : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    hypothesisSpace W φ = (fun w ↦ linearModel w φ) '' W := rfl

@[simp, grind =]
theorem mem_hypothesisSpace_iff {W : Set (EuclideanSpace ℝ ι)}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ hypothesisSpace W φ ↔ ∃ w ∈ W, linearModel w φ = f := Iff.rfl

/-- Convexity of `hypothesisSpace W φ` whenever the parameter domain `W` is convex. -/
theorem convex_hypothesisSpace {W : Set (EuclideanSpace ℝ ι)} (hW : Convex ℝ W)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) : Convex ℝ (hypothesisSpace W φ) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, hW hw₁ hw₂ ha hb hab, ?_⟩
  ext x; simp [linearModel_apply, inner_add_left, real_inner_smul_left]

end LinearModel

/-! ### 2. Coordinate Partial Derivatives and Shape Constraint Equivalences -/

section PartialDerivativesAndShapes

/-- Standard $j$-th unit coordinate vector $e_j$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordBasis (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single j (1 : ℝ)

theorem coordBasis_def (d : ℕ) (j : Fin d) :
    coordBasis d j = EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem coordBasis_apply (d : ℕ) (j k : Fin d) :
    coordBasis d j k = if k = j then 1 else 0 := by simp [coordBasis]

@[simp]
theorem norm_coordBasis (d : ℕ) (j : Fin d) : ‖coordBasis d j‖ = 1 := by simp [coordBasis]

/-- First coordinate partial derivative $\partial_{x_j} f(x) = Df(x)(e_j)$. -/
noncomputable def partialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ f x (coordBasis d j)

theorem partialDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) :
    partialDeriv j f = fun x ↦ fderiv ℝ f x (coordBasis d j) := rfl

@[simp, grind =]
theorem partialDeriv_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j f x = fderiv ℝ f x (coordBasis d j) := rfl

/-- Pure second coordinate partial derivative $\partial_{x_j}^2 f(x)$ along coordinate `j`. -/
noncomputable def partialDeriv2 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  partialDeriv j (partialDeriv j f) x

theorem partialDeriv2_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) :
    partialDeriv2 j f = partialDeriv j (partialDeriv j f) := rfl

@[simp, grind =]
theorem partialDeriv2_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 j f x = partialDeriv j (partialDeriv j f) x := rfl

/-- Directional-slice derivative bridge at `x + t • coordBasis d j`. -/
theorem hasDerivAt_coordSlice {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • coordBasis d j)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • coordBasis d j))
      (partialDeriv j f (x + t • coordBasis d j)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • coordBasis d j) (coordBasis d j) t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const (coordBasis d j)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

/-- Directional-slice derivative at `t = 0`. -/
theorem hasDerivAt_coordSlice_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • coordBasis d j)) (partialDeriv j f x) 0 := by
  simpa using hasDerivAt_coordSlice j (x := x) (t := 0) (by simpa using hf)

theorem continuous_partialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f) :
    Continuous (partialDeriv j f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem contDiff_one_partialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialDeriv j f) :=
  (ContinuousLinearMap.apply ℝ E (coordBasis d j)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

theorem continuous_partialDeriv2 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 2 f) :
    Continuous (partialDeriv2 j f) :=
  continuous_partialDeriv j (contDiff_one_partialDeriv j hf)

/-- First partial derivative of `linearModel w φ`:
$\partial_{x_j}(\langle w, \phi(x) \rangle) = \langle w, \partial_{x_j}\phi(x) \rangle$. -/
theorem partialDeriv_linearModel {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv j (linearModel w φ) x = inner ℝ w (partialDeriv j φ x) := by
  have hf := fderiv_inner_apply (𝕜 := ℝ) (differentiableAt_const w) hφ (coordBasis d j)
  change fderiv ℝ (fun t ↦ inner ℝ w (φ t)) x (coordBasis d j) =
    inner ℝ w (fderiv ℝ φ x (coordBasis d j))
  simpa [fderiv_const] using hf

/-- Second partial derivative of `linearModel w φ` under `ContDiff ℝ 2 φ`:
$\partial_{x_j}^2(\langle w, \phi(x) \rangle) = \langle w, \partial_{x_j}^2\phi(x) \rangle$. -/
theorem partialDeriv2_linearModel {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 j (linearModel w φ) x = inner ℝ w (partialDeriv2 j φ x) := by
  have hdiff_φ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hfun : partialDeriv j (linearModel w φ) = linearModel w (partialDeriv j φ) := by
    ext z; exact partialDeriv_linearModel j w (hdiff_φ z)
  have hdiff_dφ : Differentiable ℝ (partialDeriv j φ) :=
    (contDiff_one_partialDeriv j hφ).differentiable one_ne_zero
  rw [partialDeriv2_apply, hfun]
  exact partialDeriv_linearModel j w (hdiff_dφ x)

/-- Lower-bound shape property $c \le f(x)$ for all $x \in X$. -/
def IsLowerBoundedOn {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ x ∈ X, c ≤ f x

theorem isLowerBoundedOn_def {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : IsLowerBoundedOn c f X = (∀ x ∈ X, c ≤ f x) := rfl

/-- Upper-bound shape property $f(x) \le C$ for all $x \in X$. -/
def IsUpperBoundedOn {d : ℕ} (C : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ x ∈ X, f x ≤ C

theorem isUpperBoundedOn_def {d : ℕ} (C : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : IsUpperBoundedOn C f X = (∀ x ∈ X, f x ≤ C) := rfl

/-- Coordinatewise monotonic increasingness of `f` on `X` along coordinate `j`. -/
def IsCoordMonoIncOn {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X → (∀ k ≠ j, x k = y k) → x j ≤ y j → f x ≤ f y

theorem isCoordMonoIncOn_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordMonoIncOn j f X = (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X →
      (∀ k ≠ j, x k = y k) → x j ≤ y j → f x ≤ f y) := rfl

/-- Coordinatewise monotonic decreasingness of `f` on `X` along coordinate `j`. -/
def IsCoordMonoDecOn {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X → (∀ k ≠ j, x k = y k) → x j ≤ y j → f y ≤ f x

theorem isCoordMonoDecOn_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordMonoDecOn j f X = (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X →
      (∀ k ≠ j, x k = y k) → x j ≤ y j → f y ≤ f x) := rfl

/-- Coordinatewise convexity of `f` on `X` along coordinate `j`. -/
def IsCoordConvexOn {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X → (∀ k ≠ j, x k = y k) →
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) ≤ a * f x + b * f y

theorem isCoordConvexOn_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordConvexOn j f X = (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X →
      (∀ k ≠ j, x k = y k) → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ a * f x + b * f y) := rfl

/-- Coordinatewise concavity of `f` on `X` along coordinate `j`. -/
def IsCoordConcaveOn {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X → (∀ k ≠ j, x k = y k) →
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → a * f x + b * f y ≤ f (a • x + b • y)

theorem isCoordConcaveOn_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordConcaveOn j f X = (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, x ∈ X → y ∈ X →
      (∀ k ≠ j, x k = y k) → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * f x + b * f y ≤ f (a • x + b • y)) := rfl

theorem isCoordMonoDecOn_iff_neg {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordMonoDecOn j f X ↔ IsCoordMonoIncOn j (fun x ↦ -f x) X := by
  simp only [IsCoordMonoDecOn, IsCoordMonoIncOn, neg_le_neg_iff]

theorem isCoordConcaveOn_iff_neg {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordConcaveOn j f X ↔ IsCoordConvexOn j (fun x ↦ -f x) X :=
  ⟨fun h _ _ hx hy hc _ _ ha hb hab ↦ by linarith [h hx hy hc ha hb hab],
   fun h _ _ hx hy hc _ _ ha hb hab ↦ by linarith [h hx hy hc ha hb hab]⟩

/-- General affine-in-parameters SIP constraint $g(w, x) = \langle w, \psi(x) \rangle + c(x)$. -/
noncomputable def affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ w (ψ x) + c x

theorem affineParamConstraint_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    affineParamConstraint ψ c = fun w x ↦ inner ℝ w (ψ x) + c x := rfl

@[simp, grind =]
theorem affineParamConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    affineParamConstraint ψ c w x = inner ℝ w (ψ x) + c x := rfl

/-- Lower-bound SIP constraint $g(w, x) = c - \widehat{y}_w(x)$. -/
noncomputable def lowerBoundConstraint {d : ℕ} {ι : Type*} [Fintype ι] (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := c - linearModel w φ x

theorem lowerBoundConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    lowerBoundConstraint c φ = fun w x ↦ c - linearModel w φ x := rfl

@[simp, grind =]
theorem lowerBoundConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : lowerBoundConstraint c φ w x = c - linearModel w φ x := rfl

/-- Upper-bound SIP constraint $g(w, x) = \widehat{y}_w(x) - C$. -/
noncomputable def upperBoundConstraint {d : ℕ} {ι : Type*} [Fintype ι] (C : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := linearModel w φ x - C

theorem upperBoundConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (C : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    upperBoundConstraint C φ = fun w x ↦ linearModel w φ x - C := rfl

@[simp, grind =]
theorem upperBoundConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (C : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : upperBoundConstraint C φ w x = linearModel w φ x - C := rfl

/-- Monotonic-increasing SIP constraint $g(w, x) = -\langle w, \partial_{x_j}\phi(x) \rangle$. -/
noncomputable def monoIncConstraint {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -inner ℝ w (partialDeriv j φ x)

theorem monoIncConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    monoIncConstraint j φ = fun w x ↦ -inner ℝ w (partialDeriv j φ x) := rfl

@[simp, grind =]
theorem monoIncConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    monoIncConstraint j φ w x = -inner ℝ w (partialDeriv j φ x) := rfl

/-- Monotonic-decreasing SIP constraint $g(w, x) = \langle w, \partial_{x_j}\phi(x) \rangle$. -/
noncomputable def monoDecConstraint {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ w (partialDeriv j φ x)

theorem monoDecConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    monoDecConstraint j φ = fun w x ↦ inner ℝ w (partialDeriv j φ x) := rfl

@[simp, grind =]
theorem monoDecConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    monoDecConstraint j φ w x = inner ℝ w (partialDeriv j φ x) := rfl

/-- Coordinate-convexity SIP constraint $g(w, x) = -\langle w, \partial_{x_j}^2\phi(x) \rangle$. -/
noncomputable def coordConvexConstraint {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -inner ℝ w (partialDeriv2 j φ x)

theorem coordConvexConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    coordConvexConstraint j φ = fun w x ↦ -inner ℝ w (partialDeriv2 j φ x) := rfl

@[simp, grind =]
theorem coordConvexConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordConvexConstraint j φ w x = -inner ℝ w (partialDeriv2 j φ x) := rfl

/-- Coordinate-concavity SIP constraint $g(w, x) = \langle w, \partial_{x_j}^2\phi(x) \rangle$. -/
noncomputable def coordConcaveConstraint {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ w (partialDeriv2 j φ x)

theorem coordConcaveConstraint_def {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    coordConcaveConstraint j φ = fun w x ↦ inner ℝ w (partialDeriv2 j φ x) := rfl

@[simp, grind =]
theorem coordConcaveConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordConcaveConstraint j φ w x = inner ℝ w (partialDeriv2 j φ x) := rfl

theorem lowerBoundConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    lowerBoundConstraint c φ = affineParamConstraint (fun x ↦ -φ x) (fun _ ↦ c) := by
  ext w x; simp [lowerBoundConstraint_apply, affineParamConstraint_apply, sub_eq_add_neg, add_comm]

theorem upperBoundConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (C : ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    upperBoundConstraint C φ = affineParamConstraint φ (fun _ ↦ -C) := by
  ext w x; simp [upperBoundConstraint_apply, affineParamConstraint_apply, sub_eq_add_neg]

theorem monoIncConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    monoIncConstraint j φ = affineParamConstraint (fun x ↦ -partialDeriv j φ x) 0 := by
  ext w x; simp [monoIncConstraint_apply, affineParamConstraint_apply]

theorem monoDecConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    monoDecConstraint j φ = affineParamConstraint (partialDeriv j φ) 0 := by
  ext w x; simp [monoDecConstraint_apply, affineParamConstraint_apply]

theorem coordConvexConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    coordConvexConstraint j φ = affineParamConstraint (fun x ↦ -partialDeriv2 j φ x) 0 := by
  ext w x; simp [coordConvexConstraint_apply, affineParamConstraint_apply]

theorem coordConcaveConstraint_eq_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    coordConcaveConstraint j φ = affineParamConstraint (partialDeriv2 j φ) 0 := by
  ext w x; simp [coordConcaveConstraint_apply, affineParamConstraint_apply]

/-- Continuity of `w ↦ affineParamConstraint ψ c w x` for every fixed input `x`. -/
theorem continuous_affineParamConstraint_param {d : ℕ} {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (fun w ↦ affineParamConstraint ψ c w x) :=
  (continuous_id.inner continuous_const).add continuous_const

/-- Joint continuity of `(w, x) ↦ affineParamConstraint ψ c w x` on `W ×ˢ X` when `ψ` and `c` are
continuous on `X`. -/
theorem continuousOn_affineParamConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContinuousOn ψ X) (hc : ContinuousOn c X) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      affineParamConstraint ψ c p.1 p.2) (W ×ˢ X) :=
  (continuous_fst.continuousOn.inner
    (hψ.comp continuous_snd.continuousOn
      (fun p (hp : p ∈ W ×ˢ X) ↦ hp.2))).add
    (hc.comp continuous_snd.continuousOn (fun p (hp : p ∈ W ×ˢ X) ↦ hp.2))

/-- Convexity of `w ↦ affineParamConstraint ψ c w x` on any convex parameter set `s`. -/
theorem convexOn_affineParamConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ s (fun w ↦ affineParamConstraint ψ c w x) := by
  refine ⟨hs, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
  simp only [affineParamConstraint_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  linarith [congrArg (· * c x) hab]

theorem isLowerBoundedOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι] (c : ℝ)
    (w : EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsLowerBoundedOn c (linearModel w φ) X ↔ ∀ x ∈ X, lowerBoundConstraint c φ w x ≤ 0 := by
  simp only [IsLowerBoundedOn, lowerBoundConstraint_apply, sub_nonpos]

theorem isUpperBoundedOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι] (C : ℝ)
    (w : EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsUpperBoundedOn C (linearModel w φ) X ↔ ∀ x ∈ X, upperBoundConstraint C φ w x ≤ 0 := by
  simp only [IsUpperBoundedOn, upperBoundConstraint_apply, sub_nonpos]

private lemma eq_add_sub_smul_coordBasis {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hcoord : ∀ k ≠ j, x k = y k) : y = x + (y j - x j) • coordBasis d j := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [coordBasis_apply]
  · simp [coordBasis_apply, hkj, hcoord k hkj]

private lemma mem_of_coord_segment {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X)
    {x y : EuclideanSpace ℝ (Fin d)} {j : Fin d} (hx : x ∈ X) (hy : y ∈ X)
    (hcoord : ∀ k ≠ j, x k = y k) (hxy : x j ≤ y j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (y j - x j)) :
    x + s • coordBasis d j ∈ X := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq (sub_eq_zero.mpr heq.symm)) hs.1
    simpa [hs0] using hx
  · have hpos : 0 < y j - x j := sub_pos.mpr hlt
    let b : ℝ := s / (y j - x j)
    let a : ℝ := 1 - b
    have hcomb : a • x + b • y = x + s • coordBasis d j := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordBasis_apply, ↓reduceIte,
          mul_one]
        calc a * x k + b * y k = (a + b) * x k + b * (y k - x k) := by ring
          _ = x k + s := by rw [sub_add_cancel 1 b, one_mul, div_mul_cancel₀ s hpos.ne']
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordBasis_apply, hkj, ↓reduceIte,
          mul_zero, add_zero, ← hcoord k hkj]
        dsimp [a]; ring
    exact hcomb ▸ hX hx hy (sub_nonneg.mpr ((div_le_one hpos).mpr hs.2))
      (div_nonneg hs.1 hpos.le) (sub_add_cancel 1 b)

private lemma isCoordMonoIncOn_of_partialDeriv_nonneg {d : ℕ} {j : Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex ℝ X) (hf : Differentiable ℝ f) (hderiv : ∀ x ∈ X, 0 ≤ partialDeriv j f x) :
    IsCoordMonoIncOn j f X := by
  intro x y hx hy hcoord hxy
  let g : ℝ → ℝ := fun s ↦ f (x + s • coordBasis d j)
  have hg_deriv : ∀ s, HasDerivAt g (partialDeriv j f (x + s • coordBasis d j)) s :=
    fun s ↦ hasDerivAt_coordSlice j (hf _)
  have hg_mono : MonotoneOn g (Icc 0 (y j - x j)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (y j - x j))
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hg_deriv s).deriv]
        exact hderiv _ (mem_of_coord_segment hX hx hy hcoord hxy (interior_subset hs))
  have hle := hg_mono ⟨le_rfl, sub_nonneg.mpr hxy⟩ ⟨sub_nonneg.mpr hxy, le_rfl⟩ (sub_nonneg.mpr hxy)
  have hy_eq : g (y j - x j) = f y := by dsimp [g]; rw [← eq_add_sub_smul_coordBasis hcoord]
  simpa [g, hy_eq] using hle

private lemma partialDeriv_nonneg_of_isCoordMonoIncOn {d : ℕ} {j : Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex ℝ X) (hInt : (interior X).Nonempty) (hf : ContDiff ℝ 1 f)
    (hmono : IsCoordMonoIncOn j f X) : ∀ x ∈ X, 0 ≤ partialDeriv j f x := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hint_nn : ∀ z ∈ interior X, 0 ≤ partialDeriv j f z := fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hmem_b : ∀ s ∈ Ioo (-r) r, z + s • coordBasis d j ∈ X := fun s hs ↦ by
      apply hball
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_coordBasis, mul_one,
        Real.norm_eq_abs]
      exact abs_lt.mpr hs
    have hg_mono : MonotoneOn (fun s : ℝ ↦ f (z + s • coordBasis d j)) (Ioo (-r) r) :=
      fun s₁ hs₁ s₂ hs₂ hsle ↦ hmono (hmem_b s₁ hs₁) (hmem_b s₂ hs₂)
        (fun k hk ↦ by simp [coordBasis_apply, hk]) (by simp [coordBasis_apply, hsle])
    have hg0 := (hasDerivAt_coordSlice_zero j (hf_diff z)).hasDerivWithinAt (s := Ioo (-r) r)
    rw [← hg0.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ⟨neg_lt_zero.mpr hr, hr⟩)]
    exact hg_mono.derivWithin_nonneg
  obtain ⟨z₀, hz₀⟩ := hInt
  intro x hx
  let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (z₀ - x)
  have hcont : Continuous (fun t : ℝ ↦ partialDeriv j f (seg t)) :=
    (continuous_partialDeriv j hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have htend :
      Tendsto (fun t : ℝ ↦ partialDeriv j f (seg t)) (𝓝[>] 0) (𝓝 (partialDeriv j f x)) := by
    have h0 : seg 0 = x := by simp [seg]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hint_nn (seg t) (hX.add_smul_sub_mem_interior hx hz₀ ⟨ht.1, ht.2.le⟩)

/-- Sufficiency of `monoIncConstraint j φ w x ≤ 0` on any convex `X`. -/
theorem isCoordMonoIncOn_linearModel_of_constraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hφ : Differentiable ℝ φ)
    (hg : ∀ x ∈ X, monoIncConstraint j φ w x ≤ 0) : IsCoordMonoIncOn j (linearModel w φ) X := by
  refine isCoordMonoIncOn_of_partialDeriv_nonneg hX ((differentiable_const w).inner ℝ hφ)
    fun x hx ↦ ?_
  have h1 := hg x hx; rw [monoIncConstraint_apply] at h1; rw [partialDeriv_linearModel j w (hφ x)]
  linarith

/-- Exact characterization of coordinatewise monotonic increasingness of `linearModel w φ` on a
convex domain `X` with nonempty interior under `ContDiff ℝ 1 φ`. -/
theorem isCoordMonoIncOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hInt : (interior X).Nonempty)
    (hφ : ContDiff ℝ 1 φ) :
    IsCoordMonoIncOn j (linearModel w φ) X ↔ ∀ x ∈ X, monoIncConstraint j φ w x ≤ 0 := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  refine ⟨fun hmono x hx ↦ ?_, isCoordMonoIncOn_linearModel_of_constraint j w hX hdiff⟩
  have hnn := partialDeriv_nonneg_of_isCoordMonoIncOn (f := linearModel w φ)
    hX hInt (contDiff_const.inner ℝ hφ) hmono x hx
  rw [partialDeriv_linearModel j w (hdiff x)] at hnn; rw [monoIncConstraint_apply]; linarith

/-- Sufficiency of `monoDecConstraint j φ w x ≤ 0` on any convex `X`. -/
theorem isCoordMonoDecOn_linearModel_of_constraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hφ : Differentiable ℝ φ)
    (hg : ∀ x ∈ X, monoDecConstraint j φ w x ≤ 0) : IsCoordMonoDecOn j (linearModel w φ) X := by
  rw [isCoordMonoDecOn_iff_neg, show (fun x ↦ -linearModel w φ x) = linearModel (-w) φ by
    ext x; simp [linearModel_apply]]
  exact isCoordMonoIncOn_linearModel_of_constraint j (-w) hX hφ fun x hx ↦ by
    simpa [monoIncConstraint_apply, monoDecConstraint_apply] using hg x hx

/-- Exact characterization of coordinatewise monotonic decreasingness of `linearModel w φ` on a
convex domain `X` with nonempty interior under `ContDiff ℝ 1 φ`. -/
theorem isCoordMonoDecOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hInt : (interior X).Nonempty)
    (hφ : ContDiff ℝ 1 φ) :
    IsCoordMonoDecOn j (linearModel w φ) X ↔ ∀ x ∈ X, monoDecConstraint j φ w x ≤ 0 := by
  rw [isCoordMonoDecOn_iff_neg, show (fun x ↦ -linearModel w φ x) = linearModel (-w) φ by
    ext x; simp [linearModel_apply], isCoordMonoIncOn_linearModel_iff j (-w) hX hInt hφ]
  simp [monoIncConstraint_apply, monoDecConstraint_apply]

private lemma isCoordConvexOn_of_partialDeriv2_nonneg {d : ℕ} {j : Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex ℝ X) (hf : ContDiff ℝ 2 f) (hderiv2 : ∀ x ∈ X, 0 ≤ partialDeriv2 j f x) :
    IsCoordConvexOn j f X := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf_diff : Differentiable ℝ (partialDeriv j f) :=
    (contDiff_one_partialDeriv j hf).differentiable one_ne_zero
  intro x y hx hy hcoord a b ha hb hab
  wlog hxy : x j ≤ y j generalizing x y a b
  · have hswap := this hy hx (fun k hk ↦ (hcoord k hk).symm) hb ha (by linarith) (le_of_not_ge hxy)
    rwa [add_comm (b • y) (a • x), add_comm (b * f y) (a * f x)] at hswap
  let g : ℝ → ℝ := fun s ↦ f (x + s • coordBasis d j)
  let D : Set ℝ := Icc 0 (y j - x j)
  have hg_conv : ConvexOn ℝ D g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (y j - x j))
      (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      (fun s _ ↦ (hasDerivAt_coordSlice j (hf_diff _)).hasDerivWithinAt)
      (fun s _ ↦ (hasDerivAt_coordSlice j (hdf_diff _)).hasDerivWithinAt)
      (fun s hs ↦ hderiv2 _ (mem_of_coord_segment hX hx hy hcoord hxy (interior_subset hs)))
  have hstep := hg_conv.2 ⟨le_rfl, sub_nonneg.mpr hxy⟩ ⟨sub_nonneg.mpr hxy, le_rfl⟩ ha hb hab
  have hpt : x + (a • (0 : ℝ) + b • (y j - x j)) • coordBasis d j = a • x + b • y := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordBasis_apply, ↓reduceIte,
        mul_one, mul_zero, zero_add]
      calc x k + b * (y k - x k) = (1 - b) * x k + b * y k := by ring
        _ = a * x k + b * y k := by rw [show 1 - b = a by linarith]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordBasis_apply, hkj, ↓reduceIte,
        mul_zero, add_zero, ← hcoord k hkj]
      calc x k = (a + b) * x k := by rw [hab, one_mul]
        _ = a * x k + b * x k := by ring
  have hstep' : g (a • (0 : ℝ) + b • (y j - x j)) ≤ a * g 0 + b * g (y j - x j) := hstep
  have hy_eq : g (y j - x j) = f y := by dsimp [g]; rw [← eq_add_sub_smul_coordBasis hcoord]
  have hx_eq : g 0 = f x := by simp [g]
  dsimp only [g] at hstep'
  rwa [hpt, show f (x + (0 : ℝ) • coordBasis d j) = f x from hx_eq,
    show f (x + (y j - x j) • coordBasis d j) = f y from hy_eq] at hstep'

private lemma partialDeriv2_nonneg_of_isCoordConvexOn {d : ℕ} {j : Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex ℝ X) (hInt : (interior X).Nonempty) (hf : ContDiff ℝ 2 f)
    (hconv : IsCoordConvexOn j f X) : ∀ x ∈ X, 0 ≤ partialDeriv2 j f x := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf_diff : Differentiable ℝ (partialDeriv j f) :=
    (contDiff_one_partialDeriv j hf).differentiable one_ne_zero
  have hint_nn : ∀ z ∈ interior X, 0 ≤ partialDeriv2 j f z := fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    let g : ℝ → ℝ := fun s ↦ f (z + s • coordBasis d j)
    let g' : ℝ → ℝ := fun s ↦ partialDeriv j f (z + s • coordBasis d j)
    have hmem_b : ∀ s ∈ Ioo (-r) r, z + s • coordBasis d j ∈ X := fun s hs ↦ by
      apply hball
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_coordBasis, mul_one,
        Real.norm_eq_abs]
      exact abs_lt.mpr hs
    have hg_conv : ConvexOn ℝ (Ioo (-r) r) g := by
      refine ⟨convex_Ioo (-r) r, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
      have hpt : a • (z + s₁ • coordBasis d j) + b • (z + s₂ • coordBasis d j) =
          z + (a • s₁ + b • s₂) • coordBasis d j := by
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc a * (z k + s₁ * coordBasis d j k) + b * (z k + s₂ * coordBasis d j k)
            = (a + b) * z k + (a * s₁ + b * s₂) * coordBasis d j k := by ring
          _ = z k + (a * s₁ + b * s₂) * coordBasis d j k := by rw [hab, one_mul]
      have hstep := hconv (hmem_b s₁ hs₁) (hmem_b s₂ hs₂)
        (fun k hk ↦ by simp [coordBasis_apply, hk]) ha hb hab
      rw [hpt] at hstep; simpa [g, smul_eq_mul] using hstep
    have hderiv_g : ∀ s, HasDerivAt g (g' s) s := fun s ↦ hasDerivAt_coordSlice j (hf_diff _)
    have hg'_mono : MonotoneOn g' (Ioo (-r) r) := fun s₁ hs₁ s₂ hs₂ hsle ↦ by
      rw [← (hderiv_g s₁).deriv, ← (hderiv_g s₂).deriv]
      exact (hg_conv.monotoneOn_deriv fun s _ ↦ (hderiv_g s).differentiableAt) hs₁ hs₂ hsle
    have hg'0 := (hasDerivAt_coordSlice_zero j (hdf_diff z)).hasDerivWithinAt (s := Ioo (-r) r)
    rw [partialDeriv2_apply,
      ← hg'0.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ⟨neg_lt_zero.mpr hr, hr⟩)]
    exact hg'_mono.derivWithin_nonneg
  obtain ⟨z₀, hz₀⟩ := hInt
  intro x hx
  let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (z₀ - x)
  have hcont : Continuous (fun t : ℝ ↦ partialDeriv2 j f (seg t)) :=
    (continuous_partialDeriv2 j hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have htend :
      Tendsto (fun t : ℝ ↦ partialDeriv2 j f (seg t)) (𝓝[>] 0) (𝓝 (partialDeriv2 j f x)) := by
    have h0 : seg 0 = x := by simp [seg]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hint_nn (seg t) (hX.add_smul_sub_mem_interior hx hz₀ ⟨ht.1, ht.2.le⟩)

/-- Sufficiency of `coordConvexConstraint j φ w x ≤ 0` on any convex `X` under `ContDiff ℝ 2 φ`. -/
theorem isCoordConvexOn_linearModel_of_constraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hφ : ContDiff ℝ 2 φ)
    (hg : ∀ x ∈ X, coordConvexConstraint j φ w x ≤ 0) : IsCoordConvexOn j (linearModel w φ) X := by
  refine isCoordConvexOn_of_partialDeriv2_nonneg hX (contDiff_const.inner ℝ hφ) fun x hx ↦ ?_
  have h1 := hg x hx; rw [coordConvexConstraint_apply] at h1
  rw [partialDeriv2_linearModel j w hφ x]; linarith

/-- Exact characterization of coordinatewise convexity of `linearModel w φ` on a convex domain `X`
with nonempty interior under `ContDiff ℝ 2 φ`. -/
theorem isCoordConvexOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hInt : (interior X).Nonempty)
    (hφ : ContDiff ℝ 2 φ) :
    IsCoordConvexOn j (linearModel w φ) X ↔ ∀ x ∈ X, coordConvexConstraint j φ w x ≤ 0 := by
  refine ⟨fun hconv x hx ↦ ?_, isCoordConvexOn_linearModel_of_constraint j w hX hφ⟩
  have hnn := partialDeriv2_nonneg_of_isCoordConvexOn (f := linearModel w φ)
    hX hInt (contDiff_const.inner ℝ hφ) hconv x hx
  rw [partialDeriv2_linearModel j w hφ x] at hnn; rw [coordConvexConstraint_apply]; linarith

/-- Sufficiency of `coordConcaveConstraint j φ w x ≤ 0` on any convex `X` under `ContDiff ℝ 2 φ`. -/
theorem isCoordConcaveOn_linearModel_of_constraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hφ : ContDiff ℝ 2 φ)
    (hg : ∀ x ∈ X, coordConcaveConstraint j φ w x ≤ 0) :
    IsCoordConcaveOn j (linearModel w φ) X := by
  rw [isCoordConcaveOn_iff_neg, show (fun x ↦ -linearModel w φ x) = linearModel (-w) φ by
    ext x; simp [linearModel_apply]]
  exact isCoordConvexOn_linearModel_of_constraint j (-w) hX hφ fun x hx ↦ by
    simpa [coordConvexConstraint_apply, coordConcaveConstraint_apply] using hg x hx

/-- Exact characterization of coordinatewise concavity of `linearModel w φ` on a convex domain `X`
with nonempty interior under `ContDiff ℝ 2 φ`. -/
theorem isCoordConcaveOn_linearModel_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (w : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) (hInt : (interior X).Nonempty)
    (hφ : ContDiff ℝ 2 φ) :
    IsCoordConcaveOn j (linearModel w φ) X ↔ ∀ x ∈ X, coordConcaveConstraint j φ w x ≤ 0 := by
  rw [isCoordConcaveOn_iff_neg, show (fun x ↦ -linearModel w φ x) = linearModel (-w) φ by
    ext x; simp [linearModel_apply], isCoordConvexOn_linearModel_iff j (-w) hX hInt hφ]
  simp [coordConvexConstraint_apply, coordConcaveConstraint_apply]

end PartialDerivativesAndShapes

end Papers.arxiv_2409_17084
