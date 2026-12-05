module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Subinvariant metric functionals for nonexpansive mappings", arXiv:2407.04234 (v1),
   https://arxiv.org/abs/2407.04234, DOI: https://doi.org/10.1080/01630563.2025.2528908.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Pointwise
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Real

/-!
# Metric Functionals, Subinvariance, and Motivating Examples

This module formalizes Sections 1 and 2 of Armando W. Gutiérrez and Olavi Nevanlinna,
*"Subinvariant metric functionals for nonexpansive mappings"* (`arXiv:2407.04234v1`):

1. **Metric functionals and subinvariance** (Section 1):
   - `internalMetricFunctional`, `metricFunctionalSpace`, and `subsetMetricFunctionalSpace`:
     pointwise internal metric functionals $\mathbf{h}_w(x) = d(x, w) - d(o, w)$, the full
     compactification $E^\diamondsuit$, and subset closures $X^\diamondsuit$.
   - `injective_internalMetricFunctional`, `continuous_internalMetricFunctional`,
     `isCompact_metricFunctionalSpace`, `t2Space_metricFunctionalSpace`,
     `subsetMetricFunctionalSpace_subset`, `restrict_subsetMetricFunctionalSpace_mem`, and
     `extend_subsetMetricFunctionalSpace_mem`: injectivity and continuity of
     $w \mapsto \mathbf{h}_w$, compactness and Hausdorff separation of $E^\diamondsuit$, and
     restriction/extension between $X^\diamondsuit$ and $E^\diamondsuit$.
   - `IsSubinvariant`, `isFixedPt_of_isSubinvariant_internal`,
     `isSubinvariant_internal_of_isFixedPt`, and `isSubinvariant_internal_iff_isFixedPt`:
     subinvariance $f(Tx) \le f(x)$ and its equivalence with fixed points on internal metric
     functionals of nonexpansive maps.

2. **Commuting affine families and the shift example** (Section 2):
   - `averagedAffineMap`, `averagedAffineMap_comp_apply`, `commute_averagedAffineMap`, and
     `lipschitzWith_one_averagedAffineMap`: averaged operators $T_\mu x = (1 - \mu)x + \mu(Ax + b)$
     form a commuting family of nonexpansive mappings for $\mu \in (0, 1)$ when $\|A\| \le 1$.
   - `polyResidual`, `polyAffineMap`, `commute_polyAffineMap`, and
     `lipschitzWith_one_polyAffineMap`: polynomial affine maps $T_q x = p(A)x + q(A)b$ with
     $p(\lambda) = 1 - (1 - \lambda)q(\lambda)$ commute for all $q$ and are nonexpansive
     whenever $\|p(A)\| \le 1$.
   - `shiftOneSeq`, `shiftOneC0`, `shiftOneL1`, `shiftOneL2`, `shiftOneLInf`,
     `isometry_shiftOneC0`, `isometry_shiftOneL1`, `isometry_shiftOneL2`,
     `isometry_shiftOneLInf`: the affine right-shift isometry
     $T(x_0, x_1, \dots) = (1, x_0, x_1, \dots)$ on $c_0$, $\ell^1$, $\ell^2$, and $\ell^\infty$.
   - `constOneLInf`, `existsUnique_fixedPt_shiftOneLInf`, and
     `exists_ne_subinvariant_metricFunctional_shiftOneLInf`: unique fixed point in $\ell^\infty$
     together with a non-internal subinvariant metric functional in $\ell^\infty^\diamondsuit$.
   - `ex2L1Subinvariant` and `ex2C0Subinvariant`: explicit non-internal subinvariant metric
     functionals on $\ell^1$ and $c_0$.

## Main declarations

- `internalMetricFunctional`, `metricFunctionalSpace`, `subsetMetricFunctionalSpace`,
  `injective_internalMetricFunctional`, `continuous_internalMetricFunctional`,
  `isCompact_metricFunctionalSpace`, `t2Space_metricFunctionalSpace`,
  `subsetMetricFunctionalSpace_subset`, `restrict_subsetMetricFunctionalSpace_mem`,
  `extend_subsetMetricFunctionalSpace_mem`.
- `IsSubinvariant`, `isFixedPt_of_isSubinvariant_internal`,
  `isSubinvariant_internal_of_isFixedPt`, `isSubinvariant_internal_iff_isFixedPt`.
- `averagedAffineMap`, `averagedAffineMap_comp_apply`, `commute_averagedAffineMap`,
  `lipschitzWith_one_averagedAffineMap`, `polyResidual`, `polyAffineMap`,
  `commute_polyAffineMap`, `lipschitzWith_one_polyAffineMap`.
- `shiftOneSeq`, `shiftOneC0`, `shiftOneL1`, `shiftOneL2`, `shiftOneLInf`,
  `isometry_shiftOneC0`, `isometry_shiftOneL1`, `isometry_shiftOneL2`,
  `isometry_shiftOneLInf`, `shiftOneC0_affine`, `shiftOneL1_affine`, `shiftOneL2_affine`,
  `shiftOneLInf_affine`.
- `constOneLInf`, `existsUnique_fixedPt_shiftOneLInf`,
  `isSubinvariant_internal_shiftOneLInf_iff`,
  `exists_ne_subinvariant_metricFunctional_shiftOneLInf`.
- `ex2L1Subinvariant`, `ex2L1Subinvariant_mem_metricFunctionalSpace`,
  `ex2L1Subinvariant_shiftOneL1`, `isSubinvariant_ex2L1Subinvariant`,
  `not_exists_fixedPt_shiftOneL1`.
- `ex2C0Subinvariant`, `ex2C0Subinvariant_mem_metricFunctionalSpace`,
  `isSubinvariant_ex2C0Subinvariant`.

## Source correspondence

- Section 1, Definition 1.1: `internalMetricFunctional`, `metricFunctionalSpace`,
  `subsetMetricFunctionalSpace`.
- Section 1, Proposition 1.2: `injective_internalMetricFunctional`,
  `continuous_internalMetricFunctional`, `isCompact_metricFunctionalSpace`,
  `t2Space_metricFunctionalSpace`, `subsetMetricFunctionalSpace_subset`,
  `restrict_subsetMetricFunctionalSpace_mem`, `extend_subsetMetricFunctionalSpace_mem`.
- Section 1, Definition 1.3: `IsSubinvariant`.
- Section 1, Proposition 1.4 (`\label{proppu1}`): `isFixedPt_of_isSubinvariant_internal`,
  `isSubinvariant_internal_of_isFixedPt`, `isSubinvariant_internal_iff_isFixedPt`.
- Section 2, Example 2.1: `averagedAffineMap`, `averagedAffineMap_comp_apply`,
  `commute_averagedAffineMap`, `lipschitzWith_one_averagedAffineMap`, `polyResidual`,
  `polyAffineMap`, `commute_polyAffineMap`, `lipschitzWith_one_polyAffineMap`.
- Section 2, Example 2.2 (`\label{ex:1}`): `shiftOneSeq`, `shiftOneC0`, `shiftOneL1`,
  `shiftOneL2`, `shiftOneLInf`, `constOneLInf`, `existsUnique_fixedPt_shiftOneLInf`,
  `exists_ne_subinvariant_metricFunctional_shiftOneLInf`, `ex2L1Subinvariant`,
  `ex2C0Subinvariant`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2407_04234

/-! ### Section 1: Metric functionals and subinvariance -/

section SectionOne

/-- The internal metric functional based at $o \in X$ associated to $w \in X$, defined by
$\mathbf{h}_w(x) = d(x, w) - d(o, w)$. -/
abbrev internalMetricFunctional {X : Type*} [PseudoMetricSpace X] (o w : X) : X → ℝ :=
  Metric.metricFunctional o w

/-- Definitional unfolding of `internalMetricFunctional`. -/
theorem internalMetricFunctional_def {X : Type*} [PseudoMetricSpace X] (o w : X) :
    internalMetricFunctional o w = fun x ↦ dist x w - dist o w := rfl

/-- Evaluation formula for `internalMetricFunctional`. -/
@[simp, grind =] theorem internalMetricFunctional_apply {X : Type*} [PseudoMetricSpace X]
    (o w x : X) :
    internalMetricFunctional o w x = dist x w - dist o w := rfl

/-- The metric functional space $X^\diamondsuit$ based at $o \in X$: the closure of the internal
metric functionals $\{\mathbf{h}_w \mid w \in X\}$ in $X \to \mathbb{R}$ under pointwise
convergence. -/
abbrev metricFunctionalSpace {X : Type*} [PseudoMetricSpace X] (o : X) : Set (X → ℝ) :=
  Metric.MetricFunctionalSpace o

/-- Definitional unfolding of `metricFunctionalSpace`. -/
theorem metricFunctionalSpace_def {X : Type*} [PseudoMetricSpace X] (o : X) :
    metricFunctionalSpace o = closure (Set.range (internalMetricFunctional o)) := rfl

/-- Membership characterization for `metricFunctionalSpace`. -/
@[grind =] theorem mem_metricFunctionalSpace_iff {X : Type*} [PseudoMetricSpace X]
    {o : X} {h : X → ℝ} :
    h ∈ metricFunctionalSpace o ↔ h ∈ closure (Set.range (internalMetricFunctional o)) :=
  Iff.rfl

/-- The subset metric functional closure $S^\diamondsuit$ based at $o \in X$: the closure of
$\{\mathbf{h}_w \mid w \in S\}$ in $X \to \mathbb{R}$ under pointwise convergence. -/
abbrev subsetMetricFunctionalSpace {X : Type*} [PseudoMetricSpace X] (o : X) (S : Set X) :
    Set (X → ℝ) :=
  Metric.subsetMetricFunctionalSpace o S

/-- Definitional unfolding of `subsetMetricFunctionalSpace`. -/
theorem subsetMetricFunctionalSpace_def {X : Type*} [PseudoMetricSpace X] (o : X) (S : Set X) :
    subsetMetricFunctionalSpace o S = closure (internalMetricFunctional o '' S) := rfl

/-- Membership characterization for `subsetMetricFunctionalSpace`. -/
@[grind =] theorem mem_subsetMetricFunctionalSpace_iff {X : Type*} [PseudoMetricSpace X]
    {o : X} {S : Set X} {h : X → ℝ} :
    h ∈ subsetMetricFunctionalSpace o S ↔ h ∈ closure (internalMetricFunctional o '' S) :=
  Iff.rfl

/-- On any metric space $X$, the embedding $w \mapsto \mathbf{h}_w$ from $X$ into
$X \to \mathbb{R}$ is injective. -/
theorem injective_internalMetricFunctional {X : Type*} [MetricSpace X] (o : X) :
    Function.Injective (internalMetricFunctional o) :=
  Metric.injective_metricFunctional o

/-- On any pseudometric space $X$, the map $w \mapsto \mathbf{h}_w$ from $X$ into
$X \to \mathbb{R}$ is continuous with respect to pointwise convergence. -/
@[continuity, fun_prop] theorem continuous_internalMetricFunctional {X : Type*}
    [PseudoMetricSpace X] (o : X) :
    Continuous (internalMetricFunctional o) :=
  Metric.continuous_metricFunctional o

/-- The metric functional space $X^\diamondsuit$ is compact in $X \to \mathbb{R}$. -/
theorem isCompact_metricFunctionalSpace {X : Type*} [PseudoMetricSpace X] (o : X) :
    IsCompact (metricFunctionalSpace o) :=
  Metric.isCompact_metricFunctionalSpace o

/-- The metric functional space $X^\diamondsuit$ is Hausdorff in the subspace topology inherited
from $X \to \mathbb{R}$. -/
theorem t2Space_metricFunctionalSpace {X : Type*} [PseudoMetricSpace X] (o : X) :
    T2Space (metricFunctionalSpace o) :=
  inferInstance

/-- Every element of $S^\diamondsuit$ extends to an element of $X^\diamondsuit$ (as an ambient
functional on $X$, $S^\diamondsuit \subseteq X^\diamondsuit$). -/
theorem subsetMetricFunctionalSpace_subset {X : Type*} [PseudoMetricSpace X]
    (o : X) (S : Set X) :
    subsetMetricFunctionalSpace o S ⊆ metricFunctionalSpace o :=
  Metric.subsetMetricFunctionalSpace_subset o S

/-- When $o \in S$, restricting any $h \in S^\diamondsuit$ to $S$ yields an element of the
intrinsic metric functional space of $S$ based at $o$. -/
theorem restrict_subsetMetricFunctionalSpace_mem {X : Type*} [PseudoMetricSpace X]
    {o : X} {S : Set X} (ho : o ∈ S) {h : X → ℝ}
    (hh : h ∈ subsetMetricFunctionalSpace o S) :
    (fun x : S ↦ h x.1) ∈ metricFunctionalSpace (⟨o, ho⟩ : S) :=
  Metric.restrict_subsetMetricFunctionalSpace_mem ho hh

/-- When $o \in S$, every intrinsic metric functional $h_0 \in S^\diamondsuit$ extends to an
element of the ambient closure `subsetMetricFunctionalSpace o S` agreeing with $h_0$ on $S$. -/
theorem extend_subsetMetricFunctionalSpace_mem {X : Type*} [PseudoMetricSpace X]
    {o : X} {S : Set X} (ho : o ∈ S) {h₀ : S → ℝ}
    (hh₀ : h₀ ∈ metricFunctionalSpace (⟨o, ho⟩ : S)) :
    ∃ h ∈ subsetMetricFunctionalSpace o S, ∀ x : S, h x.1 = h₀ x :=
  Metric.exists_mem_subsetMetricFunctionalSpace_restrict_eq ho hh₀

/-- A functional $f : X \to \mathbb{R}$ is *subinvariant* for $T : X \to X$ if
$f(T x) \le f(x)$ for all $x \in X$. -/
abbrev IsSubinvariant {X : Type*} (T : X → X) (f : X → ℝ) : Prop :=
  Metric.IsSubinvariant T f

/-- Definitional unfolding of `IsSubinvariant`. -/
theorem isSubinvariant_def {X : Type*} (T : X → X) (f : X → ℝ) :
    IsSubinvariant T f = (∀ x : X, f (T x) ≤ f x) := rfl

/-- Logical characterization of `IsSubinvariant`. -/
@[grind =] theorem isSubinvariant_iff {X : Type*} {T : X → X} {f : X → ℝ} :
    IsSubinvariant T f ↔ ∀ x : X, f (T x) ≤ f x := Iff.rfl

/-- If an internal metric functional $\mathbf{h}_z$ on a metric space is subinvariant for $T$,
then $z$ is a fixed point of $T$. -/
theorem isFixedPt_of_isSubinvariant_internal {X : Type*} [MetricSpace X] {T : X → X} {o z : X}
    (h : IsSubinvariant T (internalMetricFunctional o z)) :
    Function.IsFixedPt T z :=
  Metric.isFixedPt_of_isSubinvariant_metricFunctional h

/-- If $T$ is nonexpansive ($1$-Lipschitz) and $z$ is a fixed point of $T$, then
$\mathbf{h}_z$ is subinvariant for $T$. -/
theorem isSubinvariant_internal_of_isFixedPt {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : LipschitzWith 1 T) {o z : X} (hz : Function.IsFixedPt T z) :
    IsSubinvariant T (internalMetricFunctional o z) :=
  Metric.isSubinvariant_metricFunctional_of_isFixedPt hT hz

/-- For a nonexpansive mapping $T$ on a metric space, $\mathbf{h}_z$ is subinvariant for $T$
if and only if $z$ is a fixed point of $T$. -/
theorem isSubinvariant_internal_iff_isFixedPt {X : Type*} [MetricSpace X] {T : X → X}
    (hT : LipschitzWith 1 T) {o z : X} :
    IsSubinvariant T (internalMetricFunctional o z) ↔ Function.IsFixedPt T z :=
  Metric.isSubinvariant_metricFunctional_iff_isFixedPt hT

end SectionOne

/-! ### Section 2: Commuting affine families and the shift example -/

section SectionTwo

/-! #### Averaged and polynomial affine families -/

/-- The averaged affine mapping $T_\mu x = (1 - \mu)x + \mu(Ax + b)$ associated to a bounded
linear operator $A : E \to E$, a vector $b \in E$, and a parameter $\mu \in \mathbb{R}$. -/
def averagedAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (μ : ℝ) : E → E :=
  fun x ↦ (1 - μ) • x + μ • (A x + b)

/-- Definitional unfolding of `averagedAffineMap`. -/
theorem averagedAffineMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (μ : ℝ) :
    averagedAffineMap A b μ = fun x ↦ (1 - μ) • x + μ • (A x + b) := rfl

/-- Evaluation formula for `averagedAffineMap`. -/
@[simp, grind =] theorem averagedAffineMap_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (b : E) (μ : ℝ) (x : E) :
    averagedAffineMap A b μ x = (1 - μ) • x + μ • (A x + b) := rfl

/-- Composition formula for two averaged affine mappings $T_\mu$ and $T_\nu$. -/
theorem averagedAffineMap_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (μ ν : ℝ) (x : E) :
    averagedAffineMap A b μ (averagedAffineMap A b ν x) =
      ((1 - μ) * (1 - ν)) • x + (ν - 2 * μ * ν + μ) • A x +
        (μ * ν) • A (A x + b) + (ν - μ * ν + μ) • b := by
  simp only [averagedAffineMap_apply, map_add, map_smul]
  module

/-- Any two averaged affine mappings $T_\mu$ and $T_\nu$ with the same $(A, b)$ commute. -/
theorem commute_averagedAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (μ ν : ℝ) :
    Function.Commute (averagedAffineMap A b μ) (averagedAffineMap A b ν) := by
  intro x
  rw [averagedAffineMap_comp_apply, averagedAffineMap_comp_apply]
  have h1 : (1 - μ) * (1 - ν) = (1 - ν) * (1 - μ) := by ring
  have h2 : ν - 2 * μ * ν + μ = μ - 2 * ν * μ + ν := by ring
  have h3 : μ * ν = ν * μ := by ring
  have h4 : ν - μ * ν + μ = μ - ν * μ + ν := by ring
  simp only [h1, h2, h3]
  rw [show ν - ν * μ + μ = μ - ν * μ + ν by ring]

/-- If $\|Ax\| \le \|x\|$ for all $x \in E$ and $\mu \in (0, 1)$, then `averagedAffineMap A b μ`
is nonexpansive ($1$-Lipschitz). -/
theorem lipschitzWith_one_averagedAffineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (b : E) {μ : ℝ}
    (hA : ∀ x : E, ‖A x‖ ≤ ‖x‖) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith 1 (averagedAffineMap A b μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, averagedAffineMap_apply,
    averagedAffineMap_apply]
  have hdiff : ((1 - μ) • x + μ • (A x + b)) - ((1 - μ) • y + μ • (A y + b)) =
      (1 - μ) • (x - y) + μ • A (x - y) := by
    rw [map_sub]
    module
  rw [hdiff]
  calc ‖(1 - μ) • (x - y) + μ • A (x - y)‖
      ≤ ‖(1 - μ) • (x - y)‖ + ‖μ • A (x - y)‖ := norm_add_le _ _
    _ = |1 - μ| * ‖x - y‖ + |μ| * ‖A (x - y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - μ) * ‖x - y‖ + μ * ‖A (x - y)‖ := by
        rw [abs_of_pos (sub_pos.mpr hμ.2), abs_of_pos hμ.1]
    _ ≤ (1 - μ) * ‖x - y‖ + μ * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hA (x - y)) hμ.1.le)
    _ = ‖x - y‖ := by ring

/-- The residual polynomial $p(\lambda) = 1 - (1 - \lambda) q(\lambda)$ associated to a
polynomial $q \in \mathbb{R}[X]$. -/
noncomputable def polyResidual (q : Polynomial ℝ) : Polynomial ℝ :=
  1 - (1 - Polynomial.X) * q

/-- Definitional unfolding of `polyResidual`. -/
theorem polyResidual_def (q : Polynomial ℝ) :
    polyResidual q = 1 - (1 - Polynomial.X) * q := rfl

/-- Formula for `polyResidual`. -/
@[simp, grind =] theorem polyResidual_eq (q : Polynomial ℝ) :
    polyResidual q = 1 - (1 - Polynomial.X) * q := rfl

/-- The polynomial affine mapping $T_q x = p(A)x + q(A)b$ where $p = \mathrm{polyResidual}\ q$. -/
noncomputable def polyAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (q : Polynomial ℝ) : E → E :=
  fun x ↦ Polynomial.aeval A (polyResidual q) x + Polynomial.aeval A q b

/-- Definitional unfolding of `polyAffineMap`. -/
theorem polyAffineMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (q : Polynomial ℝ) :
    polyAffineMap A b q =
      fun x ↦ Polynomial.aeval A (polyResidual q) x + Polynomial.aeval A q b := rfl

/-- Evaluation formula for `polyAffineMap`. -/
@[simp, grind =] theorem polyAffineMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (q : Polynomial ℝ) (x : E) :
    polyAffineMap A b q x =
      Polynomial.aeval A (polyResidual q) x + Polynomial.aeval A q b := rfl

/-- For any two polynomials $q_1, q_2 \in \mathbb{R}[X]$, the affine maps `polyAffineMap A b q₁`
and `polyAffineMap A b q₂` commute. -/
theorem commute_polyAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (q₁ q₂ : Polynomial ℝ) :
    Function.Commute (polyAffineMap A b q₁) (polyAffineMap A b q₂) := by
  intro x
  simp only [polyAffineMap_apply, map_add]
  have hmul : ∀ r₁ r₂ : Polynomial ℝ, ∀ y : E,
      Polynomial.aeval A r₁ (Polynomial.aeval A r₂ y) = Polynomial.aeval A (r₁ * r₂) y := by
    intro r₁ r₂ y
    rw [map_mul]
    rfl
  rw [hmul, hmul, hmul, hmul]
  have hp : polyResidual q₁ * polyResidual q₂ = polyResidual q₂ * polyResidual q₁ :=
    mul_comm _ _
  have hconst : Polynomial.aeval A (polyResidual q₁ * q₂) b + Polynomial.aeval A q₁ b =
      Polynomial.aeval A (polyResidual q₂ * q₁) b + Polynomial.aeval A q₂ b := by
    rw [← add_apply, ← map_add, ← add_apply, ← map_add]
    have hpoly : polyResidual q₁ * q₂ + q₁ = polyResidual q₂ * q₁ + q₂ := by
      simp only [polyResidual_eq]
      ring
    rw [hpoly]
  rw [hp, add_assoc, add_assoc, hconst]

/-- Whenever $\|p(A)\| \le 1$ where $p = \mathrm{polyResidual}\ q$, `polyAffineMap A b q` is
nonexpansive ($1$-Lipschitz). -/
theorem lipschitzWith_one_polyAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (q : Polynomial ℝ)
    (hq : ‖Polynomial.aeval A (polyResidual q)‖ ≤ 1) :
    LipschitzWith 1 (polyAffineMap A b q) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, polyAffineMap_apply,
    polyAffineMap_apply]
  have hdiff : (Polynomial.aeval A (polyResidual q) x + Polynomial.aeval A q b) -
      (Polynomial.aeval A (polyResidual q) y + Polynomial.aeval A q b) =
      Polynomial.aeval A (polyResidual q) (x - y) := by
    rw [map_sub]
    abel
  rw [hdiff]
  calc ‖Polynomial.aeval A (polyResidual q) (x - y)‖
      ≤ ‖Polynomial.aeval A (polyResidual q)‖ * ‖x - y‖ :=
        (Polynomial.aeval A (polyResidual q)).le_opNorm (x - y)
    _ ≤ 1 * ‖x - y‖ := by gcongr
    _ = ‖x - y‖ := one_mul _

/-! #### The affine right-shift isometry on `c₀`, `ℓ¹`, `ℓ²`, and `ℓ^∞` -/

/-- The sequence transformation $(x_0, x_1, \dots) \mapsto (1, x_0, x_1, \dots)$. -/
def shiftOneSeq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => x n

/-- Definitional unfolding of `shiftOneSeq`. -/
theorem shiftOneSeq_def (x : ℕ → ℝ) :
    shiftOneSeq x = fun n ↦ match n with | 0 => 1 | k + 1 => x k := by
  funext n
  cases n <;> rfl

/-- Evaluation of `shiftOneSeq` at index $0$. -/
@[simp, grind =] theorem shiftOneSeq_zero (x : ℕ → ℝ) :
    shiftOneSeq x 0 = 1 := rfl

/-- Evaluation of `shiftOneSeq` at successor index $n + 1$. -/
@[simp, grind =] theorem shiftOneSeq_succ (x : ℕ → ℝ) (n : ℕ) :
    shiftOneSeq x (n + 1) = x n := rfl

private lemma shiftOneSeq_affine (t : ℝ) (x y : ℕ → ℝ) :
    shiftOneSeq ((1 - t) • x + t • y) = (1 - t) • shiftOneSeq x + t • shiftOneSeq y := by
  funext n
  cases n with
  | zero =>
    simp only [shiftOneSeq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | succ k =>
    simp only [shiftOneSeq_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma tendsto_shiftOneSeq_atTop {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (shiftOneSeq x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  rw [shiftOneSeq_succ]
  exact hN k (by omega)

/-- The affine right-shift mapping on $C_0(\mathbb{N}, \mathbb{R})$. -/
def shiftOneC0 (x : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) where
  toFun := shiftOneSeq x
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_shiftOneSeq_atTop
    simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

/-- Definitional unfolding of `shiftOneC0`. -/
theorem shiftOneC0_def (x : C₀(ℕ, ℝ)) :
    (shiftOneC0 x : ℕ → ℝ) = shiftOneSeq x := rfl

/-- Coordinate evaluation of `shiftOneC0`. -/
@[simp, grind =] theorem shiftOneC0_apply (x : C₀(ℕ, ℝ)) (n : ℕ) :
    shiftOneC0 x n = shiftOneSeq x n := rfl

/-- Evaluation of `shiftOneC0` at index $0$. -/
theorem shiftOneC0_apply_zero (x : C₀(ℕ, ℝ)) :
    shiftOneC0 x 0 = 1 := rfl

/-- Evaluation of `shiftOneC0` at successor index $n + 1$. -/
theorem shiftOneC0_apply_succ (x : C₀(ℕ, ℝ)) (n : ℕ) :
    shiftOneC0 x (n + 1) = x n := rfl

/-- `shiftOneC0` is an isometry on $C_0(\mathbb{N}, \mathbb{R})$. -/
theorem isometry_shiftOneC0 : Isometry shiftOneC0 := by
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (x - y))).mpr fun n ↦ ?_
    cases n with
    | zero =>
      simp only [FunLike.coe_sub, Pi.sub_apply, shiftOneC0_apply,
        shiftOneSeq_zero, sub_self, norm_zero, norm_nonneg]
    | succ k =>
      simpa only [FunLike.coe_sub, Pi.sub_apply, shiftOneC0_apply,
        shiftOneSeq_succ] using ZeroAtInftyContinuousMap.norm_coe_le_norm (x - y) k
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (shiftOneC0 x - shiftOneC0 y))).mpr
      fun k ↦ ?_
    simpa only [FunLike.coe_sub, Pi.sub_apply, shiftOneC0_apply,
      shiftOneSeq_succ] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (shiftOneC0 x - shiftOneC0 y) (k + 1)

/-- `shiftOneC0` is affine on $C_0(\mathbb{N}, \mathbb{R})$. -/
theorem shiftOneC0_affine (t : ℝ) (x y : C₀(ℕ, ℝ)) :
    shiftOneC0 ((1 - t) • x + t • y) = (1 - t) • shiftOneC0 x + t • shiftOneC0 y := by
  ext n
  exact congrFun (shiftOneSeq_affine t x y) n

lemma memℓp_shiftOneSeq {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℝ) p) :
    Memℓp (shiftOneSeq x) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨max 1 ‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      simp only [shiftOneSeq_zero, norm_one]
      exact le_max_left 1 ‖x‖
    | succ k =>
      dsimp only
      rw [shiftOneSeq_succ]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans (le_max_right 1 ‖x‖)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine memℓp_gen' (C := 1 + ‖x‖ ^ p.toReal) fun s ↦ ?_
    let s' : Finset ℕ := (s.erase 0).image (fun n ↦ n - 1)
    have hsum : ∑ n ∈ s, ‖shiftOneSeq x n‖ ^ p.toReal ≤ 1 + ∑ k ∈ s', ‖x k‖ ^ p.toReal := by
      have hsub : s ⊆ insert 0 (s.erase 0) := fun n hn ↦ by
        by_cases hn0 : n = 0
        · subst hn0; exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      have h1 : ∑ n ∈ s, ‖shiftOneSeq x n‖ ^ p.toReal ≤
          ∑ n ∈ insert 0 (s.erase 0), ‖shiftOneSeq x n‖ ^ p.toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have h2 : ∑ n ∈ insert 0 (s.erase 0), ‖shiftOneSeq x n‖ ^ p.toReal =
          1 + ∑ n ∈ s.erase 0, ‖shiftOneSeq x n‖ ^ p.toReal := by
        rw [Finset.sum_insert (Finset.notMem_erase 0 s), shiftOneSeq_zero, norm_one,
          Real.one_rpow]
      have h3 : ∑ n ∈ s.erase 0, ‖shiftOneSeq x n‖ ^ p.toReal =
          ∑ k ∈ s', ‖x k‖ ^ p.toReal := by
        refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
        · intro n hn
          exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
        · intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
        · intro k _
          exact Nat.add_sub_cancel k 1
        · intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨k, rfl⟩
          rfl
      linarith
    exact hsum.trans (add_le_add le_rfl (lp.sum_rpow_le_norm_rpow hq x s'))

private lemma isometry_of_eq_shiftOneSeq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p}
    (hT : ∀ x n, T x n = shiftOneSeq x n) :
    Isometry T := by
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (lp.norm_nonneg' (x - y)) fun n ↦ ?_
      rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, hT x n, hT y n]
      cases n with
      | zero =>
        rw [shiftOneSeq_zero, shiftOneSeq_zero, sub_self, abs_zero]
        exact lp.norm_nonneg' (x - y)
      | succ k =>
        rw [shiftOneSeq_succ, shiftOneSeq_succ]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) k
    · refine lp.norm_le_of_forall_le (lp.norm_nonneg' (T x - T y)) fun k ↦ ?_
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (T x - T y) (k + 1)
      simpa only [lp.coeFn_sub, Pi.sub_apply, hT x (k + 1), hT y (k + 1), shiftOneSeq_succ]
        using hle
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have h1 : HasSum (fun n : ℕ ↦ ‖(T x - T y) n‖ ^ p.toReal) (‖T x - T y‖ ^ p.toReal) :=
      lp.hasSum_norm hq (T x - T y)
    have hsub : HasSum (fun n : ℕ ↦ ‖(T x - T y) (n + 1)‖ ^ p.toReal)
        (‖x - y‖ ^ p.toReal - ∑ i ∈ Finset.range 1, ‖(T x - T y) i‖ ^ p.toReal) := by
      have h0 : ∑ i ∈ Finset.range 1, ‖(T x - T y) i‖ ^ p.toReal = 0 := by
        simp [hT x 0, hT y 0, Real.zero_rpow hq.ne']
      rw [h0, sub_zero]
      simpa only [lp.coeFn_sub, Pi.sub_apply, hT x _, hT y _, shiftOneSeq_succ] using
        lp.hasSum_norm hq (x - y)
    have h2 : HasSum (fun n : ℕ ↦ ‖(T x - T y) n‖ ^ p.toReal) (‖x - y‖ ^ p.toReal) :=
      (hasSum_nat_add_iff' 1).mp hsub
    have hpow : ‖T x - T y‖ ^ p.toReal = ‖x - y‖ ^ p.toReal := h1.unique h2
    exact (Real.rpow_left_inj (lp.norm_nonneg' _) (lp.norm_nonneg' _) hq.ne').mp hpow

private lemma affine_of_eq_shiftOneSeq {p : ℝ≥0∞}
    {T : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p}
    (hT : ∀ x n, T x n = shiftOneSeq x n) (t : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) p) :
    T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y := by
  ext n
  rw [hT _ n, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, shiftOneSeq_affine, lp.coeFn_add,
    lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT x n, hT y n]

/-- The affine right-shift mapping on $\ell^1(\mathbb{N})$. -/
def shiftOneL1 (x : lp (fun _ : ℕ ↦ ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨shiftOneSeq x, memℓp_shiftOneSeq x⟩

/-- Definitional unfolding of `shiftOneL1`. -/
theorem shiftOneL1_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    (shiftOneL1 x : ℕ → ℝ) = shiftOneSeq x := rfl

/-- Coordinate evaluation of `shiftOneL1`. -/
@[simp, grind =] theorem shiftOneL1_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    shiftOneL1 x n = shiftOneSeq x n := rfl

/-- Evaluation of `shiftOneL1` at index $0$. -/
theorem shiftOneL1_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    shiftOneL1 x 0 = 1 := rfl

/-- Evaluation of `shiftOneL1` at successor index $n + 1$. -/
theorem shiftOneL1_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    shiftOneL1 x (n + 1) = x n := rfl

/-- `shiftOneL1` is an isometry on $\ell^1(\mathbb{N})$. -/
theorem isometry_shiftOneL1 : Isometry shiftOneL1 :=
  isometry_of_eq_shiftOneSeq fun _ _ ↦ rfl

/-- `shiftOneL1` is affine on $\ell^1(\mathbb{N})$. -/
theorem shiftOneL1_affine (t : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) 1) :
    shiftOneL1 ((1 - t) • x + t • y) = (1 - t) • shiftOneL1 x + t • shiftOneL1 y :=
  affine_of_eq_shiftOneSeq (fun _ _ ↦ rfl) t x y

/-- The affine right-shift mapping on $\ell^2(\mathbb{N})$. -/
def shiftOneL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨shiftOneSeq x, memℓp_shiftOneSeq x⟩

/-- Definitional unfolding of `shiftOneL2`. -/
theorem shiftOneL2_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (shiftOneL2 x : ℕ → ℝ) = shiftOneSeq x := rfl

/-- Coordinate evaluation of `shiftOneL2`. -/
@[simp, grind =] theorem shiftOneL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    shiftOneL2 x n = shiftOneSeq x n := rfl

/-- Evaluation of `shiftOneL2` at index $0$. -/
theorem shiftOneL2_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    shiftOneL2 x 0 = 1 := rfl

/-- Evaluation of `shiftOneL2` at successor index $n + 1$. -/
theorem shiftOneL2_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    shiftOneL2 x (n + 1) = x n := rfl

/-- `shiftOneL2` is an isometry on $\ell^2(\mathbb{N})$. -/
theorem isometry_shiftOneL2 : Isometry shiftOneL2 :=
  isometry_of_eq_shiftOneSeq fun _ _ ↦ rfl

/-- `shiftOneL2` is affine on $\ell^2(\mathbb{N})$. -/
theorem shiftOneL2_affine (t : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    shiftOneL2 ((1 - t) • x + t • y) = (1 - t) • shiftOneL2 x + t • shiftOneL2 y :=
  affine_of_eq_shiftOneSeq (fun _ _ ↦ rfl) t x y

/-- The affine right-shift mapping on $\ell^\infty(\mathbb{N})$. -/
def shiftOneLInf (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨shiftOneSeq x, memℓp_shiftOneSeq x⟩

/-- Definitional unfolding of `shiftOneLInf`. -/
theorem shiftOneLInf_def (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    (shiftOneLInf x : ℕ → ℝ) = shiftOneSeq x := rfl

/-- Coordinate evaluation of `shiftOneLInf`. -/
@[simp, grind =] theorem shiftOneLInf_apply (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    shiftOneLInf x n = shiftOneSeq x n := rfl

/-- Evaluation of `shiftOneLInf` at index $0$. -/
theorem shiftOneLInf_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    shiftOneLInf x 0 = 1 := rfl

/-- Evaluation of `shiftOneLInf` at successor index $n + 1$. -/
theorem shiftOneLInf_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    shiftOneLInf x (n + 1) = x n := rfl

/-- `shiftOneLInf` is an isometry on $\ell^\infty(\mathbb{N})$. -/
theorem isometry_shiftOneLInf : Isometry shiftOneLInf :=
  isometry_of_eq_shiftOneSeq fun _ _ ↦ rfl

/-- `shiftOneLInf` is affine on $\ell^\infty(\mathbb{N})$. -/
theorem shiftOneLInf_affine (t : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    shiftOneLInf ((1 - t) • x + t • y) = (1 - t) • shiftOneLInf x + t • shiftOneLInf y :=
  affine_of_eq_shiftOneSeq (fun _ _ ↦ rfl) t x y

/-! #### Fixed points and subinvariant metric functionals for the shift map -/

/-- The constant sequence $(1, 1, 1, \dots)$ in $\ell^\infty(\mathbb{N})$. -/
def constOneLInf : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

/-- Definitional unfolding of `constOneLInf`. -/
theorem constOneLInf_def : (constOneLInf : ℕ → ℝ) = fun _ ↦ 1 := rfl

/-- Coordinate evaluation of `constOneLInf`. -/
@[simp, grind =] theorem constOneLInf_apply (n : ℕ) : constOneLInf n = 1 := rfl

private lemma eq_constOne_of_shiftOneSeq_eq {x : ℕ → ℝ} (hx : shiftOneSeq x = x) (n : ℕ) :
    x n = 1 := by
  induction n with
  | zero => rw [← hx, shiftOneSeq_zero]
  | succ k ih => rw [← hx, shiftOneSeq_succ, ih]

/-- `constOneLInf` is the unique fixed point of `shiftOneLInf` in $\ell^\infty(\mathbb{N})$. -/
theorem existsUnique_fixedPt_shiftOneLInf :
    ∃! z : lp (fun _ : ℕ ↦ ℝ) ⊤, shiftOneLInf z = z := by
  refine ⟨constOneLInf, ?_, ?_⟩
  · ext n
    cases n <;> simp
  · intro z hz
    ext n
    exact eq_constOne_of_shiftOneSeq_eq
      (funext fun k ↦ by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ f k) hz) n

/-- An internal metric functional $\mathbf{h}_z$ on $\ell^\infty(\mathbb{N})$ is subinvariant for
`shiftOneLInf` if and only if $z = \mathrm{constOneLInf}$. -/
theorem isSubinvariant_internal_shiftOneLInf_iff (o z : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    IsSubinvariant shiftOneLInf (internalMetricFunctional o z) ↔ z = constOneLInf := by
  rw [isSubinvariant_internal_iff_isFixedPt isometry_shiftOneLInf.lipschitzWith]
  have hconst : shiftOneLInf constOneLInf = constOneLInf := by
    ext n
    cases n <;> simp
  exact ⟨fun hz ↦ existsUnique_fixedPt_shiftOneLInf.unique hz hconst, fun hz ↦ hz ▸ hconst⟩

private lemma shiftOneLInf_iterate_zero_apply (n k : ℕ) :
    (shiftOneLInf^[n] 0 : lp (fun _ : ℕ ↦ ℝ) ⊤) k = if k < n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ j =>
      rw [shiftOneLInf_apply_succ, ih j]
      simp

private lemma norm_shiftOneLInf_iterate_succ_zero (n : ℕ) :
    ‖(shiftOneLInf^[n + 1] 0 : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    rw [Real.norm_eq_abs, shiftOneLInf_iterate_zero_apply]
    split_ifs <;> norm_num
  · have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (shiftOneLInf^[n + 1] 0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 0
    simpa only [Real.norm_eq_abs, shiftOneLInf_iterate_zero_apply, Nat.zero_lt_succ, ↓reduceIte,
      abs_one] using h0

private noncomputable def shiftOneLInfPrefixMax (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) : ℝ :=
  ⨆ k : Fin (n + 1), |x k.1 - 1|

private noncomputable def shiftOneLInfTailSup (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) : ℝ :=
  ⨆ k : {k : ℕ // n + 1 ≤ k}, |x k.1|

private lemma norm_sub_shiftOneLInf_iterate_eq (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    ‖x - shiftOneLInf^[n + 1] 0‖ =
      max (shiftOneLInfPrefixMax x n) (shiftOneLInfTailSup x n) := by
  have hbdd_pre : BddAbove (Set.range fun k : Fin (n + 1) ↦ |x k.1 - 1|) :=
    (Set.finite_range _).bddAbove
  have hbdd_tail : BddAbove (Set.range fun k : {k : ℕ // n + 1 ≤ k} ↦ |x k.1|) :=
    ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k.1⟩
  have hnonneg_pre : 0 ≤ shiftOneLInfPrefixMax x n :=
    (abs_nonneg _).trans (le_ciSup hbdd_pre ⟨0, Nat.zero_lt_succ n⟩)
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (hnonneg_pre.trans (le_max_left _ _)) fun k ↦ ?_
    rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, shiftOneLInf_iterate_zero_apply]
    by_cases hk : k < n + 1
    · rw [ite_eq_left hk]
      exact (le_ciSup hbdd_pre ⟨k, hk⟩).trans (le_max_left _ _)
    · rw [ite_eq_right hk, sub_zero]
      exact (le_ciSup hbdd_tail ⟨k, not_lt.mp hk⟩).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - shiftOneLInf^[n + 1] 0) k.1
      simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, shiftOneLInf_iterate_zero_apply,
        ite_eq_left k.2] using hle
    · refine ciSup_le fun k ↦ ?_
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - shiftOneLInf^[n + 1] 0) k.1
      simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, shiftOneLInf_iterate_zero_apply,
        ite_eq_right (not_lt.mpr k.2), sub_zero] using hle

private noncomputable def shiftOneLInfLim (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℝ :=
  max (⨆ n, shiftOneLInfPrefixMax x n) (⨅ n, shiftOneLInfTailSup x n) - 1

private lemma tendsto_shiftOneLInf_iterate_zero (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0) x) atTop
      (𝓝 (shiftOneLInfLim x)) := by
  have hpre_mono : Monotone (shiftOneLInfPrefixMax x) := by
    intro m n hmn
    have hbdd : BddAbove (Set.range fun k : Fin (n + 1) ↦ |x k.1 - 1|) :=
      (Set.finite_range _).bddAbove
    exact ciSup_le fun k ↦ le_ciSup hbdd (Fin.castLE (Nat.add_le_add_right hmn 1) k)
  have hpre_bdd : BddAbove (Set.range (shiftOneLInfPrefixMax x)) := by
    refine ⟨‖x‖ + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ciSup_le fun k ↦ ?_
    have h1 : |x k.1 - 1| ≤ |x k.1| + 1 := by
      simpa only [sub_eq_add_neg, abs_neg, abs_one] using abs_add_le (x k.1) (-1)
    have h2 : |x k.1| ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x k.1
    linarith
  have htail_anti : Antitone (shiftOneLInfTailSup x) := by
    intro m n hmn
    have hbdd : BddAbove (Set.range fun k : {k : ℕ // m + 1 ≤ k} ↦ |x k.1|) :=
      ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k.1⟩
    exact ciSup_le fun k ↦ le_ciSup hbdd ⟨k.1, (Nat.add_le_add_right hmn 1).trans k.2⟩
  have htail_bdd : BddBelow (Set.range (shiftOneLInfTailSup x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hbdd : BddAbove (Set.range fun k : {k : ℕ // n + 1 ≤ k} ↦ |x k.1|) :=
      ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k.1⟩
    exact (abs_nonneg _).trans (le_ciSup hbdd ⟨n + 1, le_rfl⟩)
  have h1 := tendsto_atTop_ciSup hpre_mono hpre_bdd
  have h2 := tendsto_atTop_ciInf htail_anti htail_bdd
  refine ((h1.max h2).sub_const 1).congr fun n ↦ ?_
  rw [internalMetricFunctional_apply, dist_eq_norm x _, dist_zero_left,
    norm_shiftOneLInf_iterate_succ_zero, norm_sub_shiftOneLInf_iterate_eq]

/-- In $\ell^\infty(\mathbb{N})$, there exists a subinvariant metric functional for
`shiftOneLInf` distinct from the unique internal subinvariant metric functional
`internalMetricFunctional 0 constOneLInf` (namely the pointwise limit of
`internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0)`). -/
theorem exists_ne_subinvariant_metricFunctional_shiftOneLInf :
    ∃ h ∈ metricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) ⊤),
      IsSubinvariant shiftOneLInf h ∧ h ≠ internalMetricFunctional 0 constOneLInf := by
  have hlim : Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0)) atTop
      (𝓝 shiftOneLInfLim) :=
    tendsto_pi_nhds.mpr tendsto_shiftOneLInf_iterate_zero
  refine ⟨shiftOneLInfLim, ?_, ?_, ?_⟩
  · exact mem_metricFunctionalSpace_iff.mpr
      (mem_closure_of_tendsto hlim
        (Eventually.of_forall fun n ↦ ⟨(shiftOneLInf^[n + 1] 0 : lp (fun _ : ℕ ↦ ℝ) ⊤), rfl⟩))
  · rw [isSubinvariant_iff]
    intro x
    have hshift : ∀ n : ℕ,
        internalMetricFunctional 0 (shiftOneLInf^[n + 2] 0) (shiftOneLInf x) =
          internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0) x := by
      intro n
      have ha_succ : (shiftOneLInf^[n + 2] 0 : lp (fun _ : ℕ ↦ ℝ) ⊤) =
          shiftOneLInf (shiftOneLInf^[n + 1] 0) :=
        Function.iterate_succ_apply' shiftOneLInf (n + 1) 0
      rw [internalMetricFunctional_apply, internalMetricFunctional_apply, dist_zero_left,
        dist_zero_left, norm_shiftOneLInf_iterate_succ_zero (n + 1),
        norm_shiftOneLInf_iterate_succ_zero n, ha_succ,
        isometry_shiftOneLInf.dist_eq x (shiftOneLInf^[n + 1] 0)]
    have hlim_shift :
        Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneLInf^[n + 2] 0) (shiftOneLInf x))
          atTop (𝓝 (shiftOneLInfLim (shiftOneLInf x))) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_shiftOneLInf_iterate_zero (shiftOneLInf x))
    have hlim_x :
        Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0) x) atTop
          (𝓝 (shiftOneLInfLim x)) :=
      tendsto_shiftOneLInf_iterate_zero x
    exact (tendsto_nhds_unique hlim_shift (hlim_x.congr fun n ↦ (hshift n).symm)).le
  · intro heq
    let y : lp (fun _ : ℕ ↦ ℝ) ⊤ := (2 : ℝ) • constOneLInf
    have hy_val : ∀ n : ℕ, internalMetricFunctional 0 (shiftOneLInf^[n + 1] 0) y = 1 := by
      intro n
      have hnorm_y : ‖y - shiftOneLInf^[n + 1] 0‖ = 2 := by
        refine le_antisymm ?_ ?_
        · refine lp.norm_le_of_forall_le (by norm_num) fun k ↦ ?_
          rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, constOneLInf_apply, mul_one, shiftOneLInf_iterate_zero_apply]
          split_ifs <;> norm_num
        · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
            (y - shiftOneLInf^[n + 1] 0) (n + 1)
          rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, constOneLInf_apply, mul_one, shiftOneLInf_iterate_zero_apply,
            ite_eq_right (lt_irrefl _), sub_zero, abs_of_pos zero_lt_two] at hle
          exact hle
      rw [internalMetricFunctional_apply, dist_eq_norm y _, dist_zero_left, hnorm_y,
        norm_shiftOneLInf_iterate_succ_zero]
      norm_num
    have hy_h : shiftOneLInfLim y = 1 := by
      have hlim_y := tendsto_shiftOneLInf_iterate_zero y
      simp_rw [hy_val] at hlim_y
      exact tendsto_nhds_unique hlim_y tendsto_const_nhds
    have hy_int : internalMetricFunctional 0 constOneLInf y = 0 := by
      have hy_sub : y - constOneLInf = constOneLInf := by
        ext k
        simp only [y, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          constOneLInf_apply]
        ring
      have hnorm_one : ‖constOneLInf‖ = 1 := by
        refine le_antisymm ?_ ?_
        · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
          rw [Real.norm_eq_abs, constOneLInf_apply, abs_one]
        · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero constOneLInf 0
          simpa only [Real.norm_eq_abs, constOneLInf_apply, abs_one] using hle
      rw [internalMetricFunctional_apply, dist_eq_norm y _, dist_zero_left, hy_sub, hnorm_one,
        sub_self]
    have h10 : (1 : ℝ) = 0 := by
      rw [← hy_h, heq, hy_int]
    norm_num at h10

/-- The explicit non-internal subinvariant metric functional
$\mathbf{h}(x) = \sum_{k=0}^\infty (|x_k - 1| - 1)$ on $\ell^1(\mathbb{N})$. -/
noncomputable def ex2L1Subinvariant (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  ∑' k : ℕ, (|x k - 1| - 1)

/-- Definitional unfolding of `ex2L1Subinvariant`. -/
theorem ex2L1Subinvariant_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex2L1Subinvariant x = ∑' k : ℕ, (|x k - 1| - 1) := rfl

/-- Evaluation formula for `ex2L1Subinvariant`. -/
@[simp, grind =] theorem ex2L1Subinvariant_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex2L1Subinvariant x = ∑' k : ℕ, (|x k - 1| - 1) := rfl

private lemma summable_abs_lp_one (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun k : ℕ ↦ |x k|) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (lp.hasSum_norm zero_lt_one x).summable

private lemma summable_ex2L1Subinvariant (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun k : ℕ ↦ |x k - 1| - 1) := by
  refine Summable.of_norm_bounded (summable_abs_lp_one x) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  simpa only [abs_one, abs_neg, sub_neg_eq_add, sub_add_cancel] using
    abs_abs_sub_abs_le_abs_sub (x k - 1) (-1)

private lemma shiftOneL1_iterate_zero_apply (n k : ℕ) :
    (shiftOneL1^[n] 0 : lp (fun _ : ℕ ↦ ℝ) 1) k = if k < n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ j =>
      rw [shiftOneL1_apply_succ, ih j]
      simp

/-- `ex2L1Subinvariant` belongs to `metricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem ex2L1Subinvariant_mem_metricFunctionalSpace :
    ex2L1Subinvariant ∈ metricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1) := by
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ shiftOneL1^[n] 0
  have hlim : Tendsto (fun n ↦ internalMetricFunctional 0 (a n)) atTop
      (𝓝 ex2L1Subinvariant) := by
    rw [tendsto_pi_nhds]
    intro x
    have hmf_eq : ∀ n : ℕ, internalMetricFunctional 0 (a n) x =
        ∑' k : ℕ, (|x k - a n k| - |a n k|) := by
      intro n
      have h1 : HasSum (fun k : ℕ ↦ |x k - a n k|) ‖x - a n‖ := by
        simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, lp.coeFn_sub,
          Pi.sub_apply] using lp.hasSum_norm zero_lt_one (x - a n)
      have h2 : HasSum (fun k : ℕ ↦ |a n k|) ‖a n‖ := by
        simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
          lp.hasSum_norm zero_lt_one (a n)
      rw [internalMetricFunctional_apply, dist_eq_norm x _, dist_zero_left, ← h1.tsum_eq,
        ← h2.tsum_eq, ← h1.summable.tsum_sub h2.summable]
    simp_rw [hmf_eq, ex2L1Subinvariant_apply]
    refine tendsto_tsum_of_dominated_convergence (summable_abs_lp_one x) ?_
      (Eventually.of_forall fun n k ↦ ?_)
    · intro k
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
      have hak : a n k = 1 := by
        dsimp only [a]
        rw [shiftOneL1_iterate_zero_apply, ite_eq_left (Nat.lt_of_succ_le hn)]
      dsimp only
      rw [hak, abs_one]
    · rw [Real.norm_eq_abs]
      simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
        abs_abs_sub_abs_le_abs_sub (x k - a n k) (-a n k)
  exact mem_metricFunctionalSpace_iff.mpr
    (mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨a n, rfl⟩))

/-- For every $x \in \ell^1(\mathbb{N})$,
`ex2L1Subinvariant (shiftOneL1 x) = ex2L1Subinvariant x - 1`. -/
theorem ex2L1Subinvariant_shiftOneL1 (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex2L1Subinvariant (shiftOneL1 x) = ex2L1Subinvariant x - 1 := by
  rw [ex2L1Subinvariant_apply, ex2L1Subinvariant_apply,
    (summable_ex2L1Subinvariant (shiftOneL1 x)).tsum_eq_zero_add]
  simp only [shiftOneL1_apply_zero, sub_self, abs_zero, zero_sub, shiftOneL1_apply_succ]
  ring

/-- `ex2L1Subinvariant` is subinvariant for `shiftOneL1`. -/
theorem isSubinvariant_ex2L1Subinvariant :
    IsSubinvariant shiftOneL1 ex2L1Subinvariant := by
  intro x
  rw [ex2L1Subinvariant_shiftOneL1]
  linarith

/-- `shiftOneL1` has no fixed point in $\ell^1(\mathbb{N})$. -/
theorem not_exists_fixedPt_shiftOneL1 :
    ¬ ∃ z : lp (fun _ : ℕ ↦ ℝ) 1, shiftOneL1 z = z := by
  rintro ⟨z, hz⟩
  have hz1 : ∀ n : ℕ, z n = 1 :=
    eq_constOne_of_shiftOneSeq_eq
      (funext fun k ↦ by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f k) hz)
  have hlim : Tendsto (fun n : ℕ ↦ |z n|) atTop (𝓝 0) :=
    (summable_abs_lp_one z).tendsto_atTop_zero
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    rw [hz1 n, abs_one]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h10

/-- The explicit non-internal subinvariant metric functional
$\mathbf{h}(x) = \sup_{k \in \mathbb{N}} |x_k - 1| - 1$ on $C_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def ex2C0Subinvariant (x : C₀(ℕ, ℝ)) : ℝ :=
  (⨆ k : ℕ, |x k - 1|) - 1

/-- Definitional unfolding of `ex2C0Subinvariant`. -/
theorem ex2C0Subinvariant_def (x : C₀(ℕ, ℝ)) :
    ex2C0Subinvariant x = (⨆ k : ℕ, |x k - 1|) - 1 := rfl

/-- Evaluation formula for `ex2C0Subinvariant`. -/
@[simp, grind =] theorem ex2C0Subinvariant_apply (x : C₀(ℕ, ℝ)) :
    ex2C0Subinvariant x = (⨆ k : ℕ, |x k - 1|) - 1 := rfl

private lemma shiftOneC0_iterate_zero_apply (n k : ℕ) :
    (shiftOneC0^[n] 0 : C₀(ℕ, ℝ)) k = if k < n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ j =>
      rw [shiftOneC0_apply_succ, ih j]
      simp

private lemma norm_shiftOneC0_iterate_succ_zero (n : ℕ) :
    ‖(shiftOneC0^[n + 1] 0 : C₀(ℕ, ℝ))‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, shiftOneC0_iterate_zero_apply]
    split_ifs <;> norm_num
  · have h0 := ZeroAtInftyContinuousMap.norm_coe_le_norm (shiftOneC0^[n + 1] 0 : C₀(ℕ, ℝ)) 0
    simpa only [Real.norm_eq_abs, shiftOneC0_iterate_zero_apply, Nat.zero_lt_succ, ↓reduceIte,
      abs_one] using h0

private lemma bddAbove_abs_sub_one_c0 (x : C₀(ℕ, ℝ)) :
    BddAbove (Set.range fun k : ℕ ↦ |x k - 1|) := by
  refine ⟨‖x‖ + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 : |x k - 1| ≤ |x k| + 1 := by
    simpa only [sub_eq_add_neg, abs_neg, abs_one] using abs_add_le (x k) (-1)
  have h2 : |x k| ≤ ‖x‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm x k
  linarith

private lemma one_le_iSup_abs_sub_one_c0 (x : C₀(ℕ, ℝ)) :
    1 ≤ ⨆ k : ℕ, |x k - 1| := by
  by_contra hlt
  push Not at hlt
  have h0 : Tendsto (x : ℕ → ℝ) atTop (𝓝 0) := by
    simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨k, hk⟩ := h0 (1 - ⨆ j : ℕ, |x j - 1|) (sub_pos.mpr hlt)
  have hkk := hk k le_rfl
  rw [Real.dist_eq, sub_zero] at hkk
  have h1 : 1 - |x k| ≤ |x k - 1| := by
    have htri := abs_add_le (x k - 1) (-x k)
    have heq : (x k - 1) + -x k = -1 := by ring
    rw [heq, abs_neg, abs_one, abs_neg] at htri
    linarith
  have h2 : |x k - 1| ≤ ⨆ j : ℕ, |x j - 1| :=
    le_ciSup (bddAbove_abs_sub_one_c0 x) k
  linarith

/-- For every $x \in C_0(\mathbb{N}, \mathbb{R})$, the internal metric functionals
$\mathbf{h}_{T^n 0}(x)$ converge to `ex2C0Subinvariant x` as $n \to \infty$. -/
theorem tendsto_metricFunctional_shiftOneC0_iterate (x : C₀(ℕ, ℝ)) :
    Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneC0^[n] 0) x) atTop
      (𝓝 (ex2C0Subinvariant x)) := by
  have h0 : Tendsto (x : ℕ → ℝ) atTop (𝓝 0) := by
    simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
  rw [Metric.tendsto_atTop] at h0 ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h0 1 zero_lt_one
  obtain ⟨j₀, hj₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ k : ℕ, |x k - 1|) hε)
  refine ⟨max 1 (max N₀ (j₀ + 1)), fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hnorm_a : ‖(shiftOneC0^[m + 1] 0 : C₀(ℕ, ℝ))‖ = 1 :=
    norm_shiftOneC0_iterate_succ_zero m
  have hle_sup : ‖x - shiftOneC0^[m + 1] 0‖ ≤ ⨆ k : ℕ, |x k - 1| := by
    refine (ZeroAtInftyContinuousMap.norm_le
      (zero_le_one.trans (one_le_iSup_abs_sub_one_c0 x))).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply,
      shiftOneC0_iterate_zero_apply]
    by_cases hk : k < m + 1
    · rw [ite_eq_left hk]
      exact le_ciSup (bddAbove_abs_sub_one_c0 x) k
    · rw [ite_eq_right hk, sub_zero]
      have hkN : N₀ ≤ k := by omega
      have hxk : |x k| ≤ 1 := by
        have hdist := hN₀ k hkN
        rw [Real.dist_eq, sub_zero] at hdist
        exact hdist.le
      exact hxk.trans (one_le_iSup_abs_sub_one_c0 x)
  have hlt_norm : (⨆ k : ℕ, |x k - 1|) - ε < ‖x - shiftOneC0^[m + 1] 0‖ := by
    have hj_lt : j₀ < m + 1 := by omega
    have hle_j : |x j₀ - 1| ≤ ‖x - shiftOneC0^[m + 1] 0‖ := by
      have hcoe := ZeroAtInftyContinuousMap.norm_coe_le_norm (x - shiftOneC0^[m + 1] 0) j₀
      rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply,
        shiftOneC0_iterate_zero_apply, ite_eq_left hj_lt] at hcoe
      exact hcoe
    linarith
  rw [internalMetricFunctional_apply, dist_eq_norm x _, dist_zero_left, hnorm_a,
    ex2C0Subinvariant_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `ex2C0Subinvariant` belongs to `metricFunctionalSpace (0 : C₀(ℕ, ℝ))`. -/
theorem ex2C0Subinvariant_mem_metricFunctionalSpace :
    ex2C0Subinvariant ∈ metricFunctionalSpace (0 : C₀(ℕ, ℝ)) := by
  have hlim : Tendsto (fun n ↦ internalMetricFunctional 0 (shiftOneC0^[n] 0)) atTop
      (𝓝 ex2C0Subinvariant) :=
    tendsto_pi_nhds.mpr tendsto_metricFunctional_shiftOneC0_iterate
  exact mem_metricFunctionalSpace_iff.mpr
    (mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n ↦ ⟨(shiftOneC0^[n] 0 : C₀(ℕ, ℝ)), rfl⟩))

/-- `ex2C0Subinvariant` is subinvariant for `shiftOneC0`. -/
theorem isSubinvariant_ex2C0Subinvariant :
    IsSubinvariant shiftOneC0 ex2C0Subinvariant := by
  intro x
  rw [ex2C0Subinvariant_apply, ex2C0Subinvariant_apply, sub_le_sub_iff_right]
  refine ciSup_le fun k ↦ ?_
  cases k with
  | zero =>
    rw [shiftOneC0_apply_zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans (le_ciSup (bddAbove_abs_sub_one_c0 x) 0)
  | succ j =>
    rw [shiftOneC0_apply_succ]
    exact le_ciSup (bddAbove_abs_sub_one_c0 x) j

end SectionTwo

end Papers.arxiv_2407_04234
