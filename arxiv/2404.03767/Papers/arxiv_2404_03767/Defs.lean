module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedPolyhedron
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Mathematical Program Networks: Euclidean Cones, Halfspaces, Recombination, and Quadratic Costs

Formalizes Section 2 (`notation.tex`) and the Euclidean geometric, subvector-recombination, and
quadratic-cost primitives of Section 3 (`formulation.tex`) of Forrest Laine,
*Mathematical Program Networks* (`arXiv:2404.03767v2`), under standard Lean axioms:

- **Cones and halfspaces**: Euclidean dual cones `dualCone`, finite conic hulls `conicHull`,
  closed/open inner-product halfspaces `halfspaceGe` and `halfspaceGt`, and equivalence between
  `Convex.IsMixedPolyhedron` and finite halfspace intersections.
- **Subvector recombination and local-optimum solution graphs**: coordinate recombination
  `recombineByIndices` and local-optimum solution graphs `subvectorSolGraph`.
- **Quadratic objective functions**: continuous self-adjoint quadratic functions `IsQuadraticFunc`,
  their gradient `Q x + q`, and stability under sums, scalar multiples, and continuous affine
  pullbacks.

## Main declarations

- `Papers.arxiv_2404_03767.dualCone`, `Papers.arxiv_2404_03767.conicHull`,
  `Papers.arxiv_2404_03767.halfspaceGe`, `Papers.arxiv_2404_03767.halfspaceGt`,
  `Papers.arxiv_2404_03767.isMixedPolyhedron_iff_iInter_halfspace`.
- `Papers.arxiv_2404_03767.recombineByIndices`, `Papers.arxiv_2404_03767.subvectorSolGraph`.
- `Papers.arxiv_2404_03767.IsQuadraticFunc`,
  `Papers.arxiv_2404_03767.IsQuadraticFunc.hasGradientAt`,
  `Papers.arxiv_2404_03767.IsQuadraticFunc.comp_continuousAffineMap`,
  `Papers.arxiv_2404_03767.isQuadraticFunc_norm_sq_comp`.

## Source correspondence

- `notation.tex:3-5`: `dualCone`, `conicHull`.
- `formulation.tex:35-60`: `recombineByIndices`, `subvectorSolGraph`.
- `formulation.tex:105-116`:
  `halfspaceGe`, `halfspaceGt`, `isMixedPolyhedron_iff_iInter_halfspace`, `IsQuadraticFunc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03767

open Set
open scoped RealInnerProductSpace

/-! ### 1. Dual cones, conic hulls, and affine halfspaces -/

section ConesAndHalfspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual cone `S* := {v ∈ E | ∀ d ∈ S, 0 ≤ ⟪v, d⟫}` of a subset `S` of a real inner product
space. -/
def dualCone (S : Set E) : Set E :=
  {v | ∀ d ∈ S, 0 ≤ ⟪v, d⟫}

theorem dualCone_def (S : Set E) : dualCone S = {v | ∀ d ∈ S, 0 ≤ ⟪v, d⟫} := by rfl

@[simp, grind =]
theorem mem_dualCone_iff {S : Set E} {v : E} :
    v ∈ dualCone S ↔ ∀ d ∈ S, 0 ≤ ⟪v, d⟫ := by rfl

/-- Inclusion reversal for `dualCone`. -/
theorem dualCone_anti {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) : dualCone S₂ ⊆ dualCone S₁ :=
  fun _ hv d hd ↦ hv d (h hd)

/-- Zero belongs to every dual cone. -/
theorem zero_mem_dualCone (S : Set E) : (0 : E) ∈ dualCone S := by
  simp [dualCone]

/-- The conic hull `coni({a i}_{i ∈ L}) := {∑ i ∈ L, t i • a i | ∀ i ∈ L, 0 ≤ t i}` of a finite
indexed family of vectors. -/
def conicHull {ι : Type*} (L : Finset ι) (a : ι → E) : Set E :=
  {v | ∃ t : ι → ℝ, (∀ i ∈ L, 0 ≤ t i) ∧ v = ∑ i ∈ L, t i • a i}

theorem conicHull_def {ι : Type*} (L : Finset ι) (a : ι → E) :
    conicHull L a = {v | ∃ t : ι → ℝ, (∀ i ∈ L, 0 ≤ t i) ∧ v = ∑ i ∈ L, t i • a i} := by rfl

@[simp, grind =]
theorem mem_conicHull_iff {ι : Type*} {L : Finset ι} {a : ι → E} {v : E} :
    v ∈ conicHull L a ↔ ∃ t : ι → ℝ, (∀ i ∈ L, 0 ≤ t i) ∧ v = ∑ i ∈ L, t i • a i := by rfl

@[simp]
theorem conicHull_empty {ι : Type*} (a : ι → E) : conicHull (∅ : Finset ι) a = {0} := by
  ext v
  simp only [mem_conicHull_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.sum_empty, true_and, mem_singleton_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨fun _ ↦ 0, hv⟩⟩

/-- Zero belongs to every finite conic hull. -/
theorem zero_mem_conicHull {ι : Type*} (L : Finset ι) (a : ι → E) :
    (0 : E) ∈ conicHull L a :=
  ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩

/-- Monotonicity of `conicHull` in the index subset `L`. -/
theorem conicHull_mono {ι : Type*} {L₁ L₂ : Finset ι} (h : L₁ ⊆ L₂) (a : ι → E) :
    conicHull L₁ a ⊆ conicHull L₂ a := by
  classical
  rintro v ⟨t, ht, rfl⟩
  refine ⟨fun i ↦ if i ∈ L₁ then t i else 0, fun i hi ↦ ?_, ?_⟩
  · by_cases hi₁ : i ∈ L₁
    · simp [hi₁, ht i hi₁]
    · simp [hi₁]
  · rw [← Finset.sum_subset h]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    · intro i _ hi₁
      simp [hi₁]

/-- Closed inner-product halfspace `{x ∈ E | b ≤ ⟪a, x⟫}`. -/
def halfspaceGe (a : E) (b : ℝ) : Set E :=
  {x | b ≤ ⟪a, x⟫}

theorem halfspaceGe_def (a : E) (b : ℝ) : halfspaceGe a b = {x | b ≤ ⟪a, x⟫} := by rfl

@[simp, grind =]
theorem mem_halfspaceGe_iff {a x : E} {b : ℝ} :
    x ∈ halfspaceGe a b ↔ b ≤ ⟪a, x⟫ := by rfl

/-- Open inner-product halfspace `{x ∈ E | b < ⟪a, x⟫}`. -/
def halfspaceGt (a : E) (b : ℝ) : Set E :=
  {x | b < ⟪a, x⟫}

theorem halfspaceGt_def (a : E) (b : ℝ) : halfspaceGt a b = {x | b < ⟪a, x⟫} := by rfl

@[simp, grind =]
theorem mem_halfspaceGt_iff {a x : E} {b : ℝ} :
    x ∈ halfspaceGt a b ↔ b < ⟪a, x⟫ := by rfl

/-- Continuous affine functional `x ↦ b - ⟪a, x⟫` cutting out `halfspaceGe a b` via `≤ 0` and
`halfspaceGt a b` via `< 0`. -/
noncomputable def halfspaceAffineMap (a : E) (b : ℝ) : E →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ E b - (innerSL ℝ a).toContinuousAffineMap

@[simp]
theorem halfspaceAffineMap_apply (a x : E) (b : ℝ) :
    halfspaceAffineMap a b x = b - ⟪a, x⟫ := by
  simp [halfspaceAffineMap]

/-- Every closed inner-product halfspace is a closed convex polyhedron. -/
theorem isConvexPolyhedron_halfspaceGe (a : E) (b : ℝ) :
    TauCeti.IsConvexPolyhedron (halfspaceGe a b) := by
  have heq : halfspaceGe a b = {x : E | halfspaceAffineMap a b x ≤ 0} := by
    ext x; simp
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_le (halfspaceAffineMap a b)

/-- Every closed inner-product halfspace is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_halfspaceGe (a : E) (b : ℝ) :
    Convex.IsMixedPolyhedron (halfspaceGe a b) :=
  Convex.IsMixedPolyhedron.of_isConvexPolyhedron (isConvexPolyhedron_halfspaceGe a b)

/-- Every open inner-product halfspace is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_halfspaceGt (a : E) (b : ℝ) :
    Convex.IsMixedPolyhedron (halfspaceGt a b) := by
  have heq : halfspaceGt a b = {x : E | halfspaceAffineMap a b x < 0} := by
    ext x; simp
  exact heq ▸ Convex.isMixedPolyhedron_setOf_lt (halfspaceAffineMap a b)

/-- Equivalence between `Convex.IsMixedPolyhedron` on `EuclideanSpace ℝ (Fin n)` and finite
intersections of closed and open inner-product halfspaces. -/
theorem isMixedPolyhedron_iff_iInter_halfspace {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    Convex.IsMixedPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
        (strict : Fin m → Bool),
        P = ⋂ r : Fin m, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r) := by
  constructor
  · rintro ⟨m₁, m₂, g, h, rfl⟩
    let riesz := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    let ag : Fin m₁ → EuclideanSpace ℝ (Fin n) := fun i ↦
      -riesz.symm ((g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear.toContinuousLinearMap)
    let bg : Fin m₁ → ℝ := fun i ↦ g i 0
    let ah : Fin m₂ → EuclideanSpace ℝ (Fin n) := fun j ↦
      -riesz.symm ((h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear.toContinuousLinearMap)
    let bh : Fin m₂ → ℝ := fun j ↦ h j 0
    have hg_eq : ∀ (i : Fin m₁) (x : EuclideanSpace ℝ (Fin n)),
        g i x = bg i - ⟪ag i, x⟫ := fun i x ↦ by
      have hv : x = x +ᵥ (0 : EuclideanSpace ℝ (Fin n)) := by simp
      have hlin : (g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) x =
          (g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear x + g i 0 := by
        conv_lhs => rw [hv]
        simpa [vadd_eq_add] using
          AffineMap.map_vadd (g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) 0 x
      have hin : ⟪ag i, x⟫ = -(g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear x := by
        simp [ag, riesz, InnerProductSpace.toDual_symm_apply]
      change (g i : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) x = g i 0 - ⟪ag i, x⟫
      linarith
    have hh_eq : ∀ (j : Fin m₂) (x : EuclideanSpace ℝ (Fin n)),
        h j x = bh j - ⟪ah j, x⟫ := fun j x ↦ by
      have hv : x = x +ᵥ (0 : EuclideanSpace ℝ (Fin n)) := by simp
      have hlin : (h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) x =
          (h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear x + h j 0 := by
        conv_lhs => rw [hv]
        simpa [vadd_eq_add] using
          AffineMap.map_vadd (h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) 0 x
      have hin : ⟪ah j, x⟫ = -(h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ).linear x := by
        simp [ah, riesz, InnerProductSpace.toDual_symm_apply]
      change (h j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) x = h j 0 - ⟪ah j, x⟫
      linarith
    let e := finSumFinEquiv (m := m₁) (n := m₂)
    refine ⟨m₁ + m₂, Sum.elim ag ah ∘ e.symm, Sum.elim bg bh ∘ e.symm,
      Sum.elim (fun _ ↦ false) (fun _ ↦ true) ∘ e.symm, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter, e.symm.forall_congr_left, Function.comp_apply,
      Sum.forall, hg_eq, hh_eq, sub_nonpos, sub_lt_zero]
    simp
  · rintro ⟨m, a, b, strict, rfl⟩
    refine Convex.isMixedPolyhedron_iInter _ fun r ↦ ?_
    cases strict r
    · exact isMixedPolyhedron_halfspaceGe (a r) (b r)
    · exact isMixedPolyhedron_halfspaceGt (a r) (b r)

end ConesAndHalfspaces

/-! ### 2. Subvector recombination and local-optimum solution graphs -/

section Recombination

/-- Recombines two vectors `x` and `xStar` in `ℝ^n` by taking coordinates in `I` from `x` and
coordinates outside `I` from `xStar`. -/
def recombineByIndices {n : ℕ} (I : Finset (Fin n)) (x xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if j ∈ I then x j else xStar j

theorem recombineByIndices_def {n : ℕ} (I : Finset (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices I x xStar =
      WithLp.toLp 2 fun j ↦ if j ∈ I then x j else xStar j := by rfl

@[simp, grind =]
theorem recombineByIndices_apply {n : ℕ} (I : Finset (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    recombineByIndices I x xStar j = if j ∈ I then x j else xStar j := by rfl

@[simp]
theorem recombineByIndices_self {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices I x x = x := by
  ext j; simp

@[simp]
theorem recombineByIndices_empty {n : ℕ} (x xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices ∅ x xStar = xStar := by
  ext j; simp

@[simp]
theorem recombineByIndices_univ {n : ℕ} (x xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices Finset.univ x xStar = x := by
  ext j; simp

@[simp]
theorem recombineByIndices_idem_left {n : ℕ} (I : Finset (Fin n))
    (x y xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices I (recombineByIndices I x y) xStar = recombineByIndices I x xStar := by
  ext j; by_cases hj : j ∈ I <;> simp [hj]

@[simp]
theorem recombineByIndices_idem_right {n : ℕ} (I : Finset (Fin n))
    (x y xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices I x (recombineByIndices I y xStar) = recombineByIndices I x xStar := by
  ext j; by_cases hj : j ∈ I <;> simp [hj]

/-- If `x` agrees with `xStar` on `I`, recombining `x` and `xStar` along `I` returns `xStar`. -/
theorem recombineByIndices_eq_self_of_forall_mem {n : ℕ} {I : Finset (Fin n)}
    {x xStar : EuclideanSpace ℝ (Fin n)} (h : ∀ j ∈ I, x j = xStar j) :
    recombineByIndices I x xStar = xStar := by
  ext j
  by_cases hj : j ∈ I
  · simp [hj, h j hj]
  · simp [hj]

/-- Squared Euclidean distance from `recombineByIndices I x xStar` to `xStar`. -/
theorem norm_recombineByIndices_sub_sq {n : ℕ} (I : Finset (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    ‖recombineByIndices I x xStar - xStar‖ ^ 2 = ∑ j ∈ I, (x j - xStar j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ j : Fin n, ‖(recombineByIndices I x xStar - xStar) j‖ ^ 2) =
      ∑ j : Fin n, if j ∈ I then (x j - xStar j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ I <;> simp [hj, Real.norm_eq_abs, sq_abs]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_univ_mem]

/-- Coordinate recombination is 1-Lipschitz around `xStar`. -/
theorem norm_recombineByIndices_sub_le {n : ℕ} (I : Finset (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    ‖recombineByIndices I x xStar - xStar‖ ≤ ‖x - xStar‖ := by
  have hle : ‖recombineByIndices I x xStar - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 := by
    rw [norm_recombineByIndices_sub_sq, EuclideanSpace.norm_sq_eq]
    have hterm : ∑ j : Fin n, ‖(x - xStar) j‖ ^ 2 = ∑ j : Fin n, (x j - xStar j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  nlinarith [norm_nonneg (recombineByIndices I x xStar - xStar), norm_nonneg (x - xStar)]

/-- Local-optimum solution graph with respect to decision coordinates `I ⊆ [n]`:
`{x* ∈ F | x*_I ∈ argmin_{x_I} f(x_I, x*_{-I}) s.t. (x_I, x*_{-I}) ∈ F}`. -/
def subvectorSolGraph {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | xStar ∈ F ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
    ‖recombineByIndices I x xStar - xStar‖ < ε →
    recombineByIndices I x xStar ∈ F →
    f xStar ≤ f (recombineByIndices I x xStar)}

theorem subvectorSolGraph_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    subvectorSolGraph f F I =
      {xStar | xStar ∈ F ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖recombineByIndices I x xStar - xStar‖ < ε →
        recombineByIndices I x xStar ∈ F →
        f xStar ≤ f (recombineByIndices I x xStar)} := by rfl

@[simp, grind =]
theorem mem_subvectorSolGraph_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ subvectorSolGraph f F I ↔
      xStar ∈ F ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖recombineByIndices I x xStar - xStar‖ < ε →
        recombineByIndices I x xStar ∈ F →
        f xStar ≤ f (recombineByIndices I x xStar) := by rfl

/-- Every point of `subvectorSolGraph f F I` belongs to `F`. -/
theorem subvectorSolGraph_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    subvectorSolGraph f F I ⊆ F :=
  fun _ hx ↦ hx.1

end Recombination

/-! ### 3. Continuous quadratic functions -/

section Quadratic

/-- A function `f : E → ℝ` on a real inner product space is *quadratic* if
`f(x) = (1 / 2) * ⟪x, Q x⟫ + ⟪q, x⟫ + c` for a self-adjoint continuous linear operator
`Q : E →L[ℝ] E`, vector `q : E`, and constant `c : ℝ`. -/
def IsQuadraticFunc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ (Q : E →L[ℝ] E) (q : E) (c : ℝ),
    (∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) ∧
    ∀ x : E, f x = (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c

theorem isQuadraticFunc_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) :
    IsQuadraticFunc f =
      (∃ (Q : E →L[ℝ] E) (q : E) (c : ℝ),
        (∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) ∧
        ∀ x : E, f x = (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c) := by rfl

theorem isQuadraticFunc_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} :
    IsQuadraticFunc f ↔
      ∃ (Q : E →L[ℝ] E) (q : E) (c : ℝ),
        (∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) ∧
        ∀ x : E, f x = (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c := by rfl

/-- Constant functions are quadratic. -/
theorem isQuadraticFunc_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) : IsQuadraticFunc (fun _ : E ↦ c) :=
  ⟨0, 0, c, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Every quadratic function on a real inner product space is continuous. -/
theorem IsQuadraticFunc.continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsQuadraticFunc f) : Continuous f := by
  obtain ⟨Q, q, c, _, hfeq⟩ := hf
  rw [show f = fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c from funext hfeq]
  exact ((continuous_const.mul (continuous_id.inner Q.continuous)).add
    (continuous_const.inner continuous_id)).add continuous_const

/-- Gradient formula `∇f(x) = Q x + q` for a self-adjoint quadratic function
`f(z) = (1 / 2) * ⟪z, Q z⟫ + ⟪q, z⟫ + c`. -/
theorem IsQuadraticFunc.hasGradientAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Q : E →L[ℝ] E} {q : E} {c : ℝ}
    (hQ : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, Q z⟫ + ⟪q, z⟫ + c) (Q x + q) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun z : E ↦ z) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have hQ' : HasFDerivAt Q Q x := ContinuousLinearMap.hasFDerivAt Q
  have hquad := HasFDerivAt.inner (𝕜 := ℝ) hid hQ'
  have hhalf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, Q z⟫)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, Q x)).comp ((ContinuousLinearMap.id ℝ E).prod Q))) x :=
    HasFDerivAt.const_smul (c := (1 / 2 : ℝ)) hquad
  have hlin : HasFDerivAt (fun z : E ↦ ⟪q, z⟫) (innerSL ℝ q) x :=
    ContinuousLinearMap.hasFDerivAt (innerSL ℝ q)
  have hconst : HasFDerivAt (fun _ : E ↦ c) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const c x
  have hsum := (HasFDerivAt.add hhalf hlin).add hconst
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, add_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hsymm : ⟪x, Q v⟫ = ⟪Q x, v⟫ := (hQ x v).symm
  have hcomm : ⟪Q x + q, v⟫ = ⟪Q x, v⟫ + ⟪q, v⟫ := inner_add_left (Q x) q v
  have hvq : ⟪v, Q x⟫ = ⟪Q x, v⟫ := real_inner_comm (Q x) v
  linarith

/-- Sum of two quadratic functions is quadratic. -/
theorem IsQuadraticFunc.add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} (hf : IsQuadraticFunc f) (hg : IsQuadraticFunc g) :
    IsQuadraticFunc (fun x ↦ f x + g x) := by
  obtain ⟨Q₁, q₁, c₁, hQ₁, hf₁⟩ := hf
  obtain ⟨Q₂, q₂, c₂, hQ₂, hg₂⟩ := hg
  refine ⟨Q₁ + Q₂, q₁ + q₂, c₁ + c₂, fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [inner_add_left, inner_add_right, hQ₁ x y, hQ₂ x y]
  · simp only [hf₁ x, hg₂ x, add_apply, inner_add_right, inner_add_left]
    ring

/-- Scalar multiple of a quadratic function is quadratic. -/
theorem IsQuadraticFunc.smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (a : ℝ) (hf : IsQuadraticFunc f) :
    IsQuadraticFunc (fun x ↦ a * f x) := by
  obtain ⟨Q, q, c, hQ, hfeq⟩ := hf
  refine ⟨a • Q, a • q, a * c, fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [real_inner_smul_left, real_inner_smul_right, hQ x y]
  · simp only [hfeq x, smul_apply, real_inner_smul_right, real_inner_smul_left]
    ring

/-- Precomposing a quadratic function with a continuous affine map between Hilbert spaces yields a
quadratic function. -/
theorem IsQuadraticFunc.comp_continuousAffineMap
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : IsQuadraticFunc f) (A : E →ᴬ[ℝ] F) :
    IsQuadraticFunc (fun x ↦ f (A x)) := by
  obtain ⟨Q, q, c, hQ, hfeq⟩ := hf
  let L : E →L[ℝ] F := A.contLinear
  let b : F := A 0
  have hA : ∀ x : E, A x = L x + b := fun x ↦ by
    have hv : x = x +ᵥ (0 : E) := by simp
    conv_lhs => rw [hv]
    simpa [L, b, vadd_eq_add] using A.toAffineMap.map_vadd 0 x
  let Ladj : F →L[ℝ] E := ContinuousLinearMap.adjoint L
  refine ⟨Ladj.comp (Q.comp L), Ladj (Q b + q),
    (1 / 2 : ℝ) * ⟪b, Q b⟫ + ⟪q, b⟫ + c, fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      hQ (L x) (L y)]
  · dsimp only
    rw [hfeq (A x), hA x]
    have h1 : ⟪L x + b, Q (L x + b)⟫ =
        ⟪x, (Ladj.comp (Q.comp L)) x⟫ + 2 * ⟪Ladj (Q b), x⟫ + ⟪b, Q b⟫ := by
      simp only [map_add, inner_add_left, inner_add_right, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right (A := L),
        ContinuousLinearMap.adjoint_inner_left (A := L)]
      have hsym : ⟪b, Q (L x)⟫ = ⟪L x, Q b⟫ := by
        rw [← hQ b (L x), real_inner_comm]
      have hcomm : ⟪Q b, L x⟫ = ⟪L x, Q b⟫ := real_inner_comm (L x) (Q b)
      linarith
    have h2 : ⟪q, L x + b⟫ = ⟪Ladj q, x⟫ + ⟪q, b⟫ := by
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left (A := L) (x := x) (y := q),
        real_inner_comm (L x) q]
    rw [h1, h2, map_add, inner_add_left]
    ring

/-- Squared Euclidean norm `x ↦ ‖A x‖ ^ 2` of any continuous affine map is a quadratic function. -/
theorem isQuadraticFunc_norm_sq_comp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →ᴬ[ℝ] F) : IsQuadraticFunc (fun x ↦ ‖A x‖ ^ 2) := by
  have hbase : IsQuadraticFunc (fun y : F ↦ ‖y‖ ^ 2) :=
    ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ F, 0, 0,
      fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right],
      fun y ↦ by simp [real_inner_smul_right]⟩
  exact hbase.comp_continuousAffineMap A

end Quadratic

end Papers.arxiv_2404_03767
