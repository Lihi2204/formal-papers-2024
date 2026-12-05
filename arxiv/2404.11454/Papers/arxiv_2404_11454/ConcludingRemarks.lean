module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, Arsenii Sagdeev, Géza Tóth,
   "Canonical theorems in geometric Ramsey theory", arXiv:2404.11454,
   https://arxiv.org/abs/2404.11454, DOI: https://doi.org/10.5070/c65465673. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.GeometricRamsey
public import PaperLib.Geometry.Euclidean.TriangleRamsey
public import Papers.arxiv_2404_11454.Hypercubes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Concluding Remarks on Canonical Geometric Ramsey Theory

Formalization of Section 4 (`Concluding remarks`) of Panna Gehér, Arsenii Sagdeev,
and Géza Tóth, *Canonical theorems in geometric Ramsey theory* (`arXiv:2404.11454`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11454.IsTypeOne`, `Papers.arxiv_2404_11454.IsTypeTwo`,
  `Papers.arxiv_2404_11454.IsTypeThree`, `Papers.arxiv_2404_11454.CanonicalRamseyType`,
  `Papers.arxiv_2404_11454.HasCanonicalRamseyType`,
  `Papers.arxiv_2404_11454.hasBoundedCanonicalRamsey_mono_succ_dim`,
  `Papers.arxiv_2404_11454.hasBoundedCanonicalRamsey_mono_pred_colors`,
  `Papers.arxiv_2404_11454.canonicalRamseyType_trichotomy`,
  `Papers.arxiv_2404_11454.IsRamseySet`,
  `Papers.arxiv_2404_11454.not_typeOne_of_ramseySet`,
  `Papers.arxiv_2404_11454.isTypeTwo_of_exists_hasCanonicalRamsey`:
  the three canonical Ramsey types, dimension/color monotonicity, trichotomy, and Ramsey sets.
* `Papers.arxiv_2404_11454.rectangleSet`,
  `Papers.arxiv_2404_11454.rationalAspectRectangle_canonical_ramsey`,
  `Papers.arxiv_2404_11454.rationalAspectRectangle_canonical_ramsey_of_rat`,
  `Papers.arxiv_2404_11454.rationalAspectRectangle_typeTwo`,
  `Papers.arxiv_2404_11454.rationalAspectRectangle_typeTwo_of_rat`:
  rectangles with rational squared aspect ratio `(b / a) ^ 2` are of type 2 (from `\label{cube}`).
* `Papers.arxiv_2404_11454.unitAPFour`,
  `Papers.arxiv_2404_11454.not_hasBoundedCanonicalRamsey_unitAPFour_three`,
  `Papers.arxiv_2404_11454.unitAPFour_typeOne`:
  the 4-term unit arithmetic progression $l_4$ is of type 1 via the spherical 3-coloring.
* `Papers.arxiv_2404_11454.not_hasBoundedCanonicalRamsey_equilateral_finTwo_two`,
  `Papers.arxiv_2404_11454.not_equilateralTriangle_canonical_ramsey_finTwo`:
  tightness of `\label{theorem_triangle}` for the unit equilateral triangle in $\mathbb{R}^2$.
* `Papers.arxiv_2404_11454.manhattan_rational_canonical_ramsey`:
  canonical Ramsey theorem in the Manhattan ($\ell_1$) norm for finite rational sets, deduced
  from `\label{Prop1}`.
* `Papers.arxiv_2404_11454.rationalAspectRectangle_witness`,
  `Papers.arxiv_2404_11454.manhattan_rational_witness`:
  concrete intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to Section 4 of `arXiv:2404.11454`
(`geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex`):
* Canonical types, monotonicity, and `\label{3cases}`:
  `Papers.arxiv_2404_11454.CanonicalRamseyType`,
  `Papers.arxiv_2404_11454.canonicalRamseyType_trichotomy`,
  `Papers.arxiv_2404_11454.not_typeOne_of_ramseySet`.
* Rational-aspect rectangles of type 2:
  `Papers.arxiv_2404_11454.rationalAspectRectangle_canonical_ramsey`,
  `Papers.arxiv_2404_11454.rationalAspectRectangle_typeTwo`.
* $l_4$ is of type 1: `Papers.arxiv_2404_11454.not_hasBoundedCanonicalRamsey_unitAPFour_three`,
  `Papers.arxiv_2404_11454.unitAPFour_typeOne`.
* Tightness of `\label{theorem_triangle}`:
  `Papers.arxiv_2404_11454.not_equilateralTriangle_canonical_ramsey_finTwo`.
* Manhattan ($\ell_1$) Ramsey corollary of `\label{Prop1}`:
  `Papers.arxiv_2404_11454.manhattan_rational_canonical_ramsey`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11454

open Set

/-! ### 1. Canonical Types, Monotonicity, and Trichotomy -/

section CanonicalTypes

/-- A configuration `A` is of **type 1** if there exists a color count `r : ℕ` such that
$\mathbb{R}^n \not\to_{\mathbf{MR}}^r A$ for every dimension `n : ℕ`. -/
def IsTypeOne {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) : Prop :=
  ∃ r : ℕ, ∀ n : ℕ,
    ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r

/-- Definitional unfolding of `Papers.arxiv_2404_11454.IsTypeOne`. -/
theorem isTypeOne_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    IsTypeOne A = (∃ r : ℕ, ∀ n : ℕ,
      ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2404_11454.IsTypeOne`. -/
theorem isTypeOne_iff {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} :
    IsTypeOne A ↔ ∃ r : ℕ, ∀ n : ℕ,
      ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r :=
  Iff.rfl

/-- A configuration `A` is of **type 2** if there exists a dimension `n : ℕ` such that
$\mathbb{R}^n \to_{\mathbf{MR}}^r A$ for every color count `r : ℕ`. -/
def IsTypeTwo {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) : Prop :=
  ∃ n : ℕ, ∀ r : ℕ,
    Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r

/-- Definitional unfolding of `Papers.arxiv_2404_11454.IsTypeTwo`. -/
theorem isTypeTwo_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    IsTypeTwo A = (∃ n : ℕ, ∀ r : ℕ,
      Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2404_11454.IsTypeTwo`. -/
theorem isTypeTwo_iff {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} :
    IsTypeTwo A ↔ ∃ n : ℕ, ∀ r : ℕ,
      Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r :=
  Iff.rfl

/-- A configuration `A` is of **type 3** if for every `r : ℕ` there exists `n : ℕ` with
$\mathbb{R}^n \to_{\mathbf{MR}}^r A$, and for every `n : ℕ` there exists `r : ℕ` with
$\mathbb{R}^n \not\to_{\mathbf{MR}}^r A$. -/
def IsTypeThree {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) : Prop :=
  (∀ r : ℕ, ∃ n : ℕ,
    Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) ∧
  (∀ n : ℕ, ∃ r : ℕ,
    ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r)

/-- Definitional unfolding of `Papers.arxiv_2404_11454.IsTypeThree`. -/
theorem isTypeThree_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    IsTypeThree A =
      ((∀ r : ℕ, ∃ n : ℕ,
        Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) ∧
      (∀ n : ℕ, ∃ r : ℕ,
        ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r)) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2404_11454.IsTypeThree`. -/
theorem isTypeThree_iff {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} :
    IsTypeThree A ↔
      (∀ r : ℕ, ∃ n : ℕ,
        Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) ∧
      (∀ n : ℕ, ∃ r : ℕ,
        ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) :=
  Iff.rfl

/-- The three canonical Ramsey types of metric configurations from Section 4. -/
inductive CanonicalRamseyType
  /-- Type 1: bounded color obstruction `∃ r, ∀ n, ¬ (ℝ^n →_MR^r A)`. -/
  | typeOne
  /-- Type 2: uniform dimension threshold `∃ n, ∀ r, ℝ^n →_MR^r A`. -/
  | typeTwo
  /-- Type 3: neither type 1 nor type 2. -/
  | typeThree
  deriving DecidableEq

/-- Predicate asserting that `A` has canonical Ramsey type `t`. -/
def HasCanonicalRamseyType {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    CanonicalRamseyType → Prop
  | .typeOne => IsTypeOne A
  | .typeTwo => IsTypeTwo A
  | .typeThree => IsTypeThree A

/-- Definitional unfolding of `Papers.arxiv_2404_11454.HasCanonicalRamseyType`. -/
theorem hasCanonicalRamseyType_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y)
    (t : CanonicalRamseyType) :
    HasCanonicalRamseyType A t = match t with
      | .typeOne => IsTypeOne A
      | .typeTwo => IsTypeTwo A
      | .typeThree => IsTypeThree A := by
  rfl

/-- Evaluation of `HasCanonicalRamseyType` on `.typeOne`. -/
@[simp]
theorem hasCanonicalRamseyType_typeOne {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    HasCanonicalRamseyType A .typeOne ↔ IsTypeOne A :=
  Iff.rfl

/-- Evaluation of `HasCanonicalRamseyType` on `.typeTwo`. -/
@[simp]
theorem hasCanonicalRamseyType_typeTwo {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    HasCanonicalRamseyType A .typeTwo ↔ IsTypeTwo A :=
  Iff.rfl

/-- Evaluation of `HasCanonicalRamseyType` on `.typeThree`. -/
@[simp]
theorem hasCanonicalRamseyType_typeThree {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    HasCanonicalRamseyType A .typeThree ↔ IsTypeThree A :=
  Iff.rfl

/-- Dimension monotonicity: $\mathbb{R}^n \to_{\mathbf{MR}}^r A$ implies
$\mathbb{R}^{n+1} \to_{\mathbf{MR}}^r A$. -/
theorem hasBoundedCanonicalRamsey_mono_succ_dim {Y : Type*} [PseudoMetricSpace Y]
    {A : Set Y} {n r : ℕ}
    (h : Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) :
    Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) A r :=
  EuclideanSpace.HasBoundedCanonicalRamsey.mono_dim (Nat.le_succ n) h

/-- Color-bound antitonicity: $\mathbb{R}^n \to_{\mathbf{MR}}^r A$ implies
$\mathbb{R}^n \to_{\mathbf{MR}}^{r-1} A$. -/
theorem hasBoundedCanonicalRamsey_mono_pred_colors {Y : Type*} [PseudoMetricSpace Y]
    {A : Set Y} {n r : ℕ}
    (h : Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) :
    Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A (r - 1) :=
  Metric.HasBoundedCanonicalRamsey.mono_colors (Nat.sub_le r 1) h

/-- Type 3 is equivalent to being neither type 1 nor type 2. -/
theorem isTypeThree_iff_not_typeOne_and_not_typeTwo {Y : Type*} [PseudoMetricSpace Y]
    (A : Set Y) : IsTypeThree A ↔ ¬ IsTypeOne A ∧ ¬ IsTypeTwo A := by
  rw [isTypeThree_iff, isTypeOne_iff, isTypeTwo_iff]
  push Not
  rfl

/-- No configuration can be simultaneously of type 1 and type 2. -/
theorem not_isTypeOne_and_isTypeTwo {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    ¬ (IsTypeOne A ∧ IsTypeTwo A) := by
  rintro ⟨⟨r, hr⟩, ⟨n, hn⟩⟩
  exact hr n (hn r)

/-- **Canonical Ramsey type trichotomy**: every metric set `A` belongs to
exactly one of types 1, 2, or 3. -/
theorem canonicalRamseyType_trichotomy {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    ∃! t : CanonicalRamseyType, HasCanonicalRamseyType A t := by
  by_cases h1 : IsTypeOne A
  · refine ⟨.typeOne, h1, fun t ht ↦ ?_⟩
    cases t with
    | typeOne => rfl
    | typeTwo => exact absurd ⟨h1, ht⟩ (not_isTypeOne_and_isTypeTwo A)
    | typeThree => exact absurd h1 ((isTypeThree_iff_not_typeOne_and_not_typeTwo A).mp ht).1
  · by_cases h2 : IsTypeTwo A
    · refine ⟨.typeTwo, h2, fun t ht ↦ ?_⟩
      cases t with
      | typeOne => exact absurd ⟨ht, h2⟩ (not_isTypeOne_and_isTypeTwo A)
      | typeTwo => rfl
      | typeThree => exact absurd h2 ((isTypeThree_iff_not_typeOne_and_not_typeTwo A).mp ht).2
    · refine ⟨.typeThree, (isTypeThree_iff_not_typeOne_and_not_typeTwo A).mpr ⟨h1, h2⟩,
        fun t ht ↦ ?_⟩
      cases t with
      | typeOne => exact absurd ht h1
      | typeTwo => exact absurd ht h2
      | typeThree => rfl

/-- A set `A` is a **Ramsey set** if for every `r : ℕ`, there exists `n : ℕ` with
$\mathbb{R}^n \xrightarrow{r} A$. -/
def IsRamseySet {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) : Prop :=
  ∀ r : ℕ, ∃ n : ℕ, Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r

/-- Definitional unfolding of `Papers.arxiv_2404_11454.IsRamseySet`. -/
theorem isRamseySet_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) :
    IsRamseySet A = (∀ r : ℕ, ∃ n : ℕ,
      Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2404_11454.IsRamseySet`. -/
theorem isRamseySet_iff {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} :
    IsRamseySet A ↔ ∀ r : ℕ, ∃ n : ℕ,
      Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r :=
  Iff.rfl

/-- Every Ramsey set cannot be of type 1. -/
theorem not_typeOne_of_ramseySet {Y : Type*} [PseudoMetricSpace Y] {A : Set Y}
    (h : IsRamseySet A) : ¬ IsTypeOne A := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn⟩ := h r
  exact hr n (Metric.HasBoundedCanonicalRamsey.of_ramseyArrow hn)

/-- Any set admitting a dimension `n` with $\mathbb{R}^n \to_{\mathbf{MR}} A$ is of type 2. -/
theorem isTypeTwo_of_exists_hasCanonicalRamsey {Y : Type*} [PseudoMetricSpace Y] {A : Set Y}
    (h : ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A) :
    IsTypeTwo A :=
  let ⟨n, hn⟩ := h
  ⟨n, fun r ↦ hn.hasBoundedCanonicalRamsey r⟩

end CanonicalTypes

/-! ### 2. Rational-Aspect Rectangles are Type 2 -/

section Rectangles

private lemma isIsometricCopy_of_subset {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A₀ A : Set Y} {A' : Set X} (hsub : A₀ ⊆ A) (hcopy : Metric.IsIsometricCopy A A') :
    ∃ A₀' ⊆ A', Metric.IsIsometricCopy A₀ A₀' := by
  rw [Metric.isIsometricCopy_iff_dist] at hcopy
  obtain ⟨f, hf_bij, hf_dist⟩ := hcopy
  let g : A₀ → X := fun x ↦ (f ⟨x.1, hsub x.2⟩).1
  refine ⟨Set.range g, by rintro _ ⟨x, rfl⟩; exact (f ⟨x.1, hsub x.2⟩).2, ?_⟩
  rw [Metric.isIsometricCopy_iff_dist]
  refine ⟨fun x ↦ ⟨g x, x, rfl⟩, ⟨fun x₁ x₂ h ↦ ?_, fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩, fun x₁ x₂ ↦ ?_⟩
  · have hfx : (⟨x₁.1, hsub x₁.2⟩ : A) = ⟨x₂.1, hsub x₂.2⟩ :=
      hf_bij.injective (Subtype.ext (congrArg (fun z : Set.range g ↦ (z : X)) h))
    exact Subtype.ext (congrArg (fun z : A ↦ (z : Y)) hfx)
  · exact hf_dist ⟨x₁.1, hsub x₁.2⟩ ⟨x₂.1, hsub x₂.2⟩

private lemma hasCanonicalRamsey_mono_right {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : Set X} {A₀ A : Set Y} (hsub : A₀ ⊆ A) (h : Metric.HasCanonicalRamsey C A) :
    Metric.HasCanonicalRamsey C A₀ := by
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff] at h ⊢
  intro κ c
  rcases h κ c with ⟨A', hAC, hcopy, col, hcol⟩ | ⟨B', hBC, hcopy, hinj⟩
  · obtain ⟨A₀', hsub', hcopy₀⟩ := isIsometricCopy_of_subset hsub hcopy
    exact Or.inl ⟨A₀', hsub'.trans hAC, hcopy₀, col, fun x hx ↦ hcol x (hsub' hx)⟩
  · obtain ⟨B₀', hsub', hcopy₀⟩ := isIsometricCopy_of_subset hsub hcopy
    exact Or.inr ⟨B₀', hsub'.trans hBC, hcopy₀,
      fun x hx y hy hxy ↦ hinj x (hsub' hx) y (hsub' hy) hxy⟩

private lemma isIsometricCopy_range_of_dist_eq {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : ι → X} {g : ι → Y} (hf : Function.Injective f)
    (hd : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    Metric.IsIsometricCopy (Set.range f) (Set.range g) := by
  have hg : Function.Injective g := fun i j hij ↦
    hf (dist_eq_zero.mp (by rw [hd, hij, dist_self]))
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  rw [Metric.isIsometricCopy_iff_dist]
  refine ⟨e, e.bijective, fun x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := x.2
  obtain ⟨j, hj⟩ := y.2
  have hxi : (Equiv.ofInjective f hf).symm x = i :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hi.symm)
  have hyj : (Equiv.ofInjective f hf).symm y = j :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hj.symm)
  simp only [e, Equiv.trans_apply, hxi, hyj, Equiv.ofInjective_apply, Subtype.dist_eq,
    ← hi, ← hj, (hd i j).symm]

/-- Vertex set of a rectangle with side lengths `a` and `b` in $\mathbb{R}^2$. -/
def rectangleSet (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[a, 0], !₂[0, b], !₂[a, b]}

/-- Definitional unfolding of `Papers.arxiv_2404_11454.rectangleSet`. -/
theorem rectangleSet_def (a b : ℝ) :
    rectangleSet a b = {!₂[(0 : ℝ), 0], !₂[a, 0], !₂[0, b], !₂[a, b]} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_11454.rectangleSet`. -/
@[simp]
theorem mem_rectangleSet_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectangleSet a b ↔
      x = !₂[(0 : ℝ), 0] ∨ x = !₂[a, 0] ∨ x = !₂[0, b] ∨ x = !₂[a, b] :=
  Iff.rfl

/-- **Rational-aspect rectangles are canonical Ramsey** (Section 4, deduced from `\label{cube}`):
if `0 < a`, `0 < b`, and `(b / a) ^ 2 = p / q` for positive integers `p, q`, then there exists
`n : ℕ` with $\mathbb{R}^n \to_{\mathbf{MR}} \mathrm{rect}(a, b)$. -/
theorem rationalAspectRectangle_canonical_ramsey {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hrat : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (b / a) ^ 2 = (p : ℝ) / q) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (rectangleSet a b) := by
  obtain ⟨p, q, _, hq, hratio⟩ := hrat
  let s : ℝ := a / Real.sqrt q
  have hsqrt_q : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hs : 0 < s := div_pos ha hsqrt_q
  have hq_sq : (q : ℝ) * s ^ 2 = a ^ 2 := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    calc (q : ℝ) * (a / Real.sqrt q) ^ 2
        = (q : ℝ) * (a ^ 2 / (Real.sqrt q) ^ 2) := by rw [div_pow]
      _ = (q : ℝ) * (a ^ 2 / q) := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
      _ = a ^ 2 := by field_simp [hq_ne]
  have hp_sq : (p : ℝ) * s ^ 2 = b ^ 2 := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    calc (p : ℝ) * s ^ 2
        = ((p : ℝ) / q) * ((q : ℝ) * s ^ 2) := by field_simp [hq_ne]
      _ = (b / a) ^ 2 * a ^ 2 := by rw [hratio, hq_sq]
      _ = b ^ 2 := by field_simp [ha.ne']
  let pt : Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun uv ↦ !₂[if uv.1 then a else 0, if uv.2 then b else 0]
  let z : Bool × Bool → EuclideanSpace ℝ (Fin (q + p)) := fun uv ↦
    WithLp.toLp 2 (fun i : Fin (q + p) ↦
      if i.1 < q then (if uv.1 then s else 0) else (if uv.2 then s else 0))
  have hrange_pt : Set.range pt = rectangleSet a b := by
    ext x
    simp only [Set.mem_range, mem_rectangleSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      cases u <;> cases v <;> simp [pt]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(false, false), by simp [pt]⟩
      · exact ⟨(true, false), by simp [pt]⟩
      · exact ⟨(false, true), by simp [pt]⟩
      · exact ⟨(true, true), by simp [pt]⟩
  have hpt_inj : Function.Injective pt := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> simp_all [pt, ha.ne', hb.ne']
  have hrange_z : Set.range z ⊆ EuclideanSpace.hypercubeSet (q + p) (s ^ 2) := by
    rintro _ ⟨uv, rfl⟩ i
    simp only [z, Real.sqrt_sq hs.le]
    split_ifs <;> simp
  have hdist : ∀ uv₁ uv₂ : Bool × Bool, dist (pt uv₁) (pt uv₂) = dist (z uv₁) (z uv₂) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_add]
    simp only [pt, z, Real.dist_eq, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
    have hleft : ∀ i : Fin q,
        ((if (Fin.castAdd p i).1 < q then (if u₁ then s else 0) else if v₁ then s else 0) -
         (if (Fin.castAdd p i).1 < q then (if u₂ then s else 0) else if v₂ then s else 0)) ^ 2 =
          ((if u₁ then s else 0) - (if u₂ then s else 0)) ^ 2 := fun i ↦ by
      simp [i.isLt]
    have hright : ∀ j : Fin p,
        ((if (Fin.natAdd q j).1 < q then (if u₁ then s else 0) else if v₁ then s else 0) -
         (if (Fin.natAdd q j).1 < q then (if u₂ then s else 0) else if v₂ then s else 0)) ^ 2 =
          ((if v₁ then s else 0) - (if v₂ then s else 0)) ^ 2 := fun j ↦ by
      simp
    simp_rw [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
      simp [hq_sq, hp_sq]
  have hcopy : Metric.IsIsometricCopy (rectangleSet a b) (Set.range z) := by
    rw [← hrange_pt]
    exact isIsometricCopy_range_of_dist_eq hpt_inj hdist
  obtain ⟨n, hn⟩ := hypercube_canonical_ramsey_scaled (sq_pos_of_pos hs) (q + p)
  have hsub_ramsey : Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (Set.range z) :=
    hasCanonicalRamsey_mono_right hrange_z hn
  exact ⟨n, hsub_ramsey.of_isIsometricCopy_right hcopy.symm hcopy.symm⟩

/-- Rational-`ℚ` variant of `rationalAspectRectangle_canonical_ramsey`: if `0 < a`, `0 < b`, and
`(b / a) ^ 2 = (q : ℝ)` for some `q : ℚ`, then $\mathbb{R}^n \to_{\mathbf{MR}} \mathrm{rect}(a, b)$
for some `n : ℕ`. -/
theorem rationalAspectRectangle_canonical_ramsey_of_rat {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hrat : ∃ q : ℚ, (b / a) ^ 2 = (q : ℝ)) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (rectangleSet a b) := by
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : 0 < q := by
    have hq_real : (0 : ℝ) < (q : ℝ) := by rw [← hq]; positivity
    exact_mod_cast hq_real
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  refine rationalAspectRectangle_canonical_ramsey ha hb
    ⟨q.num.natAbs, q.den, ?_, Nat.pos_of_ne_zero q.den_nz, ?_⟩
  · omega
  · have hcast : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    have hq_eq : (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
      rw [hcast]
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      rfl
    exact hq.trans hq_eq

/-- Rectangles with `(b / a) ^ 2 = p / q` (`p, q > 0`) are of canonical Ramsey type 2. -/
theorem rationalAspectRectangle_typeTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hrat : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (b / a) ^ 2 = (p : ℝ) / q) :
    IsTypeTwo (rectangleSet a b) :=
  isTypeTwo_of_exists_hasCanonicalRamsey (rationalAspectRectangle_canonical_ramsey ha hb hrat)

/-- Rational-`ℚ` variant of `rationalAspectRectangle_typeTwo`. -/
theorem rationalAspectRectangle_typeTwo_of_rat {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hrat : ∃ q : ℚ, (b / a) ^ 2 = (q : ℝ)) :
    IsTypeTwo (rectangleSet a b) :=
  isTypeTwo_of_exists_hasCanonicalRamsey
    (rationalAspectRectangle_canonical_ramsey_of_rat ha hb hrat)

end Rectangles

/-! ### 3. The 4-Term Unit Arithmetic Progression $l_4$ is Type 1 -/

section UnitAPFour

/-- The 4-term unit arithmetic progression $l_4 = \{0, 1, 2, 3\}$ in $\mathbb{R}^1$. -/
def unitAPFour : Set (EuclideanSpace ℝ (Fin 1)) :=
  {!₂[(0 : ℝ)], !₂[1], !₂[2], !₂[3]}

/-- Definitional unfolding of `Papers.arxiv_2404_11454.unitAPFour`. -/
theorem unitAPFour_def : unitAPFour = {!₂[(0 : ℝ)], !₂[1], !₂[2], !₂[3]} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_11454.unitAPFour`. -/
@[simp]
theorem mem_unitAPFour_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitAPFour ↔ x = !₂[(0 : ℝ)] ∨ x = !₂[1] ∨ x = !₂[2] ∨ x = !₂[3] :=
  Iff.rfl

private lemma unitAPFour_eq_range :
    unitAPFour = Set.range (fun k : Fin 4 ↦ (!₂[(k : ℝ)] : EuclideanSpace ℝ (Fin 1))) := by
  ext x
  simp only [mem_unitAPFour_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp

private lemma unitAPFour_finite : unitAPFour.Finite := by
  rw [unitAPFour_eq_range]
  exact Set.finite_range _

private lemma unitAPFour_ncard : unitAPFour.ncard = 4 := by
  let u : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun k ↦ !₂[(k : ℝ)]
  have hu_inj : Function.Injective u := fun i j h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    fin_cases i <;> fin_cases j <;> simp_all [u]
  rw [unitAPFour_eq_range, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofInjective u hu_inj).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma floor_mod_three_second_diff_contra {f₀ f₁ f₂ f₃ : ℝ}
    (hf012 : f₂ - 2 * f₁ + f₀ = 1) (hf123 : f₃ - 2 * f₂ + f₁ = 1)
    (hm01 : Int.floor f₀ % 3 = Int.floor f₁ % 3)
    (hm12 : Int.floor f₁ % 3 = Int.floor f₂ % 3)
    (hm23 : Int.floor f₂ % 3 = Int.floor f₃ % 3) : False := by
  let a₀ := Int.floor f₀
  let a₁ := Int.floor f₁
  let a₂ := Int.floor f₂
  let a₃ := Int.floor f₃
  let s₀ := f₀ - (a₀ : ℝ)
  let s₁ := f₁ - (a₁ : ℝ)
  let s₂ := f₂ - (a₂ : ℝ)
  let s₃ := f₃ - (a₃ : ℝ)
  have hs0_lo : 0 ≤ s₀ := sub_nonneg.mpr (Int.floor_le f₀)
  have hs1_lo : 0 ≤ s₁ := sub_nonneg.mpr (Int.floor_le f₁)
  have hs2_lo : 0 ≤ s₂ := sub_nonneg.mpr (Int.floor_le f₂)
  have hs3_lo : 0 ≤ s₃ := sub_nonneg.mpr (Int.floor_le f₃)
  have hs0_hi : s₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one f₀)
  have hs1_hi : s₁ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one f₁)
  have hs2_hi : s₂ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one f₂)
  have hs3_hi : s₃ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one f₃)
  have ha012_int : a₂ - 2 * a₁ + a₀ = 0 := by
    have hcast_lo : (-1 : ℝ) < ((a₂ - 2 * a₁ + a₀ : ℤ) : ℝ) := by
      push_cast; linarith
    have hcast_hi : ((a₂ - 2 * a₁ + a₀ : ℤ) : ℝ) < (3 : ℝ) := by
      push_cast; linarith
    have hlo : (-1 : ℤ) < a₂ - 2 * a₁ + a₀ := by exact_mod_cast hcast_lo
    have hhi : a₂ - 2 * a₁ + a₀ < (3 : ℤ) := by exact_mod_cast hcast_hi
    change Int.floor f₀ % 3 = Int.floor f₁ % 3 at hm01
    change Int.floor f₁ % 3 = Int.floor f₂ % 3 at hm12
    omega
  have ha123_int : a₃ - 2 * a₂ + a₁ = 0 := by
    have hcast_lo : (-1 : ℝ) < ((a₃ - 2 * a₂ + a₁ : ℤ) : ℝ) := by
      push_cast; linarith
    have hcast_hi : ((a₃ - 2 * a₂ + a₁ : ℤ) : ℝ) < (3 : ℝ) := by
      push_cast; linarith
    have hlo : (-1 : ℤ) < a₃ - 2 * a₂ + a₁ := by exact_mod_cast hcast_lo
    have hhi : a₃ - 2 * a₂ + a₁ < (3 : ℤ) := by exact_mod_cast hcast_hi
    change Int.floor f₁ % 3 = Int.floor f₂ % 3 at hm12
    change Int.floor f₂ % 3 = Int.floor f₃ % 3 at hm23
    omega
  have ha012_real : (a₂ : ℝ) - 2 * (a₁ : ℝ) + (a₀ : ℝ) = 0 := by exact_mod_cast ha012_int
  have ha123_real : (a₃ : ℝ) - 2 * (a₂ : ℝ) + (a₁ : ℝ) = 0 := by exact_mod_cast ha123_int
  linarith

/-- **Spherical 3-coloring obstruction for $l_4$** (Section 4, citing `[EGMRSS1]` and `[CX23]`):
for every `n : ℕ`, $\mathbb{R}^n \not\to_{\mathbf{MR}}^3 l_4$. -/
theorem not_hasBoundedCanonicalRamsey_unitAPFour_three (n : ℕ) :
    ¬ Metric.HasBoundedCanonicalRamsey
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) unitAPFour 3 := by
  intro h
  have hram := Metric.HasRamseyArrow.of_hasBoundedCanonicalRamsey unitAPFour_finite
    (by rw [unitAPFour_ncard]; omega) h
  let col : EuclideanSpace ℝ (Fin n) → Fin 3 := fun x ↦
    ⟨(Int.floor (‖x‖ ^ 2 / 2) % 3).toNat, by
      have h0 := Int.emod_nonneg (Int.floor (‖x‖ ^ 2 / 2)) (by decide : (3 : ℤ) ≠ 0)
      have h3 := Int.emod_lt_of_pos (Int.floor (‖x‖ ^ 2 / 2)) (by decide : (0 : ℤ) < 3)
      omega⟩
  obtain ⟨A', ⟨f, _, hf_iso⟩, c₀, hmono⟩ := Metric.hasRamseyArrow_univ_iff.mp hram col
  let u : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun k ↦ !₂[(k : ℝ)]
  have hu_mem : ∀ k : Fin 4, u k ∈ unitAPFour := fun k ↦ by
    fin_cases k <;> simp [u]
  let y : Fin 4 → EuclideanSpace ℝ (Fin n) := fun k ↦ (f ⟨u k, hu_mem k⟩).1
  have hy_dist : ∀ i j : Fin 4, dist (y i) (y j) = |((i : ℝ) - (j : ℝ))| := fun i j ↦ by
    have hiso := hf_iso.dist_eq ⟨u i, hu_mem i⟩ ⟨u j, hu_mem j⟩
    have hu_dist : dist (u i) (u j) = |((i : ℝ) - (j : ℝ))| := by
      refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one]
      simp [u, Real.dist_eq, sq_abs]
    simpa [y, Subtype.dist_eq, hu_dist] using hiso
  have h01 : ‖y 1 - y 0‖ = 1 := by
    rw [← dist_eq_norm, dist_comm, hy_dist]; norm_num
  have h12 : ‖y 2 - y 1‖ = 1 := by
    rw [← dist_eq_norm, dist_comm, hy_dist]; norm_num
  have h02 : ‖y 2 - y 0‖ = 2 := by
    rw [← dist_eq_norm, dist_comm, hy_dist]; norm_num
  have h23 : ‖y 3 - y 2‖ = 1 := by
    rw [← dist_eq_norm, dist_comm, hy_dist]; norm_num
  have h13 : ‖y 3 - y 1‖ = 2 := by
    rw [← dist_eq_norm, dist_comm, hy_dist]; norm_num
  have hstep1 : y 2 - y 1 = y 1 - y 0 := by
    have hpar := parallelogram_law_with_norm ℝ (y 2 - y 1) (y 1 - y 0)
    have hsum : (y 2 - y 1) + (y 1 - y 0) = y 2 - y 0 := by abel
    rw [hsum, h02, h12, h01] at hpar
    have hzero : ‖(y 2 - y 1) - (y 1 - y 0)‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hstep2 : y 3 - y 2 = y 2 - y 1 := by
    have hpar := parallelogram_law_with_norm ℝ (y 3 - y 2) (y 2 - y 1)
    have hsum : (y 3 - y 2) + (y 2 - y 1) = y 3 - y 1 := by abel
    rw [hsum, h13, h23, h12] at hpar
    have hzero : ‖(y 3 - y 2) - (y 2 - y 1)‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  let v := y 1 - y 0
  have hy0_eq : y 0 = y 1 - v := by simp [v]
  have hy2_eq : y 2 = y 1 + v := by dsimp only [v]; rw [← hstep1]; abel
  have hy1_eq : y 1 = y 2 - v := by dsimp only [v]; rw [← hstep1]; abel
  have hy3_eq : y 3 = y 2 + v := by dsimp only [v]; rw [← hstep1, ← hstep2]; abel
  have hf012 : ‖y 2‖ ^ 2 / 2 - 2 * (‖y 1‖ ^ 2 / 2) + ‖y 0‖ ^ 2 / 2 = 1 := by
    have hpar := parallelogram_law_with_norm ℝ (y 1) v
    rw [← hy2_eq, ← hy0_eq, show ‖v‖ = 1 from h01] at hpar
    linarith
  have hf123 : ‖y 3‖ ^ 2 / 2 - 2 * (‖y 2‖ ^ 2 / 2) + ‖y 1‖ ^ 2 / 2 = 1 := by
    have hpar := parallelogram_law_with_norm ℝ (y 2) v
    rw [← hy3_eq, ← hy1_eq, show ‖v‖ = 1 from h01] at hpar
    linarith
  have hcol_mod : ∀ i j : Fin 4,
      Int.floor (‖y i‖ ^ 2 / 2) % 3 = Int.floor (‖y j‖ ^ 2 / 2) % 3 := fun i j ↦ by
    have hce : col (y i) = col (y j) :=
      (hmono (y i) (f ⟨u i, hu_mem i⟩).2).trans (hmono (y j) (f ⟨u j, hu_mem j⟩).2).symm
    have hval := congrArg Fin.val hce
    have hi0 := Int.emod_nonneg (Int.floor (‖y i‖ ^ 2 / 2)) (by decide : (3 : ℤ) ≠ 0)
    have hj0 := Int.emod_nonneg (Int.floor (‖y j‖ ^ 2 / 2)) (by decide : (3 : ℤ) ≠ 0)
    dsimp [col] at hval
    omega
  exact floor_mod_three_second_diff_contra hf012 hf123
    (hcol_mod 0 1) (hcol_mod 1 2) (hcol_mod 2 3)

/-- The 4-term unit arithmetic progression $l_4$ is of canonical Ramsey type 1. -/
theorem unitAPFour_typeOne : IsTypeOne unitAPFour :=
  ⟨3, not_hasBoundedCanonicalRamsey_unitAPFour_three⟩

end UnitAPFour

/-! ### 4. Tightness of Theorem 2 -/

section Tightness

/-- The unit equilateral triangle in $\mathbb{R}^2$ fails the 2-color bounded canonical Ramsey
property in dimension 2: $\mathbb{R}^2 \not\to_{\mathbf{MR}}^2 \triangle$. -/
theorem not_hasBoundedCanonicalRamsey_equilateral_finTwo_two :
    ¬ Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} 2 := by
  intro h
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  have hrange : T = Set.range pts := by
    ext x
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [pts]
  have hpts_inj : Function.Injective pts := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp_all [pts, p₀, p₁, p₂]
  have hfin : T.Finite := by rw [hrange]; exact Set.finite_range pts
  have hcard : T.ncard = 3 := by
    rw [hrange, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofInjective pts hpts_inj).symm, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hram := Metric.HasRamseyArrow.of_hasBoundedCanonicalRamsey hfin (by omega) h
  exact EuclideanSpace.not_hasRamseyArrow_equilateral_finTwo_witness hram

/-- **Tightness of Theorem 2**: the unit equilateral triangle satisfies
$\mathbb{R}^2 \not\to_{\mathbf{MR}} \triangle$. -/
theorem not_equilateralTriangle_canonical_ramsey_finTwo :
    ¬ Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} :=
  fun h ↦ not_hasBoundedCanonicalRamsey_equilateral_finTwo_two (h.hasBoundedCanonicalRamsey 2)

end Tightness

/-! ### 5. Manhattan ($\ell_1$) Ramsey Theory Corollary of Proposition 1 -/

section ManhattanRamsey

private lemma l1_dist_eq_l2_dist_sq_on_hypercube {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ EuclideanSpace.hypercubeSet n 1) (hy : y ∈ EuclideanSpace.hypercubeSet n 1) :
    dist (WithLp.toLp 1 (WithLp.ofLp x)) (WithLp.toLp 1 (WithLp.ofLp y)) = dist x y ^ 2 := by
  rw [PiLp.dist_eq_of_L1, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.dist_eq]
  have hxi : x i = 0 ∨ x i = 1 := by simpa using hx i
  have hyi : y i = 0 ∨ y i = 1 := by simpa using hy i
  change |x i - y i| = |x i - y i| ^ 2
  rcases hxi with hx' | hx' <;> rcases hyi with hy' | hy' <;> simp [hx', hy']

private lemma sum_fin_lt_indicator (L n : ℕ) (hn : n ≤ L) :
    (∑ j : Fin L, if j.1 < n then (1 : ℝ) else 0) = (n : ℝ) := by
  induction L generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hle : n ≤ L
    · have hlt : ¬ L < n := by omega
      have ihL := ih n hle
      simp [hlt, ihL]
    · have hn_eq : n = L + 1 := by omega
      subst hn_eq
      simp

private lemma sum_fin_step_diff_sq (L a b : ℕ) (ha : a ≤ L) (hb : b ≤ L) (w : ℝ) :
    (∑ j : Fin L, ((if j.1 < a then w else 0) - (if j.1 < b then w else 0)) ^ 2) =
      |(a : ℝ) - (b : ℝ)| * w ^ 2 := by
  wlog hab : a ≤ b generalizing a b
  · have hswap : ∀ j : Fin L,
        ((if j.1 < a then w else 0) - (if j.1 < b then w else 0)) ^ 2 =
          ((if j.1 < b then w else 0) - (if j.1 < a then w else 0)) ^ 2 := fun j ↦ by ring
    simp_rw [hswap]
    simpa only [abs_sub_comm] using this b a hb ha (le_of_not_ge hab)
  have hterm : ∀ j : Fin L,
      ((if j.1 < a then w else 0) - (if j.1 < b then w else 0)) ^ 2 =
        ((if j.1 < b then (1 : ℝ) else 0) - (if j.1 < a then (1 : ℝ) else 0)) * w ^ 2 := by
    intro j
    by_cases hja : j.1 < a <;> by_cases hjb : j.1 < b
    · simp [hja, hjb]
    · exact absurd (lt_of_lt_of_le hja hab) hjb
    · simp [hja, hjb]
    · simp [hja, hjb]
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_fin_lt_indicator L b hb,
    sum_fin_lt_indicator L a ha]
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab_real)]

private lemma hasCanonicalRamsey_l1_subsingleton {d : ℕ}
    {M : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hM : M.Subsingleton) :
    Metric.HasCanonicalRamsey (Set.univ : Set (PiLp 1 (fun _ : Fin 0 ↦ ℝ))) M := by
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff]
  intro κ c
  by_cases hne : M.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine Or.inl ⟨{0}, Set.subset_univ _, ?_, c ⟨0, Set.mem_univ _⟩, fun x hx ↦ ?_⟩
    · rw [Metric.isIsometricCopy_iff_dist]
      refine ⟨fun _ ↦ ⟨0, rfl⟩, ⟨fun x₁ x₂ _ ↦ ?_, fun ⟨_, hx⟩ ↦ ⟨⟨p₀, hp₀⟩, ?_⟩⟩,
        fun x₁ x₂ ↦ ?_⟩
      · exact Subtype.ext (hM x₁.2 x₂.2)
      · subst hx; rfl
      · have hx : x₁ = x₂ := Subtype.ext (hM x₁.2 x₂.2)
        subst hx; simp
    · rw [Set.mem_singleton_iff] at hx
      subst hx; rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine Or.inr ⟨∅, Set.subset_univ _,
      ⟨fun x ↦ x.2.elim, ⟨fun x ↦ x.2.elim, fun y ↦ y.2.elim⟩, fun x ↦ x.2.elim⟩,
      fun _ hx _ _ _ ↦ hx.elim⟩

/-- **Manhattan ($\ell_1$) canonical Ramsey theorem for finite rational sets** (Section 4,
corollary of `\label{Prop1}`): for every finite set $M \subset \mathbb{Q}^d \subset \mathbb{R}_1^d$,
there exists `n : ℕ` such that $\mathbb{R}_1^n \to_{\mathbf{MR}} M$. -/
theorem manhattan_rational_canonical_ramsey {d : ℕ}
    {M : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hM : M.Finite)
    (hQ : ∀ x ∈ M, ∀ i : Fin d, ∃ q : ℚ, x i = (q : ℝ)) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey
      (Set.univ : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) M := by
  classical
  by_cases hsub : M.Subsingleton
  · exact ⟨0, hasCanonicalRamsey_l1_subsingleton hsub⟩
  have hM_ne : M.Nonempty := by
    by_contra h
    exact hsub ((Set.not_nonempty_iff_eq_empty.mp h) ▸ Set.subsingleton_empty)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    exact hsub fun x _ y _ ↦ by ext i; exact Fin.elim0 i
  let fs : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ)) := hM.toFinset
  have hfs_ne : fs.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    exact ⟨x₀, hM.mem_toFinset.mpr hx₀⟩
  let qfun : PiLp 1 (fun _ : Fin d ↦ ℝ) → Fin d → ℚ := fun x i ↦
    if hx : x ∈ M then Classical.choose (hQ x hx i) else 0
  have hqfun_spec : ∀ x ∈ M, ∀ i : Fin d, x i = ((qfun x i : ℚ) : ℝ) := fun x hx i ↦ by
    simp only [qfun, hx, ↓reduceDIte]
    exact Classical.choose_spec (hQ x hx i)
  let Q : ℕ := ∏ x ∈ fs, ∏ i : Fin d, (qfun x i).den
  have hQ_pos : 0 < Q :=
    Finset.prod_pos fun x _ ↦ Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (qfun x i).den_nz
  let z : PiLp 1 (fun _ : Fin d ↦ ℝ) → Fin d → ℤ := fun x i ↦
    ((Q / (qfun x i).den : ℕ) : ℤ) * (qfun x i).num
  have hz_spec : ∀ x ∈ M, ∀ i : Fin d, (Q : ℝ) * x i = (z x i : ℝ) := fun x hx i ↦ by
    have hdvd : (qfun x i).den ∣ Q := dvd_trans
      (Finset.dvd_prod_of_mem (fun j ↦ (qfun x j).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun y ↦ ∏ j : Fin d, (qfun y j).den) (hM.mem_toFinset.mpr hx))
    have hmul_nat : (Q / (qfun x i).den) * (qfun x i).den = Q := Nat.div_mul_cancel hdvd
    have hq_rat : (Q : ℚ) * qfun x i = (z x i : ℚ) := by
      calc (Q : ℚ) * qfun x i
          = (((Q / (qfun x i).den) * (qfun x i).den : ℕ) : ℚ) * qfun x i := by rw [hmul_nat]
        _ = ((Q / (qfun x i).den : ℕ) : ℚ) * (qfun x i * ((qfun x i).den : ℚ)) := by
            push_cast; ring
        _ = ((Q / (qfun x i).den : ℕ) : ℚ) * ((qfun x i).num : ℚ) := by
            rw [Rat.mul_den_eq_num]
        _ = (z x i : ℚ) := by simp only [z]; push_cast; rfl
    have hq_real : (Q : ℝ) * (qfun x i : ℝ) = (z x i : ℝ) := by exact_mod_cast hq_rat
    rw [hqfun_spec x hx i, hq_real]
  let S : Finset ℤ := fs.biUnion fun x ↦ Finset.univ.image fun i : Fin d ↦ z x i
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hfs_ne
    exact ⟨z x₀ ⟨0, hd_pos⟩, Finset.mem_biUnion.mpr ⟨x₀, hx₀,
      Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, rfl⟩⟩⟩
  let T : ℤ := S.min' hS_ne
  let Mmax : ℤ := S.max' hS_ne
  let L : ℕ := (Mmax - T).toNat
  let k : PiLp 1 (fun _ : Fin d ↦ ℝ) → Fin d → ℕ := fun x i ↦ (z x i - T).toNat
  have hk_le : ∀ x ∈ M, ∀ i : Fin d, k x i ≤ L := fun x hx i ↦ by
    have hmem : z x i ∈ S := Finset.mem_biUnion.mpr ⟨x, hM.mem_toFinset.mpr hx,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hlo : T ≤ z x i := Finset.min'_le S _ hmem
    have hhi : z x i ≤ Mmax := Finset.le_max' S _ hmem
    dsimp only [k, L]
    omega
  have hk_real : ∀ x ∈ M, ∀ i : Fin d, (k x i : ℝ) = (Q : ℝ) * x i - (T : ℝ) := fun x hx i ↦ by
    have hmem : z x i ∈ S := Finset.mem_biUnion.mpr ⟨x, hM.mem_toFinset.mpr hx,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hlo : T ≤ z x i := Finset.min'_le S _ hmem
    have hk_int : (k x i : ℤ) = z x i - T := by dsimp only [k]; omega
    have hk_r : (k x i : ℝ) = (z x i : ℝ) - (T : ℝ) := by exact_mod_cast hk_int
    rw [hk_r, hz_spec x hx i]
  let m : ℕ := d * L
  let a : ℝ := (2 : ℝ) ^ m
  have ha_pos : 0 < a := by positivity
  let embPt : M → EuclideanSpace ℝ (Fin m) := fun x ↦
    WithLp.toLp 2 (fun idx : Fin m ↦
      let p := finProdFinEquiv.symm idx
      if p.2.1 < k x.1 p.1 then Real.sqrt a else 0)
  have hemb_mem : ∀ x : M, embPt x ∈ EuclideanSpace.hypercubeSet m a := fun x idx ↦ by
    simp only [embPt]
    split_ifs <;> simp
  have hemb_dist : ∀ x y : M, dist (embPt x) (embPt y) ^ 2 = a * (Q : ℝ) * dist x.1 y.1 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq]
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin d × Fin L ↦
        dist (embPt x (finProdFinEquiv p)) (embPt y (finProdFinEquiv p)) ^ 2)
      (fun idx ↦ dist (embPt x idx) (embPt y idx) ^ 2)
      (fun _ ↦ rfl)]
    simp only [embPt, Equiv.symm_apply_apply, Real.dist_eq, sq_abs]
    rw [Fintype.sum_prod_type]
    have hsum_r : ∀ r : Fin d,
        (∑ j : Fin L, ((if j.1 < k x.1 r then Real.sqrt a else 0) -
          (if j.1 < k y.1 r then Real.sqrt a else 0)) ^ 2) =
          a * ((Q : ℝ) * |x.1 r - y.1 r|) := fun r ↦ by
      rw [sum_fin_step_diff_sq L (k x.1 r) (k y.1 r) (hk_le x.1 x.2 r) (hk_le y.1 y.2 r)
        (Real.sqrt a), Real.sq_sqrt ha_pos.le, hk_real x.1 x.2 r, hk_real y.1 y.2 r]
      have hsub : ((Q : ℝ) * x.1 r - (T : ℝ)) - ((Q : ℝ) * y.1 r - (T : ℝ)) =
          (Q : ℝ) * (x.1 r - y.1 r) := by ring
      rw [hsub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hQ_pos)]
      ring
    simp_rw [hsum_r, ← Finset.mul_sum, PiLp.dist_eq_of_L1]
    simp only [Real.dist_eq]
    ring
  obtain ⟨n, hn⟩ := hypercube_canonical_ramsey_pow m
  let scaleDen : ℝ := (Q : ℝ) * a
  have hden_pos : 0 < scaleDen := mul_pos (Nat.cast_pos.mpr hQ_pos) ha_pos
  let ι : EuclideanSpace ℝ (Fin n) → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun z ↦
    (scaleDen⁻¹) • WithLp.toLp 1 (WithLp.ofLp z)
  have hι_dist : ∀ u v : EuclideanSpace ℝ (Fin n),
      u ∈ EuclideanSpace.hypercubeSet n 1 → v ∈ EuclideanSpace.hypercubeSet n 1 →
      dist (ι u) (ι v) = dist u v ^ 2 / scaleDen := fun u v hu hv ↦ by
    simp only [ι, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hden_pos).le,
      l1_dist_eq_l2_dist_sq_on_hypercube hu hv, inv_mul_eq_div]
  refine ⟨n, ?_⟩
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff]
  intro κ c
  let c' : ↑(EuclideanSpace.hypercubeSet n 1) → κ := fun z ↦ c ⟨ι z.1, Set.mem_univ _⟩
  have buildCopy : ∀ {A' : Set (EuclideanSpace ℝ (Fin n))},
      A' ⊆ EuclideanSpace.hypercubeSet n 1 →
      Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet m a) A' →
      ∃ φ : M → PiLp 1 (fun _ : Fin n ↦ ℝ),
        (∀ x : M, ∃ u ∈ A', φ x = ι u) ∧ Metric.IsIsometricCopy M (Set.range φ) := by
    intro A' hA'_sub ⟨f, _, hf_iso⟩
    let ptA' : M → EuclideanSpace ℝ (Fin n) := fun x ↦ (f ⟨embPt x, hemb_mem x⟩).1
    let φ : M → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun x ↦ ι (ptA' x)
    have hφ_dist : ∀ x y : M, dist (φ x) (φ y) = dist x y := fun x y ↦ by
      have hu : ptA' x ∈ EuclideanSpace.hypercubeSet n 1 :=
        hA'_sub (f ⟨embPt x, hemb_mem x⟩).2
      have hv : ptA' y ∈ EuclideanSpace.hypercubeSet n 1 :=
        hA'_sub (f ⟨embPt y, hemb_mem y⟩).2
      have hf_eq : dist (ptA' x) (ptA' y) = dist (embPt x) (embPt y) := by
        simpa [ptA', Subtype.dist_eq] using
          hf_iso.dist_eq ⟨embPt x, hemb_mem x⟩ ⟨embPt y, hemb_mem y⟩
      rw [show φ x = ι (ptA' x) from rfl, show φ y = ι (ptA' y) from rfl,
        hι_dist (ptA' x) (ptA' y) hu hv, hf_eq, hemb_dist x y]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hQ_ne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ_pos).ne'
      change a * (Q : ℝ) * dist x.1 y.1 / ((Q : ℝ) * a) = dist x y
      rw [show a * (Q : ℝ) * dist x.1 y.1 / ((Q : ℝ) * a) = dist x.1 y.1 by
        field_simp [ha_ne, hQ_ne]]
      rfl
    have hφ_inj : Function.Injective φ := fun x y hxy ↦
      dist_eq_zero.mp (by rw [← hφ_dist, hxy, dist_self])
    refine ⟨φ, fun x ↦ ⟨ptA' x, (f ⟨embPt x, hemb_mem x⟩).2, rfl⟩, ?_⟩
    rw [Metric.isIsometricCopy_iff_dist]
    exact ⟨fun x ↦ ⟨φ x, x, rfl⟩, ⟨fun x y h ↦ hφ_inj (Subtype.ext_iff.mp h),
      fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩, fun x y ↦ hφ_dist x y⟩
  rcases hn.elim c' with ⟨A', hA'_sub, hA'_copy, col, hA'_col⟩ |
      ⟨B', hB'_sub, hB'_copy, hB'_inj⟩
  · obtain ⟨φ, hφ_mem, hφ_copy⟩ := buildCopy hA'_sub hA'_copy
    refine Or.inl ⟨Set.range φ, Set.subset_univ _, hφ_copy, col, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, huA', hux⟩ := hφ_mem x
    rw [show (⟨φ x, Set.mem_univ _⟩ : ↑(Set.univ : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)))) =
        ⟨ι u, Set.mem_univ _⟩ from Subtype.ext hux]
    exact hA'_col u huA'
  · obtain ⟨φ, hφ_mem, hφ_copy⟩ := buildCopy hB'_sub hB'_copy
    refine Or.inr ⟨Set.range φ, Set.subset_univ _, hφ_copy, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hcol
    obtain ⟨u, huB', hux⟩ := hφ_mem x
    obtain ⟨v, hvB', hvy⟩ := hφ_mem y
    have hc' : c' ⟨u, hB'_sub huB'⟩ = c' ⟨v, hB'_sub hvB'⟩ := by
      simpa [c', ← hux, ← hvy] using hcol
    have huv : u = v := hB'_inj u huB' v hvB' hc'
    rw [hux, hvy, huv]

/-- Universe-polymorphic elimination of `manhattan_rational_canonical_ramsey` for arbitrary
ambient colorings `c : PiLp 1 (fun _ : Fin n ↦ ℝ) → κ`. -/
theorem manhattan_rational_canonical_ramsey_elim {d : ℕ}
    {M : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hM : M.Finite)
    (hQ : ∀ x ∈ M, ∀ i : Fin d, ∃ q : ℚ, x i = (q : ℝ)) :
    ∃ n : ℕ, ∀ {κ : Type*} (c : PiLp 1 (fun _ : Fin n ↦ ℝ) → κ),
      (∃ M' : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy M M' ∧ Metric.IsMonoSet c M') ∨
      (∃ M' : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy M M' ∧ Metric.IsRainbowSet c M') := by
  obtain ⟨n, hn⟩ := manhattan_rational_canonical_ramsey hM hQ
  exact ⟨n, fun c ↦ hn.univ_elim c⟩

end ManhattanRamsey

/-! ### 6. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete intended-domain witness for `rationalAspectRectangle_typeTwo` and
`rationalAspectRectangle_canonical_ramsey`: the `1 × 2` rectangle in $\mathbb{R}^2$ is of
canonical Ramsey type 2 and satisfies $\mathbb{R}^n \to_{\mathbf{MR}} \mathrm{rect}(1, 2)$
for some `n : ℕ`. -/
theorem rationalAspectRectangle_witness :
    IsTypeTwo (rectangleSet 1 2) ∧
      ∃ n : ℕ, Metric.HasCanonicalRamsey
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (rectangleSet 1 2) := by
  have hrat : ∃ q : ℚ, ((2 : ℝ) / 1) ^ 2 = (q : ℝ) := ⟨4, by norm_num⟩
  exact ⟨rationalAspectRectangle_typeTwo_of_rat zero_lt_one two_pos hrat,
    rationalAspectRectangle_canonical_ramsey_of_rat zero_lt_one two_pos hrat⟩

/-- Concrete intended-domain witness for `manhattan_rational_canonical_ramsey`: the three-point
rational configuration `{(0, 0), (1/2, 0), (0, 1/3)}` in $\mathbb{R}_1^2$ admits a canonical
Ramsey dimension `n : ℕ`. -/
theorem manhattan_rational_witness :
    ∃ n : ℕ, Metric.HasCanonicalRamsey
      (Set.univ : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)))
      ({(0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
        WithLp.toLp 1 ![(1 / 2 : ℝ), 0],
        WithLp.toLp 1 ![0, (1 / 3 : ℝ)]} : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) := by
  have hfin : ({(0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      WithLp.toLp 1 ![(1 / 2 : ℝ), 0],
      WithLp.toLp 1 ![0, (1 / 3 : ℝ)]} : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))).Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  refine manhattan_rational_canonical_ramsey hfin ?_
  rintro x (rfl | rfl | rfl) i
  · exact ⟨0, by simp⟩
  · fin_cases i
    · exact ⟨1 / 2, by simp⟩
    · exact ⟨0, by simp⟩
  · fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1 / 3, by simp⟩

end Witnesses

end Papers.arxiv_2404_11454
