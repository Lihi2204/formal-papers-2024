module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galit Ashkenazi-Golan, János Flesch, Arkadi
   Predtetchinski, Eilon Solan, "Approximations of expectations under infinite product
   measures", arXiv:2404.07028, https://arxiv.org/abs/2404.07028. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2404_07028.Defs
public import Papers.arxiv_2404_07028.ZeroOneLaw

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact Weak $0$-Approximations of Infinite-Product Expectations

This module formalizes Theorem 4 (`\label{thm.exact}`), Claims 0–2, the single-coordinate splicing
remark (`main.tex:218`), the $d = 1$ Euclidean vector-expectation corollary (`main.tex:302–304`),
and the compiling disproof of the inverted inclusion typo (`main.tex:146`) from Galit
Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, and Eilon Solan, *Approximations of
expectations under infinite product measures* (`arXiv:2404.07028`,
`main.tex`).

## Main declarations

- **Tail classes, value hulls, and partition**: `ProbabilityTheory.tailClass`,
  `ProbabilityTheory.tailValueHull`, `ProbabilityTheory.tailHullLowerSet`,
  `ProbabilityTheory.tailHullMemSet`, `ProbabilityTheory.tailHullUpperSet`,
  `ProbabilityTheory.tailHullLowerSet_eq_sUnion`, `ProbabilityTheory.tailHullMemSet_eq_sUnion`,
  `ProbabilityTheory.tailHullUpperSet_eq_sUnion`,
  `ProbabilityTheory.mem_tailHullLowerSet_iff_forall`,
  `ProbabilityTheory.mem_tailHullUpperSet_iff_forall`,
  `ProbabilityTheory.mem_tailHullMemSet_iff_exists`.
- **Descriptive regularity (Claim 0)**: `ProbabilityTheory.analyticSet_compl_tailHullLowerSet`,
  `ProbabilityTheory.isCoanalyticSet_tailHullLowerSet`,
  `ProbabilityTheory.analyticSet_compl_tailHullUpperSet`,
  `ProbabilityTheory.isCoanalyticSet_tailHullUpperSet`,
  `ProbabilityTheory.analyticSet_tailHullMemSet`,
  `ProbabilityTheory.universallyMeasurableSet_tailHullLowerSet`,
  `ProbabilityTheory.universallyMeasurableSet_tailHullUpperSet`,
  `ProbabilityTheory.universallyMeasurableSet_tailHullMemSet`.
- **Single-coordinate splicing (Claim 1)**:
  `ProbabilityTheory.exists_tailEquiv_singleCoordMeasure_integral_eq`,
  `ProbabilityTheory.tailHullMemSet_subset_weakApproxSet_zero`.
- **Full product measure & corollaries (Claim 2, Theorem 4, Remark, $d = 1$)**:
  `ProbabilityTheory.infinitePi_tailHullLowerSet_eq_zero`,
  `ProbabilityTheory.infinitePi_tailHullUpperSet_eq_zero`,
  `ProbabilityTheory.infinitePi_tailHullMemSet_eq_one`,
  `ProbabilityTheory.toUniversallyMeasurable_infinitePi_tailHullMemSet_eq_one`,
  `ProbabilityTheory.infinitePi_weakApproxSet_zero_eq_one`,
  `ProbabilityTheory.toUniversallyMeasurable_infinitePi_weakApproxSet_zero_eq_one`,
  `ProbabilityTheory.ae_mem_weakApproxSet_zero`,
  `ProbabilityTheory.infinitePi_weakApproxSet_eq_one`,
  `ProbabilityTheory.exists_singleCoordMeasure_integral_eq`,
  `ProbabilityTheory.exists_prefixDiracMeasure_integral_eq_euclideanSpace_one`.
- **Errata disproof & non-vacuity**:
  `ProbabilityTheory.not_forall_weakApproxSet_subset_strongApproxSet`,
  `ProbabilityTheory.exists_uncountable_polish_weakApproxSet_zero_eq_one`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{section:definitions}`, line 146):
  `ProbabilityTheory.not_forall_weakApproxSet_subset_strongApproxSet`.
- Section 3 (`\label{section:results}`, Theorem 4 `\label{thm.exact}`, lines 164–219):
  - Tail classes, convex hulls $I_Z$, and partition $Z_-$, $Z_0$, $Z_+$ (lines 171–179):
    `ProbabilityTheory.tailClass`, `ProbabilityTheory.tailValueHull`,
    `ProbabilityTheory.tailHullLowerSet`, `ProbabilityTheory.tailHullMemSet`,
    `ProbabilityTheory.tailHullUpperSet`, `ProbabilityTheory.tailHullLowerSet_eq_sUnion`,
    `ProbabilityTheory.tailHullMemSet_eq_sUnion`, `ProbabilityTheory.tailHullUpperSet_eq_sUnion`,
    `ProbabilityTheory.tailHullLowerSet_union_tailHullMemSet_union_tailHullUpperSet`.
  - Claim 0 (lines 183–196): `ProbabilityTheory.isCoanalyticSet_tailHullLowerSet`,
    `ProbabilityTheory.isCoanalyticSet_tailHullUpperSet`,
    `ProbabilityTheory.analyticSet_tailHullMemSet`,
    `ProbabilityTheory.universallyMeasurableSet_tailHullLowerSet`,
    `ProbabilityTheory.universallyMeasurableSet_tailHullUpperSet`,
    `ProbabilityTheory.universallyMeasurableSet_tailHullMemSet`.
  - Claim 1 (lines 198–210): `ProbabilityTheory.exists_tailEquiv_singleCoordMeasure_integral_eq`,
    `ProbabilityTheory.tailHullMemSet_subset_weakApproxSet_zero`.
  - Claim 2, Theorem 4, and Remark (lines 164–166, 212–218):
    `ProbabilityTheory.infinitePi_tailHullLowerSet_eq_zero`,
    `ProbabilityTheory.infinitePi_tailHullUpperSet_eq_zero`,
    `ProbabilityTheory.infinitePi_tailHullMemSet_eq_one`,
    `ProbabilityTheory.infinitePi_weakApproxSet_zero_eq_one`,
    `ProbabilityTheory.toUniversallyMeasurable_infinitePi_weakApproxSet_zero_eq_one`,
    `ProbabilityTheory.ae_mem_weakApproxSet_zero`,
    `ProbabilityTheory.infinitePi_weakApproxSet_eq_one`,
    `ProbabilityTheory.exists_singleCoordMeasure_integral_eq`.
- Section 5 (`\label{ConcRem}`, lines 302–305):
  `ProbabilityTheory.exists_prefixDiracMeasure_integral_eq_euclideanSpace_one`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2404_07028»

/-! ### Tail equivalence classes, value convex hulls, and partition sets -/

section TailHullPartition

/-- The tail equivalence class $\{y \mid \mathrm{TailEquiv}\,x\,y\}$ of `x : ∀ i, X i`. -/
def tailClass {X : ℕ → Type*} (x : ∀ i, X i) : Set (∀ i, X i) := {y | TailEquiv x y}

/-- Definitional unfolding of `ProbabilityTheory.tailClass`. -/
theorem tailClass_def {X : ℕ → Type*} (x : ∀ i, X i) : tailClass x = {y | TailEquiv x y} := rfl

/-- Membership characterization for `ProbabilityTheory.tailClass`. -/
@[simp, grind =]
theorem mem_tailClass_iff {X : ℕ → Type*} {x y : ∀ i, X i} :
    y ∈ tailClass x ↔ TailEquiv x y := Iff.rfl

/-- Every sequence belongs to its own tail equivalence class. -/
theorem mem_tailClass_self {X : ℕ → Type*} (x : ∀ i, X i) : x ∈ tailClass x := TailEquiv.refl x

/-- Tail-equivalent sequences have identical tail equivalence classes. -/
theorem tailClass_eq_of_tailEquiv {X : ℕ → Type*} {x y : ∀ i, X i} (hxy : TailEquiv x y) :
    tailClass x = tailClass y :=
  Set.ext fun _ ↦ ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩

/-- The real convex hull $\mathrm{conv}(f(\mathrm{tailClass}\,x))$ of the values of `f` on the tail
equivalence class of `x`. -/
def tailValueHull {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : Set ℝ :=
  convexHull ℝ (f '' tailClass x)

/-- Definitional unfolding of `ProbabilityTheory.tailValueHull`. -/
theorem tailValueHull_def {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    tailValueHull f x = convexHull ℝ (f '' tailClass x) := rfl

/-- For every sequence `x`, the value `f x` belongs to `ProbabilityTheory.tailValueHull f x`. -/
theorem mem_tailValueHull_self {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    f x ∈ tailValueHull f x := subset_convexHull ℝ _ ⟨x, mem_tailClass_self x, rfl⟩

/-- The value convex hull `ProbabilityTheory.tailValueHull f x` is always nonempty. -/
theorem tailValueHull_nonempty {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    (tailValueHull f x).Nonempty := ⟨f x, mem_tailValueHull_self f x⟩

/-- The value convex hull `ProbabilityTheory.tailValueHull f x` is convex over `ℝ`. -/
theorem convex_tailValueHull {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    Convex ℝ (tailValueHull f x) := convex_convexHull ℝ _

/-- Tail-equivalent sequences have identical value convex hulls under `f`. -/
theorem tailValueHull_eq_of_tailEquiv {X : ℕ → Type*} (f : (∀ i, X i) → ℝ)
    {x y : ∀ i, X i} (hxy : TailEquiv x y) : tailValueHull f x = tailValueHull f y := by
  rw [tailValueHull_def, tailValueHull_def, tailClass_eq_of_tailEquiv hxy]

/-- Lower tail-hull set $\{x \mid \mathrm{tailValueHull}\,f\,x \subseteq (-\infty, r)\}$. -/
def tailHullLowerSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) : Set (∀ i, X i) :=
  {x | tailValueHull f x ⊆ Set.Iio r}

/-- Definitional unfolding of `ProbabilityTheory.tailHullLowerSet`. -/
theorem tailHullLowerSet_def {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullLowerSet f r = {x | tailValueHull f x ⊆ Set.Iio r} := rfl

/-- Membership characterization for `ProbabilityTheory.tailHullLowerSet`. -/
@[simp, grind =]
theorem mem_tailHullLowerSet_iff {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ} {x : ∀ i, X i} :
    x ∈ tailHullLowerSet f r ↔ tailValueHull f x ⊆ Set.Iio r := Iff.rfl

/-- Middle tail-hull set $\{x \mid r \in \mathrm{tailValueHull}\,f\,x\}$. -/
def tailHullMemSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) : Set (∀ i, X i) :=
  {x | r ∈ tailValueHull f x}

/-- Definitional unfolding of `ProbabilityTheory.tailHullMemSet`. -/
theorem tailHullMemSet_def {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullMemSet f r = {x | r ∈ tailValueHull f x} := rfl

/-- Membership characterization for `ProbabilityTheory.tailHullMemSet`. -/
@[simp, grind =]
theorem mem_tailHullMemSet_iff {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ} {x : ∀ i, X i} :
    x ∈ tailHullMemSet f r ↔ r ∈ tailValueHull f x := Iff.rfl

/-- Upper tail-hull set $\{x \mid \mathrm{tailValueHull}\,f\,x \subseteq (r, +\infty)\}$. -/
def tailHullUpperSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) : Set (∀ i, X i) :=
  {x | tailValueHull f x ⊆ Set.Ioi r}

/-- Definitional unfolding of `ProbabilityTheory.tailHullUpperSet`. -/
theorem tailHullUpperSet_def {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullUpperSet f r = {x | tailValueHull f x ⊆ Set.Ioi r} := rfl

/-- Membership characterization for `ProbabilityTheory.tailHullUpperSet`. -/
@[simp, grind =]
theorem mem_tailHullUpperSet_iff {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ} {x : ∀ i, X i} :
    x ∈ tailHullUpperSet f r ↔ tailValueHull f x ⊆ Set.Ioi r := Iff.rfl

/-- Representation of `ProbabilityTheory.tailHullLowerSet` as the union of all tail equivalence
classes `Z` whose image convex hull lies strictly below `r`. -/
theorem tailHullLowerSet_eq_sUnion {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullLowerSet f r =
      ⋃₀ {Z ∈ Set.range (tailClass (X := X)) | convexHull ℝ (f '' Z) ⊆ Set.Iio r} := by
  ext x; simp only [mem_tailHullLowerSet_iff, Set.mem_sUnion, Set.mem_range]
  refine ⟨fun hx ↦ ⟨tailClass x, ⟨⟨x, rfl⟩, hx⟩, mem_tailClass_self x⟩, ?_⟩
  rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, hxy⟩
  rwa [tailValueHull_eq_of_tailEquiv f (mem_tailClass_iff.mp hxy).symm]

/-- Representation of `ProbabilityTheory.tailHullMemSet` as the union of all tail equivalence
classes `Z` whose image convex hull contains `r`. -/
theorem tailHullMemSet_eq_sUnion {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullMemSet f r =
      ⋃₀ {Z ∈ Set.range (tailClass (X := X)) | r ∈ convexHull ℝ (f '' Z)} := by
  ext x; simp only [mem_tailHullMemSet_iff, Set.mem_sUnion, Set.mem_range]
  refine ⟨fun hx ↦ ⟨tailClass x, ⟨⟨x, rfl⟩, hx⟩, mem_tailClass_self x⟩, ?_⟩
  rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, hxy⟩
  rwa [tailValueHull_eq_of_tailEquiv f (mem_tailClass_iff.mp hxy).symm]

/-- Representation of `ProbabilityTheory.tailHullUpperSet` as the union of all tail equivalence
classes `Z` whose image convex hull lies strictly above `r`. -/
theorem tailHullUpperSet_eq_sUnion {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullUpperSet f r =
      ⋃₀ {Z ∈ Set.range (tailClass (X := X)) | convexHull ℝ (f '' Z) ⊆ Set.Ioi r} := by
  ext x; simp only [mem_tailHullUpperSet_iff, Set.mem_sUnion, Set.mem_range]
  refine ⟨fun hx ↦ ⟨tailClass x, ⟨⟨x, rfl⟩, hx⟩, mem_tailClass_self x⟩, ?_⟩
  rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, hxy⟩
  rwa [tailValueHull_eq_of_tailEquiv f (mem_tailClass_iff.mp hxy).symm]

/-- Pointwise characterization of `ProbabilityTheory.tailHullLowerSet`: the value convex hull of
the tail class of `x` lies in `(-∞, r)` if and only if `f y < r` for every `y` tail-equivalent to
`x`. -/
theorem mem_tailHullLowerSet_iff_forall {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ}
    {x : ∀ i, X i} : x ∈ tailHullLowerSet f r ↔ ∀ y, TailEquiv x y → f y < r := by
  rw [mem_tailHullLowerSet_iff, tailValueHull_def, (convex_Iio r).convexHull_subset_iff,
    Set.image_subset_iff]; rfl

/-- Pointwise characterization of `ProbabilityTheory.tailHullUpperSet`: the value convex hull of
the tail class of `x` lies in `(r, +∞)` if and only if `r < f y` for every `y` tail-equivalent to
`x`. -/
theorem mem_tailHullUpperSet_iff_forall {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ}
    {x : ∀ i, X i} : x ∈ tailHullUpperSet f r ↔ ∀ y, TailEquiv x y → r < f y := by
  rw [mem_tailHullUpperSet_iff, tailValueHull_def, (convex_Ioi r).convexHull_subset_iff,
    Set.image_subset_iff]; rfl

/-- Pointwise characterization of `ProbabilityTheory.tailHullMemSet`: `r` belongs to the value
convex hull of the tail class of `x` if and only if there exist `y₁, y₂` tail-equivalent to `x`
with `f y₁ ≤ r` and `r ≤ f y₂`. -/
theorem mem_tailHullMemSet_iff_exists {X : ℕ → Type*} {f : (∀ i, X i) → ℝ} {r : ℝ}
    {x : ∀ i, X i} :
    x ∈ tailHullMemSet f r ↔ ∃ y₁ y₂, TailEquiv x y₁ ∧ TailEquiv x y₂ ∧ f y₁ ≤ r ∧ r ≤ f y₂ := by
  refine ⟨fun hr ↦ ?_, fun ⟨y₁, y₂, hy₁, hy₂, hle₁, hle₂⟩ ↦
    (convex_tailValueHull f x).ordConnected.out
      (subset_convexHull ℝ _ ⟨y₁, hy₁, rfl⟩) (subset_convexHull ℝ _ ⟨y₂, hy₂, rfl⟩) ⟨hle₁, hle₂⟩⟩
  obtain ⟨y₁, hy₁, hle₁⟩ : ∃ y₁, TailEquiv x y₁ ∧ f y₁ ≤ r := by
    by_contra! hgt; exact lt_irrefl r ((mem_tailHullUpperSet_iff_forall.mpr hgt) hr)
  obtain ⟨y₂, hy₂, hle₂⟩ : ∃ y₂, TailEquiv x y₂ ∧ r ≤ f y₂ := by
    by_contra! hlt; exact lt_irrefl r ((mem_tailHullLowerSet_iff_forall.mpr hlt) hr)
  exact ⟨y₁, y₂, hy₁, hy₂, hle₁, hle₂⟩

/-- For every `f` and `r`, `ProbabilityTheory.tailHullLowerSet f r` is a tail set. -/
theorem isTailSet_tailHullLowerSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    IsTailSet (tailHullLowerSet f r) :=
  isTailSet_iff.mpr fun _ _ hxy ↦ by
    simp only [mem_tailHullLowerSet_iff, tailValueHull_eq_of_tailEquiv f hxy]

/-- For every `f` and `r`, `ProbabilityTheory.tailHullMemSet f r` is a tail set. -/
theorem isTailSet_tailHullMemSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    IsTailSet (tailHullMemSet f r) :=
  isTailSet_iff.mpr fun _ _ hxy ↦ by
    simp only [mem_tailHullMemSet_iff, tailValueHull_eq_of_tailEquiv f hxy]

/-- For every `f` and `r`, `ProbabilityTheory.tailHullUpperSet f r` is a tail set. -/
theorem isTailSet_tailHullUpperSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    IsTailSet (tailHullUpperSet f r) :=
  isTailSet_iff.mpr fun _ _ hxy ↦ by
    simp only [mem_tailHullUpperSet_iff, tailValueHull_eq_of_tailEquiv f hxy]

/-- `tailHullLowerSet f r` and `tailHullMemSet f r` are disjoint. -/
theorem disjoint_tailHullLowerSet_tailHullMemSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    Disjoint (tailHullLowerSet f r) (tailHullMemSet f r) :=
  Set.disjoint_left.mpr fun _ hx_lo hx_mem ↦ lt_irrefl r (hx_lo hx_mem)

/-- `tailHullLowerSet f r` and `tailHullUpperSet f r` are disjoint. -/
theorem disjoint_tailHullLowerSet_tailHullUpperSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    Disjoint (tailHullLowerSet f r) (tailHullUpperSet f r) :=
  Set.disjoint_left.mpr fun x hx_lo hx_hi ↦
    lt_asymm (hx_lo (mem_tailValueHull_self f x)) (hx_hi (mem_tailValueHull_self f x))

/-- `tailHullMemSet f r` and `tailHullUpperSet f r` are disjoint. -/
theorem disjoint_tailHullMemSet_tailHullUpperSet {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    Disjoint (tailHullMemSet f r) (tailHullUpperSet f r) :=
  Set.disjoint_left.mpr fun _ hx_mem hx_hi ↦ lt_irrefl r (hx_hi hx_mem)

/-- `tailHullMemSet f r` equals `(tailHullLowerSet f r)ᶜ ∩ (tailHullUpperSet f r)ᶜ`. -/
theorem tailHullMemSet_eq_compl_inter_compl {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullMemSet f r = (tailHullLowerSet f r)ᶜ ∩ (tailHullUpperSet f r)ᶜ := by
  ext x
  simp only [mem_tailHullMemSet_iff_exists, Set.mem_inter_iff, Set.mem_compl_iff,
    mem_tailHullLowerSet_iff_forall, mem_tailHullUpperSet_iff_forall]
  push Not
  exact ⟨fun ⟨y₁, y₂, hy₁, hy₂, hle₁, hle₂⟩ ↦ ⟨⟨y₂, hy₂, hle₂⟩, ⟨y₁, hy₁, hle₁⟩⟩,
    fun ⟨⟨y₂, hy₂, hle₂⟩, ⟨y₁, hy₁, hle₁⟩⟩ ↦ ⟨y₁, y₂, hy₁, hy₂, hle₁, hle₂⟩⟩

/-- The sets `tailHullLowerSet f r`, `tailHullMemSet f r`, and `tailHullUpperSet f r` cover the
entire product space `∀ i, X i`. -/
theorem tailHullLowerSet_union_tailHullMemSet_union_tailHullUpperSet {X : ℕ → Type*}
    (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullLowerSet f r ∪ tailHullMemSet f r ∪ tailHullUpperSet f r = Set.univ := by
  ext x
  simp only [Set.mem_union, tailHullMemSet_eq_compl_inter_compl, Set.mem_inter_iff,
    Set.mem_compl_iff, Set.mem_univ, iff_true]
  tauto

/-- Every point of `ProbabilityTheory.tailHullLowerSet f r` satisfies `f x < r`. -/
theorem tailHullLowerSet_subset_preimage_Iio {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullLowerSet f r ⊆ f ⁻¹' Set.Iio r := fun x hx ↦ hx (mem_tailValueHull_self f x)

/-- Every point of `ProbabilityTheory.tailHullUpperSet f r` satisfies `r < f x`. -/
theorem tailHullUpperSet_subset_preimage_Ioi {X : ℕ → Type*} (f : (∀ i, X i) → ℝ) (r : ℝ) :
    tailHullUpperSet f r ⊆ f ⁻¹' Set.Ioi r := fun x hx ↦ hx (mem_tailValueHull_self f x)

end TailHullPartition

/-! ### Descriptive regularity and universal measurability of the tail hull partition -/

section TailHullRegularity

variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

private lemma analyticSet_exists_tailEquiv_mem {S : Set (∀ i, X i)} (hS : MeasurableSet S) :
    AnalyticSet {x : ∀ i, X i | ∃ y, TailEquiv x y ∧ y ∈ S} := by
  let E : Set ((∀ i, X i) × (∀ i, X i)) := {p | TailEquiv p.1 p.2} ∩ Prod.snd ⁻¹' S
  have hE_meas : MeasurableSet E := measurableSet_tailEquiv.inter (hS.preimage measurable_snd)
  rw [show {x : ∀ i, X i | ∃ y, TailEquiv x y ∧ y ∈ S} = Prod.fst '' E by ext x; simp [E]]
  exact hE_meas.analyticSet.image_of_continuous continuous_fst

/-- On a countable product of Polish Borel spaces, for any Borel measurable function
`f : (∀ i, X i) → ℝ` and threshold `r : ℝ`, `(tailHullLowerSet f r)ᶜ` is analytic. -/
theorem analyticSet_compl_tailHullLowerSet {f : (∀ i, X i) → ℝ} (hf : Measurable f) (r : ℝ) :
    AnalyticSet (tailHullLowerSet f r)ᶜ := by
  have heq : (tailHullLowerSet f r)ᶜ = {x | ∃ y, TailEquiv x y ∧ y ∈ f ⁻¹' Set.Ici r} := by
    ext x
    simp only [Set.mem_compl_iff, mem_tailHullLowerSet_iff_forall, Set.mem_preimage, Set.mem_Ici,
      Set.mem_ofPred_eq]
    push Not; rfl
  exact heq ▸ analyticSet_exists_tailEquiv_mem (measurableSet_Ici.preimage hf)

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullLowerSet f r` is
co-analytic whenever `f` is Borel measurable. -/
theorem isCoanalyticSet_tailHullLowerSet {f : (∀ i, X i) → ℝ} (hf : Measurable f) (r : ℝ) :
    IsCoanalyticSet (tailHullLowerSet f r) :=
  isCoanalyticSet_iff.mpr (analyticSet_compl_tailHullLowerSet hf r)

/-- On a countable product of Polish Borel spaces, for any Borel measurable function
`f : (∀ i, X i) → ℝ` and threshold `r : ℝ`, `(tailHullUpperSet f r)ᶜ` is analytic. -/
theorem analyticSet_compl_tailHullUpperSet {f : (∀ i, X i) → ℝ} (hf : Measurable f) (r : ℝ) :
    AnalyticSet (tailHullUpperSet f r)ᶜ := by
  have heq : (tailHullUpperSet f r)ᶜ = {x | ∃ y, TailEquiv x y ∧ y ∈ f ⁻¹' Set.Iic r} := by
    ext x
    simp only [Set.mem_compl_iff, mem_tailHullUpperSet_iff_forall, Set.mem_preimage, Set.mem_Iic,
      Set.mem_ofPred_eq]
    push Not; rfl
  exact heq ▸ analyticSet_exists_tailEquiv_mem (measurableSet_Iic.preimage hf)

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullUpperSet f r` is
co-analytic whenever `f` is Borel measurable. -/
theorem isCoanalyticSet_tailHullUpperSet {f : (∀ i, X i) → ℝ} (hf : Measurable f) (r : ℝ) :
    IsCoanalyticSet (tailHullUpperSet f r) :=
  isCoanalyticSet_iff.mpr (analyticSet_compl_tailHullUpperSet hf r)

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullMemSet f r` is
analytic whenever `f` is Borel measurable. -/
theorem analyticSet_tailHullMemSet {f : (∀ i, X i) → ℝ} (hf : Measurable f) (r : ℝ) :
    AnalyticSet (tailHullMemSet f r) := by
  rw [tailHullMemSet_eq_compl_inter_compl, Set.inter_eq_iInter]
  exact AnalyticSet.iInter (Bool.forall_bool.mpr
    ⟨analyticSet_compl_tailHullUpperSet hf r, analyticSet_compl_tailHullLowerSet hf r⟩)

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullLowerSet f r` is
universally measurable whenever `f` is Borel measurable. -/
theorem universallyMeasurableSet_tailHullLowerSet {f : (∀ i, X i) → ℝ} (hf : Measurable f)
    (r : ℝ) : UniversallyMeasurableSet (tailHullLowerSet f r) :=
  (isCoanalyticSet_tailHullLowerSet hf r).universallyMeasurableSet

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullUpperSet f r` is
universally measurable whenever `f` is Borel measurable. -/
theorem universallyMeasurableSet_tailHullUpperSet {f : (∀ i, X i) → ℝ} (hf : Measurable f)
    (r : ℝ) : UniversallyMeasurableSet (tailHullUpperSet f r) :=
  (isCoanalyticSet_tailHullUpperSet hf r).universallyMeasurableSet

/-- On a countable product of Polish Borel spaces, `ProbabilityTheory.tailHullMemSet f r` is
universally measurable whenever `f` is Borel measurable. -/
theorem universallyMeasurableSet_tailHullMemSet {f : (∀ i, X i) → ℝ} (hf : Measurable f)
    (r : ℝ) : UniversallyMeasurableSet (tailHullMemSet f r) :=
  (analyticSet_tailHullMemSet hf r).universallyMeasurableSet

end TailHullRegularity

/-! ### Single-coordinate convex-combination splicing -/

section SingleCoordSplicing

private lemma exists_step_convex_combo (a : ℕ → ℝ) :
    ∀ {n : ℕ} {r : ℝ}, a 0 ≤ r → r ≤ a n →
      ∃ (k : ℕ) (α : ℝ), 0 ≤ α ∧ α ≤ 1 ∧ α * a k + (1 - α) * a (k + 1) = r
  | 0, _, ha0, han => ⟨0, 1, zero_le_one, le_rfl, by linarith [le_antisymm ha0 han]⟩
  | n + 1, r, ha0, han1 => by
      by_cases han : r ≤ a n
      · exact exists_step_convex_combo a ha0 han
      · have hd : 0 < a (n + 1) - a n := by linarith [lt_of_not_ge han]
        refine ⟨n, (a (n + 1) - r) / (a (n + 1) - a n), div_nonneg (by linarith) hd.le,
          (div_le_one hd).mpr (by linarith [lt_of_not_ge han]), ?_⟩
        have hd_ne : a (n + 1) - a n ≠ 0 := hd.ne'
        field_simp; ring

private lemma integrable_dirac_of_measurable {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ}
    (hg : Measurable g) (u : Ω) : Integrable g (Measure.dirac u) := by
  let S : Set Ω := (fun x ↦ ‖g x‖) ⁻¹' Set.Iic ‖g u‖
  have hS : MeasurableSet S := measurableSet_Iic.preimage hg.norm
  have hae : ∀ᵐ x ∂(Measure.dirac u), ‖g x‖ ≤ ‖g u‖ := by
    rw [ae_iff, show {x : Ω | ¬ ‖g x‖ ≤ ‖g u‖} = Sᶜ from rfl,
      Measure.dirac_apply' u hS.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show u ∈ S from le_rfl))]
  exact Integrable.of_bound hg.aestronglyMeasurable ‖g u‖ hae

private lemma integral_twoPoint_dirac {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ}
    (hg : Measurable g) (u₁ u₂ : Ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫ u, g u ∂(ENNReal.ofReal α • Measure.dirac u₁ + ENNReal.ofReal (1 - α) • Measure.dirac u₂) =
      α * g u₁ + (1 - α) * g u₂ := by
  have hg₁ : Integrable g (ENNReal.ofReal α • Measure.dirac u₁) :=
    (integrable_dirac_of_measurable hg u₁).smul_measure ENNReal.ofReal_ne_top
  have hg₂ : Integrable g (ENNReal.ofReal (1 - α) • Measure.dirac u₂) :=
    (integrable_dirac_of_measurable hg u₂).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hg₁ hg₂, integral_smul_measure, integral_smul_measure,
    integral_dirac' g u₁ hg.stronglyMeasurable, integral_dirac' g u₂ hg.stronglyMeasurable,
    ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), smul_eq_mul, smul_eq_mul]

/-- Over arbitrary coordinate measurable spaces, for any product family `σ`, measurable real
observable `f`, and `z ∈ tailHullMemSet f (∫ y, f y ∂Measure.infinitePi σ)`, there exist a
sequence `w` tail-equivalent to `z`, a coordinate `k : ℕ`, and a probability measure `τk` on `X k`
such that replacing `Measure.dirac w` by `τk` in coordinate `k` alone yields exact expectation
`∫ y, f y ∂Measure.infinitePi σ`. -/
theorem exists_tailEquiv_singleCoordMeasure_integral_eq {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i)) {f : (∀ i, X i) → ℝ}
    (hf_meas : Measurable f) {z : ∀ i, X i}
    (hz : z ∈ tailHullMemSet f (∫ y, f y ∂(Measure.infinitePi σ))) :
    ∃ (w : ∀ i, X i) (k : ℕ) (τk : Measure (X k)) (_ : IsProbabilityMeasure τk),
      TailEquiv z w ∧
        ∫ y, f y ∂(singleCoordMeasure k τk w) = ∫ y, f y ∂(Measure.infinitePi σ) := by
  obtain ⟨x, y, hzx, hzy, hfx, hfy⟩ := mem_tailHullMemSet_iff_exists.mp hz
  obtain ⟨n, hxy⟩ := tailEquiv_iff.mp (hzx.symm.trans hzy)
  let seq : ℕ → ∀ i, X i := fun k i ↦ if i < k then y i else x i
  have hseq_zero : seq 0 = x := funext fun i ↦ ite_eq_right (Nat.not_lt_zero i)
  have hseq_n : seq n = y := funext fun i ↦ by
    by_cases hi : i < n
    · exact ite_eq_left hi
    · exact (ite_eq_right hi).trans (hxy i (not_lt.mp hi))
  obtain ⟨k, α, hα0, hα1, hconv⟩ := exists_step_convex_combo (fun m ↦ f (seq m))
    (hseq_zero.symm ▸ hfx) (hseq_n.symm ▸ hfy)
  let w : ∀ i, X i := seq k
  let τk : Measure (X k) :=
    ENNReal.ofReal α • Measure.dirac (x k) + ENNReal.ofReal (1 - α) • Measure.dirac (y k)
  have hτk_prob : IsProbabilityMeasure τk := ⟨by
    simp only [τk, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hzw : TailEquiv z w := hzx.trans (tailEquiv_iff.mpr ⟨k, fun i hi ↦ by
    dsimp only [w, seq]; exact (ite_eq_right (not_lt.mpr hi)).symm⟩)
  have hupd_x : Function.update w k (x k) = seq k := funext fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [w, seq]
    · rw [Function.update_of_ne hik]
  have hupd_y : Function.update w k (y k) = seq (k + 1) := funext fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [w, seq]
    · rw [Function.update_of_ne hik]; dsimp only [w, seq]
      have hiff : (i < k + 1) ↔ (i < k) :=
        ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hik, Nat.lt_succ_of_lt⟩
      by_cases hik' : i < k <;> simp [hik', hiff.mpr, mt hiff.mp]
  refine ⟨w, k, τk, hτk_prob, hzw, ?_⟩
  rw [integral_singleCoordMeasure k τk w hf_meas]
  exact (integral_twoPoint_dirac (g := fun u ↦ f (Function.update w k u))
    (hf_meas.comp (measurable_update w)) (x k) (y k) hα0 hα1).trans
    (by rw [hupd_x, hupd_y, hconv])

/-- Over arbitrary coordinate measurable spaces, every point whose tail value hull contains the
product expectation belongs to the weak $0$-approximation set `weakApproxSet 0 σ f`. -/
theorem tailHullMemSet_subset_weakApproxSet_zero {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f) :
    tailHullMemSet f (∫ y, f y ∂(Measure.infinitePi σ)) ⊆ weakApproxSet 0 σ f := by
  intro z hz
  obtain ⟨w, k, τk, hτk, hzw, hint⟩ :=
    exists_tailEquiv_singleCoordMeasure_integral_eq σ hf_meas hz
  have hw : IsWeakEpsApprox 0 σ f w :=
    @isWeakEpsApprox_of_singleCoordMeasure X _ 0 σ f w k τk hτk (by rw [hint, sub_self, abs_zero])
  obtain ⟨N, hN⟩ := tailEquiv_iff.mp hzw.symm
  exact mem_weakApproxSet_iff.mpr (hw.of_eq_from hN)

end SingleCoordSplicing

/-! ### Full product measure of weak $0$-approximations and corollaries -/

section ExactWeakApproximations

variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- On a countable product of Polish Borel probability spaces, the lower tail-hull set of a bounded
Borel measurable function at its expectation has product measure `0`. -/
theorem infinitePi_tailHullLowerSet_eq_zero (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ) (tailHullLowerSet f (∫ y, f y ∂(Measure.infinitePi σ))) = 0 := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  set r : ℝ := ∫ y, f y ∂μ
  rcases infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet σ
    (universallyMeasurableSet_tailHullLowerSet hf_meas r) (isTailSet_tailHullLowerSet f r) with
    h0 | h1
  · exact h0
  · exfalso
    have hlt_one : μ (f ⁻¹' Set.Iio r) = 1 :=
      le_antisymm prob_le_one
        (h1.symm.le.trans (measure_mono (tailHullLowerSet_subset_preimage_Iio f r)))
    have hae_lt : ∀ᵐ x ∂μ, f x < r := by
      rw [ae_iff, show {x : ∀ i, X i | ¬ f x < r} = (f ⁻¹' Set.Iio r)ᶜ from rfl,
        measure_compl (measurableSet_Iio.preimage hf_meas) (measure_ne_top μ _), hlt_one,
        measure_univ, tsub_self]
    have hf_int : Integrable f μ := integrable_of_measurable_of_isBounded_range hf_meas hf_bdd
    let g : (∀ i, X i) → ℝ := fun x ↦ r - f x
    have hg_pos : ∀ᵐ x ∂μ, 0 < g x := hae_lt.mono fun _ hx ↦ sub_pos.mpr hx
    have hg_int_zero : ∫ x, g x ∂μ = 0 := by
      change ∫ x, r - f x ∂μ = 0
      rw [integral_sub (integrable_const r) hf_int, integral_const, probReal_univ, one_smul,
        sub_self]
    have hg_ae_zero : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hg_pos.mono fun _ hx ↦ hx.le)
        ((integrable_const r).sub hf_int)).mp hg_int_zero
    obtain ⟨x, hx_pos, hx_zero⟩ := (hg_pos.and hg_ae_zero).exists
    rw [Pi.zero_apply] at hx_zero
    exact lt_irrefl (0 : ℝ) (hx_zero ▸ hx_pos)

/-- On a countable product of Polish Borel probability spaces, the upper tail-hull set of a bounded
Borel measurable function at its expectation has product measure `0`. -/
theorem infinitePi_tailHullUpperSet_eq_zero (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ) (tailHullUpperSet f (∫ y, f y ∂(Measure.infinitePi σ))) = 0 := by
  have hbnd_neg : Bornology.IsBounded (Set.range fun x ↦ -f x) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
    exact isBounded_iff_forall_norm_le.mpr
      ⟨C, by rintro _ ⟨x, rfl⟩; rw [norm_neg]; exact hC (f x) ⟨x, rfl⟩⟩
  have heq : tailHullUpperSet f (∫ y, f y ∂(Measure.infinitePi σ)) =
      tailHullLowerSet (fun x ↦ -f x) (∫ y, -f y ∂(Measure.infinitePi σ)) := by
    rw [integral_neg]; ext x
    simp only [mem_tailHullUpperSet_iff_forall, mem_tailHullLowerSet_iff_forall, neg_lt_neg_iff]
  exact heq ▸ infinitePi_tailHullLowerSet_eq_zero σ hf_meas.neg hbnd_neg

/-- On a countable product of Polish Borel probability spaces, the middle tail-hull set of a
bounded Borel measurable function at its expectation has product measure `1`. -/
theorem infinitePi_tailHullMemSet_eq_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ) (tailHullMemSet f (∫ y, f y ∂(Measure.infinitePi σ))) = 1 := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  set r : ℝ := ∫ y, f y ∂μ
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞)
      = μ (tailHullLowerSet f r ∪ tailHullMemSet f r ∪ tailHullUpperSet f r) := by
          rw [tailHullLowerSet_union_tailHullMemSet_union_tailHullUpperSet, measure_univ]
    _ ≤ μ (tailHullLowerSet f r ∪ tailHullMemSet f r) + μ (tailHullUpperSet f r) :=
          measure_union_le _ _
    _ ≤ μ (tailHullLowerSet f r) + μ (tailHullMemSet f r) + μ (tailHullUpperSet f r) :=
          add_le_add (measure_union_le _ _) le_rfl
    _ = μ (tailHullMemSet f r) := by
          rw [infinitePi_tailHullLowerSet_eq_zero σ hf_meas hf_bdd,
            infinitePi_tailHullUpperSet_eq_zero σ hf_meas hf_bdd, zero_add, add_zero]

/-- Under the canonical extension `Measure.toUniversallyMeasurable` of `Measure.infinitePi σ`, the
middle tail-hull set at the expectation of a bounded Borel measurable function has measure `1`. -/
theorem toUniversallyMeasurable_infinitePi_tailHullMemSet_eq_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ).toUniversallyMeasurable
      (tailHullMemSet f (∫ y, f y ∂(Measure.infinitePi σ))) = 1 := by
  rw [toUniversallyMeasurable_apply_of_universallyMeasurableSet _
    (universallyMeasurableSet_tailHullMemSet hf_meas _)]
  exact infinitePi_tailHullMemSet_eq_one σ hf_meas hf_bdd

/-- On a countable product of Polish Borel probability spaces, for every bounded Borel measurable
function `f : (∀ i, X i) → ℝ`, the weak $0$-approximation set `weakApproxSet 0 σ f` has product
measure `1`. -/
theorem infinitePi_weakApproxSet_zero_eq_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ) (weakApproxSet 0 σ f) = 1 :=
  le_antisymm prob_le_one
    ((infinitePi_tailHullMemSet_eq_one σ hf_meas hf_bdd).symm.le.trans
      (measure_mono (tailHullMemSet_subset_weakApproxSet_zero σ hf_meas)))

/-- Under the canonical universal extension `Measure.toUniversallyMeasurable` of
`Measure.infinitePi σ`, the weak $0$-approximation set `weakApproxSet 0 σ f` of any bounded Borel
measurable function has measure `1`. -/
theorem toUniversallyMeasurable_infinitePi_weakApproxSet_zero_eq_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (Measure.infinitePi σ).toUniversallyMeasurable (weakApproxSet 0 σ f) = 1 := by
  rw [toUniversallyMeasurable_apply_of_universallyMeasurableSet _
    (universallyMeasurableSet_weakApproxSet 0 σ hf_meas)]
  exact infinitePi_weakApproxSet_zero_eq_one σ hf_meas hf_bdd

/-- On a countable product of Polish Borel probability spaces, `Measure.infinitePi σ`-almost every
sequence belongs to `weakApproxSet 0 σ f` for any bounded Borel measurable function `f`. -/
theorem ae_mem_weakApproxSet_zero (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ x ∂(Measure.infinitePi σ), x ∈ weakApproxSet 0 σ f := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  obtain ⟨B, hB_meas, hWB⟩ := nullMeasurableSet_weakApproxSet 0 σ hf_meas
  have hB_one : μ B = 1 :=
    (measure_congr hWB.symm).trans (infinitePi_weakApproxSet_zero_eq_one σ hf_meas hf_bdd)
  have hB_ae : ∀ᵐ x ∂μ, x ∈ B := by
    rw [ae_iff, show {x : ∀ i, X i | x ∉ B} = Bᶜ from rfl,
      measure_compl hB_meas (measure_ne_top μ B), hB_one, measure_univ, tsub_self]
  exact hB_ae.mp (hWB.symm.mono fun _ h hx ↦ h.mp hx)

/-- On a countable product of Polish Borel probability spaces, for every `ε ≥ 0` and every bounded
Borel measurable function `f : (∀ i, X i) → ℝ`, the weak $\varepsilon$-approximation set
`weakApproxSet ε σ f` has product measure `1`. -/
theorem infinitePi_weakApproxSet_eq_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi σ) (weakApproxSet ε σ f) = 1 :=
  le_antisymm prob_le_one
    ((infinitePi_weakApproxSet_zero_eq_one σ hf_meas hf_bdd).symm.le.trans
      (measure_mono (weakApproxSet_mono hε σ f)))

/-- On a countable product of Polish Borel probability spaces, for every bounded Borel measurable
function `f : (∀ i, X i) → ℝ`, there exist a weak $0$-approximation `x`, a coordinate `n : ℕ`, and
a Borel probability measure `τ` on `X n` whose single-coordinate splicing `singleCoordMeasure n τ x`
matches the expectation of `f` under `Measure.infinitePi σ`. -/
theorem exists_singleCoordMeasure_integral_eq (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ (x : ∀ i, X i) (n : ℕ) (τ : Measure (X n)) (_ : IsProbabilityMeasure τ),
      x ∈ weakApproxSet 0 σ f ∧
        ∫ y, f y ∂(singleCoordMeasure n τ x) = ∫ y, f y ∂(Measure.infinitePi σ) := by
  have hne_zero :
      (Measure.infinitePi σ) (tailHullMemSet f (∫ y, f y ∂(Measure.infinitePi σ))) ≠ 0 := by
    rw [infinitePi_tailHullMemSet_eq_one σ hf_meas hf_bdd]; exact one_ne_zero
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hne_zero
  obtain ⟨x, n, τ, hτ, -, hint⟩ := exists_tailEquiv_singleCoordMeasure_integral_eq σ hf_meas hz
  refine ⟨x, n, τ, hτ, mem_weakApproxSet_iff.mpr ?_, hint⟩
  exact @isWeakEpsApprox_of_singleCoordMeasure X _ 0 σ f x n τ hτ (by rw [hint, sub_self, abs_zero])

/-- On a countable product of Polish Borel probability spaces, every bounded Borel measurable
observable `f : (∀ i, X i) → EuclideanSpace ℝ (Fin 1)` admits a point `x`, prefix length `n`, and
prefix probability measures `τ` such that `prefixDiracMeasure n τ x` matches the Bochner and
coordinatewise expectations of `f` under `Measure.infinitePi σ`. -/
theorem exists_prefixDiracMeasure_integral_eq_euclideanSpace_one (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → EuclideanSpace ℝ (Fin 1)}
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ (x : ∀ i, X i) (n : ℕ) (τ : ∀ i : Fin n, Measure (X i))
      (_ : ∀ i, IsProbabilityMeasure (τ i)),
      ∫ y, f y ∂(prefixDiracMeasure n τ x) = ∫ y, f y ∂(Measure.infinitePi σ) ∧
        ∀ j : Fin 1,
          ∫ y, (f y).ofLp j ∂(prefixDiracMeasure n τ x) =
            ∫ y, (f y).ofLp j ∂(Measure.infinitePi σ) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let g : (∀ i, X i) → ℝ := fun x ↦ L (f x)
  have hg_meas : Measurable g := L.continuous.measurable.comp hf_meas
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    Set.range_comp L f ▸ L.lipschitzWith.isBounded_image hf_bdd
  have hne : (Measure.infinitePi σ) (weakApproxSet 0 σ g) ≠ 0 := by
    rw [infinitePi_weakApproxSet_zero_eq_one σ hg_meas hg_bdd]; exact one_ne_zero
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hne
  obtain ⟨n, τ, hτ, hint_g⟩ := isWeakEpsApprox_zero_iff.mp (mem_weakApproxSet_iff.mp hx)
  have _ : IsProbabilityMeasure (prefixDiracMeasure n τ x) :=
    @instIsProbabilityMeasurePrefixDiracMeasure X _ n τ hτ x
  obtain ⟨C, hC⟩ := hf_bdd.exists_norm_le
  have hf_int (ν : Measure (∀ i, X i)) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable C
      (Eventually.of_forall fun y ↦ hC (f y) ⟨y, rfl⟩)
  refine ⟨x, n, τ, hτ, ?_, fun j ↦ Subsingleton.elim j 0 ▸ hint_g⟩
  ext j; rw [Subsingleton.elim j 0]
  change L (∫ y, f y ∂(prefixDiracMeasure n τ x)) = L (∫ y, f y ∂(Measure.infinitePi σ))
  rw [← L.integral_comp_comm (hf_int _), ← L.integral_comp_comm (hf_int _)]
  exact hint_g

end ExactWeakApproximations

/-! ### Errata disproof and intended-domain non-vacuity witness -/

section ErrataAndNonVacuity

/-- Refutation of the universal inclusion `weakApproxSet ε σ f ⊆ strongApproxSet ε σ f`: there
exist a countable product of Polish Borel spaces, tolerance `ε ≥ 0`, product probability family
`σ`, and bounded Borel measurable function `f` for which `weakApproxSet ε σ f` is not contained in
`strongApproxSet ε σ f`. -/
theorem not_forall_weakApproxSet_subset_strongApproxSet :
    ¬ ∀ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (ε : ℝ) (_ : 0 ≤ ε) (σ : ∀ i, Measure (X i)) (_ : ∀ i, IsProbabilityMeasure (σ i))
      (f : (∀ i, X i) → ℝ), Measurable f → Bornology.IsBounded (Set.range f) →
        weakApproxSet ε σ f ⊆ strongApproxSet ε σ f := by
  intro h
  have hsub := h (fun _ ↦ Bool) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (1 / 4 : ℝ) (by norm_num)
    boolFairCoins inferInstance boolApproxTestFn measurable_boolApproxTestFn
    isBounded_range_boolApproxTestFn
  exact not_mem_strongApproxSet_boolApproxTestFn_false (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (hsub (mem_weakApproxSet_boolApproxTestFn_false (by norm_num)))

private noncomputable def weakUnitIntervalMeasure : ℕ → Measure ℝ :=
  fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureWeakUnitIntervalMeasure (i : ℕ) :
    IsProbabilityMeasure (weakUnitIntervalMeasure i) := ⟨by
  simp only [weakUnitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Uncountable Polish Borel product witness on `ℕ → ℝ` simultaneously certifying every hypothesis
of the weak $0$-approximation full-measure property on a continuous, bounded, non-tail-measurable,
non-a.e.-constant observable. -/
theorem exists_uncountable_polish_weakApproxSet_zero_eq_one :
    ∃ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (σ : ∀ i, Measure (X i)) (_ : ∀ i, IsProbabilityMeasure (σ i))
      (f : (∀ i, X i) → ℝ),
      (∀ i, ¬ Countable (X i)) ∧
      Continuous f ∧ Measurable f ∧ Bornology.IsBounded (Set.range f) ∧
      ¬ Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f ∧
      (¬ ∃ c : ℝ, f =ᵐ[Measure.infinitePi σ] fun _ ↦ c) ∧
      (Measure.infinitePi σ) (weakApproxSet 0 σ f) = 1 := by
  let f : (ℕ → ℝ) → ℝ := fun x ↦ max 0 (min 1 (x 0))
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.min (continuous_apply 0))
  have hf_meas : Measurable f := hf_cont.measurable
  have hf_bdd : Bornology.IsBounded (Set.range f) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun _ ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, weakUnitIntervalMeasure, inferInstance, f, ?_, hf_cont, hf_meas, hf_bdd,
    ?_, ?_, infinitePi_weakApproxSet_zero_eq_one weakUnitIntervalMeasure hf_meas hf_bdd⟩
  · intro _ hcnt
    have : Countable ℝ := hcnt
    have h0 : volume (Set.Icc (0 : ℝ) 1) = 0 := (Set.to_countable _).measure_zero volume
    rw [Real.volume_Icc] at h0; norm_num at h0
  · intro hm
    have htail : IsTailSet (f ⁻¹' ({1} : Set ℝ)) :=
      isTailSet_of_measurableSet_tailProcess (hm (measurableSet_singleton 1))
    let x₀ : ℕ → ℝ := fun _ ↦ 0
    have hiff := htail.mem_iff (TailEquiv.update x₀ 0 1)
    have hx₀ : x₀ ∉ f ⁻¹' ({1} : Set ℝ) := by simp [f, x₀]
    have hx₁ : Function.update x₀ 0 1 ∈ f ⁻¹' ({1} : Set ℝ) := by simp [f, x₀]
    exact hx₀ (hiff.mpr hx₁)
  · rintro ⟨c, hc⟩
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi weakUnitIntervalMeasure
    have hex : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b → ∃ x : ℕ → ℝ, x 0 ∈ Set.Icc a b ∧ f x = c := by
      intro a b ha hb hab
      let E : Set (ℕ → ℝ) := (fun x : ℕ → ℝ ↦ x 0) ⁻¹' Set.Icc a b
      have hE_pos : μ E ≠ 0 := by
        rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc,
          Measure.infinitePi_map_eval, weakUnitIntervalMeasure,
          Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc ha hb), Real.volume_Icc]
        exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
      obtain ⟨x, hxE, hxc⟩ := nonempty_of_measure_ne_zero (μ := μ)
        (s := E ∩ {x : ℕ → ℝ | f x = c}) fun h0 ↦ hE_pos <|
          measure_mono_null (fun x hx ↦ by
            by_cases hfx : f x = c
            · exact Or.inl ⟨hx, hfx⟩
            · exact Or.inr hfx) (measure_union_null h0 (ae_iff.mp hc))
      exact ⟨x, hxE, hxc⟩
    obtain ⟨x, hx, hfx⟩ := hex 0 (1 / 3) le_rfl (by norm_num) (by norm_num)
    obtain ⟨y, hy, hfy⟩ := hex (2 / 3) 1 (by norm_num) le_rfl (by norm_num)
    have hx_le : f x ≤ 1 / 3 := max_le (by norm_num) ((min_le_right _ _).trans hx.2)
    have hy_ge : 2 / 3 ≤ f y := (le_min (by norm_num) hy.1).trans (le_max_right _ _)
    linarith

end ErrataAndNonVacuity

end Papers.«arxiv_2404_07028»
