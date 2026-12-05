module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Averkov, Ivan Soprunov, "An
   Algebraic-Combinatorial Proof of a Bézout-Type Inequality for Mixed Volumes of
   Three-Dimensional Zonoids", arXiv:2409.18928, https://arxiv.org/abs/2409.18928v1, DOI:
   https://doi.org/10.1007/s00454-025-00745-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Polyhedral Subdivisions, Bi-Convexity, and the Weighted Braid Arrangement

This module develops the polyhedral-subdivision and bi-convexity reduction framework on
`EuclideanSpace ℝ (Fin m)` and instantiates it on the weighted braid hyperplane arrangement:

1. **Polyhedral subdivisions and generating sets**: proper exposed faces `IsProperPolyhedralFace`,
   full-dimensional finite polyhedral covers `IsPolyhedralSubdivision`, and generating sets
   `IsGeneratingSet`.
2. **Piecewise affine functions and bi-convexity**: subdivision consistency `IsConsistentWith`,
   piecewise affine scalar functions `IsPiecewiseAffine`, and bi-convex functions `IsBiConvex`.
3. **Generating-set reduction**: `f(x, y) ≤ g(x) h(y)` holds on all of `ℝ^m × ℝ^n` if and only if
   it holds on `G × H` for generating sets `G, H` (`biconvex_le_mul_iff_on_generatingSet`).
4. **Weighted braid subdivision and 2-slope generating set**: for nowhere-vanishing weights `z`,
   the `m!` chambers `weightedBraidRegion z σ` form a polyhedral subdivision
   `weightedBraidSubdivision z` consistent with `sumAbsSlopeDet z`, with generating set
   `twoSlopeGeneratingSet z`.

## Main declarations

* `Papers.arxiv_2409_18928.IsProperPolyhedralFace`,
  `Papers.arxiv_2409_18928.IsPolyhedralSubdivision`,
  `Papers.arxiv_2409_18928.affineSpan_eq_top_of_interior_nonempty`,
  `Papers.arxiv_2409_18928.IsGeneratingSet`, `Papers.arxiv_2409_18928.IsConsistentWith`,
  `Papers.arxiv_2409_18928.IsPiecewiseAffine`, `Papers.arxiv_2409_18928.IsBiConvex`,
  `Papers.arxiv_2409_18928.isBiConvex_abs_of_biaffine`,
  `Papers.arxiv_2409_18928.biconvex_le_mul_iff_on_generatingSet`
* `Papers.arxiv_2409_18928.weightedBraidRegion`,
  `Papers.arxiv_2409_18928.weightedBraidSubdivision`,
  `Papers.arxiv_2409_18928.card_weightedBraidSubdivision`,
  `Papers.arxiv_2409_18928.isPolyhedralSubdivision_weightedBraidSubdivision`,
  `Papers.arxiv_2409_18928.twoSlopeGeneratingSet`,
  `Papers.arxiv_2409_18928.sumAbsSlopeDet`,
  `Papers.arxiv_2409_18928.isGeneratingSet_twoSlopeGeneratingSet`,
  `Papers.arxiv_2409_18928.sumAbsSlopeDet_eq_of_twoSlope`,
  `Papers.arxiv_2409_18928.isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet`,
  `Papers.arxiv_2409_18928.isPiecewiseAffine_sumAbsSlopeDet`

## Source correspondence

* Defs 3–5 & Fig. 1 (`\label{ex:subdivis:gen:set}`, `3_zonoids_dim_3.tex`, lines 387–416):
  `IsProperPolyhedralFace`, `IsPolyhedralSubdivision`, `IsGeneratingSet`, `IsConsistentWith`,
  `IsPiecewiseAffine`, `IsBiConvex`.
* Prop. 6 (`\label{P:abstract}`, lines 425–444): `biconvex_le_mul_iff_on_generatingSet`.
* Weighted braid subdivision, Fig. 2, and 2-slope generating set (lines
  450–480): `weightedBraidRegion`, `weightedBraidSubdivision`,
  `card_weightedBraidSubdivision_three_ones`, `isPolyhedralSubdivision_weightedBraidSubdivision`,
  `twoSlopeGeneratingSet`, `isGeneratingSet_twoSlopeGeneratingSet`, `sumAbsSlopeDet`,
  `sumAbsSlopeDet_eq_of_twoSlope`, `isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet`.

## Formalization Notes

None.
-/

public section

open Set Topology

namespace Papers.arxiv_2409_18928

/-! ### Polyhedral subdivisions and generating sets -/

/-- A subset `F` is a proper exposed face of `P` in `EuclideanSpace ℝ (Fin m)` if `F` is nonempty,
strictly contained in `P`, and exposed in `P`. -/
def IsProperPolyhedralFace {m : ℕ} (P F : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  F.Nonempty ∧ F ⊂ P ∧ IsExposed ℝ P F

theorem isProperPolyhedralFace_def {m : ℕ} (P F : Set (EuclideanSpace ℝ (Fin m))) :
    IsProperPolyhedralFace P F = (F.Nonempty ∧ F ⊂ P ∧ IsExposed ℝ P F) := by rfl

@[simp, grind =]
theorem isProperPolyhedralFace_iff {m : ℕ} {P F : Set (EuclideanSpace ℝ (Fin m))} :
    IsProperPolyhedralFace P F ↔ F.Nonempty ∧ F ⊂ P ∧ IsExposed ℝ P F := Iff.rfl

private lemma exists_pos_add_smul_mem_of_mem_interior {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ interior C)
    (v : EuclideanSpace ℝ (Fin m)) : ∃ δ : ℝ, 0 < δ ∧ x + δ • v ∈ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  let δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hε hden
  refine ⟨δ, hδ, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
  have hv_lt : δ * ‖v‖ < δ * (2 * (‖v‖ + 1)) :=
    mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) hδ
  linarith [div_mul_cancel₀ ε hden.ne']

/-- Any subset `C` of `EuclideanSpace ℝ (Fin m)` with nonempty topological interior spans the
entire ambient affine space. -/
theorem affineSpan_eq_top_of_interior_nonempty {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : (interior C).Nonempty) : affineSpan ℝ C = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hC
  have hx₀_span : x₀ ∈ affineSpan ℝ C := subset_affineSpan ℝ C (interior_subset hx₀)
  rw [eq_top_iff]
  intro y _
  obtain ⟨δ, hδ, hw_mem⟩ := exists_pos_add_smul_mem_of_mem_interior hx₀ (y - x₀)
  have hw_span : x₀ + δ • (y - x₀) ∈ affineSpan ℝ C := subset_affineSpan ℝ C hw_mem
  have hδv_dir : δ • (y - x₀) ∈ (affineSpan ℝ C).direction := by
    have hvsub := AffineSubspace.vsub_mem_direction hw_span hx₀_span
    rwa [vsub_eq_sub, add_sub_cancel_left] at hvsub
  have hv_dir : y - x₀ ∈ (affineSpan ℝ C).direction := by
    have hsmul := (affineSpan ℝ C).direction.smul_mem δ⁻¹ hδv_dir
    rwa [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at hsmul
  have hy_mem : (y - x₀) +ᵥ x₀ ∈ affineSpan ℝ C :=
    AffineSubspace.vadd_mem_of_mem_direction hv_dir hx₀_span
  rwa [vadd_eq_add, sub_add_cancel] at hy_mem

/-- A finite family `P` of subsets of `EuclideanSpace ℝ (Fin m)` is a polyhedral subdivision of
`ℝ^m` if every cell in `P` is a full-dimensional convex polyhedron, the cells cover the ambient
space, and any two distinct cells are either disjoint or meet in a proper exposed face of each. -/
def IsPolyhedralSubdivision {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m)))) : Prop :=
  (∀ C ∈ P, TauCeti.IsConvexPolyhedron C) ∧ (∀ C ∈ P, (interior C).Nonempty) ∧
    (⋃ C ∈ P, C) = Set.univ ∧ ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ →
      C₁ ∩ C₂ = ∅ ∨ (IsProperPolyhedralFace C₁ (C₁ ∩ C₂) ∧ IsProperPolyhedralFace C₂ (C₁ ∩ C₂))

theorem isPolyhedralSubdivision_def {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m)))) :
    IsPolyhedralSubdivision P =
      ((∀ C ∈ P, TauCeti.IsConvexPolyhedron C) ∧ (∀ C ∈ P, (interior C).Nonempty) ∧
        (⋃ C ∈ P, C) = Set.univ ∧ ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ →
          C₁ ∩ C₂ = ∅ ∨
            (IsProperPolyhedralFace C₁ (C₁ ∩ C₂) ∧ IsProperPolyhedralFace C₂ (C₁ ∩ C₂))) := by rfl

@[simp, grind =]
theorem isPolyhedralSubdivision_iff {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} :
    IsPolyhedralSubdivision P ↔
      (∀ C ∈ P, TauCeti.IsConvexPolyhedron C) ∧ (∀ C ∈ P, (interior C).Nonempty) ∧
        (⋃ C ∈ P, C) = Set.univ ∧ ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ →
          C₁ ∩ C₂ = ∅ ∨
            (IsProperPolyhedralFace C₁ (C₁ ∩ C₂) ∧ IsProperPolyhedralFace C₂ (C₁ ∩ C₂)) := Iff.rfl

/-- Every cell of a polyhedral subdivision has full affine span `⊤`. -/
theorem IsPolyhedralSubdivision.affineSpan_eq_top {m : ℕ}
    {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} (hP : IsPolyhedralSubdivision P)
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : C ∈ P) : affineSpan ℝ C = ⊤ :=
  affineSpan_eq_top_of_interior_nonempty (hP.2.1 C hC)

/-- Every point of `EuclideanSpace ℝ (Fin m)` lies in at least one cell of a polyhedral
subdivision. -/
theorem IsPolyhedralSubdivision.exists_mem {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    (hP : IsPolyhedralSubdivision P) (x : EuclideanSpace ℝ (Fin m)) : ∃ C ∈ P, x ∈ C := by
  obtain ⟨C, hCP, hxC⟩ := mem_iUnion₂.mp (hP.2.2.1.symm ▸ mem_univ x)
  exact ⟨C, hCP, hxC⟩

/-- Distinct cells of a polyhedral subdivision have disjoint topological interiors. -/
theorem IsPolyhedralSubdivision.disjoint_interior {m : ℕ}
    {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} (hP : IsPolyhedralSubdivision P)
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin m))} (hC₁ : C₁ ∈ P) (hC₂ : C₂ ∈ P) (hne : C₁ ≠ C₂) :
    Disjoint (interior C₁) (interior C₂) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  have hx_inter : x ∈ C₁ ∩ C₂ := ⟨interior_subset hx₁, interior_subset hx₂⟩
  rcases hP.2.2.2 C₁ hC₁ C₂ hC₂ hne with hempty | ⟨⟨_, hssub, hexp⟩, _⟩
  · exact hempty ▸ hx_inter
  · obtain ⟨z, hzC₁, hzF⟩ := Set.exists_of_ssubset hssub
    obtain ⟨l, hl⟩ := hexp ⟨x, hx_inter⟩
    have hx_max : ∀ y ∈ C₁, l y ≤ l x := (hl ▸ hx_inter).2
    have hlz_lt : l z < l x := lt_of_le_of_ne (hx_max z hzC₁) fun heq ↦
      hzF (hl ▸ ⟨hzC₁, fun y hy ↦ (hx_max y hy).trans heq.symm.le⟩)
    obtain ⟨t, ht_pos, hw_mem⟩ := exists_pos_add_smul_mem_of_mem_interior hx₁ (x - z)
    have hlw_le : l (x + t • (x - z)) ≤ l x := hx_max _ hw_mem
    have hpos : 0 < t * (l x - l z) := mul_pos ht_pos (sub_pos.mpr hlz_lt)
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at hlw_le
    linarith

/-- A subset `G` of `EuclideanSpace ℝ (Fin m)` is a generating set of a finite family `P` of cells
if every cell `C ∈ P` is the convex hull of some subset of `G`. -/
def IsGeneratingSet {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m))))
    (G : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ C ∈ P, ∃ G_C ⊆ G, convexHull ℝ G_C = C

theorem isGeneratingSet_def {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m))))
    (G : Set (EuclideanSpace ℝ (Fin m))) :
    IsGeneratingSet P G = ∀ C ∈ P, ∃ G_C ⊆ G, convexHull ℝ G_C = C := by rfl

@[simp, grind =]
theorem isGeneratingSet_iff {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    {G : Set (EuclideanSpace ℝ (Fin m))} :
    IsGeneratingSet P G ↔ ∀ C ∈ P, ∃ G_C ⊆ G, convexHull ℝ G_C = C := Iff.rfl

/-- Any superset of a generating set of `P` is also a generating set of `P`. -/
theorem IsGeneratingSet.mono {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin m))} (hG : IsGeneratingSet P G₁) (hsub : G₁ ⊆ G₂) :
    IsGeneratingSet P G₂ := fun C hC ↦
  let ⟨G_C, hGC, hhull⟩ := hG C hC
  ⟨G_C, hGC.trans hsub, hhull⟩

/-- The ambient space `Set.univ` is a generating set for any polyhedral subdivision. -/
theorem isGeneratingSet_univ {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    (hP : IsPolyhedralSubdivision P) : IsGeneratingSet P Set.univ := fun C hC ↦
  ⟨C, subset_univ C, (hP.1 C hC).convex.convexHull_eq⟩

/-! ### Piecewise affine functions and subdivision consistency -/

/-- A family `P` of subsets of `EuclideanSpace ℝ (Fin m)` is consistent with `g` if on every cell
`C ∈ P` the function `g` agrees with an affine map `EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ`. -/
def IsConsistentWith {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m))))
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ C ∈ P, ∃ φ : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, Set.EqOn g φ C

theorem isConsistentWith_def {m : ℕ} (P : Finset (Set (EuclideanSpace ℝ (Fin m))))
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsConsistentWith P g = ∀ C ∈ P, ∃ φ : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, Set.EqOn g φ C := by
  rfl

@[simp, grind =]
theorem isConsistentWith_iff {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsConsistentWith P g ↔ ∀ C ∈ P, ∃ φ : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, Set.EqOn g φ C :=
  Iff.rfl

/-- Subdivision consistency is closed under pointwise addition. -/
theorem IsConsistentWith.add {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg₁ : IsConsistentWith P g₁) (hg₂ : IsConsistentWith P g₂) :
    IsConsistentWith P (g₁ + g₂) := fun C hC ↦
  let ⟨φ₁, hφ₁⟩ := hg₁ C hC
  let ⟨φ₂, hφ₂⟩ := hg₂ C hC
  ⟨φ₁ + φ₂, fun _ hx ↦ by simp [hφ₁ hx, hφ₂ hx]⟩

/-- Subdivision consistency is closed under scalar multiplication. -/
theorem IsConsistentWith.smul {m : ℕ} {P : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    (c : ℝ) {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsConsistentWith P g) :
    IsConsistentWith P (c • g) := fun C hC ↦
  let ⟨φ, hφ⟩ := hg C hC
  ⟨c • φ, fun _ hx ↦ by simp [hφ hx]⟩

/-- Subdivision consistency is closed under finite sums. -/
theorem IsConsistentWith.finset_sum {m : ℕ} {ι : Type*}
    {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin m) → ℝ} (hF : ∀ i ∈ s, IsConsistentWith P (F i)) :
    IsConsistentWith P (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have hadd := (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    intro C hC
    obtain ⟨φ, hφ⟩ := hadd C hC
    exact ⟨φ, fun x hx ↦ by simpa [Finset.sum_insert ha, Pi.add_apply] using hφ hx⟩

/-- A scalar function `g : EuclideanSpace ℝ (Fin m) → ℝ` is piecewise affine if there exists a
polyhedral subdivision `P` consistent with `g`. -/
def IsPiecewiseAffine {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∃ P : Finset (Set (EuclideanSpace ℝ (Fin m))), IsPolyhedralSubdivision P ∧ IsConsistentWith P g

theorem isPiecewiseAffine_def {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsPiecewiseAffine g = ∃ P : Finset (Set (EuclideanSpace ℝ (Fin m))),
      IsPolyhedralSubdivision P ∧ IsConsistentWith P g := by rfl

@[simp, grind =]
theorem isPiecewiseAffine_iff {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsPiecewiseAffine g ↔ ∃ P : Finset (Set (EuclideanSpace ℝ (Fin m))),
      IsPolyhedralSubdivision P ∧ IsConsistentWith P g := Iff.rfl

/-- Any function consistent with a polyhedral subdivision is piecewise affine. -/
theorem IsConsistentWith.isPiecewiseAffine {m : ℕ}
    {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : IsConsistentWith P g) (hP : IsPolyhedralSubdivision P) : IsPiecewiseAffine g :=
  ⟨P, hP, hg⟩

/-! ### Bi-convex functions -/

/-- A function `f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ` is bi-convex if
`x ↦ f (x, y)` is convex on `ℝ^m` for every `y` and `y ↦ f (x, y)` is convex on `ℝ^n` for every
`x`. -/
def IsBiConvex {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f (x, y))) ∧ (∀ x, ConvexOn ℝ Set.univ (fun y ↦ f (x, y)))

theorem isBiConvex_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBiConvex f = ((∀ y, ConvexOn ℝ Set.univ (fun x ↦ f (x, y))) ∧
      (∀ x, ConvexOn ℝ Set.univ (fun y ↦ f (x, y)))) := by rfl

@[simp, grind =]
theorem isBiConvex_iff {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsBiConvex f ↔ (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f (x, y))) ∧
      (∀ x, ConvexOn ℝ Set.univ (fun y ↦ f (x, y))) := Iff.rfl

/-- Bi-convexity is closed under pointwise addition. -/
theorem IsBiConvex.add {m n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsBiConvex f₁) (hf₂ : IsBiConvex f₂) : IsBiConvex (f₁ + f₂) :=
  ⟨fun y ↦ (hf₁.1 y).add (hf₂.1 y), fun x ↦ (hf₁.2 x).add (hf₂.2 x)⟩

/-- Bi-convexity is closed under multiplication by nonnegative scalars. -/
theorem IsBiConvex.smul {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBiConvex f) :
    IsBiConvex (c • f) :=
  ⟨fun y ↦ (hf.1 y).smul hc, fun x ↦ (hf.2 x).smul hc⟩

/-- Bi-convexity is closed under finite sums. -/
theorem IsBiConvex.finset_sum {m n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ i ∈ s, IsBiConvex (F i)) : IsBiConvex (fun p ↦ ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction with
  | empty => refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have hadd := (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact ⟨fun y ↦ by simpa [Finset.sum_insert ha] using hadd.1 y,
      fun x ↦ by simpa [Finset.sum_insert ha] using hadd.2 x⟩

private lemma convexOn_univ_abs_real : ConvexOn ℝ (Set.univ : Set ℝ) abs := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)

/-- If `B(x, y)` is affine in `x` for each fixed `y` and affine in `y` for each fixed `x`, then
`(x, y) ↦ |B(x, y)|` is bi-convex. -/
theorem isBiConvex_abs_of_biaffine {m n : ℕ}
    {B : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hx : ∀ y, ∃ φ : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, ∀ x, B (x, y) = φ x)
    (hy : ∀ x, ∃ ψ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ, ∀ y, B (x, y) = ψ y) :
    IsBiConvex (fun p ↦ |B p|) := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hx y
    simpa [Function.comp_def, hφ] using
      (convexOn_univ_abs_real.comp_affineMap φ).subset (subset_univ _) convex_univ
  · obtain ⟨ψ, hψ⟩ := hy x
    simpa [Function.comp_def, hψ] using
      (convexOn_univ_abs_real.comp_affineMap ψ).subset (subset_univ _) convex_univ

/-! ### Generating-set reduction for bi-convex inequalities -/

private lemma affineMap_apply_convex_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (φ : E →ᵃ[ℝ] ℝ) (w : ι → ℝ) (z : ι → E) (hw₁ : ∑ i, w i = 1) :
    φ (∑ i, w i • z i) = ∑ i, w i * φ (z i) := by
  have hdecomp : ∀ p : E, φ p = φ.linear p + φ 0 := fun p ↦ by simpa using congr_fun φ.decomp p
  rw [hdecomp, map_sum]
  calc
    (∑ i, φ.linear (w i • z i)) + φ 0 = (∑ i, w i * φ.linear (z i)) + (∑ i, w i) * φ 0 := by
        simp [map_smul, smul_eq_mul, hw₁]
    _ = ∑ i, w i * (φ.linear (z i) + φ 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i, w i * φ (z i) := Finset.sum_congr rfl fun i _ ↦ by rw [hdecomp (z i)]

/-- Let `P` and `Q` be polyhedral subdivisions of `ℝ^m` and `ℝ^n` with generating sets `G` and `H`,
let `f` be bi-convex, and let `g` and `h` be consistent with `P` and `Q`. Then `f(x, y) ≤ g(x) h(y)`
holds on all of `ℝ^m × ℝ^n` if and only if it holds on `G × H`. -/
theorem biconvex_le_mul_iff_on_generatingSet {m n : ℕ}
    {P : Finset (Set (EuclideanSpace ℝ (Fin m)))} {Q : Finset (Set (EuclideanSpace ℝ (Fin n)))}
    {G : Set (EuclideanSpace ℝ (Fin m))} {H : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsPolyhedralSubdivision P) (hQ : IsPolyhedralSubdivision Q)
    (hG : IsGeneratingSet P G) (hH : IsGeneratingSet Q H) (hf : IsBiConvex f)
    (hg : IsConsistentWith P g) (hh : IsConsistentWith Q h) :
    (∀ x y, f (x, y) ≤ g x * h y) ↔ (∀ x ∈ G, ∀ y ∈ H, f (x, y) ≤ g x * h y) := by
  refine ⟨fun hall x _ y _ ↦ hall x y, fun hGH x y ↦ ?_⟩
  obtain ⟨C, hC, hxC⟩ := hP.exists_mem x
  obtain ⟨D, hD, hyD⟩ := hQ.exists_mem y
  obtain ⟨G_C, hGC_sub, hhullC⟩ := hG C hC
  obtain ⟨H_D, hHD_sub, hhullD⟩ := hH D hD
  obtain ⟨S, _, lam, xs, hlam₀, hlam₁, hxs, rfl⟩ :=
    mem_convexHull_iff_exists_fintype.mp (hhullC.symm ▸ hxC)
  obtain ⟨T, _, mu, yt, hmu₀, hmu₁, hyt, rfl⟩ :=
    mem_convexHull_iff_exists_fintype.mp (hhullD.symm ▸ hyD)
  obtain ⟨φ, hφ⟩ := hg C hC
  obtain ⟨ψ, hψ⟩ := hh D hD
  have hxsC : ∀ s, xs s ∈ C := fun s ↦ hhullC ▸ subset_convexHull ℝ G_C (hxs s)
  have hytD : ∀ t, yt t ∈ D := fun t ↦ hhullD ▸ subset_convexHull ℝ H_D (hyt t)
  have hg_sum : g (∑ s, lam s • xs s) = ∑ s, lam s * g (xs s) := by
    rw [hφ hxC, affineMap_apply_convex_sum φ lam xs hlam₁]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hφ (hxsC s)]
  have hh_sum : h (∑ t, mu t • yt t) = ∑ t, mu t * h (yt t) := by
    rw [hψ hyD, affineMap_apply_convex_sum ψ mu yt hmu₁]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hψ (hytD t)]
  calc
    f (∑ s, lam s • xs s, ∑ t, mu t • yt t)
        ≤ ∑ s, lam s • f (xs s, ∑ t, mu t • yt t) :=
          (hf.1 (∑ t, mu t • yt t)).map_sum_le (fun s _ ↦ hlam₀ s) hlam₁ fun _ _ ↦ mem_univ _
    _ ≤ ∑ s, lam s * ∑ t, mu t * f (xs s, yt t) := Finset.sum_le_sum fun s _ ↦ by
          rw [smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hlam₀ s)
          simpa [smul_eq_mul] using
            (hf.2 (xs s)).map_sum_le (fun t _ ↦ hmu₀ t) hmu₁ fun _ _ ↦ mem_univ _
    _ ≤ ∑ s, lam s * ∑ t, mu t * (g (xs s) * h (yt t)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
              (hGH (xs s) (hGC_sub (hxs s)) (yt t) (hHD_sub (hyt t))) (hmu₀ t)) (hlam₀ s)
    _ = (∑ s, lam s * g (xs s)) * (∑ t, mu t * h (yt t)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = g (∑ s, lam s • xs s) * h (∑ t, mu t • yt t) := by rw [hg_sum, hh_sum]

/-! ### Weighted braid arrangement and 2-slope generating set -/

/-- The closed cone `R_σ` of the weighted braid arrangement associated to a weight vector
`z : Fin m → ℝ` and a permutation `σ : Equiv.Perm (Fin m)`, defined by sorting the ratios
`x_{σ(k)} / z_{σ(k)}`. -/
def weightedBraidRegion {m : ℕ} (z : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ k l : Fin m, k ≤ l → x (σ k) / z (σ k) ≤ x (σ l) / z (σ l)}

theorem weightedBraidRegion_def {m : ℕ} (z : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    weightedBraidRegion z σ =
      {x | ∀ k l : Fin m, k ≤ l → x (σ k) / z (σ k) ≤ x (σ l) / z (σ l)} := by rfl

@[simp, grind =]
theorem mem_weightedBraidRegion_iff {m : ℕ} {z : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ weightedBraidRegion z σ ↔
      ∀ k l : Fin m, k ≤ l → x (σ k) / z (σ k) ≤ x (σ l) / z (σ l) := Iff.rfl

/-- The finite family `{R_σ | σ ∈ S_m}` of chambers of the weighted braid arrangement in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def weightedBraidSubdivision {m : ℕ} (z : Fin m → ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin m))) :=
  Finset.univ.image (weightedBraidRegion z)

theorem weightedBraidSubdivision_def {m : ℕ} (z : Fin m → ℝ) :
    weightedBraidSubdivision z = Finset.univ.image (weightedBraidRegion z) := by rfl

@[simp, grind =]
theorem mem_weightedBraidSubdivision_iff {m : ℕ} {z : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin m))} :
    C ∈ weightedBraidSubdivision z ↔ ∃ σ : Equiv.Perm (Fin m), weightedBraidRegion z σ = C := by
  simp [weightedBraidSubdivision]

private def braidInteriorWitness {m : ℕ} (z : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ z i * ((σ.symm i : ℕ) : ℝ)

private lemma braidInteriorWitness_div {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    braidInteriorWitness z σ i / z i = ((σ.symm i : ℕ) : ℝ) :=
  mul_div_cancel_left₀ _ (hz i)

private lemma braidInteriorWitness_mem {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin m)) : braidInteriorWitness z σ ∈ weightedBraidRegion z σ := by
  rw [mem_weightedBraidRegion_iff]
  intro k l hkl
  rw [braidInteriorWitness_div hz σ (σ k), braidInteriorWitness_div hz σ (σ l),
    σ.symm_apply_apply, σ.symm_apply_apply]
  exact Nat.cast_le.mpr hkl

private lemma perm_eq_one_of_monotone {m : ℕ} (π : Equiv.Perm (Fin m)) (hmono : Monotone π) :
    π = 1 := by
  cases m with
  | zero => ext k; exact k.elim0
  | succ n =>
    have hstrict : StrictMono π := hmono.strictMono_of_injective π.injective
    have hid_le : ∀ k : Fin (n + 1), (k : ℕ) ≤ (π k : ℕ) := fun k ↦ by
      induction k using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict Fin.castSucc_lt_succ))
    have hsum : ∑ k : Fin (n + 1), (π k : ℕ) = ∑ k : Fin (n + 1), (k : ℕ) :=
      Equiv.sum_comp π fun k : Fin (n + 1) ↦ (k : ℕ)
    have hall := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hid_le k).mp hsum.symm
    ext k
    exact (hall k (Finset.mem_univ k)).symm

private lemma eq_of_braidInteriorWitness_mem {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0)
    {σ τ : Equiv.Perm (Fin m)} (hmem : braidInteriorWitness z σ ∈ weightedBraidRegion z τ) :
    σ = τ := by
  rw [mem_weightedBraidRegion_iff] at hmem
  have hmono : Monotone (σ.symm * τ) := fun k l hkl ↦ by
    have h := hmem k l hkl
    rwa [braidInteriorWitness_div hz σ (τ k), braidInteriorWitness_div hz σ (τ l), Nat.cast_le] at h
  have hπ := perm_eq_one_of_monotone (σ.symm * τ) hmono
  ext k
  have hk : (σ.symm * τ) k = k := by simp [hπ]
  calc
    (σ k : ℕ) = (σ ((σ.symm * τ) k) : ℕ) := by rw [hk]
    _ = (τ k : ℕ) := by simp

/-- For nowhere-vanishing weights `z`, distinct permutations of `Fin m` define distinct weighted
braid regions. -/
theorem weightedBraidRegion_injective {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0) :
    Function.Injective (weightedBraidRegion z) := fun σ _ hEq ↦
  eq_of_braidInteriorWitness_mem hz (hEq ▸ braidInteriorWitness_mem hz σ)

/-- For nowhere-vanishing weights `z`, the weighted braid subdivision of `ℝ^m` consists of `m!`
distinct regions. -/
theorem card_weightedBraidSubdivision {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0) :
    (weightedBraidSubdivision z).card = m.factorial := by
  rw [weightedBraidSubdivision_def,
    Finset.card_image_of_injective _ (weightedBraidRegion_injective hz),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The standard three-dimensional braid arrangement (`z = (1, 1, 1)`) decomposes `ℝ^3` into `6`
chambers. -/
theorem card_weightedBraidSubdivision_three_ones :
    (weightedBraidSubdivision (fun _ : Fin 3 ↦ (1 : ℝ))).card = 6 := by
  rw [card_weightedBraidSubdivision (fun _ ↦ one_ne_zero)]
  rfl

private lemma isConvexPolyhedron_weightedBraidRegion {m : ℕ} (z : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : TauCeti.IsConvexPolyhedron (weightedBraidRegion z σ) := by
  let ι := {p : Fin m × Fin m // p.1 ≤ p.2}
  let l : ι → StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := fun p ↦
    (z (σ p.1.1))⁻¹ • EuclideanSpace.proj (σ p.1.1) -
      (z (σ p.1.2))⁻¹ • EuclideanSpace.proj (σ p.1.2)
  let g : ι → (EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] ℝ) := fun p ↦ (l p).toContinuousAffineMap
  have hEq : weightedBraidRegion z σ = {x | ∀ p : ι, g p x ≤ 0} := by
    ext x
    simp only [mem_weightedBraidRegion_iff, mem_ofPred_eq, ι, g, l, Subtype.forall, Prod.forall,
      ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      sub_nonpos, div_eq_inv_mul]
  exact hEq ▸ TauCeti.isConvexPolyhedron_setOf_forall g

private lemma interior_weightedBraidRegion_nonempty {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin m)) : (interior (weightedBraidRegion z σ)).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x i / z i) ⁻¹'
      Metric.ball ((σ.symm i : ℕ) : ℝ) (1 / 2)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    Metric.isOpen_ball.preimage ((EuclideanSpace.proj i).continuous.div_const (z i))
  have hx₀U : braidInteriorWitness z σ ∈ U := mem_iInter.mpr fun i ↦ by
    simp [Metric.mem_ball, braidInteriorWitness_div hz σ i]
  have hU_sub : U ⊆ weightedBraidRegion z σ := fun x hx ↦ by
    rw [mem_weightedBraidRegion_iff]
    intro k l hkl
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact le_rfl
    · have hk : dist (x (σ k) / z (σ k)) ((k : ℕ) : ℝ) < 1 / 2 := by
        simpa [U, Metric.mem_ball] using mem_iInter.mp hx (σ k)
      have hl : dist (x (σ l) / z (σ l)) ((l : ℕ) : ℝ) < 1 / 2 := by
        simpa [U, Metric.mem_ball] using mem_iInter.mp hx (σ l)
      rw [Real.dist_eq, abs_lt] at hk hl
      have hkl_nat : ((k : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  exact ⟨braidInteriorWitness z σ, interior_maximal hU_sub hU_open hx₀U⟩

private lemma fin_telescope {n : ℕ} (u : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    u s = u 0 + ∑ k : Fin n, if k.succ ≤ s then u k.succ - u k.castSucc else 0 := by
  induction s using Fin.induction with
  | zero => simp [fun k : Fin n ↦ (Fin.succ_pos k).not_ge]
  | succ j ih =>
    have hterm : ∀ k : Fin n,
        (if k.succ ≤ j.succ then u k.succ - u k.castSucc else 0) =
          (if k.succ ≤ j.castSucc then u k.succ - u k.castSucc else 0) +
            if k = j then u j.succ - u j.castSucc else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [Fin.castSucc_lt_succ.not_ge]
      · have hiff : k.succ ≤ j.succ ↔ k.succ ≤ j.castSucc := by
          rw [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff, lt_iff_le_and_ne]
          exact ⟨fun hk ↦ ⟨hk, hkj⟩, fun hk ↦ hk.1⟩
        simp [hkj, hiff]
    have hsplit : (∑ k : Fin n, if k.succ ≤ j.succ then u k.succ - u k.castSucc else 0) =
        (∑ k : Fin n, if k.succ ≤ j.castSucc then u k.succ - u k.castSucc else 0) +
          (u j.succ - u j.castSucc) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith

private def upperTail {n : ℕ} (k : Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (k.succ ≤ ·)

private lemma perm_diff_sum_upper_add_sdiff_nonpos {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1)))
    (k : Fin n) :
    (∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))) +
      (((upperTail k).image ρ \ upperTail k).card : ℝ) ≤ 0 := by
  let U : Finset (Fin (n + 1)) := upperTail k
  let A : Finset (Fin (n + 1)) := U.image ρ
  change (∑ s ∈ U, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))) + ((A \ U).card : ℝ) ≤ 0
  have hcard : A.card = U.card := Finset.card_image_of_injective U ρ.injective
  have hcard_A : (A ∩ U).card + (A \ U).card = A.card := Finset.card_inter_add_card_sdiff A U
  have hcard_U : (U ∩ A).card + (U \ A).card = U.card := Finset.card_inter_add_card_sdiff U A
  have hsdiff_card : (A \ U).card = (U \ A).card := by rw [Finset.inter_comm] at hcard_U; omega
  have hsum_A := (Finset.sum_inter_add_sum_sdiff A U (fun t : Fin (n + 1) ↦ (t : ℕ))).symm
  have hsum_U := (Finset.sum_inter_add_sum_sdiff U A (fun s : Fin (n + 1) ↦ (s : ℕ))).symm
  have hle_AU : ∑ t ∈ A \ U, (t : ℕ) ≤ (A \ U).card * (k : ℕ) := by
    have hstep : ∑ t ∈ A \ U, (t : ℕ) ≤ ∑ _t ∈ A \ U, (k : ℕ) :=
      Finset.sum_le_sum fun t ht ↦ Nat.le_of_lt_succ (not_le.mp fun hle ↦
        (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hle⟩))
    simpa using hstep
  have hge_UA : (A \ U).card * (k : ℕ) + (A \ U).card ≤ ∑ s ∈ U \ A, (s : ℕ) := by
    have hstep : ∑ _s ∈ U \ A, ((k : ℕ) + 1) ≤ ∑ s ∈ U \ A, (s : ℕ) :=
      Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
    rw [hsdiff_card, ← Nat.mul_succ]; simpa using hstep
  have hinter_eq : ∑ t ∈ A ∩ U, (t : ℕ) = ∑ s ∈ U ∩ A, (s : ℕ) := by rw [Finset.inter_comm]
  have himg : ∑ t ∈ A, (t : ℕ) = ∑ s ∈ U, (ρ s : ℕ) :=
    Finset.sum_image fun _ _ _ _ h ↦ ρ.injective h
  have hnat : (∑ s ∈ U, (ρ s : ℕ)) + (A \ U).card ≤ ∑ s ∈ U, (s : ℕ) := by omega
  have hreal : (∑ s ∈ U, ((ρ s : ℕ) : ℝ)) + ((A \ U).card : ℝ) ≤ ∑ s ∈ U, ((s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Finset.sum_sub_distrib]; linarith

private lemma perm_diff_sum_upper_nonpos {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (k : Fin n) :
    (∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))) ≤ 0 := by
  linarith [perm_diff_sum_upper_add_sdiff_nonpos ρ k,
    Nat.cast_nonneg (α := ℝ) ((upperTail k).image ρ \ upperTail k).card]

private lemma perm_diff_sum_upper_eq_zero_imp {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (k : Fin n)
    (hzero : (∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))) = 0) :
    (upperTail k).image ρ = upperTail k := by
  have h := perm_diff_sum_upper_add_sdiff_nonpos ρ k; rw [hzero, zero_add] at h
  have hsdiff_zero := Nat.cast_eq_zero.mp (le_antisymm h (Nat.cast_nonneg _))
  exact Finset.eq_of_subset_of_card_le
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff_zero))
    (Finset.card_image_of_injective (upperTail k) ρ.injective).ge

private lemma perm_diff_weighted_sum_decomp {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ℝ) :
    (∑ s : Fin (n + 1), (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) * v s) =
      ∑ k : Fin n, (v k.succ - v k.castSucc) *
        ∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) := by
  have hsum_c : ∑ s : Fin (n + 1), (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]; exact Equiv.sum_comp ρ fun s ↦ ((s : ℕ) : ℝ)
  calc
    (∑ s : Fin (n + 1), (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) * v s)
        = ∑ s : Fin (n + 1), (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) *
            (v 0 + ∑ k : Fin n, if k.succ ≤ s then v k.succ - v k.castSucc else 0) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [← fin_telescope v s]
    _ = (∑ s : Fin (n + 1), (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))) * v 0 +
          ∑ s : Fin (n + 1), ∑ k : Fin n, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) *
            (if k.succ ≤ s then v k.succ - v k.castSucc else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k : Fin n, ∑ s : Fin (n + 1), (if k.succ ≤ s then (v k.succ - v k.castSucc) *
          (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) else 0) := by
          rw [hsum_c, zero_mul, zero_add, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ k : Fin n, (v k.succ - v k.castSucc) *
          ∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [upperTail, ← Finset.sum_filter, Finset.mul_sum]

private lemma perm_diff_weighted_sum_nonpos {m : ℕ} (ρ : Equiv.Perm (Fin m)) {v : Fin m → ℝ}
    (hv : Monotone v) : (∑ s : Fin m, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) * v s) ≤ 0 := by
  cases m with
  | zero => simp
  | succ n =>
    rw [perm_diff_weighted_sum_decomp ρ v]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hv (Fin.castSucc_le_succ k))) (perm_diff_sum_upper_nonpos ρ k)

private lemma monotone_const_on_interval_of_adj_eq {n : ℕ} {v : Fin (n + 1) → ℝ}
    {a b : Fin (n + 1)} (hab : a ≤ b)
    (hadj : ∀ k : Fin n, a ≤ k.castSucc → k.succ ≤ b → v k.succ = v k.castSucc) : v b = v a := by
  rw [fin_telescope v b, fin_telescope v a]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkb : k.succ ≤ b
  · by_cases hka : k.succ ≤ a
    · simp [hkb, hka]
    · simp [hkb, hka, hadj k (Fin.le_castSucc_iff.mpr (not_le.mp hka)) hkb]
  · have hka : ¬ k.succ ≤ a := fun h ↦ hkb (h.trans hab)
    simp [hkb, hka]

private lemma perm_invariant_of_weighted_sum_eq_zero {m : ℕ} (ρ : Equiv.Perm (Fin m))
    {v : Fin m → ℝ} (hv : Monotone v)
    (hzero : (∑ s : Fin m, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) * v s) = 0) :
    ∀ s : Fin m, v (ρ s) = v s := by
  cases m with
  | zero => exact fun s ↦ s.elim0
  | succ n =>
    rw [perm_diff_weighted_sum_decomp ρ v] at hzero
    let D : Fin n → ℝ := fun k ↦ ∑ s ∈ upperTail k, (((ρ s : ℕ) : ℝ) - ((s : ℕ) : ℝ))
    have hterm_nonpos : ∀ k : Fin n, (v k.succ - v k.castSucc) * D k ≤ 0 := fun k ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hv (Fin.castSucc_le_succ k)))
        (perm_diff_sum_upper_nonpos ρ k)
    have hneg : ∑ k : Fin n, -((v k.succ - v k.castSucc) * D k) = 0 := by
      rw [Finset.sum_neg_distrib, ← neg_zero]; exact congrArg Neg.neg hzero
    have hterm_zero : ∀ k : Fin n, (v k.succ - v k.castSucc) * D k = 0 := fun k ↦
      neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        neg_nonneg.mpr (hterm_nonpos i)).mp hneg k (Finset.mem_univ k))
    have hle : ∀ s : Fin (n + 1), v (ρ s) ≤ v s := fun s ↦ by
      by_contra hlt
      replace hlt : v s < v (ρ s) := not_le.mp hlt
      have hs_lt : s < ρ s := by by_contra hge; exact hlt.not_ge (hv (not_lt.mp hge))
      have hexists : ∃ k : Fin n, s ≤ k.castSucc ∧ k.succ ≤ ρ s ∧ v k.succ ≠ v k.castSucc := by
        by_contra hno; push Not at hno
        exact hlt.ne (monotone_const_on_interval_of_adj_eq hs_lt.le hno).symm
      obtain ⟨k, hsk, hkρ, hvne⟩ := hexists
      have himg := perm_diff_sum_upper_eq_zero_imp ρ k
        ((mul_eq_zero.mp (hterm_zero k)).resolve_left (sub_ne_zero.mpr hvne))
      have hρ_mem : ρ s ∈ (upperTail k).image ρ := by
        rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkρ⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_image.mp hρ_mem
      have hks : k.succ ≤ s := ρ.injective hy_eq ▸ (Finset.mem_filter.mp hy_mem).2
      exact Fin.castSucc_lt_succ.not_ge (hks.trans hsk)
    have hall := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle s).mp (Equiv.sum_comp ρ v)
    exact fun s ↦ hall s (Finset.mem_univ s)

private noncomputable def braidSeparatingFunctional {m : ℕ} (z : Fin m → ℝ)
    (σ τ : Equiv.Perm (Fin m)) : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  ∑ i : Fin m, ((((τ.symm i : ℕ) : ℝ) - ((σ.symm i : ℕ) : ℝ)) * (z i)⁻¹) • EuclideanSpace.proj i

private lemma braidSeparatingFunctional_apply {m : ℕ} (z : Fin m → ℝ)
    (σ τ : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin m)) :
    braidSeparatingFunctional z σ τ x =
      ∑ i : Fin m, (((τ.symm i : ℕ) : ℝ) - ((σ.symm i : ℕ) : ℝ)) * (x i / z i) := by
  simp only [braidSeparatingFunctional, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma braidSeparatingFunctional_reindex {m : ℕ} (z : Fin m → ℝ)
    (σ τ : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin m)) :
    braidSeparatingFunctional z σ τ x =
      ∑ s : Fin m, ((((τ.symm * σ) s : ℕ) : ℝ) - ((s : ℕ) : ℝ)) * (x (σ s) / z (σ s)) := by
  rw [braidSeparatingFunctional_apply, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma braidSeparatingFunctional_nonpos {m : ℕ} (z : Fin m → ℝ)
    (σ τ : Equiv.Perm (Fin m)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ weightedBraidRegion z σ) : braidSeparatingFunctional z σ τ x ≤ 0 := by
  rw [braidSeparatingFunctional_reindex]
  exact perm_diff_weighted_sum_nonpos (τ.symm * σ) fun k l hkl ↦
    mem_weightedBraidRegion_iff.mp hx k l hkl

private lemma braidSeparatingFunctional_eq_zero_iff_mem {m : ℕ} (z : Fin m → ℝ)
    (σ τ : Equiv.Perm (Fin m)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ weightedBraidRegion z σ) :
    braidSeparatingFunctional z σ τ x = 0 ↔ x ∈ weightedBraidRegion z τ := by
  refine ⟨fun hzero ↦ ?_, fun hxτ ↦ ?_⟩
  · rw [braidSeparatingFunctional_reindex] at hzero
    have hinv := perm_invariant_of_weighted_sum_eq_zero (τ.symm * σ)
      (fun k l hkl ↦ mem_weightedBraidRegion_iff.mp hx k l hkl) hzero
    have hval : ∀ r : Fin m, x (τ r) / z (τ r) = x (σ r) / z (σ r) := fun r ↦ by
      simpa [Equiv.Perm.mul_apply] using (hinv (σ.symm (τ r))).symm
    rw [mem_weightedBraidRegion_iff]
    intro k l hkl
    rw [hval k, hval l]
    exact mem_weightedBraidRegion_iff.mp hx k l hkl
  · have h₁ := braidSeparatingFunctional_nonpos z σ τ hx
    have h₂ := braidSeparatingFunctional_nonpos z τ σ hxτ
    have hswap : braidSeparatingFunctional z τ σ x = -braidSeparatingFunctional z σ τ x := by
      rw [braidSeparatingFunctional_apply, braidSeparatingFunctional_apply,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

private lemma isProperPolyhedralFace_inter_weightedBraidRegion {m : ℕ} {z : Fin m → ℝ}
    (hz : ∀ i, z i ≠ 0) {σ τ : Equiv.Perm (Fin m)} (hστ : σ ≠ τ) :
    IsProperPolyhedralFace (weightedBraidRegion z σ)
      (weightedBraidRegion z σ ∩ weightedBraidRegion z τ) := by
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈
      weightedBraidRegion z σ ∩ weightedBraidRegion z τ :=
    ⟨by simp [mem_weightedBraidRegion_iff], by simp [mem_weightedBraidRegion_iff]⟩
  refine ⟨⟨0, hzero_mem⟩, ⟨Set.inter_subset_left, fun hsub ↦
    hστ (eq_of_braidInteriorWitness_mem hz (hsub (braidInteriorWitness_mem hz σ)).2)⟩, fun _ ↦ ?_⟩
  refine ⟨braidSeparatingFunctional z σ τ, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxσ, hxτ⟩
    refine ⟨hxσ, fun y hyσ ↦ ?_⟩
    rw [(braidSeparatingFunctional_eq_zero_iff_mem z σ τ hxσ).mpr hxτ]
    exact braidSeparatingFunctional_nonpos z σ τ hyσ
  · rintro x ⟨hxσ, hmax⟩
    have hge : 0 ≤ braidSeparatingFunctional z σ τ x := by simpa using hmax 0 hzero_mem.1
    have hzero := le_antisymm (braidSeparatingFunctional_nonpos z σ τ hxσ) hge
    exact ⟨hxσ, (braidSeparatingFunctional_eq_zero_iff_mem z σ τ hxσ).mp hzero⟩

/-- For nowhere-vanishing weights `z : Fin m → ℝ`, the chambers `weightedBraidRegion z σ` form a
polyhedral subdivision of `EuclideanSpace ℝ (Fin m)`. -/
theorem isPolyhedralSubdivision_weightedBraidSubdivision {m : ℕ} {z : Fin m → ℝ}
    (hz : ∀ i, z i ≠ 0) : IsPolyhedralSubdivision (weightedBraidSubdivision z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro C hC; obtain ⟨σ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC
    exact isConvexPolyhedron_weightedBraidRegion z σ
  · rintro C hC; obtain ⟨σ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC
    exact interior_weightedBraidRegion_nonempty hz σ
  · refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
    let σ : Equiv.Perm (Fin m) := Tuple.sort fun i : Fin m ↦ x i / z i
    exact mem_iUnion₂.mpr ⟨weightedBraidRegion z σ, mem_weightedBraidSubdivision_iff.mpr ⟨σ, rfl⟩,
      mem_weightedBraidRegion_iff.mpr fun _ _ hkl ↦
        Tuple.monotone_sort (fun i : Fin m ↦ x i / z i) hkl⟩
  · rintro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨σ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC₁
    obtain ⟨τ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC₂
    have hστ : σ ≠ τ := fun h ↦ hne (h ▸ rfl)
    exact Or.inr ⟨isProperPolyhedralFace_inter_weightedBraidRegion hz hστ,
      Set.inter_comm _ _ ▸ isProperPolyhedralFace_inter_weightedBraidRegion hz hστ.symm⟩

/-! ### The 2-slope generating set and piecewise affine minor sums -/

/-- The subset of `EuclideanSpace ℝ (Fin m)` consisting of vectors `x` for which the slope sequence
`i ↦ x_i / z_i` takes at most two values across a binary partition `{E, Eᶜ}` of `Fin m`. -/
def twoSlopeGeneratingSet {m : ℕ} (z : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ (E : Finset (Fin m)) (lam lam' : ℝ),
    ∀ i : Fin m, x i / z i = if i ∈ E then lam else lam'}

theorem twoSlopeGeneratingSet_def {m : ℕ} (z : Fin m → ℝ) :
    twoSlopeGeneratingSet z = {x | ∃ (E : Finset (Fin m)) (lam lam' : ℝ),
      ∀ i : Fin m, x i / z i = if i ∈ E then lam else lam'} := by rfl

@[simp, grind =]
theorem mem_twoSlopeGeneratingSet_iff {m : ℕ} {z : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ twoSlopeGeneratingSet z ↔ ∃ (E : Finset (Fin m)) (lam lam' : ℝ),
      ∀ i : Fin m, x i / z i = if i ∈ E then lam else lam' := Iff.rfl

/-- A vector `x` belongs to `twoSlopeGeneratingSet z` if and only if the image of `i ↦ x_i / z_i`
has cardinality at most `2`. -/
theorem mem_twoSlopeGeneratingSet_iff_card_image_le_two {m : ℕ} {z : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ twoSlopeGeneratingSet z ↔ (Finset.univ.image fun i : Fin m ↦ x i / z i).card ≤ 2 := by
  classical
  set S : Finset ℝ := Finset.univ.image fun i : Fin m ↦ x i / z i
  refine ⟨?_, fun hcard ↦ ?_⟩
  · rintro ⟨E, lam, lam', hx⟩
    have hsub : S ⊆ {lam, lam'} := fun r hr ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      rw [hx i]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · interval_cases hS : S.card
    · refine ⟨∅, 0, 0, fun i ↦ ?_⟩
      have hmem : x i / z i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [Finset.card_eq_zero.mp hS] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · obtain ⟨lam, hlam⟩ := Finset.card_eq_one.mp hS
      refine ⟨Finset.univ, lam, lam, fun i ↦ ?_⟩
      have hmem : x i / z i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hlam, Finset.mem_singleton] at hmem
      simp [hmem]
    · obtain ⟨lam, lam', _, hpair⟩ := Finset.card_eq_two.mp hS
      refine ⟨Finset.univ.filter (fun i : Fin m ↦ x i / z i = lam), lam, lam', fun i ↦ ?_⟩
      have hmem : x i / z i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      by_cases hi : x i / z i = lam
      · simp [hi]
      · simp [hmem.resolve_left hi]

/-- For nowhere-vanishing weights `z : Fin m → ℝ`, the 2-slope locus `twoSlopeGeneratingSet z` is a
generating set of `weightedBraidSubdivision z`. -/
theorem isGeneratingSet_twoSlopeGeneratingSet {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0) :
    IsGeneratingSet (weightedBraidSubdivision z) (twoSlopeGeneratingSet z) := by
  intro C hC
  obtain ⟨σ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC
  let G_C : Set (EuclideanSpace ℝ (Fin m)) := weightedBraidRegion z σ ∩ twoSlopeGeneratingSet z
  refine ⟨G_C, Set.inter_subset_right, Subset.antisymm
    (convexHull_min Set.inter_subset_left (isConvexPolyhedron_weightedBraidRegion z σ).convex) ?_⟩
  intro x hx
  cases m with
  | zero =>
    exact subset_convexHull ℝ G_C ⟨hx,
      mem_twoSlopeGeneratingSet_iff_card_image_le_two.mpr (Finset.card_image_le.trans (by simp))⟩
  | succ d =>
    cases d with
    | zero =>
      exact subset_convexHull ℝ G_C ⟨hx,
        mem_twoSlopeGeneratingSet_iff_card_image_le_two.mpr (Finset.card_image_le.trans (by simp))⟩
    | succ n =>
      let N : ℕ := n + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      let u : Fin (N + 1) → ℝ := fun r ↦ x (σ r) / z (σ r)
      have hu_mono : Monotone u := fun k l hkl ↦ mem_weightedBraidRegion_iff.mp hx k l hkl
      let v : Fin N → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦
        WithLp.toLp 2 fun i : Fin (N + 1) ↦ z i * (u 0 + (N : ℝ) * (u k.succ - u k.castSucc) *
          if k.succ ≤ σ.symm i then 1 else 0)
      have hv_div : ∀ (k : Fin N) (i : Fin (N + 1)), v k i / z i =
          u 0 + (N : ℝ) * (u k.succ - u k.castSucc) * if k.succ ≤ σ.symm i then 1 else 0 :=
        fun _ i ↦ mul_div_cancel_left₀ _ (hz i)
      have hv_mem : ∀ k : Fin N, v k ∈ G_C := fun k ↦ by
        refine ⟨mem_weightedBraidRegion_iff.mpr fun r₁ r₂ hr ↦ ?_,
          ⟨Finset.univ.filter (fun i : Fin (N + 1) ↦ k.succ ≤ σ.symm i),
            u 0 + (N : ℝ) * (u k.succ - u k.castSucc), u 0, fun i ↦ ?_⟩⟩
        · rw [hv_div k (σ r₁), hv_div k (σ r₂), σ.symm_apply_apply, σ.symm_apply_apply]
          have hcoeff : 0 ≤ (N : ℝ) * (u k.succ - u k.castSucc) :=
            mul_nonneg hN_pos.le (sub_nonneg.mpr (hu_mono (Fin.castSucc_le_succ k)))
          have hite : (if k.succ ≤ r₁ then (1 : ℝ) else 0) ≤ if k.succ ≤ r₂ then 1 else 0 := by
            split_ifs with h₁ h₂
            exacts [le_rfl, False.elim (h₂ (h₁.trans hr)), zero_le_one, le_rfl]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hite hcoeff) (u 0)
        · rw [hv_div k i]; by_cases hi : k.succ ≤ σ.symm i <;> simp [hi]
      let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
      have hsum_v : ∑ k : Fin N, w k • v k = x := by
        ext i
        have hmap := map_sum (EuclideanSpace.proj i) (fun k : Fin N ↦ w k • v k) Finset.univ
        simp only [EuclideanSpace.coe_proj, map_smul, smul_eq_mul] at hmap
        rw [hmap]
        calc
          ∑ k : Fin N, w k * v k i
              = ∑ k : Fin N, z i * ((N : ℝ)⁻¹ * u 0 +
                  if k.succ ≤ σ.symm i then u k.succ - u k.castSucc else 0) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                change (N : ℝ)⁻¹ * (z i * (u 0 + (N : ℝ) * (u k.succ - u k.castSucc) *
                  if k.succ ≤ σ.symm i then 1 else 0)) = _
                split_ifs <;> field_simp [hN_ne]; ring
          _ = z i * (u 0 + ∑ k : Fin N,
                if k.succ ≤ σ.symm i then u k.succ - u k.castSucc else 0) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
                congr 1; simp [hN_ne]
          _ = x i := by
                rw [← fin_telescope u (σ.symm i)]
                simp only [u, σ.apply_symm_apply]
                exact mul_div_cancel₀ (x i) (hz i)
      exact mem_convexHull_of_exists_fintype w v (fun _ ↦ inv_nonneg.mpr hN_pos.le)
        (by simp [w, hN_ne]) hv_mem hsum_v

/-- Sum of absolute `2 × 2` slope minors `∑_{i < j} |x_i z_j - x_j z_i|`. -/
def sumAbsSlopeDet {m : ℕ} (z : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |x i * z j - x j * z i|

theorem sumAbsSlopeDet_def {m : ℕ} (z : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    sumAbsSlopeDet z x =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |x i * z j - x j * z i| := by rfl

/-- Closed-form factorization of `sumAbsSlopeDet z x` whenever `x_i = z_i λ` on `E` and
`x_i = z_i λ'` on `Eᶜ`. -/
theorem sumAbsSlopeDet_eq_of_twoSlope {m : ℕ} (z : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (E : Finset (Fin m)) (lam lam' : ℝ)
    (hx : ∀ i : Fin m, x i = z i * if i ∈ E then lam else lam') :
    sumAbsSlopeDet z x = |lam - lam'| * (∑ i ∈ E, |z i|) * (∑ j ∈ Eᶜ, |z j|) := by
  let term : Fin m → Fin m → ℝ := fun i j ↦ |x i * z j - x j * z i|
  have hsymm : ∀ i j : Fin m, term i j = term j i := fun _ _ ↦ abs_sub_comm _ _
  have htri : ∀ i j : Fin m,
      term i j = (if i < j then term i j else 0) + if j < i then term j i else 0 := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp [term]
    · simp [hji, hji.not_gt, hsymm i j]
  have hdouble : ∑ i : Fin m, ∑ j : Fin m, term i j = 2 * sumAbsSlopeDet z x := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, term i j
          = ∑ i : Fin m, ∑ j : Fin m,
              ((if i < j then term i j else 0) + if j < i then term j i else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ htri i j
      _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then term i j else 0) +
            ∑ i : Fin m, ∑ j : Fin m, if j < i then term j i else 0 := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * sumAbsSlopeDet z x := by
            rw [Finset.sum_comm (f := fun i j ↦ if j < i then term j i else 0)]
            simp_rw [← Finset.sum_filter]
            rw [sumAbsSlopeDet_def, two_mul]
  have hEE : ∀ i ∈ E, ∀ j ∈ E, term i j = 0 := fun i hi j hj ↦ by
    dsimp [term]; rw [hx i, hx j, ite_eq_left hi, ite_eq_left hj]; exact abs_eq_zero.mpr (by ring)
  have hEcEc : ∀ i ∈ Eᶜ, ∀ j ∈ Eᶜ, term i j = 0 := fun i hi j hj ↦ by
    dsimp [term]
    rw [hx i, hx j, ite_eq_right (Finset.mem_compl.mp hi), ite_eq_right (Finset.mem_compl.mp hj)]
    exact abs_eq_zero.mpr (by ring)
  have hEEc : ∀ i ∈ E, ∀ j ∈ Eᶜ, term i j = |lam - lam'| * |z i| * |z j| := fun i hi j hj ↦ by
    dsimp [term]; rw [hx i, hx j, ite_eq_left hi, ite_eq_right (Finset.mem_compl.mp hj)]
    have hfac : z i * lam * z j - z j * lam' * z i = (lam - lam') * z i * z j := by ring
    rw [hfac, abs_mul, abs_mul]
  have hrow (A B : Finset (Fin m)) (hu : (Finset.univ : Finset (Fin m)) = A ∪ B)
      (hd : Disjoint A B) (hAA : ∀ i ∈ A, ∀ j ∈ A, term i j = 0)
      (hAB : ∀ i ∈ A, ∀ j ∈ B, term i j = |lam - lam'| * |z i| * |z j|) :
      ∑ i ∈ A, ∑ j : Fin m, term i j = |lam - lam'| * (∑ i ∈ A, |z i|) * (∑ j ∈ B, |z j|) := by
    calc
      ∑ i ∈ A, ∑ j : Fin m, term i j
          = ∑ i ∈ A, ((∑ j ∈ A, term i j) + ∑ j ∈ B, term i j) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [hu, Finset.sum_union hd]
      _ = ∑ i ∈ A, ∑ j ∈ B, (|lam - lam'| * |z i|) * |z j| :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.sum_eq_zero (hAA i hi), zero_add]; exact Finset.sum_congr rfl (hAB i hi)
      _ = |lam - lam'| * (∑ i ∈ A, |z i|) * (∑ j ∈ B, |z j|) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have h₁ := hrow E Eᶜ (Finset.union_compl E).symm disjoint_compl_right hEE hEEc
  have h₂ := hrow Eᶜ E (by rw [Finset.union_comm, Finset.union_compl]) disjoint_compl_left hEcEc
    fun i hi j hj ↦ by rw [hsymm i j, hEEc j hj i hi]; ring
  have hfull : ∑ i : Fin m, ∑ j : Fin m, term i j =
      2 * (|lam - lam'| * (∑ i ∈ E, |z i|) * (∑ j ∈ Eᶜ, |z j|)) := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, term i j
          = (∑ i ∈ E, ∑ j : Fin m, term i j) + ∑ i ∈ Eᶜ, ∑ j : Fin m, term i j := by
            rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      _ = 2 * (|lam - lam'| * (∑ i ∈ E, |z i|) * (∑ j ∈ Eᶜ, |z j|)) := by rw [h₁, h₂]; ring
  linarith

/-- For nowhere-vanishing weights `z : Fin m → ℝ`, the `2 × 2` minor sum `sumAbsSlopeDet z` is
consistent with `weightedBraidSubdivision z`. -/
theorem isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet {m : ℕ} {z : Fin m → ℝ}
    (hz : ∀ i, z i ≠ 0) :
    IsConsistentWith (weightedBraidSubdivision z) (sumAbsSlopeDet z) := by
  refine IsConsistentWith.finset_sum Finset.univ fun i _ ↦ ?_
  refine IsConsistentWith.finset_sum (Finset.univ.filter (i < ·)) fun j _ C hC ↦ ?_
  obtain ⟨σ, rfl⟩ := mem_weightedBraidSubdivision_iff.mp hC
  let sgn : ℝ := if σ.symm i ≤ σ.symm j then -1 else 1
  let φₗ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    (sgn * |z i * z j| * (z i)⁻¹) • EuclideanSpace.projₗ i -
      (sgn * |z i * z j| * (z j)⁻¹) • EuclideanSpace.projₗ j
  refine ⟨φₗ.toAffineMap, fun x hx ↦ ?_⟩
  have hzi := hz i; have hzj := hz j
  have hid : x i * z j - x j * z i = (z i * z j) * (x i / z i - x j / z j) := by field_simp
  dsimp only; rw [hid, abs_mul]
  have hsgn : |x i / z i - x j / z j| = sgn * (x i / z i - x j / z j) := by
    by_cases hkl : σ.symm i ≤ σ.symm j
    · have hle : x i / z i ≤ x j / z j := by
        simpa using mem_weightedBraidRegion_iff.mp hx (σ.symm i) (σ.symm j) hkl
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; simp [sgn, hkl]
    · have hle : x j / z j ≤ x i / z i := by
        simpa using mem_weightedBraidRegion_iff.mp hx (σ.symm j) (σ.symm i) (le_of_not_ge hkl)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; simp [sgn, hkl]
  rw [hsgn]
  simp only [φₗ, LinearMap.coe_toAffineMap, LinearMap.sub_apply, LinearMap.smul_apply,
    PiLp.projₗ_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- For nowhere-vanishing weights `z : Fin m → ℝ`, `sumAbsSlopeDet z` is piecewise affine. -/
theorem isPiecewiseAffine_sumAbsSlopeDet {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, z i ≠ 0) :
    IsPiecewiseAffine (sumAbsSlopeDet z) :=
  (isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet hz).isPiecewiseAffine
    (isPolyhedralSubdivision_weightedBraidSubdivision hz)

end Papers.arxiv_2409_18928
