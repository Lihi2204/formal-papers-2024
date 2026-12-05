module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Order.Prod.Lex.Basic

/-!
# Dot Product Trees: Basic Definitions and Structural Lemmas

Foundational definitions and structural lemmas for distinct and repeated dot product trees in
Euclidean space, supporting the formalization of `arXiv:2409.09683`.

## Main declarations

- **Dot product and pinned dot product sets (`namespace EuclideanSpace`)**:
  `EuclideanSpace.inner_eq_dotProduct`, `inner_fin_two`,
  `EuclideanSpace.pinnedDotProducts`, `EuclideanSpace.pinnedDotProducts_def`,
  `EuclideanSpace.mem_pinnedDotProducts_iff`, `EuclideanSpace.pinnedDotProducts_empty`,
  `EuclideanSpace.pinnedDotProducts_singleton`, `EuclideanSpace.pinnedDotProducts_mono`,
  `EuclideanSpace.card_pinnedDotProducts_le`, `EuclideanSpace.card_pinnedDotProducts_eq_of_injOn`,
  `EuclideanSpace.dotProductSet`, `EuclideanSpace.dotProductSet_def`,
  `EuclideanSpace.mem_dotProductSet_iff`, `EuclideanSpace.dotProductSet_empty`,
  `EuclideanSpace.pinnedDotProducts_subset_dotProductSet`.
- **Radial lines and dot-product hyperplanes (`namespace AffineSubspace`, `EuclideanSpace`)**:
  `IsLineThroughOrigin`, `AffineSubspace.isLineThroughOrigin_def`,
  `AffineSubspace.isLineThroughOrigin_iff`,
  `AffineSubspace.isLineThroughOrigin_iff_exists_span_singleton`,
  `radialLine`, `AffineSubspace.mem_radialLine_self`,
  `AffineSubspace.zero_mem_radialLine`, `isLineThroughOrigin_radialLine`,
  `eq_radialLine_of_isLineThroughOrigin`,
  `EuclideanSpace.injOn_inner_of_isLineThroughOrigin`,
  `EuclideanSpace.card_filter_mem_line_le_card_pinnedDotProducts`,
  `EuclideanSpace.mem_radialLine_of_innerEqLine_eq`,
  `AffineSubspace.innerEqHyperplane`, `AffineSubspace.innerEqHyperplane_def`,
  `AffineSubspace.mem_innerEqHyperplane_iff`, `AffineSubspace.innerEqHyperplane_eq_innerEqLine`,
  `AffineSubspace.innerEqHyperplane_nonempty`, `AffineSubspace.direction_innerEqHyperplane`,
  `AffineSubspace.finrank_direction_innerEqHyperplane`.
- **Weighted dot-product graphs, realizations, and copy counts (`namespace SimpleGraph`)**:
  `SimpleGraph.copyCompleteGraphEquivEmbedding`, `SimpleGraph.dotProductEdgeWeights`,
  `SimpleGraph.dotProductEdgeWeights_def`, `SimpleGraph.dotProductEdgeWeights_mk`,
  `SimpleGraph.IsDotProductRealization`, `SimpleGraph.isDotProductRealization_def`,
  `SimpleGraph.isDotProductRealization_iff`, `SimpleGraph.realizedDotProductWeights`,
  `SimpleGraph.mem_realizedDotProductWeights_iff`,
  `SimpleGraph.realizedDotProductWeights_mono`,
  `SimpleGraph.Iso.card_realizedDotProductWeights_eq`,
  `SimpleGraph.card_image_realizedDotProductWeights_equiv`,
  `SimpleGraph.exists_lexOrderEquiv_edgeSet`,
  `SimpleGraph.IsPinnedDotProductRealization`, `SimpleGraph.isPinnedDotProductRealization_def`,
  `SimpleGraph.isPinnedDotProductRealization_iff`,
  `SimpleGraph.realizedPinnedDotProductWeights`,
  `SimpleGraph.mem_realizedPinnedDotProductWeights_iff`,
  `SimpleGraph.realizedPinnedDotProductWeights_mono`,
  `SimpleGraph.realizedPinnedDotProductWeights_subset`,
  `SimpleGraph.Iso.card_realizedPinnedDotProductWeights_eq`,
  `SimpleGraph.labelledDotProductCopyCount`, `SimpleGraph.labelledDotProductCopyCount_def`,
  `SimpleGraph.labelledDotProductCopyCount_eq_natCard`,
  `SimpleGraph.unlabelledDotProductCopyCount`, `SimpleGraph.unlabelledDotProductCopyCount_def`,
  `SimpleGraph.unlabelledDotProductCopyCount_le_labelledDotProductCopyCount`,
  `SimpleGraph.labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount`,
  `SimpleGraph.exists_pathGraph_two_realization_witness`.

## Source correspondence

Corresponds to Section 1.2 (Setting) and Section 2.1–2.3 of `arXiv:2409.09683` (`dpTree3arxiv.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open AffineSubspace SimpleGraph
open scoped InnerProductSpace

/-! ### 1. EuclideanSpace Dot Product and Pinned Dot Product Sets -/


section DotProducts

/-- The inner product on `EuclideanSpace ℝ (Fin d)` equals the `Matrix.dotProduct` of its
coordinate vectors. -/
theorem inner_eq_dotProduct {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    ⟪p, q⟫_ℝ = p.ofLp ⬝ᵥ q.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Explicit coordinate formula for the inner product in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]

/-- The pinned dot product set `\Pi_p(E) := \{⟪p, q⟫_ℝ : q ∈ E\}` for a pin `p` and a finite
point set `E`. -/
noncomputable def pinnedDotProducts {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (E : Finset (EuclideanSpace ℝ (Fin d))) : Finset ℝ := by
  classical exact E.image (fun q ↦ ⟪p, q⟫_ℝ)

@[simp, grind =]
theorem mem_pinnedDotProducts_iff {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (E : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    α ∈ pinnedDotProducts p E ↔ ∃ q ∈ E, ⟪p, q⟫_ℝ = α := by
  classical simp [pinnedDotProducts]

/-- Definitional expansion of `EuclideanSpace.pinnedDotProducts`. -/
theorem pinnedDotProducts_def {d : ℕ} [DecidableEq ℝ] (p : EuclideanSpace ℝ (Fin d))
    (E : Finset (EuclideanSpace ℝ (Fin d))) :
    pinnedDotProducts p E = E.image (fun q ↦ ⟪p, q⟫_ℝ) := by
  ext α
  simp [mem_pinnedDotProducts_iff]

@[simp, grind =]
theorem pinnedDotProducts_empty {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    pinnedDotProducts p (∅ : Finset (EuclideanSpace ℝ (Fin d))) = ∅ := by
  classical simp [pinnedDotProducts_def]

@[simp, grind =]
theorem pinnedDotProducts_singleton {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    pinnedDotProducts p {q} = {⟪p, q⟫_ℝ} := by
  classical simp [pinnedDotProducts_def]

/-- Monotonicity of `pinnedDotProducts` in the point set `E`. -/
@[gcongr]
theorem pinnedDotProducts_mono {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {E₁ E₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : E₁ ⊆ E₂) :
    pinnedDotProducts p E₁ ⊆ pinnedDotProducts p E₂ := by
  classical
  rw [pinnedDotProducts_def, pinnedDotProducts_def]
  exact Finset.image_subset_image h

/-- The pinned dot product set has cardinality at most `E.card`. -/
theorem card_pinnedDotProducts_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (E : Finset (EuclideanSpace ℝ (Fin d))) :
    (pinnedDotProducts p E).card ≤ E.card := by
  classical
  rw [pinnedDotProducts_def]
  exact Finset.card_image_le

/-- If `q ↦ ⟪p, q⟫_ℝ` is injective on `E`, then `pinnedDotProducts p E` has cardinality `E.card`. -/
theorem card_pinnedDotProducts_eq_of_injOn {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {E : Finset (EuclideanSpace ℝ (Fin d))}
    (hinj : Set.InjOn (fun q ↦ ⟪p, q⟫_ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))) :
    (pinnedDotProducts p E).card = E.card := by
  classical
  rw [pinnedDotProducts_def]
  exact Finset.card_image_of_injOn hinj

/-- The set of distinct dot products `\{⟪p, q⟫_ℝ : p ∈ E, q ∈ E\}` determined by a finite point
set `E`. -/
noncomputable def dotProductSet {d : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin d))) : Finset ℝ := by
  classical exact (E ×ˢ E).image (fun pq ↦ ⟪pq.1, pq.2⟫_ℝ)

@[simp, grind =]
theorem mem_dotProductSet_iff {d : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    α ∈ dotProductSet E ↔ ∃ p ∈ E, ∃ q ∈ E, ⟪p, q⟫_ℝ = α := by
  classical
  simp only [dotProductSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨p, q, ⟨hp, hq⟩, h⟩ ↦ ⟨p, hp, q, hq, h⟩,
    fun ⟨p, hp, q, hq, h⟩ ↦ ⟨p, q, ⟨hp, hq⟩, h⟩⟩

/-- Definitional expansion of `EuclideanSpace.dotProductSet`. -/
theorem dotProductSet_def {d : ℕ} [DecidableEq ℝ]
    (E : Finset (EuclideanSpace ℝ (Fin d))) :
    dotProductSet E = (E ×ˢ E).image (fun pq ↦ ⟪pq.1, pq.2⟫_ℝ) := by
  ext α
  simp only [mem_dotProductSet_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨p, q, ⟨hp, hq⟩, h⟩,
    fun ⟨p, q, ⟨hp, hq⟩, h⟩ ↦ ⟨p, hp, q, hq, h⟩⟩

@[simp, grind =]
theorem dotProductSet_empty {d : ℕ} :
    dotProductSet (∅ : Finset (EuclideanSpace ℝ (Fin d))) = ∅ := by
  classical simp [dotProductSet_def]

/-- For `p ∈ E`, the pinned dot product set `pinnedDotProducts p E` is a subset of
`dotProductSet E`. -/
theorem pinnedDotProducts_subset_dotProductSet {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ E) :
    pinnedDotProducts p E ⊆ dotProductSet E := by
  intro α hα
  rw [mem_pinnedDotProducts_iff] at hα
  obtain ⟨q, hq, rfl⟩ := hα
  rw [mem_dotProductSet_iff]
  exact ⟨p, hp, q, hq, rfl⟩

end DotProducts


/-! ### 2. Radial Lines (Lines Through the Origin) and α-Hyperplanes -/


section RadialLines

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Predicate asserting that an affine subspace `ℓ` is a line through the origin, i.e., `0 ∈ ℓ` and
`Module.finrank K ℓ.direction = 1`. -/
def IsLineThroughOrigin (ℓ : AffineSubspace K V) : Prop :=
  (0 : V) ∈ ℓ ∧ Module.finrank K ℓ.direction = 1

/-- Definitional expansion of `IsLineThroughOrigin`. -/
theorem isLineThroughOrigin_def (ℓ : AffineSubspace K V) :
    IsLineThroughOrigin ℓ ↔ (0 : V) ∈ ℓ ∧ Module.finrank K ℓ.direction = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isLineThroughOrigin_iff (ℓ : AffineSubspace K V) :
    IsLineThroughOrigin ℓ ↔ (0 : V) ∈ ℓ ∧ Module.finrank K ℓ.direction = 1 :=
  Iff.rfl

/-- The radial line through the origin and `p`, given by `AffineSubspace.mk' 0 (K ∙ p)`. -/
def radialLine (p : V) : AffineSubspace K V :=
  AffineSubspace.mk' 0 (Submodule.span K {p})

/-- Every point `p` lies on its own `radialLine p`. -/
theorem mem_radialLine_self (p : V) : p ∈ radialLine (K := K) p := by
  rw [radialLine, mem_mk', vsub_eq_sub, sub_zero]
  exact Submodule.subset_span (Set.mem_singleton p)

/-- The origin `0` lies on every `radialLine p`. -/
theorem zero_mem_radialLine (p : V) : (0 : V) ∈ radialLine (K := K) p := by
  rw [radialLine, mem_mk', vsub_eq_sub, sub_zero]
  exact Submodule.zero_mem _

/-- For `p ≠ 0`, `radialLine p` is a line through the origin. -/
theorem isLineThroughOrigin_radialLine {p : V} (hp : p ≠ 0) :
    IsLineThroughOrigin (radialLine (K := K) p) := by
  refine ⟨zero_mem_radialLine p, ?_⟩
  rw [radialLine, direction_mk']
  exact finrank_span_singleton hp

/-- Uniqueness of a line through the origin containing a nonzero point `p`. -/
theorem eq_radialLine_of_isLineThroughOrigin {ℓ : AffineSubspace K V}
    (hℓ : IsLineThroughOrigin ℓ) {p : V} (hp_mem : p ∈ ℓ) (hp_ne : p ≠ 0) :
    ℓ = radialLine (K := K) p := by
  have h0 : (0 : V) ∈ ℓ := hℓ.1
  have hfin : Module.finrank K ℓ.direction = 1 := hℓ.2
  have hrad := isLineThroughOrigin_radialLine (K := K) hp_ne
  exact eq_of_mem_of_finrank_direction_eq_one hfin hrad.2 hp_ne.symm h0 hp_mem
    (zero_mem_radialLine p) (mem_radialLine_self p)

/-- Characterization of `IsLineThroughOrigin`: `ℓ` is a line through the origin if and only if
there exists `v ≠ 0` such that `ℓ = radialLine v` (with `(ℓ : Set V) = (K ∙ v : Set V)`). -/
theorem isLineThroughOrigin_iff_exists_span_singleton (ℓ : AffineSubspace K V) :
    IsLineThroughOrigin ℓ ↔
      ∃ v : V, v ≠ 0 ∧ ℓ = AffineSubspace.mk' 0 (Submodule.span K {v}) ∧
        (ℓ : Set V) = (Submodule.span K {v} : Set V) := by
  constructor
  · intro hℓ
    have hdir : Module.finrank K ℓ.direction = 1 := hℓ.2
    have : Module.Free K ℓ.direction := Module.Free.of_divisionRing K ℓ.direction
    obtain ⟨⟨v, hv_dir⟩, hv_ne, hv_span⟩ :=
      (finrank_eq_one_iff' (K := K) (V := ℓ.direction)).mp hdir
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hv_mem : v ∈ ℓ := by
      have hv' : v +ᵥ (0 : V) ∈ ℓ := vadd_mem_of_mem_direction hv_dir hℓ.1
      simpa using hv'
    have h_eq : ℓ = AffineSubspace.mk' 0 (Submodule.span K {v}) :=
      eq_radialLine_of_isLineThroughOrigin hℓ hv_mem hv0
    refine ⟨v, hv0, h_eq, ?_⟩
    ext x
    rw [SetLike.mem_coe, h_eq, mem_mk', vsub_eq_sub, sub_zero, SetLike.mem_coe]
  · rintro ⟨v, hv0, h_eq, _⟩
    rw [h_eq]
    exact isLineThroughOrigin_radialLine hv0

end RadialLines

section InnerEqHyperplane

/-- The `\alpha`-hyperplane `{v | ⟪a, v⟫_ℝ = c}` in `EuclideanSpace ℝ (Fin d)` with normal `a`
and level `c`. -/
noncomputable def innerEqHyperplane {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {v | ⟪a, v⟫_ℝ = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    change ⟪a, t • (p₁ - p₂) + p₃⟫_ℝ = c
    rw [inner_add_right, inner_smul_right, inner_sub_right, h₁, h₂, h₃]
    ring

/-- Definitional expansion of `AffineSubspace.innerEqHyperplane`. -/
theorem innerEqHyperplane_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (innerEqHyperplane a c : Set (EuclideanSpace ℝ (Fin d))) = {v | ⟪a, v⟫_ℝ = c} :=
  rfl

@[simp, grind =]
theorem mem_innerEqHyperplane_iff {d : ℕ} (a v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    v ∈ innerEqHyperplane a c ↔ ⟪a, v⟫_ℝ = c :=
  Iff.rfl

/-- In dimension `2`, `innerEqHyperplane a c` agrees with `innerEqLine a c`. -/
theorem innerEqHyperplane_eq_innerEqLine (a : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    innerEqHyperplane a c = innerEqLine a c := by
  ext v
  simp [mem_innerEqLine_iff]

/-- For `a ≠ 0`, `innerEqHyperplane a c` is nonempty. -/
theorem innerEqHyperplane_nonempty {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (c : ℝ) :
    (innerEqHyperplane a c : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  refine ⟨(c / ‖a‖ ^ 2) • a, ?_⟩
  rw [SetLike.mem_coe, mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ c (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))

/-- For `a ≠ 0`, the direction of `innerEqHyperplane a c` is `LinearMap.ker (innerSL ℝ a)`. -/
theorem direction_innerEqHyperplane {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (c : ℝ) :
    (innerEqHyperplane a c).direction = LinearMap.ker (innerSL ℝ a).toLinearMap := by
  obtain ⟨p₀, hp₀⟩ := innerEqHyperplane_nonempty ha c
  have hp₀' : p₀ ∈ innerEqHyperplane a c := hp₀
  ext v
  constructor
  · intro hv
    have hv' : v +ᵥ p₀ ∈ innerEqHyperplane a c := vadd_mem_of_mem_direction hv hp₀'
    rw [mem_innerEqHyperplane_iff] at hp₀' hv'
    change ⟪a, v⟫_ℝ = 0
    have hadd : ⟪a, v + p₀⟫_ℝ = c := hv'
    rw [inner_add_right, hp₀'] at hadd
    linarith
  · intro hv
    have hv0 : ⟪a, v⟫_ℝ = 0 := hv
    have hpv : v +ᵥ p₀ ∈ innerEqHyperplane a c := by
      rw [mem_innerEqHyperplane_iff, vadd_eq_add, inner_add_right, hv0, zero_add]
      exact hp₀'
    simpa [vsub_eq_sub] using vsub_mem_direction hpv hp₀'

/-- For `a ≠ 0`, `innerEqHyperplane a c` has direction of finrank `d - 1`. -/
theorem finrank_direction_innerEqHyperplane {d : ℕ} {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) (c : ℝ) :
    Module.finrank ℝ (innerEqHyperplane a c).direction = d - 1 := by
  rw [direction_innerEqHyperplane ha c]
  have htop : LinearMap.range (innerSL ℝ a).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun r ↦ ⟨(r / ‖a‖ ^ 2) • a, by
      change ⟪a, (r / ‖a‖ ^ 2) • a⟫_ℝ = r
      rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ r (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]⟩
  have hker := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ a).toLinearMap
  rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hker
  omega

end InnerEqHyperplane



/-- On any line `ℓ` through the origin containing a nonzero point `x`, the map `y ↦ ⟪x, y⟫_ℝ` is
injective on `ℓ`. -/
theorem injOn_inner_of_isLineThroughOrigin {d : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hℓ : IsLineThroughOrigin ℓ)
    {x : EuclideanSpace ℝ (Fin d)} (hx_mem : x ∈ ℓ) (hx_ne : x ≠ 0) :
    Set.InjOn (fun y ↦ ⟪x, y⟫_ℝ) (ℓ : Set (EuclideanSpace ℝ (Fin d))) := by
  have h_eq : ℓ = radialLine (K := ℝ) x :=
    eq_radialLine_of_isLineThroughOrigin hℓ hx_mem hx_ne
  intro y₁ hy₁ y₂ hy₂ h_inner
  rw [SetLike.mem_coe, h_eq, radialLine, mem_mk', vsub_eq_sub,
    sub_zero, Submodule.mem_span_singleton] at hy₁ hy₂
  obtain ⟨c₁, rfl⟩ := hy₁
  obtain ⟨c₂, rfl⟩ := hy₂
  have hnorm : ⟪x, x⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hx_ne
  have hc : c₁ * ⟪x, x⟫_ℝ = c₂ * ⟪x, x⟫_ℝ := by
    simpa [inner_smul_right, mul_comm] using h_inner
  have hc_eq : c₁ = c₂ := mul_right_cancel₀ hnorm hc
  rw [hc_eq]

/-- For a line `ℓ` through the origin containing a nonzero point `x`, the number of points of `E`
on `ℓ` is at most `(pinnedDotProducts x E).card`. -/
theorem card_filter_mem_line_le_card_pinnedDotProducts {d : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin d)))
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hℓ : IsLineThroughOrigin ℓ)
    {x : EuclideanSpace ℝ (Fin d)} (hx_mem : x ∈ ℓ) (hx_ne : x ≠ 0) :
    (by classical exact (E.filter (· ∈ ℓ)).card) ≤ (pinnedDotProducts x E).card := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := E.filter (· ∈ ℓ)
  have h_inj : Set.InjOn (fun y ↦ ⟪x, y⟫_ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) := by
    refine (injOn_inner_of_isLineThroughOrigin hℓ hx_mem hx_ne).mono ?_
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, S] at hy
    exact hy.2
  have h_sub : pinnedDotProducts x S ⊆ pinnedDotProducts x E :=
    pinnedDotProducts_mono x (Finset.filter_subset _ _)
  calc
    (E.filter (· ∈ ℓ)).card = S.card := rfl
    _ = (pinnedDotProducts x S).card := (card_pinnedDotProducts_eq_of_injOn x h_inj).symm
    _ ≤ (pinnedDotProducts x E).card := Finset.card_le_card h_sub

/-- If two nonzero points `p, q ∈ ℝ²` define equal `α`-lines (`innerEqLine p α = innerEqLine q β`),
then `q` lies on the radial line of `p`. -/
theorem mem_radialLine_of_innerEqLine_eq {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ 0) (hq : q ≠ 0) {α β : ℝ}
    (h : innerEqLine p α = innerEqLine q β) :
    q ∈ radialLine (K := ℝ) p := by
  have hdir : (innerEqLine p α).direction =
      (innerEqLine q β).direction := by
    rw [h]
  rw [direction_innerEqLine hp α,
    direction_innerEqLine hq β] at hdir
  have hnorm_p : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  let w : EuclideanSpace ℝ (Fin 2) := q - (⟪p, q⟫_ℝ / ‖p‖ ^ 2) • p
  have hw_ker_p : w ∈ LinearMap.ker (innerSL ℝ p).toLinearMap := by
    change ⟪p, q - (⟪p, q⟫_ℝ / ‖p‖ ^ 2) • p⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_p, sub_self]
  have hw_ker_q : w ∈ LinearMap.ker (innerSL ℝ q).toLinearMap := hdir ▸ hw_ker_p
  have hwq0 : ⟪q, w⟫_ℝ = 0 := hw_ker_q
  have hwp0 : ⟪p, w⟫_ℝ = 0 := hw_ker_p
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    calc
      ⟪w, w⟫_ℝ = ⟪q - (⟪p, q⟫_ℝ / ‖p‖ ^ 2) • p, w⟫_ℝ := rfl
      _ = ⟪q, w⟫_ℝ - (⟪p, q⟫_ℝ / ‖p‖ ^ 2) * ⟪p, w⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      _ = 0 := by rw [hwq0, hwp0, mul_zero, sub_zero]
  have hw0 : w = 0 := inner_self_eq_zero.mp hw_self
  have hq_eq : q = (⟪p, q⟫_ℝ / ‖p‖ ^ 2) • p := sub_eq_zero.mp hw0
  rw [radialLine, mem_mk', vsub_eq_sub, sub_zero,
    Submodule.mem_span_singleton]
  exact ⟨⟪p, q⟫_ℝ / ‖p‖ ^ 2, hq_eq.symm⟩


/-! ### 3. Weighted Dot-Product Graphs, Realizations, and Copy Counts -/


section DotProductGraph

/-- Copies of a graph `G` in `completeGraph X` correspond bijectively to vertex embeddings
`V ↪ X`. -/
def copyCompleteGraphEquivEmbedding {V : Type*} (G : SimpleGraph V) (X : Type*) :
    Copy G (completeGraph X) ≃ (V ↪ X) where
  toFun c := c.toEmbedding
  invFun f :=
    { toHom :=
        { toFun := f
          map_rel' := fun {_ _} huv ↦ f.injective.ne (G.ne_of_adj huv) }
      injective' := f.injective }
  left_inv c := by ext v; rfl
  right_inv f := by ext v; rfl

@[simp, grind =]
theorem copyCompleteGraphEquivEmbedding_apply {V : Type*} (G : SimpleGraph V) (X : Type*)
    (c : Copy G (completeGraph X)) (v : V) :
    copyCompleteGraphEquivEmbedding G X c v = c v :=
  rfl

@[simp, grind =]
theorem copyCompleteGraphEquivEmbedding_symm_apply {V : Type*} (G : SimpleGraph V) (X : Type*)
    (f : V ↪ X) (v : V) :
    (copyCompleteGraphEquivEmbedding G X).symm f v = f v :=
  rfl

/-- Edge-weight function induced on `G.edgeSet` by a vertex realization
`f : V → EuclideanSpace ℝ (Fin d)`, mapping edge `s(u, v)` to `⟪f u, f v⟫_ℝ`. -/
noncomputable def dotProductEdgeWeights {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (f : V → EuclideanSpace ℝ (Fin d)) : G.edgeSet → ℝ :=
  fun e ↦ Sym2.lift ⟨fun u v ↦ ⟪f u, f v⟫_ℝ, fun u v ↦ real_inner_comm (f v) (f u)⟩ e.1

/-- Definitional expansion of `SimpleGraph.dotProductEdgeWeights`. -/
theorem dotProductEdgeWeights_def {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (f : V → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) :
    dotProductEdgeWeights G f e =
      Sym2.lift ⟨fun u v ↦ ⟪f u, f v⟫_ℝ, fun u v ↦ real_inner_comm (f v) (f u)⟩ e.1 :=
  rfl

@[simp, grind =]
theorem dotProductEdgeWeights_mk {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (f : V → EuclideanSpace ℝ (Fin d)) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    dotProductEdgeWeights G f ⟨s(u, v), h⟩ = ⟪f u, f v⟫_ℝ :=
  rfl

/-- Predicate asserting that `f : V → EuclideanSpace ℝ (Fin d)` is an injective realization of `G`
in `E` realizing the edge-weight vector `w : G.edgeSet → ℝ`. -/
def IsDotProductRealization {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective f ∧ (∀ u, f u ∈ E) ∧ dotProductEdgeWeights G f = w

/-- Definitional expansion of `SimpleGraph.IsDotProductRealization`. -/
theorem isDotProductRealization_def {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d)) :
    IsDotProductRealization G E w f ↔
      Function.Injective f ∧ (∀ u, f u ∈ E) ∧ dotProductEdgeWeights G f = w :=
  Iff.rfl

@[simp, grind =]
theorem isDotProductRealization_iff {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d)) :
    IsDotProductRealization G E w f ↔
      Function.Injective f ∧ (∀ u, f u ∈ E) ∧ dotProductEdgeWeights G f = w :=
  Iff.rfl

/-- The finite set of all edge-weight vectors `w : G.edgeSet → ℝ` realized by copies of `G` in
`E`. -/
noncomputable def realizedDotProductWeights {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) : Finset (G.edgeSet → ℝ) := by
  classical
  exact (Finset.univ : Finset (V ↪ ↥E)).image
    (fun f ↦ dotProductEdgeWeights G (fun u ↦ (f u).1))

@[simp, grind =]
theorem mem_realizedDotProductWeights_iff {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    w ∈ realizedDotProductWeights G E ↔ ∃ f, IsDotProductRealization G E w f := by
  classical
  rw [realizedDotProductWeights]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, isDotProductRealization_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun u ↦ (f u).1, Subtype.val_injective.comp f.injective,
      fun u ↦ (f u).2, rfl⟩
  · rintro ⟨f, h_inj, h_mem, rfl⟩
    refine ⟨⟨fun u ↦ ⟨f u, h_mem u⟩, fun u v h ↦ h_inj (congrArg Subtype.val h)⟩, rfl⟩

/-- Monotonicity of `realizedDotProductWeights` in the point set `E`. -/
@[gcongr]
theorem realizedDotProductWeights_mono {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    {E₁ E₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : E₁ ⊆ E₂) :
    realizedDotProductWeights G E₁ ⊆ realizedDotProductWeights G E₂ := by
  intro w hw
  rw [mem_realizedDotProductWeights_iff] at hw ⊢
  obtain ⟨f, h_inj, h_mem, rfl⟩ := hw
  exact ⟨f, h_inj, fun u ↦ h (h_mem u), rfl⟩

/-- Graph isomorphism preserves the number of realized dot-product weight vectors. -/
theorem Iso.card_realizedDotProductWeights_eq {V W : Type*} [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (E : Finset (EuclideanSpace ℝ (Fin d))) :
    (realizedDotProductWeights G E).card = (realizedDotProductWeights H E).card := by
  classical
  let eEdge : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e x, e.map_mem_edgeSet_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.symm y, e.symm.map_mem_edgeSet_iff.mpr hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext1
        induction x using Sym2.ind with | _ a b
        simp
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext1
        induction y using Sym2.ind with | _ a b
        simp }
  let φ : (G.edgeSet → ℝ) ≃ (H.edgeSet → ℝ) := Equiv.arrowCongr eEdge (Equiv.refl ℝ)
  refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
  · intro w hw
    rw [mem_realizedDotProductWeights_iff] at hw ⊢
    obtain ⟨f, h_inj, h_mem, rfl⟩ := hw
    refine ⟨f ∘ e.symm, h_inj.comp e.symm.injective, fun u ↦ h_mem (e.symm u), ?_⟩
    ext ⟨y, hy⟩
    induction y using Sym2.ind with | _ a b
    simp [φ, eEdge]
  · intro w₁ _ w₂ _ h
    exact φ.injective h
  · intro w hw
    rw [mem_realizedDotProductWeights_iff] at hw
    obtain ⟨g, h_inj, h_mem, rfl⟩ := hw
    refine ⟨φ.symm (dotProductEdgeWeights H g), ?_, φ.apply_symm_apply _⟩
    rw [mem_realizedDotProductWeights_iff]
    refine ⟨g ∘ e, h_inj.comp e.injective, fun u ↦ h_mem (e u), ?_⟩
    ext ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b
    simp [φ, eEdge]

/-- Re-indexing `realizedDotProductWeights G E` as `k`-tuples via any equivalence
`e : Fin k ≃ G.edgeSet` preserves cardinality. -/
theorem card_image_realizedDotProductWeights_equiv {V : Type*} [Fintype V] {d k : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (e : Fin k ≃ G.edgeSet) :
    (by classical exact ((realizedDotProductWeights G E).image (fun w i ↦ w (e i))).card) =
      (realizedDotProductWeights G E).card := by
  classical
  refine Finset.card_image_of_injective _ ?_
  intro w₁ w₂ h
  ext x
  have hx := congrFun h (e.symm x)
  simpa using hx

private def orderedPairOfSym2 {n : ℕ} (s : Sym2 (Fin n)) : Fin n ×ₗ Fin n :=
  Sym2.lift ⟨fun u v ↦ toLex (min u v, max u v), fun u v ↦ by
    simp only [min_comm u v, max_comm u v]⟩ s

private lemma orderedPairOfSym2_injOn_offDiag {n : ℕ} :
    Set.InjOn (orderedPairOfSym2 (n := n)) {s : Sym2 (Fin n) | ¬s.IsDiag} := by
  intro s₁ hs₁ s₂ hs₂ h_eq
  induction s₁ using Sym2.ind with | _ a b
  induction s₂ using Sym2.ind with | _ c d
  have h1 : toLex (min a b, max a b) = toLex (min c d, max c d) := h_eq
  have hmin : min a b = min c d := congrArg (fun p : Fin n ×ₗ Fin n ↦ (ofLex p).1) h1
  have hmax : max a b = max c d := congrArg (fun p : Fin n ×ₗ Fin n ↦ (ofLex p).2) h1
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [min_eq_left hab, min_eq_left hcd] at hmin
    rw [max_eq_right hab, max_eq_right hcd] at hmax
    rw [hmin, hmax]
  · rw [min_eq_left hab, min_eq_right hdc] at hmin
    rw [max_eq_right hab, max_eq_left hdc] at hmax
    rw [hmin, hmax, Sym2.eq_swap]
  · rw [min_eq_right hba, min_eq_left hcd] at hmin
    rw [max_eq_left hba, max_eq_right hcd] at hmax
    rw [hmin, hmax, Sym2.eq_swap]
  · rw [min_eq_right hba, min_eq_right hdc] at hmin
    rw [max_eq_left hba, max_eq_left hdc] at hmax
    rw [hmin, hmax]

/-- For a graph `G` on `Fin (k + 1)` with `k` edges, there exists a canonical equivalence
`Fin k ≃ G.edgeSet` ordered lexicographically by `(min u v, max u v)`. -/
theorem exists_lexOrderEquiv_edgeSet {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (hk : Nat.card G.edgeSet = k) :
    ∃ e : Fin k ≃ G.edgeSet, ∀ i j : Fin k, i ≤ j →
      Sym2.lift ⟨fun u v ↦ toLex (min u v, max u v), fun u v ↦ by
        simp only [min_comm u v, max_comm u v]⟩ (e i : Sym2 (Fin (k + 1))) ≤
      Sym2.lift ⟨fun u v ↦ toLex (min u v, max u v), fun u v ↦ by
        simp only [min_comm u v, max_comm u v]⟩ (e j : Sym2 (Fin (k + 1))) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let pairs : Finset (Fin (k + 1) ×ₗ Fin (k + 1)) :=
    G.edgeFinset.image orderedPairOfSym2
  have h_inj : Set.InjOn (orderedPairOfSym2 (n := k + 1))
      (G.edgeFinset : Set (Sym2 (Fin (k + 1)))) :=
    orderedPairOfSym2_injOn_offDiag.mono fun s hs ↦ G.not_isDiag_of_mem_edgeFinset hs
  have hcard : pairs.card = k := by
    rw [Finset.card_image_of_injOn h_inj, edgeFinset_card, ← Nat.card_eq_fintype_card, hk]
  let ordIso : Fin k ≃o pairs := pairs.orderIsoOfFin hcard
  have h_bij : Set.BijOn orderedPairOfSym2 (G.edgeFinset : Set (Sym2 (Fin (k + 1))))
      (pairs : Set (Fin (k + 1) ×ₗ Fin (k + 1))) :=
    ⟨fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs),
      h_inj,
      fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_image, pairs] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        exact ⟨s, Finset.mem_coe.mpr hs, rfl⟩⟩
  let edgeEquiv : G.edgeSet ≃ pairs :=
    { toFun := fun e ↦ ⟨orderedPairOfSym2 e.1,
        Finset.mem_image_of_mem _ (G.mem_edgeFinset.mpr e.2)⟩
      invFun := fun p ↦
        ⟨(Finset.mem_image.mp p.2).choose,
          G.mem_edgeFinset.mp (Finset.mem_image.mp p.2).choose_spec.1⟩
      left_inv := fun e ↦ Subtype.ext <| h_inj
        (Finset.mem_image.mp (Finset.mem_image_of_mem orderedPairOfSym2
          (G.mem_edgeFinset.mpr e.2))).choose_spec.1
        (G.mem_edgeFinset.mpr e.2)
        (Finset.mem_image.mp (Finset.mem_image_of_mem orderedPairOfSym2
          (G.mem_edgeFinset.mpr e.2))).choose_spec.2
      right_inv := fun p ↦ Subtype.ext (Finset.mem_image.mp p.2).choose_spec.2 }
  refine ⟨ordIso.toEquiv.trans edgeEquiv.symm, fun i j hij ↦ ?_⟩
  have h_ord : (ordIso i : Fin (k + 1) ×ₗ Fin (k + 1)) ≤
      (ordIso j : Fin (k + 1) ×ₗ Fin (k + 1)) := ordIso.monotone hij
  have h_eq : ∀ m : Fin k,
      orderedPairOfSym2 ((edgeEquiv.symm (ordIso m) : G.edgeSet) : Sym2 (Fin (k + 1))) =
        (ordIso m : Fin (k + 1) ×ₗ Fin (k + 1)) := fun m ↦
    congrArg Subtype.val (Equiv.apply_symm_apply edgeEquiv (ordIso m))
  change orderedPairOfSym2 ((edgeEquiv.symm (ordIso i) : G.edgeSet) : Sym2 (Fin (k + 1))) ≤
      orderedPairOfSym2 ((edgeEquiv.symm (ordIso j) : G.edgeSet) : Sym2 (Fin (k + 1)))
  rw [h_eq i, h_eq j]
  exact h_ord

end DotProductGraph

section PinnedRealizations

/-- Predicate asserting that `f : V → EuclideanSpace ℝ (Fin d)` is an injective realization of `G`
sending the distinguished vertex `v` to `x` and all other vertices into `F`, with edge weights
`w`. -/
def IsPinnedDotProductRealization {V : Type*} {d : ℕ} (G : SimpleGraph V) (v : V)
    (x : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective f ∧ f v = x ∧ (∀ u, u ≠ v → f u ∈ F) ∧ dotProductEdgeWeights G f = w

/-- Definitional expansion of `SimpleGraph.IsPinnedDotProductRealization`. -/
theorem isPinnedDotProductRealization_def {V : Type*} {d : ℕ} (G : SimpleGraph V) (v : V)
    (x : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) :
    IsPinnedDotProductRealization G v x F w f ↔
      Function.Injective f ∧ f v = x ∧ (∀ u, u ≠ v → f u ∈ F) ∧ dotProductEdgeWeights G f = w :=
  Iff.rfl

@[simp, grind =]
theorem isPinnedDotProductRealization_iff {V : Type*} {d : ℕ} (G : SimpleGraph V) (v : V)
    (x : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) (f : V → EuclideanSpace ℝ (Fin d)) :
    IsPinnedDotProductRealization G v x F w f ↔
      Function.Injective f ∧ f v = x ∧ (∀ u, u ≠ v → f u ∈ F) ∧ dotProductEdgeWeights G f = w :=
  Iff.rfl

/-- The finite set of edge-weight vectors `w : G.edgeSet → ℝ` realized by copies of `G` pinned at
`v ↦ x` with all other vertices in `F`. -/
noncomputable def realizedPinnedDotProductWeights {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (v : V) (x : EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : Finset (G.edgeSet → ℝ) := by
  classical
  exact (Finset.univ : Finset ({u : V // u ≠ v} ↪ ↥(F.erase x))).image
    (fun g ↦ dotProductEdgeWeights G (fun u ↦ if h : u = v then x else (g ⟨u, h⟩).1))

@[simp, grind =]
theorem mem_realizedPinnedDotProductWeights_iff {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (v : V) (x : EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    w ∈ realizedPinnedDotProductWeights G v x F ↔
      ∃ f, IsPinnedDotProductRealization G v x F w f := by
  classical
  rw [realizedPinnedDotProductWeights]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, isPinnedDotProductRealization_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun u ↦ if h : u = v then x else (g ⟨u, h⟩).1, ?_, ?_, ?_, rfl⟩
    · intro u₁ u₂ h_eq
      by_cases h₁ : u₁ = v <;> by_cases h₂ : u₂ = v
      · exact h₁.trans h₂.symm
      · exfalso
        have hmem := (g ⟨u₂, h₂⟩).2
        simp only [Finset.mem_erase] at hmem
        simp only [h₁, h₂, ↓reduceDIte] at h_eq
        exact hmem.1 h_eq.symm
      · exfalso
        have hmem := (g ⟨u₁, h₁⟩).2
        simp only [Finset.mem_erase] at hmem
        simp only [h₁, h₂, ↓reduceDIte] at h_eq
        exact hmem.1 h_eq
      · simp only [h₁, h₂, ↓reduceDIte] at h_eq
        have h_sub := g.injective (Subtype.ext h_eq)
        exact congrArg Subtype.val h_sub
    · simp
    · intro u hu
      simp only [hu, ↓reduceDIte]
      exact Finset.mem_of_mem_erase (g ⟨u, hu⟩).2
  · rintro ⟨f, h_inj, h_fv, h_mem, rfl⟩
    let g : {u : V // u ≠ v} ↪ ↥(F.erase x) :=
      { toFun := fun u ↦ ⟨f u.1, Finset.mem_erase.mpr
          ⟨fun hx ↦ u.2 (h_inj (hx.trans h_fv.symm)), h_mem u.1 u.2⟩⟩
        inj' := fun u₁ u₂ h_eq ↦ Subtype.ext (h_inj (congrArg Subtype.val h_eq)) }
    refine ⟨g, ?_⟩
    congr 1
    funext u
    by_cases hu : u = v
    · subst hu; simp [h_fv]
    · simp only [hu, ↓reduceDIte]; rfl

/-- Monotonicity of `realizedPinnedDotProductWeights` in the target set `F`. -/
@[gcongr]
theorem realizedPinnedDotProductWeights_mono {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (v : V) (x : EuclideanSpace ℝ (Fin d))
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : F₁ ⊆ F₂) :
    realizedPinnedDotProductWeights G v x F₁ ⊆
      realizedPinnedDotProductWeights G v x F₂ := by
  intro w hw
  rw [mem_realizedPinnedDotProductWeights_iff] at hw ⊢
  obtain ⟨f, h_inj, h_fv, h_mem, rfl⟩ := hw
  exact ⟨f, h_inj, h_fv, fun u hu ↦ h (h_mem u hu), rfl⟩

/-- When `x ∈ E`, any pinned realization in `E` is an unpinned realization in `E`. -/
theorem realizedPinnedDotProductWeights_subset {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (v : V) {x : EuclideanSpace ℝ (Fin d)}
    {E : Finset (EuclideanSpace ℝ (Fin d))} (hx : x ∈ E) :
    realizedPinnedDotProductWeights G v x E ⊆ realizedDotProductWeights G E := by
  intro w hw
  rw [mem_realizedPinnedDotProductWeights_iff] at hw
  rw [mem_realizedDotProductWeights_iff]
  obtain ⟨f, h_inj, h_fv, h_mem, rfl⟩ := hw
  refine ⟨f, h_inj, fun u ↦ ?_, rfl⟩
  by_cases hu : u = v
  · subst hu; simpa [h_fv] using hx
  · exact h_mem u hu

/-- Rooted graph isomorphism preserves `realizedPinnedDotProductWeights` cardinality. -/
theorem Iso.card_realizedPinnedDotProductWeights_eq {V W : Type*} [Fintype V] [Fintype W]
    {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} {v' : W} (hv : e v = v') (x : EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    (realizedPinnedDotProductWeights G v x F).card =
      (realizedPinnedDotProductWeights H v' x F).card := by
  classical
  let eEdge : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e x, e.map_mem_edgeSet_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.symm y, e.symm.map_mem_edgeSet_iff.mpr hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext1
        induction x using Sym2.ind with | _ a b
        simp
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext1
        induction y using Sym2.ind with | _ a b
        simp }
  let φ : (G.edgeSet → ℝ) ≃ (H.edgeSet → ℝ) := Equiv.arrowCongr eEdge (Equiv.refl ℝ)
  refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
  · intro w hw
    rw [mem_realizedPinnedDotProductWeights_iff] at hw ⊢
    obtain ⟨f, h_inj, h_fv, h_mem, rfl⟩ := hw
    refine ⟨f ∘ e.symm, h_inj.comp e.symm.injective, ?_, fun u hu ↦ ?_, ?_⟩
    · simp [← hv, h_fv]
    · exact h_mem (e.symm u) fun h_eq ↦ hu (by rw [← hv, ← h_eq, e.apply_symm_apply])
    · ext ⟨y, hy⟩
      induction y using Sym2.ind with | _ a b
      simp [φ, eEdge]
  · intro w₁ _ w₂ _ h
    exact φ.injective h
  · intro w hw
    rw [mem_realizedPinnedDotProductWeights_iff] at hw
    obtain ⟨g, h_inj, h_gv, h_mem, rfl⟩ := hw
    refine ⟨φ.symm (dotProductEdgeWeights H g), ?_, φ.apply_symm_apply _⟩
    rw [mem_realizedPinnedDotProductWeights_iff]
    refine ⟨g ∘ e, h_inj.comp e.injective, ?_, fun u hu ↦ ?_, ?_⟩
    · simp [hv, h_gv]
    · exact h_mem (e u) fun h_eq ↦ hu (e.injective (h_eq.trans hv.symm))
    · ext ⟨x, hx⟩
      induction x using Sym2.ind with | _ a b
      simp [φ, eEdge]

end PinnedRealizations

section CopyCounts

/-- Number of labelled copies of `G` in `G_E = completeGraph ↥E` with dot-product edge weights
`w`, i.e., embeddings `f : V ↪ ↥E` satisfying `dotProductEdgeWeights G (Subtype.val ∘ f) = w`. -/
noncomputable def labelledDotProductCopyCount {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V ↪ ↥E)).filter
    fun (f : V ↪ ↥E) ↦ dotProductEdgeWeights G (fun u ↦ (f u).1) = w).card

/-- Definitional expansion of `SimpleGraph.labelledDotProductCopyCount`. -/
theorem labelledDotProductCopyCount_def {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ)
    [DecidablePred fun f : V ↪ ↥E ↦ dotProductEdgeWeights G (fun u ↦ (f u).1) = w] :
    labelledDotProductCopyCount G E w =
      ((Finset.univ : Finset (V ↪ ↥E)).filter
        fun (f : V ↪ ↥E) ↦ dotProductEdgeWeights G (fun u ↦ (f u).1) = w).card := by
  unfold labelledDotProductCopyCount
  congr 1
  ext f
  simp

/-- `labelledDotProductCopyCount` equals `Nat.card` of dot-product realizations of `w` in `E`. -/
theorem labelledDotProductCopyCount_eq_natCard {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    labelledDotProductCopyCount G E w =
      Nat.card {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} := by
  classical
  rw [labelledDotProductCopyCount_def]
  let e : {f : V ↪ ↥E // dotProductEdgeWeights G (fun u ↦ (f u).1) = w} ≃
      {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun u ↦ (f u).1,
        Subtype.val_injective.comp f.injective, fun u ↦ (f u).2, hf⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨⟨fun u ↦ ⟨f u, hf.2.1 u⟩,
        fun u₁ u₂ h ↦ hf.1 (congrArg Subtype.val h)⟩, hf.2.2⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext u; rfl
      right_inv := fun ⟨f, _⟩ ↦ by ext u; rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of unlabelled copies of `G` in `G_E = completeGraph ↥E` realizing dot-product edge
weights `w`, i.e., subgraphs `H : (completeGraph ↥E).Subgraph` admitting a graph isomorphism
`φ : G ≃g H.coe` with `dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w`. -/
noncomputable def unlabelledDotProductCopyCount {V : Type*} {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (completeGraph ↥E).Subgraph).filter
    fun (H : (completeGraph ↥E).Subgraph) ↦ ∃ φ : G ≃g H.coe,
      dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w).card

/-- Definitional expansion of `SimpleGraph.unlabelledDotProductCopyCount`. -/
theorem unlabelledDotProductCopyCount_def {V : Type*} {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ)
    [DecidablePred fun H : (completeGraph ↥E).Subgraph ↦
      ∃ φ : G ≃g H.coe, dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w] :
    unlabelledDotProductCopyCount G E w =
      ((Finset.univ : Finset (completeGraph ↥E).Subgraph).filter
        fun (H : (completeGraph ↥E).Subgraph) ↦ ∃ φ : G ≃g H.coe,
          dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w).card := by
  unfold unlabelledDotProductCopyCount
  congr 1
  ext H
  simp

private noncomputable def embeddingToSubgraph {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (f : V ↪ ↥E) : (completeGraph ↥E).Subgraph :=
  ((copyCompleteGraphEquivEmbedding G ↥E).symm f).toSubgraph

private lemma embeddingToSubgraph_verts {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (f : V ↪ ↥E) :
    (embeddingToSubgraph G E f).verts = Set.range f := by
  change (Subgraph.map ((copyCompleteGraphEquivEmbedding G ↥E).symm f).toHom ⊤).verts = Set.range f
  ext x
  simp

private lemma unlabelledFinset_eq_image_labelledFinset {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    (by classical exact (Finset.univ : Finset (completeGraph ↥E).Subgraph).filter fun H ↦
      ∃ φ : G ≃g H.coe, dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w) =
    (by classical exact ((Finset.univ : Finset (V ↪ ↥E)).filter fun f ↦
      dotProductEdgeWeights G (fun u ↦ (f u).1) = w).image (embeddingToSubgraph G E)) := by
  classical
  ext H
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨φ, hφ⟩
    let f : V ↪ ↥E :=
      { toFun := fun u ↦ (φ u).1
        inj' := Subtype.val_injective.comp φ.injective }
    refine ⟨f, hφ, Subgraph.ext ?_ ?_⟩
    · ext x
      simp only [embeddingToSubgraph_verts, Set.mem_range, f]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (φ u).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
    · ext x y
      change (Subgraph.map ((copyCompleteGraphEquivEmbedding G ↥E).symm f).toHom ⊤).Adj x y ↔
        H.Adj x y
      simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.map_apply]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact (φ.map_rel_iff).mpr hab
      · intro hxy
        have hx : x ∈ H.verts := H.edge_vert hxy
        have hy : y ∈ H.verts := H.edge_vert (H.adj_symm hxy)
        refine ⟨φ.symm ⟨x, hx⟩, φ.symm ⟨y, hy⟩, ?_, ?_, ?_⟩
        · exact (φ.symm.map_rel_iff).mpr hxy.coe
        · simp [f]
        · simp [f]
  · rintro ⟨f, hf, rfl⟩
    let c := (copyCompleteGraphEquivEmbedding G ↥E).symm f
    refine ⟨c.isoToSubgraph, ?_⟩
    convert hf using 2
    funext u
    rfl

/-- The number of unlabelled copies of `G` in `E` realizing `w` is at most the number of labelled
copies. -/
theorem unlabelledDotProductCopyCount_le_labelledDotProductCopyCount {V : Type*} [Fintype V]
    {d : ℕ} (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d)))
    (w : G.edgeSet → ℝ) :
    unlabelledDotProductCopyCount G E w ≤ labelledDotProductCopyCount G E w := by
  classical
  rw [unlabelledDotProductCopyCount_def, labelledDotProductCopyCount_def,
    unlabelledFinset_eq_image_labelledFinset]
  exact Finset.card_image_le

/-- The number of labelled copies of `G` in `E` realizing `w` is at most `(Fintype.card V)!` times
the number of unlabelled copies. -/
theorem labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount
    {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    labelledDotProductCopyCount G E w ≤
      (Fintype.card V).factorial * unlabelledDotProductCopyCount G E w := by
  classical
  rw [unlabelledDotProductCopyCount_def, labelledDotProductCopyCount_def]
  let S_lab := (Finset.univ : Finset (V ↪ ↥E)).filter
    fun (f : V ↪ ↥E) ↦ dotProductEdgeWeights G (fun u ↦ (f u).1) = w
  let S_unlab := (Finset.univ : Finset (completeGraph ↥E).Subgraph).filter
    fun (H : (completeGraph ↥E).Subgraph) ↦ ∃ φ : G ≃g H.coe,
      dotProductEdgeWeights G (fun u ↦ (φ u).1.1) = w
  have h_maps : ∀ f ∈ S_lab, embeddingToSubgraph G E f ∈ S_unlab := by
    intro f hf
    rw [show S_unlab = S_lab.image (embeddingToSubgraph G E) from
      unlabelledFinset_eq_image_labelledFinset G E w]
    exact Finset.mem_image_of_mem _ hf
  rw [Finset.card_eq_sum_card_fiberwise h_maps]
  have h_fiber : ∀ H ∈ S_unlab,
      (S_lab.filter fun f ↦ embeddingToSubgraph G E f = H).card ≤ (Fintype.card V).factorial := by
    intro H _
    let F := S_lab.filter fun f ↦ embeddingToSubgraph G E f = H
    by_cases hne : F.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      have hf₀_sub : embeddingToSubgraph G E f₀ = H := (Finset.mem_filter.mp hf₀).2
      have h_perm_of : ∀ f ∈ F, ∃ σ : Equiv.Perm V, ∀ u, f₀ (σ u) = f u := by
        intro f hf
        have hf_sub : embeddingToSubgraph G E f = H := (Finset.mem_filter.mp hf).2
        have h_range : Set.range f = Set.range f₀ := by
          rw [← embeddingToSubgraph_verts G E f, ← embeddingToSubgraph_verts G E f₀,
            hf_sub, hf₀_sub]
        have h_exists : ∀ u : V, ∃ v : V, f₀ v = f u := fun u ↦ by
          have hu : f u ∈ Set.range f₀ := h_range ▸ Set.mem_range_self u
          exact hu
        let σfun : V → V := fun u ↦ (h_exists u).choose
        have hσ_spec : ∀ u, f₀ (σfun u) = f u := fun u ↦ (h_exists u).choose_spec
        have hσ_inj : Function.Injective σfun := by
          intro u₁ u₂ h_eq
          have : f u₁ = f u₂ := by rw [← hσ_spec u₁, ← hσ_spec u₂, h_eq]
          exact f.injective this
        have hσ_bij : Function.Bijective σfun :=
          (Fintype.bijective_iff_injective_and_card σfun).mpr ⟨hσ_inj, rfl⟩
        exact ⟨Equiv.ofBijective σfun hσ_bij, hσ_spec⟩
      let toPerm : F → Equiv.Perm V := fun ⟨f, hf⟩ ↦ (h_perm_of f hf).choose
      have h_toPerm_inj : Function.Injective toPerm := by
        rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h_eq
        ext u
        have h₁ := (h_perm_of f₁ hf₁).choose_spec u
        have h₂ := (h_perm_of f₂ hf₂).choose_spec u
        have hσ : toPerm ⟨f₁, hf₁⟩ = toPerm ⟨f₂, hf₂⟩ := h_eq
        change f₀ (toPerm ⟨f₁, hf₁⟩ u) = f₁ u at h₁
        change f₀ (toPerm ⟨f₂, hf₂⟩ u) = f₂ u at h₂
        rw [← h₁, ← h₂, hσ]
      calc
        F.card = Fintype.card F := (Fintype.card_coe F).symm
        _ ≤ Fintype.card (Equiv.Perm V) := Fintype.card_le_of_injective toPerm h_toPerm_inj
        _ = (Fintype.card V).factorial := Fintype.card_perm
    · change F.card ≤ (Fintype.card V).factorial
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc
    ∑ H ∈ S_unlab, (S_lab.filter fun f ↦ embeddingToSubgraph G E f = H).card
        ≤ ∑ _H ∈ S_unlab, (Fintype.card V).factorial := Finset.sum_le_sum h_fiber
    _ = S_unlab.card * (Fintype.card V).factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ = (Fintype.card V).factorial * S_unlab.card := mul_comm _ _

/-- Concrete sanity-check witness on `pathGraph 2` in `ℝ²`: the orthogonal basis set
`{(1, 0), (0, 1)}` realizes a unique dot-product weight `0` with `2` labelled copies and `1`
unlabelled copy. -/
theorem exists_pathGraph_two_realization_witness :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (pathGraph 2).edgeSet → ℝ),
      E.card = 2 ∧
      realizedDotProductWeights (pathGraph 2) E = {w} ∧
      labelledDotProductCopyCount (pathGraph 2) E w = 2 ∧
      unlabelledDotProductCopyCount (pathGraph 2) E w = 1 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he_ne : e₀ ≠ e₁ := by
    intro h
    have h0 : e₀ 0 = e₁ 0 := congrArg (fun x ↦ x 0) h
    norm_num [e₀, e₁] at h0
  have he_inner : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [inner_fin_two]
    norm_num [e₀, e₁]
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
  let w : (pathGraph 2).edgeSet → ℝ := fun _ ↦ 0
  have hE_card : E.card = 2 := Finset.card_pair he_ne
  have hadj01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hf_weight : ∀ f : Fin 2 ↪ ↥E,
      dotProductEdgeWeights (pathGraph 2) (fun u ↦ (f u).1) = w := by
    intro f
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ a b
    have hab : a ≠ b := (pathGraph 2).ne_of_adj he
    have ha : (f a).1 = e₀ ∨ (f a).1 = e₁ := by
      have ha_mem : (f a).1 ∈ ({e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))) := (f a).2
      exact Finset.mem_insert.mp ha_mem |>.imp id Finset.mem_singleton.mp
    have hb : (f b).1 = e₀ ∨ (f b).1 = e₁ := by
      have hb_mem : (f b).1 ∈ ({e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))) := (f b).2
      exact Finset.mem_insert.mp hb_mem |>.imp id Finset.mem_singleton.mp
    have hfab : (f a).1 ≠ (f b).1 := Subtype.val_injective.ne (f.injective.ne hab)
    rw [dotProductEdgeWeights_mk]
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · exact absurd (ha0.trans hb0.symm) hfab
    · rw [ha0, hb1, he_inner]
    · rw [ha1, hb0, real_inner_comm, he_inner]
    · exact absurd (ha1.trans hb1.symm) hfab
  have h_realized : realizedDotProductWeights (pathGraph 2) E = {w} := by
    ext u
    rw [mem_realizedDotProductWeights_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨f, h_inj, h_mem, rfl⟩
      let f_emb : Fin 2 ↪ ↥E :=
        ⟨fun i ↦ ⟨f i, h_mem i⟩, fun i j h ↦ h_inj (congrArg Subtype.val h)⟩
      exact hf_weight f_emb
    · rintro rfl
      let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [f, he_ne.symm]
      · intro i
        fin_cases i <;> simp [f, E]
      · let f_emb : Fin 2 ↪ ↥E :=
          ⟨fun i ↦ ⟨f i, by fin_cases i <;> simp [f, E]⟩,
            fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, he_ne.symm]⟩
        exact hf_weight f_emb
  let eE : ↥E ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = e₀ then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨e₀, by simp [E]⟩ else ⟨e₁, by simp [E]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, E] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [he_ne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [he_ne.symm] }
  have h_lab : labelledDotProductCopyCount (pathGraph 2) E w = 2 := by
    rw [labelledDotProductCopyCount_def]
    have h_filt : ((Finset.univ : Finset (Fin 2 ↪ ↥E)).filter
        fun (f : Fin 2 ↪ ↥E) ↦ dotProductEdgeWeights (pathGraph 2) (fun u ↦ (f u).1) = w) =
        Finset.univ := by
      ext f
      simp [hf_weight f]
    rw [h_filt, Finset.card_univ]
    have eEquiv : (Fin 2 ↪ ↥E) ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun f ↦
          let g : Fin 2 → Fin 2 := fun i ↦ eE (f i)
          Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
            ⟨eE.injective.comp f.injective, rfl⟩)
        invFun := fun σ ↦ σ.toEmbedding.trans eE.symm.toEmbedding
        left_inv := fun f ↦ by
          ext i
          simp
        right_inv := fun σ ↦ by
          ext i
          simp }
    rw [Fintype.card_congr eEquiv, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have h_unlab : unlabelledDotProductCopyCount (pathGraph 2) E w = 1 := by
    rw [unlabelledDotProductCopyCount_def]
    have h_top : (⊤ : (completeGraph ↥E).Subgraph) ∈
        (Finset.univ : Finset (completeGraph ↥E).Subgraph).filter
          fun (H : (completeGraph ↥E).Subgraph) ↦ ∃ φ : pathGraph 2 ≃g H.coe,
            dotProductEdgeWeights (pathGraph 2) (fun u ↦ (φ u).1.1) = w := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let f₀ : Fin 2 ↪ ↥E := eE.symm.toEmbedding
      let φ : pathGraph 2 ≃g (⊤ : (completeGraph ↥E).Subgraph).coe :=
        { toFun := fun i ↦ ⟨f₀ i, trivial⟩
          invFun := fun x ↦ eE x.1
          left_inv := fun i ↦ eE.apply_symm_apply i
          right_inv := fun x ↦ Subtype.ext (eE.symm_apply_apply x.1)
          map_rel_iff' := fun {a b} ↦ by
            rw [pathGraph_two_eq_top]
            simp [f₀] }
      refine ⟨φ, ?_⟩
      simpa [φ, f₀] using hf_weight f₀
    have h_uniq : ∀ H : (completeGraph ↥E).Subgraph,
        (∃ φ : pathGraph 2 ≃g H.coe,
          dotProductEdgeWeights (pathGraph 2) (fun u ↦ (φ u).1.1) = w) →
        H = ⊤ := by
      rintro H ⟨φ, _⟩
      have hverts : H.verts = Set.univ := by
        have h_card : Fintype.card H.verts = 2 := by
          trans Fintype.card (Fin 2)
          · exact Fintype.card_congr φ.toEquiv.symm
          · exact Fintype.card_fin 2
        have h_E : Fintype.card (↥E) = 2 := by simpa using hE_card
        exact (Set.eq_univ_iff_forall).mpr fun x ↦ by
          by_contra hx
          have h_le : Fintype.card H.verts < Fintype.card (↥E) := by
            have h_fin_lt : H.verts.toFinset.card < (Finset.univ : Finset ↥E).card :=
              Finset.card_lt_card (by
                rw [Finset.ssubset_iff_subset_ne]
                exact ⟨Finset.subset_univ _, fun h_eq ↦ hx (by
                  have := Finset.ext_iff.mp h_eq x
                  simpa using this)⟩)
            simpa [Set.toFinset_card] using h_fin_lt
          omega
      ext x y
      · simp [hverts]
      · simp only [Subgraph.top_adj, completeGraph_eq_top, top_adj]
        constructor
        · intro hxy; exact (H.adj_sub hxy).ne
        · intro hxy
          have hx_mem : x ∈ H.verts := hverts ▸ Set.mem_univ x
          have hy_mem : y ∈ H.verts := hverts ▸ Set.mem_univ y
          let a := φ.symm ⟨x, hx_mem⟩
          let b := φ.symm ⟨y, hy_mem⟩
          have hab : a ≠ b := fun h ↦ hxy (by
            have h1 := congrArg (fun t ↦ (φ t : ↥E)) h
            simpa [a, b] using h1)
          have hadj_ab : (pathGraph 2).Adj a b := by
            rw [pathGraph_two_eq_top, top_adj]
            exact hab
          have hadj_H : H.coe.Adj (φ a) (φ b) := (φ.map_rel_iff).mpr hadj_ab
          simpa [a, b] using hadj_H
    have h_eq : ((Finset.univ : Finset (completeGraph ↥E).Subgraph).filter
        fun (H : (completeGraph ↥E).Subgraph) ↦ ∃ φ : pathGraph 2 ≃g H.coe,
          dotProductEdgeWeights (pathGraph 2) (fun u ↦ (φ u).1.1) = w) = {⊤} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨h_uniq H, fun hH ↦ hH ▸ by simpa using h_top⟩
    rw [h_eq, Finset.card_singleton]
  exact ⟨E, w, hE_card, h_realized, h_lab, h_unlab⟩

end CopyCounts


end Papers.arxiv_2409_09683
