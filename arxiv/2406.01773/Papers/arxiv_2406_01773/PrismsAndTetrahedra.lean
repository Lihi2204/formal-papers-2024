module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.SimplePolytopes3DApplications
public import Papers.arxiv_2406_01773.TetrahedraLowerBound

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
import PaperLib.Geometry.Convex.Zonotope
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Triangular Prisms and Tetrahedra: Section 5 Ten-Normals Lower Bounds

Formalization of Proposition `\label{PropTetrPrism}` (`ConcNormals.tex`, lines 855–871) of
Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01773.IsTriangularPrism`: nondegenerate triangular prism in $\mathbb{R}^3$.
- `Papers.arxiv_2406_01773.isSimplePolytope_of_isTriangularPrism`: every triangular prism is a
  3-dimensional simple convex polytope with nonempty interior and 6 extreme points.
- `Papers.arxiv_2406_01773.rightTriangularPrism`,
  `Papers.arxiv_2406_01773.rightTriangularPrism_isSimplePolytope`,
  `Papers.arxiv_2406_01773.rightTriangularPrism_witness`: explicit simple right prism witness.
- `Papers.arxiv_2406_01773.maxNormalCount_triangularPrism_ge_ten`:
  Proposition `\label{PropTetrPrism}`(1) ($10 \le \mathcal{N}(P)$ for any triangular prism).
- `Papers.arxiv_2406_01773.maxNormalCount_tetrahedron_ge_ten`,
  `Papers.arxiv_2406_01773.maxNormalCount_tetrahedron_ge_ten_dual`,
  `Papers.arxiv_2406_01773.maxNormalCount_isSimplex_ge_ten`:
  Proposition `\label{PropTetrPrism}`(2) ($10 \le \mathcal{N}(P)$ for any tetrahedron via both
  the planar angle-counting proof (a) and the dual outer-normal-fan midpoint hemisphere proof (b)).

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Lines 855–864 (`\label{PropTetrPrism}`(1)): `IsTriangularPrism`,
  `isSimplePolytope_of_isTriangularPrism`, `maxNormalCount_triangularPrism_ge_ten`,
  `rightTriangularPrism_witness`.
- Lines 865–871 (`\label{PropTetrPrism}`(2)(a)–(b)): `maxNormalCount_tetrahedron_ge_ten`,
  `maxNormalCount_tetrahedron_ge_ten_dual`, `maxNormalCount_isSimplex_ge_ten`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real InnerProductGeometry PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section TriangularPrismGeometry

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A nondegenerate **triangular prism** in $\mathbb{R}^3$ (`ConcNormals.tex`, lines 856 and
862–864): the convex hull of a triangle `{b 0, b 1, b 2}` and its translate `{b 0 + h, b 1 + h,
b 2 + h}` along a vector `h` affinely independent of the base plane. -/
def IsTriangularPrism (P : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3)),
    AffineIndependent ℝ ![b 0, b 1, b 2, b 0 + h] ∧
      P = convexHull ℝ (Set.range b ∪ Set.range (fun i ↦ b i + h))

/-- Definitional unfolding of `IsTriangularPrism`. -/
theorem isTriangularPrism_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    IsTriangularPrism P ↔
      ∃ (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3)),
        AffineIndependent ℝ ![b 0, b 1, b 2, b 0 + h] ∧
          P = convexHull ℝ (Set.range b ∪ Set.range (fun i ↦ b i + h)) := by
  rfl

private def stdPrism : Set E3 :=
  {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1}

private def stdPrismVerts : Fin 6 → E3
  | 0 => vec3 0 0 0
  | 1 => vec3 1 0 0
  | 2 => vec3 0 1 0
  | 3 => vec3 0 0 1
  | 4 => vec3 1 0 1
  | 5 => vec3 0 1 1

private lemma convex_stdPrism : Convex ℝ stdPrism := fun x hx y hy a b ha hb hab ↦ by
  simp only [stdPrism, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
    by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2.1, hy.2.2.2.1],
    by nlinarith [hx.2.2.2.2, hy.2.2.2.2]⟩

private lemma stdPrism_eq_convexHull : stdPrism = convexHull ℝ (Set.range stdPrismVerts) := by
  refine Subset.antisymm (fun q hq ↦ ?_) (convexHull_min ?_ convex_stdPrism)
  · obtain ⟨hq0, hq1, hq01, hq2, hq21⟩ := hq
    let w : Fin 6 → ℝ :=
      ![(1 - q 0 - q 1) * (1 - q 2), q 0 * (1 - q 2), q 1 * (1 - q 2),
        (1 - q 0 - q 1) * q 2, q 0 * q 2, q 1 * q 2]
    have hw_nn : ∀ i : Fin 6, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> nlinarith
    have hw_sum : ∑ i : Fin 6, w i = 1 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      ring
    have hw_pt : ∑ i : Fin 6, w i • stdPrismVerts i = q := by
      ext k; fin_cases k <;>
        simp [Fin.sum_univ_succ, w, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
          vec3_apply_two] <;> ring
    rw [← hw_pt]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      simp [stdPrism, stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two]

private lemma isPolytope_stdPrism : Convex.IsPolytope stdPrism := by
  have hr : Set.range stdPrismVerts =
      ((Finset.image stdPrismVerts Finset.univ : Finset E3) : Set E3) := by
    simp [Finset.coe_image]
  rw [stdPrism_eq_convexHull, hr]
  exact Convex.isPolytope_convexHull_finset _

private lemma interior_stdPrism_nonempty : (interior stdPrism).Nonempty := by
  let S : Set E3 := {q | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1 ∧ 0 < q 2 ∧ q 2 < 1}
  have hc0 : Continuous fun z : E3 ↦ z 0 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hc1 : Continuous fun z : E3 ↦ z 1 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hc2 : Continuous fun z : E3 ↦ z 2 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const hc0).inter <|
      (isOpen_lt continuous_const hc1).inter <|
        (isOpen_lt (hc0.add hc1) continuous_const).inter <|
          (isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const)
  have hS_sub : S ⊆ stdPrism := fun q hq ↦
    ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.1.le, hq.2.2.2.2.le⟩
  refine ⟨vec3 (1 / 4) (1 / 4) (1 / 2), interior_maximal hS_sub hS_open ?_⟩
  simp [S, vec3_apply_zero, vec3_apply_one, vec3_apply_two]; norm_num

private lemma finrank_vectorSpan_stdPrism : Module.finrank ℝ (vectorSpan ℝ stdPrism) = 3 := by
  have htop : affineSpan ℝ stdPrism = ⊤ :=
    top_le_iff.mp ((isOpen_interior.affineSpan_eq_top interior_stdPrism_nonempty) ▸
      affineSpan_mono ℝ interior_subset)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private lemma eq_zero_of_convex_eq_zero {t s x y : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t * x + s * y = 0) : x = 0 ∧ y = 0 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma eq_one_of_convex_eq_one {t s x y : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (h : t * x + s * y = 1) : x = 1 ∧ y = 1 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma stdPrism_extremePoints_eq : stdPrism.extremePoints ℝ = Set.range stdPrismVerts := by
  refine Subset.antisymm (stdPrism_eq_convexHull ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩,
    fun a ha b hb ⟨t, s, ht, hs, hts, hcomb⟩ ↦ ?_⟩
  have ha0 := ha.1; have ha1 := ha.2.1; have ha01 := ha.2.2.1
  have ha2 := ha.2.2.2.1; have ha21 := ha.2.2.2.2
  have hb0 := hb.1; have hb1 := hb.2.1; have hb01 := hb.2.2.1
  have hb2 := hb.2.2.2.1; have hb21 := hb.2.2.2.2
  have hc0 : t * a 0 + s * b 0 = (stdPrismVerts i) 0 := by
    simpa [smul_eq_mul] using congrArg (fun v : E3 ↦ v 0) hcomb
  have hc1 : t * a 1 + s * b 1 = (stdPrismVerts i) 1 := by
    simpa [smul_eq_mul] using congrArg (fun v : E3 ↦ v 1) hcomb
  have hc2 : t * a 2 + s * b 2 = (stdPrismVerts i) 2 := by
    simpa [smul_eq_mul] using congrArg (fun v : E3 ↦ v 2) hcomb
  fin_cases i <;>
    simp only [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hc0 hc1 hc2
  · obtain ⟨ha_0, _⟩ := eq_zero_of_convex_eq_zero ht hs ha0 hb0 hc0
    obtain ⟨ha_1, _⟩ := eq_zero_of_convex_eq_zero ht hs ha1 hb1 hc1
    obtain ⟨ha_2, _⟩ := eq_zero_of_convex_eq_zero ht hs ha2 hb2 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]
  · obtain ⟨ha_0, _⟩ := eq_one_of_convex_eq_one ht hs hts (by linarith) (by linarith) hc0
    obtain ⟨ha_1, _⟩ := eq_zero_of_convex_eq_zero ht hs ha1 hb1 hc1
    obtain ⟨ha_2, _⟩ := eq_zero_of_convex_eq_zero ht hs ha2 hb2 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]
  · obtain ⟨ha_0, _⟩ := eq_zero_of_convex_eq_zero ht hs ha0 hb0 hc0
    obtain ⟨ha_1, _⟩ := eq_one_of_convex_eq_one ht hs hts (by linarith) (by linarith) hc1
    obtain ⟨ha_2, _⟩ := eq_zero_of_convex_eq_zero ht hs ha2 hb2 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]
  · obtain ⟨ha_0, _⟩ := eq_zero_of_convex_eq_zero ht hs ha0 hb0 hc0
    obtain ⟨ha_1, _⟩ := eq_zero_of_convex_eq_zero ht hs ha1 hb1 hc1
    obtain ⟨ha_2, _⟩ := eq_one_of_convex_eq_one ht hs hts ha21 hb21 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]
  · obtain ⟨ha_0, _⟩ := eq_one_of_convex_eq_one ht hs hts (by linarith) (by linarith) hc0
    obtain ⟨ha_1, _⟩ := eq_zero_of_convex_eq_zero ht hs ha1 hb1 hc1
    obtain ⟨ha_2, _⟩ := eq_one_of_convex_eq_one ht hs hts ha21 hb21 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]
  · obtain ⟨ha_0, _⟩ := eq_zero_of_convex_eq_zero ht hs ha0 hb0 hc0
    obtain ⟨ha_1, _⟩ := eq_one_of_convex_eq_one ht hs hts (by linarith) (by linarith) hc1
    obtain ⟨ha_2, _⟩ := eq_one_of_convex_eq_one ht hs hts ha21 hb21 hc2
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ha_0, ha_1, ha_2]

private noncomputable def prismFun : Fin 5 → (E3 →ᴬ[ℝ] ℝ)
  | 0 => (innerSL ℝ (vec3 (-1) 0 0)).toContinuousAffineMap
  | 1 => (innerSL ℝ (vec3 0 (-1) 0)).toContinuousAffineMap
  | 2 => (innerSL ℝ (vec3 1 1 0)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E3 1
  | 3 => (innerSL ℝ (vec3 0 0 (-1))).toContinuousAffineMap
  | 4 => (innerSL ℝ (vec3 0 0 1)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E3 1

private lemma prismFun_apply (i : Fin 5) (q : E3) :
    prismFun i q =
      match i with
      | 0 => -q 0
      | 1 => -q 1
      | 2 => q 0 + q 1 - 1
      | 3 => -q 2
      | 4 => q 2 - 1 := by
  fin_cases i <;>
    simp [prismFun, innerSL_apply_apply, inner_fin3, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]

private lemma stdPrism_eq_setOf_prismFun : stdPrism = {q : E3 | ∀ i : Fin 5, prismFun i q ≤ 0} := by
  ext q; simp only [stdPrism, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h01, h2, h21⟩ i
    fin_cases i <;> rw [prismFun_apply] <;> dsimp only <;> linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp only [prismFun_apply] at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def stdFacet (i : Fin 5) : Set E3 := {q ∈ stdPrism | prismFun i q = 0}

private lemma convex_stdFacet (i : Fin 5) : Convex ℝ (stdFacet i) :=
  fun a ha b hb s t hs ht hst ↦ by
    refine ⟨convex_stdPrism ha.1 hb.1 hs ht hst, ?_⟩
    have hfa : prismFun i a = 0 := ha.2
    have hfb : prismFun i b = 0 := hb.2
    change prismFun i (s • a + t • b) = 0
    fin_cases i <;>
      simp only [prismFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hfa hfb ⊢ <;>
      nlinarith

private lemma stdFacet_isFace (i : Fin 5) : Convex.IsFace stdPrism (stdFacet i) := by
  rw [isPolytope_stdPrism.isFace_iff_convex_and_isExtreme]
  refine ⟨convex_stdFacet i, ⟨fun _ h ↦ h.1, ?_⟩⟩
  intro x hx y hy z ⟨_, hzg⟩ hxz
  obtain ⟨t, s, ht, hs, hts, hxy⟩ := hxz
  have hx' : prismFun i x ≤ 0 := (stdPrism_eq_setOf_prismFun ▸ hx) i
  have hy' : prismFun i y ≤ 0 := (stdPrism_eq_setOf_prismFun ▸ hy) i
  have hcomb : t * prismFun i x + s * prismFun i y = 0 := by
    have hz' : prismFun i z = 0 := hzg
    rw [← hxy] at hz'
    fin_cases i <;>
      simp only [prismFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz' ⊢ <;>
      linarith
  exact ⟨hx, le_antisymm hx' (by nlinarith)⟩

private lemma stdFacet_isFacet (i : Fin 5) : Convex.IsFacet stdPrism (stdFacet i) := by
  have hface := stdFacet_isFace i
  have hmem_vert (k : Fin 6) (hk : prismFun i (stdPrismVerts k) = 0) :
      stdPrismVerts k ∈ stdFacet i :=
    ⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨k, rfl⟩, hk⟩
  have hsub_span (p₀ p₁ p₂ : E3) (hp0 : p₀ ∈ stdFacet i) (hp1 : p₁ ∈ stdFacet i)
      (hp2 : p₂ ∈ stdFacet i) (hli : LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀]) :
      2 ≤ Module.finrank ℝ (vectorSpan ℝ (stdFacet i)) := by
    have hle : Submodule.span ℝ (Set.range ![p₁ - p₀, p₂ - p₀]) ≤
        vectorSpan ℝ (stdFacet i) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact vsub_mem_vectorSpan ℝ hp1 hp0
      · exact vsub_mem_vectorSpan ℝ hp2 hp0
    calc 2 = Fintype.card (Fin 2) := by simp
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![p₁ - p₀, p₂ - p₀])) :=
        (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (stdFacet i)) := Submodule.finrank_mono hle
  have hli_pair (u v : E3)
      (hinj : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
      LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := hinj (c 0) (c 1) (by simpa [Fin.sum_univ_two] using hc)
    fin_cases k <;> [exact h0.1; exact h0.2]
  have hne_stdPrism : stdFacet i ≠ stdPrism := by
    intro heq
    have hmem : vec3 (1 / 4) (1 / 4) (1 / 2) ∈ stdFacet i := by
      rw [heq]; simp [stdPrism, vec3_apply_zero, vec3_apply_one, vec3_apply_two]; norm_num
    have h0 := hmem.2
    fin_cases i <;>
      simp [prismFun_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h0 <;>
      norm_num at h0
  have hne : (stdFacet i).Nonempty ∧ 2 ≤ Module.finrank ℝ (vectorSpan ℝ (stdFacet i)) := by
    fin_cases i
    · have hp0 : stdPrismVerts 0 ∈ stdFacet 0 :=
        hmem_vert 0 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      have hp1 : stdPrismVerts 2 ∈ stdFacet 0 :=
        hmem_vert 2 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      have hp2 : stdPrismVerts 3 ∈ stdFacet 0 :=
        hmem_vert 3 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      refine ⟨⟨_, hp0⟩, hsub_span _ _ _ hp0 hp1 hp2 (hli_pair _ _ fun a b hab ↦ ?_)⟩
      have h1 := congrArg (fun v : E3 ↦ v 1) hab
      have h2 := congrArg (fun v : E3 ↦ v 2) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        stdPrismVerts, vec3_apply_one, vec3_apply_two, sub_zero, mul_one, mul_zero, add_zero,
        zero_add] at h1 h2
      exact ⟨h1, h2⟩
    · have hp0 : stdPrismVerts 0 ∈ stdFacet 1 :=
        hmem_vert 0 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      have hp1 : stdPrismVerts 1 ∈ stdFacet 1 :=
        hmem_vert 1 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      have hp2 : stdPrismVerts 3 ∈ stdFacet 1 :=
        hmem_vert 3 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      refine ⟨⟨_, hp0⟩, hsub_span _ _ _ hp0 hp1 hp2 (hli_pair _ _ fun a b hab ↦ ?_)⟩
      have h0 := congrArg (fun v : E3 ↦ v 0) hab
      have h2 := congrArg (fun v : E3 ↦ v 2) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        stdPrismVerts, vec3_apply_zero, vec3_apply_two, sub_zero, mul_one, mul_zero, add_zero,
        zero_add] at h0 h2
      exact ⟨h0, h2⟩
    · have hp0 : stdPrismVerts 1 ∈ stdFacet 2 :=
        hmem_vert 1 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      have hp1 : stdPrismVerts 2 ∈ stdFacet 2 :=
        hmem_vert 2 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      have hp2 : stdPrismVerts 4 ∈ stdFacet 2 :=
        hmem_vert 4 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      refine ⟨⟨_, hp0⟩, hsub_span _ _ _ hp0 hp1 hp2 (hli_pair _ _ fun a b hab ↦ ?_)⟩
      have h1 := congrArg (fun v : E3 ↦ v 1) hab
      have h2 := congrArg (fun v : E3 ↦ v 2) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        stdPrismVerts, vec3_apply_one, vec3_apply_two, sub_zero, sub_self, mul_one, mul_zero,
        add_zero, zero_add] at h1 h2
      exact ⟨h1, h2⟩
    · have hp0 : stdPrismVerts 0 ∈ stdFacet 3 :=
        hmem_vert 0 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      have hp1 : stdPrismVerts 1 ∈ stdFacet 3 :=
        hmem_vert 1 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      have hp2 : stdPrismVerts 2 ∈ stdFacet 3 :=
        hmem_vert 2 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      refine ⟨⟨_, hp0⟩, hsub_span _ _ _ hp0 hp1 hp2 (hli_pair _ _ fun a b hab ↦ ?_)⟩
      have h0 := congrArg (fun v : E3 ↦ v 0) hab
      have h1 := congrArg (fun v : E3 ↦ v 1) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        stdPrismVerts, vec3_apply_zero, vec3_apply_one, sub_zero, mul_one, mul_zero, add_zero,
        zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · have hp0 : stdPrismVerts 3 ∈ stdFacet 4 :=
        hmem_vert 3 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      have hp1 : stdPrismVerts 4 ∈ stdFacet 4 :=
        hmem_vert 4 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      have hp2 : stdPrismVerts 5 ∈ stdFacet 4 :=
        hmem_vert 5 (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      refine ⟨⟨_, hp0⟩, hsub_span _ _ _ hp0 hp1 hp2 (hli_pair _ _ fun a b hab ↦ ?_)⟩
      have h0 := congrArg (fun v : E3 ↦ v 0) hab
      have h1 := congrArg (fun v : E3 ↦ v 1) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        stdPrismVerts, vec3_apply_zero, vec3_apply_one, sub_zero, mul_one, mul_zero, add_zero,
        zero_add] at h0 h1
      exact ⟨h0, h1⟩
  have hlt := Convex.affineDim_lt_of_isFace_ne convex_stdPrism hface hne.1 hne_stdPrism
  rw [Convex.affineDim_def, Convex.affineDim_def, finrank_vectorSpan_stdPrism] at hlt
  rw [Convex.isFacet_iff, Convex.affineDim_def, Convex.affineDim_def, finrank_vectorSpan_stdPrism]
  have h2 := hne.2
  refine ⟨hface, hne.1, hne_stdPrism, by omega⟩

private lemma finrank_vectorSpan_le_one_of_sub_span {S : Set E3} (d : E3)
    (hsub : ∀ x ∈ S, ∀ y ∈ S, ∃ t : ℝ, y - x = t • d) :
    Module.finrank ℝ (vectorSpan ℝ S) ≤ 1 := by
  have hle : vectorSpan ℝ S ≤ Submodule.span ℝ {d} := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hy, x, hx, rfl⟩
    obtain ⟨t, ht⟩ := hsub x hx y hy
    dsimp only
    rw [vsub_eq_sub, ht]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton d))
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _ |>.trans (by simp))

private lemma not_two_tight_of_isFacet {F : Set E3} (hF : Convex.IsFacet stdPrism F)
    {i j : Fin 5} (hij : i ≠ j) (hi : ∀ y ∈ F, prismFun i y = 0)
    (hj : ∀ y ∈ F, prismFun j y = 0) : False := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ F) = 2 := by
    have h := hF.finrank_vectorSpan
    rw [finrank_vectorSpan_stdPrism] at h; omega
  have h1 : ∀ d : E3, (∀ x ∈ F, ∀ y ∈ F, ∃ t : ℝ, y - x = t • d) → False := fun d hd ↦ by
    have hle := finrank_vectorSpan_le_one_of_sub_span d hd; omega
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  have h0i := hi y₀ hy₀; have h0j := hj y₀ hy₀
  fin_cases i <;> fin_cases j <;>
    simp only [prismFun_apply] at hi hj h0i h0j
  · exact absurd rfl hij
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 1 0) fun x hx y hy ↦ ⟨y 1 - x 1, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 1 0) fun x hx y hy ↦ ⟨y 1 - x 1, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · exact absurd rfl hij
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 0 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 0 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 0 1) fun x hx y hy ↦ ⟨y 2 - x 2, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · exact absurd rfl hij
  · refine h1 (vec3 1 (-1) 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 (-1) 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 0 1 0) fun x hx y hy ↦ ⟨y 1 - x 1, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 0 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 (-1) 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · exact absurd rfl hij
  · linarith
  · refine h1 (vec3 0 1 0) fun x hx y hy ↦ ⟨y 1 - x 1, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 0 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · refine h1 (vec3 1 (-1) 0) fun x hx y hy ↦ ⟨y 0 - x 0, by
      have hx1 := hi x hx; have hx2 := hj x hx; have hy1 := hi y hy; have hy2 := hj y hy
      ext k; fin_cases k <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> linarith⟩
  · linarith
  · exact absurd rfl hij

private lemma isFacet_stdPrism_iff {F : Set E3} :
    Convex.IsFacet stdPrism F ↔ ∃ i : Fin 5, F = stdFacet i := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have hFace' : Convex.IsFace {q : E3 | ∀ i : Fin 5, prismFun i q ≤ 0} F :=
      stdPrism_eq_setOf_prismFun ▸ hF.isFace
    have hFeq := Convex.isFace_eq_inter_tight_defining prismFun rfl hFace' hF.nonempty
    have hex : ∃ i : Fin 5, ∀ y ∈ F, prismFun i y = 0 := by
      by_contra hnot; push Not at hnot
      apply hF.ne
      rw [hFeq, stdPrism_eq_setOf_prismFun]
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ i hti
      obtain ⟨y, hyF, hy0⟩ := hnot i
      exact absurd (hti y hyF) hy0
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    rw [hFeq, ← stdPrism_eq_setOf_prismFun]; ext x; simp only [stdFacet, mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ h i hi, fun h j hj ↦ ?_⟩
    by_cases hij : i = j
    · exact hij ▸ h
    · exact absurd hj (fun hj' ↦ not_two_tight_of_isFacet hF hij hi hj')
  · rintro ⟨i, rfl⟩; exact stdFacet_isFacet i

private lemma stdFacet_inj : Function.Injective stdFacet := fun i j hij ↦ by
  let mid : Fin 5 → E3
    | 0 => vec3 0 (1 / 2) (1 / 2)
    | 1 => vec3 (1 / 2) 0 (1 / 2)
    | 2 => vec3 (1 / 2) (1 / 2) (1 / 2)
    | 3 => vec3 (1 / 4) (1 / 4) 0
    | 4 => vec3 (1 / 4) (1 / 4) 1
  have hmid : mid i ∈ stdFacet i := by
    fin_cases i <;> simp [stdFacet, stdPrism, mid, prismFun_apply, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two] <;> norm_num
  have hmj := (hij ▸ hmid).2
  fin_cases i <;> fin_cases j <;>
    simp only [mid, prismFun_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hmj <;>
    first | rfl | norm_num at hmj

private lemma isSimplePolytope_stdPrism : Convex.IsSimplePolytope stdPrism := by
  rw [Convex.isSimplePolytope_iff]
  refine ⟨isPolytope_stdPrism, fun v hv ↦ ?_⟩
  rw [finrank_vectorSpan_stdPrism]
  rw [stdPrism_extremePoints_eq] at hv
  obtain ⟨k, rfl⟩ := hv
  let S : Set (Fin 5) := {i : Fin 5 | prismFun i (stdPrismVerts k) = 0}
  have himg : {F : Set E3 | Convex.IsFacet stdPrism F ∧ stdPrismVerts k ∈ F} = stdFacet '' S := by
    ext F
    simp only [mem_ofPred_eq, mem_image, S]
    constructor
    · rintro ⟨hF, hvF⟩
      obtain ⟨i, rfl⟩ := isFacet_stdPrism_iff.mp hF
      exact ⟨i, hvF.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨stdFacet_isFacet i,
        ⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨k, rfl⟩, hi⟩⟩
  rw [himg, Set.ncard_image_of_injective _ stdFacet_inj]
  have hcard :
      S.ncard = (Finset.univ.filter fun i : Fin 5 ↦ prismFun i (stdPrismVerts k) = 0).card := by
    have heq : S = ((Finset.univ.filter fun i : Fin 5 ↦ prismFun i (stdPrismVerts k) = 0 :
        Finset (Fin 5)) : Set (Fin 5)) := by ext i; simp [S]
    rw [heq, Set.ncard_coe_finset]
  rw [hcard]
  have hfilt (T : Finset (Fin 5)) (hT : ∀ i : Fin 5, prismFun i (stdPrismVerts k) = 0 ↔ i ∈ T)
      (hcardT : T.card = 3) :
      (Finset.univ.filter fun i : Fin 5 ↦ prismFun i (stdPrismVerts k) = 0).card = 3 := by
    have heq : Finset.univ.filter (fun i : Fin 5 ↦ prismFun i (stdPrismVerts k) = 0) = T := by
      ext i; simp [hT i]
    rw [heq, hcardT]
  fin_cases k
  · refine hfilt {0, 1, 3} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
  · refine hfilt {1, 2, 3} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
  · refine hfilt {0, 2, 3} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
  · refine hfilt {0, 1, 4} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
  · refine hfilt {1, 2, 4} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
  · refine hfilt {0, 2, 4} (fun i ↦ ?_) (by decide)
    fin_cases i <;> simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]

private lemma affineEquiv_stdPrism_of_basis {b : Fin 3 → E3} {h : E3}
    (haff : AffineIndependent ℝ ![b 0, b 1, b 2, b 0 + h]) :
    ∃ φ : E3 ≃ᴬ[ℝ] E3,
      φ (vec3 0 0 0) = b 0 ∧ φ (vec3 1 0 0) = b 1 ∧ φ (vec3 0 1 0) = b 2 ∧
      φ (vec3 0 0 1) = b 0 + h ∧ φ (vec3 1 0 1) = b 1 + h ∧ φ (vec3 0 1 1) = b 2 + h ∧
      φ '' stdPrism = convexHull ℝ (Set.range b ∪ Set.range (fun i ↦ b i + h)) := by
  let u : Fin 3 → E3 := ![b 1 - b 0, b 2 - b 0, h]
  have hli : LinearIndependent ℝ u := by
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![b 0, b 1, b 2, b 0 + h] 0).mp haff
    let idx : Fin 3 → {i : Fin 4 // i ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    have he : Function.Injective idx := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
    convert h0.comp idx he using 1
    ext i; fin_cases i <;> simp [u, idx]
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : Module.Basis (Fin 3) ℝ E3 := Module.Basis.mk hli hspan.ge
  let L : E3 ≃ₗ[ℝ] E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv B (Equiv.refl (Fin 3))
  let φ : E3 ≃ᴬ[ℝ] E3 :=
    L.toContinuousLinearEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.vaddConst ℝ (b 0))
  have hL_basis (i : Fin 3) : L (EuclideanSpace.single i 1) = u i := by
    have heq : EuclideanSpace.single i (1 : ℝ) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [heq, Module.Basis.equiv_apply]
    simp [B]
  have hvec_basis (x : E3) :
      x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
        x 2 • EuclideanSpace.single 2 1 := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have hφ_apply (x : E3) : φ x = b 0 + (x 0 • (b 1 - b 0) + x 1 • (b 2 - b 0) + x 2 • h) := by
    change L x +ᵥ b 0 = _
    rw [vadd_eq_add, add_comm (L x) (b 0)]
    congr 1
    conv_lhs => rw [hvec_basis x]
    simp only [map_add, map_smul, hL_basis]
    rfl
  have h0 : φ (vec3 0 0 0) = b 0 := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_smul, add_zero]
  have h1 : φ (vec3 1 0 0) = b 1 := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, one_smul, zero_smul,
      add_zero]; module
  have h2 : φ (vec3 0 1 0) = b 2 := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_smul, one_smul,
      zero_add, add_zero]; module
  have h3 : φ (vec3 0 0 1) = b 0 + h := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_smul, one_smul,
      zero_add]
  have h4 : φ (vec3 1 0 1) = b 1 + h := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, one_smul, zero_smul,
      add_zero]; module
  have h5 : φ (vec3 0 1 1) = b 2 + h := by
    simp only [hφ_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_smul, one_smul,
      zero_add]; module
  refine ⟨φ, h0, h1, h2, h3, h4, h5, ?_⟩
  rw [stdPrism_eq_convexHull, show ⇑φ '' convexHull ℝ (Set.range stdPrismVerts) =
    convexHull ℝ (⇑φ '' Set.range stdPrismVerts) from
      AffineMap.image_convexHull (φ.toContinuousAffineMap.toAffineMap) _]
  congr 1
  ext y
  simp only [mem_image, mem_range, mem_union]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    fin_cases k
    · exact Or.inl ⟨0, h0.symm⟩
    · exact Or.inl ⟨1, h1.symm⟩
    · exact Or.inl ⟨2, h2.symm⟩
    · exact Or.inr ⟨0, h3.symm⟩
    · exact Or.inr ⟨1, h4.symm⟩
    · exact Or.inr ⟨2, h5.symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact ⟨vec3 0 0 0, ⟨0, rfl⟩, h0⟩
      · exact ⟨vec3 1 0 0, ⟨1, rfl⟩, h1⟩
      · exact ⟨vec3 0 1 0, ⟨2, rfl⟩, h2⟩
    · fin_cases i
      · exact ⟨vec3 0 0 1, ⟨3, rfl⟩, h3⟩
      · exact ⟨vec3 1 0 1, ⟨4, rfl⟩, h4⟩
      · exact ⟨vec3 0 1 1, ⟨5, rfl⟩, h5⟩

private lemma openSegment_affineEquiv {e : E3 ≃ᵃ[ℝ] E3} {x a b : E3}
    (h : e x ∈ openSegment ℝ (e a) (e b)) : x ∈ openSegment ℝ a b := by
  obtain ⟨t, u, ht, hu, htu, hcomb⟩ := h
  refine ⟨t, u, ht, hu, htu, e.injective ?_⟩
  have ht' : t = 1 - u := by linarith
  have hlin : e ((1 - u) • a + u • b) = (1 - u) • e a + u • e b := by
    simpa [AffineMap.lineMap_apply_module] using e.toAffineMap.apply_lineMap a b u
  rw [ht', hlin, ← ht']
  exact hcomb

private lemma affineEquiv_image_extremePoints (e : E3 ≃ᵃ[ℝ] E3) (s : Set E3) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hopen
    exact congrArg e (hx.2 ha hb (openSegment_affineEquiv hopen))
  · intro hy
    refine ⟨e.symm y, ⟨?_, fun a ha b hb hopen ↦ ?_⟩, e.apply_symm_apply y⟩
    · obtain ⟨x, hx, hxy⟩ := hy.1
      rwa [← hxy, e.symm_apply_apply]
    · have ha' : a = e.symm (e a) := (e.symm_apply_apply a).symm
      have hb' : b = e.symm (e b) := (e.symm_apply_apply b).symm
      rw [ha', hb'] at hopen
      have h1 := hy.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (openSegment_affineEquiv hopen)
      rw [← h1, e.symm_apply_apply]

/-- Every triangular prism in `ℝ³` is a simple 3-dimensional convex polytope with nonempty
interior and 6 vertices. -/
theorem isSimplePolytope_of_isTriangularPrism {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsTriangularPrism P) :
    Convex.IsSimplePolytope P ∧ (interior P).Nonempty ∧ (P.extremePoints ℝ).ncard = 6 := by
  rcases hP with ⟨b, h, haff, rfl⟩
  obtain ⟨φ, -, -, -, -, -, -, himg⟩ := @affineEquiv_stdPrism_of_basis b h haff
  rw [← himg]
  have hStd_card : (stdPrism.extremePoints ℝ).ncard = 6 := by
    have hinj : Function.Injective stdPrismVerts := fun i j hij ↦ by
      have h0 := congrArg (fun v : E3 ↦ v 0) hij
      have h1 := congrArg (fun v : E3 ↦ v 1) hij
      have h2 := congrArg (fun v : E3 ↦ v 2) hij
      fin_cases i <;> fin_cases j <;>
        simp only [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h0 h1 h2 <;>
        first | rfl | exact False.elim (by linarith)
    rw [stdPrism_extremePoints_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨(Convex.isSimplePolytope_image_affineEquiv φ.toAffineEquiv stdPrism).mpr
      isSimplePolytope_stdPrism, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := interior_stdPrism_nonempty
    exact ⟨φ x, φ.toHomeomorph.image_interior stdPrism ▸ ⟨x, hx, rfl⟩⟩
  · change ((⇑φ.toAffineEquiv '' stdPrism).extremePoints ℝ).ncard = 6
    rw [← affineEquiv_image_extremePoints φ.toAffineEquiv stdPrism,
      Set.ncard_image_of_injective _ φ.toAffineEquiv.injective, hStd_card]

end TriangularPrismGeometry

section SkewOrderedMidInner

private lemma isSkewOrdered_mid_inner_pos (T : SphericalTriangle)
    (hsk : SphericalTriangle.IsSkewOrdered T.A T.B T.C) :
    ⟪T.C.1, T.A.1⟫ < ⟪T.A.1, T.B.1⟫ ∧ ⟪T.C.1, T.A.1⟫ < ⟪T.B.1, T.C.1⟫ ∧
      0 < ⟪T.A.1, T.A.1 + T.C.1⟫ ∧ 0 < ⟪T.B.1, T.A.1 + T.C.1⟫ ∧
      0 < ⟪T.C.1, T.A.1 + T.C.1⟫ := by
  obtain ⟨hq, hp, _, _, hR, _, _⟩ := T.isSkewOrdered_iff_inner.mp hsk
  obtain ⟨hp2, hq2, _⟩ := T.inner_sq_lt_one
  have hq_gt : -1 < ⟪T.C.1, T.A.1⟫ := by nlinarith
  have hp_lt : ⟪T.B.1, T.C.1⟫ < 1 := by nlinarith
  have hqr : ⟪T.C.1, T.A.1⟫ < ⟪T.A.1, T.B.1⟫ := by
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hp_lt) hq]
  refine ⟨hqr, hq.trans hp, ?_, ?_, ?_⟩
  · rw [inner_add_right, real_inner_self_eq_norm_sq, norm_s2 T.A, one_pow, real_inner_comm]
    linarith
  · rw [inner_add_right, real_inner_comm (T.A : E3) (T.B : E3)]
    nlinarith [mul_pos hp (show (0 : ℝ) < 1 + ⟪T.C.1, T.A.1⟫ by linarith)]
  · rw [inner_add_right, real_inner_self_eq_norm_sq, norm_s2 T.C, one_pow]
    linarith

private lemma isSkew_exact_one_pos_inner (T : SphericalTriangle) (hsk : T.IsSkew) :
    (0 < ⟪T.A.1, T.B.1⟫ ∧ ⟪T.B.1, T.C.1⟫ < 0 ∧ ⟪T.C.1, T.A.1⟫ < 0) ∨
      (⟪T.A.1, T.B.1⟫ < 0 ∧ 0 < ⟪T.B.1, T.C.1⟫ ∧ ⟪T.C.1, T.A.1⟫ < 0) ∨
      (⟪T.A.1, T.B.1⟫ < 0 ∧ ⟪T.B.1, T.C.1⟫ < 0 ∧ 0 < ⟪T.C.1, T.A.1⟫) := by
  have h1 (S : SphericalTriangle) (hS : SphericalTriangle.IsSkewOrdered S.A S.B S.C) :
      ⟪S.A.1, S.B.1⟫ < 0 ∧ 0 < ⟪S.B.1, S.C.1⟫ ∧ ⟪S.C.1, S.A.1⟫ < 0 := by
    obtain ⟨hq, hp, _, _, _, hr, _⟩ := S.isSkewOrdered_iff_inner.mp hS
    exact ⟨hr, hp, hq⟩
  rw [T.isSkew_iff_seven_conditions, T.satisfiesSkewConditions_def] at hsk
  rcases hsk with h | h | h | h | h | h
  · exact Or.inr (Or.inl (h1 T h))
  · obtain ⟨hr, hp, hq⟩ := h1 T.cycle.cycle.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C,
      SphericalTriangle.cycle_A, SphericalTriangle.cycle_B, SphericalTriangle.cycle_C] at hr hp hq
    exact Or.inr (Or.inl ⟨by linarith [real_inner_comm T.A.1 T.B.1],
      by linarith [real_inner_comm T.B.1 T.C.1], by linarith [real_inner_comm T.C.1 T.A.1]⟩)
  · obtain ⟨hr, hp, hq⟩ := h1 T.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B,
      SphericalTriangle.swapAB_C] at hr hp hq
    exact Or.inr (Or.inr ⟨by rwa [real_inner_comm], by rwa [real_inner_comm],
      by rwa [real_inner_comm]⟩)
  · obtain ⟨hr, hp, hq⟩ := h1 T.cycle (by simpa using h)
    simp only [SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
      SphericalTriangle.cycle_C] at hr hp hq
    exact Or.inr (Or.inr ⟨hq, hr, hp⟩)
  · obtain ⟨hr, hp, hq⟩ := h1 T.cycle.cycle (by simpa using h)
    simp only [SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
      SphericalTriangle.cycle_C] at hr hp hq
    exact Or.inl ⟨hp, hq, hr⟩
  · obtain ⟨hr, hp, hq⟩ := h1 T.cycle.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C,
      SphericalTriangle.cycle_A, SphericalTriangle.cycle_B, SphericalTriangle.cycle_C] at hr hp hq
    exact Or.inl ⟨by linarith [real_inner_comm T.A.1 T.B.1],
      by linarith [real_inner_comm T.B.1 T.C.1], by linarith [real_inner_comm T.C.1 T.A.1]⟩

private lemma isSkew_mid_inner_pos_of_AB_min (T : SphericalTriangle) (hsk : T.IsSkew)
    (h1 : ⟪T.A.1, T.B.1⟫ ≤ ⟪T.B.1, T.C.1⟫) (h2 : ⟪T.A.1, T.B.1⟫ ≤ ⟪T.C.1, T.A.1⟫) :
    0 < ⟪T.A.1, T.A.1 + T.B.1⟫ ∧ 0 < ⟪T.B.1, T.A.1 + T.B.1⟫ ∧
      0 < ⟪T.C.1, T.A.1 + T.B.1⟫ := by
  rw [T.isSkew_iff_seven_conditions, T.satisfiesSkewConditions_def] at hsk
  rcases hsk with h | h | h | h | h | h
  · obtain ⟨hca, _⟩ := isSkewOrdered_mid_inner_pos T h
    exact False.elim (by linarith)
  · obtain ⟨_, _, hA, hC, hB⟩ := isSkewOrdered_mid_inner_pos T.cycle.cycle.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C,
      SphericalTriangle.cycle_A, SphericalTriangle.cycle_B, SphericalTriangle.cycle_C] at hA hC hB
    exact ⟨hA, hB, hC⟩
  · obtain ⟨hcb, _⟩ := isSkewOrdered_mid_inner_pos T.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B,
      SphericalTriangle.swapAB_C] at hcb
    exact False.elim (by linarith [real_inner_comm T.A.1 T.B.1, real_inner_comm T.B.1 T.C.1])
  · obtain ⟨_, _, hB, hC, hA⟩ := isSkewOrdered_mid_inner_pos T.cycle (by simpa using h)
    simp only [SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
      SphericalTriangle.cycle_C] at hB hC hA
    rw [add_comm] at hA hC hB
    exact ⟨hA, hB, hC⟩
  · obtain ⟨_, hbc, _⟩ := isSkewOrdered_mid_inner_pos T.cycle.cycle (by simpa using h)
    simp only [SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
      SphericalTriangle.cycle_C] at hbc
    exact False.elim (by linarith)
  · obtain ⟨_, hba, _⟩ := isSkewOrdered_mid_inner_pos T.cycle.swapAB (by simpa using h)
    simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C,
      SphericalTriangle.cycle_A, SphericalTriangle.cycle_B, SphericalTriangle.cycle_C] at hba
    exact False.elim (by linarith [real_inner_comm T.A.1 T.B.1, real_inner_comm T.C.1 T.A.1])

private lemma skewVertex_acute_inner_count {P : Set E3}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : E3} (hv : v ∈ P.extremePoints ℝ) (hsk : IsSkewVertex P v)
    {e₀ e₁ e₂ : Set E3} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {w₀ w₁ w₂ : E3} (hw₀ : w₀ ≠ v) (he₀_seg : e₀ = segment ℝ v w₀)
    (hw₁ : w₁ ≠ v) (he₁_seg : e₁ = segment ℝ v w₁)
    (hw₂ : w₂ ≠ v) (he₂_seg : e₂ = segment ℝ v w₂) :
    (⟪w₀ - v, w₁ - v⟫ ≠ 0 ∧ ⟪w₁ - v, w₂ - v⟫ ≠ 0 ∧ ⟪w₂ - v, w₀ - v⟫ ≠ 0) ∧
      (if 0 < ⟪w₀ - v, w₁ - v⟫ then (1 : ℕ) else 0) +
        (if 0 < ⟪w₁ - v, w₂ - v⟫ then 1 else 0) +
        (if 0 < ⟪w₂ - v, w₀ - v⟫ then 1 else 0) = 1 := by
  let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hT_sk : T.IsSkew := (isSkewVertex_iff_isSkew hP hPint hv he₀ he₁ he₂ h01 h12 h20).mp hsk
  have hA : T.A.1 = ‖w₀ - v‖⁻¹ • (w₀ - v) := by
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope he₀.1 hv he₀.2 hw₀ he₀_seg,
      normalizeS2_val]
  have hB : T.B.1 = ‖w₁ - v‖⁻¹ • (w₁ - v) := by
    rw [vertexSphericalTriangle_B, edgeUnitDir_eq hP.isPolytope he₁.1 hv he₁.2 hw₁ he₁_seg,
      normalizeS2_val]
  have hC : T.C.1 = ‖w₂ - v‖⁻¹ • (w₂ - v) := by
    rw [vertexSphericalTriangle_C, edgeUnitDir_eq hP.isPolytope he₂.1 hv he₂.2 hw₂ he₂_seg,
      normalizeS2_val]
  have hpos_iff {a b : E3} {ha : a ≠ v} {hb : b ≠ v} :
      0 < ⟪‖a - v‖⁻¹ • (a - v), ‖b - v‖⁻¹ • (b - v)⟫ ↔ 0 < ⟪a - v, b - v⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right,
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ha))),
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hb)))]
  have hneg_iff {a b : E3} {ha : a ≠ v} {hb : b ≠ v} :
      ⟪‖a - v‖⁻¹ • (a - v), ‖b - v‖⁻¹ • (b - v)⟫ < 0 ↔ ⟪a - v, b - v⟫ < 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, ← neg_pos,
      show -(‖a - v‖⁻¹ * (‖b - v‖⁻¹ * ⟪a - v, b - v⟫)) =
        ‖a - v‖⁻¹ * (‖b - v‖⁻¹ * (-⟪a - v, b - v⟫)) by ring,
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ha))),
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hb))), neg_pos]
  have hsigns := isSkew_exact_one_pos_inner T hT_sk
  rw [hA, hB, hC] at hsigns
  rcases hsigns with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have h1' := hpos_iff (ha := hw₀) (hb := hw₁) |>.mp h1
    have h2' := hneg_iff (ha := hw₁) (hb := hw₂) |>.mp h2
    have h3' := hneg_iff (ha := hw₂) (hb := hw₀) |>.mp h3
    refine ⟨⟨h1'.ne', h2'.ne, h3'.ne⟩, ?_⟩
    simp [h1', not_lt.mpr h2'.le, not_lt.mpr h3'.le]
  · have h1' := hneg_iff (ha := hw₀) (hb := hw₁) |>.mp h1
    have h2' := hpos_iff (ha := hw₁) (hb := hw₂) |>.mp h2
    have h3' := hneg_iff (ha := hw₂) (hb := hw₀) |>.mp h3
    refine ⟨⟨h1'.ne, h2'.ne', h3'.ne⟩, ?_⟩
    simp [not_lt.mpr h1'.le, h2', not_lt.mpr h3'.le]
  · have h1' := hneg_iff (ha := hw₀) (hb := hw₁) |>.mp h1
    have h2' := hneg_iff (ha := hw₁) (hb := hw₂) |>.mp h2
    have h3' := hpos_iff (ha := hw₂) (hb := hw₀) |>.mp h3
    refine ⟨⟨h1'.ne, h2'.ne, h3'.ne'⟩, ?_⟩
    simp [not_lt.mpr h1'.le, not_lt.mpr h2'.le, h3']

private lemma triangle_two_acute_inner {A B C : E3} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    2 ≤ (if 0 < ⟪B - A, C - A⟫ then (1 : ℕ) else 0) +
      (if 0 < ⟪A - B, C - B⟫ then 1 else 0) +
      (if 0 < ⟪B - C, A - C⟫ then 1 else 0) := by
  have h1 : ⟪B - A, C - A⟫ + ⟪A - B, C - B⟫ = ⟪B - A, B - A⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    linarith [real_inner_comm C B, real_inner_comm A B, real_inner_comm C A, real_inner_comm B A]
  have h2 : ⟪A - B, C - B⟫ + ⟪B - C, A - C⟫ = ⟪C - B, C - B⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    linarith [real_inner_comm C B, real_inner_comm A B, real_inner_comm C A, real_inner_comm B A]
  have h3 : ⟪B - C, A - C⟫ + ⟪B - A, C - A⟫ = ⟪C - A, C - A⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    linarith [real_inner_comm C B, real_inner_comm A B, real_inner_comm C A, real_inner_comm B A]
  have p1 : 0 < ⟪B - A, B - A⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hAB.symm)
  have p2 : 0 < ⟪C - B, C - B⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hBC.symm)
  have p3 : 0 < ⟪C - A, C - A⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hCA)
  by_cases ha : 0 < ⟪B - A, C - A⟫ <;> by_cases hb : 0 < ⟪A - B, C - B⟫ <;>
    by_cases hc : 0 < ⟪B - C, A - C⟫ <;> simp [ha, hb, hc] <;> linarith

end SkewOrderedMidInner

section TriangularPrismTenNormals

private lemma stdEdge_isEdge {i j : Fin 6} {m₁ m₂ : Fin 5}
    (hne : stdPrismVerts i ≠ stdPrismVerts j)
    (heq : stdFacet m₁ ∩ stdFacet m₂ = segment ℝ (stdPrismVerts i) (stdPrismVerts j)) :
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts i) (stdPrismVerts j)) := by
  have hface : Convex.IsFace stdPrism (segment ℝ (stdPrismVerts i) (stdPrismVerts j)) := by
    rw [← heq]; exact (stdFacet_isFace m₁).inter (stdFacet_isFace m₂)
  refine Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hface, ⟨_, left_mem_segment ℝ _ _⟩, ?_⟩)
  rw [Convex.affineDim_def, vectorSpan_segment, finrank_span_singleton (sub_ne_zero.mpr hne.symm)]

private lemma stdEdge_seg_of_facets {i j : Fin 6} {m₁ m₂ : Fin 5}
    (hi1 : prismFun m₁ (stdPrismVerts i) = 0) (hi2 : prismFun m₂ (stdPrismVerts i) = 0)
    (hj1 : prismFun m₁ (stdPrismVerts j) = 0) (hj2 : prismFun m₂ (stdPrismVerts j) = 0)
    (hsub : ∀ q ∈ stdPrism, prismFun m₁ q = 0 → prismFun m₂ q = 0 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • stdPrismVerts i + t • stdPrismVerts j = q) :
    stdFacet m₁ ∩ stdFacet m₂ = segment ℝ (stdPrismVerts i) (stdPrismVerts j) := by
  refine Subset.antisymm (fun q ⟨hq1, hq2⟩ ↦ ?_)
    (((convex_stdFacet m₁).inter (convex_stdFacet m₂)).segment_subset
      ⟨⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩, hi1⟩,
       ⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩, hi2⟩⟩
      ⟨⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨j, rfl⟩, hj1⟩,
       ⟨stdPrism_eq_convexHull ▸ subset_convexHull ℝ _ ⟨j, rfl⟩, hj2⟩⟩)
  obtain ⟨t, ht0, ht1, htq⟩ := hsub q hq1.1 hq1.2 hq2.2
  exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, htq⟩

private lemma isEdge_stdPrism_pairs :
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 0) (stdPrismVerts 1)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 1) (stdPrismVerts 2)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 2) (stdPrismVerts 0)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 3) (stdPrismVerts 4)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 4) (stdPrismVerts 5)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 5) (stdPrismVerts 3)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 0) (stdPrismVerts 3)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 1) (stdPrismVerts 4)) ∧
    Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts 2) (stdPrismVerts 5)) := by
  have hne : ∀ i j : Fin 6, i ≠ j → stdPrismVerts i ≠ stdPrismVerts j := fun i j hij h ↦ by
    have h0 := congrArg (fun v : E3 ↦ v 0) h
    have h1 := congrArg (fun v : E3 ↦ v 1) h
    have h2 := congrArg (fun v : E3 ↦ v 2) h
    fin_cases i <;> fin_cases j <;>
      simp only [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h0 h1 h2 <;>
      first | exact hij rfl | exact False.elim (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine stdEdge_isEdge (hne 0 1 (by decide)) (stdEdge_seg_of_facets (m₁ := 1) (m₂ := 3)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 0, hq.1, by linarith [hq.2.1, hq.2.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 1 2 (by decide)) (stdEdge_seg_of_facets (m₁ := 2) (m₂ := 3)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 1, hq.2.1, by linarith [hq.1, hq.2.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 2 0 (by decide)) (stdEdge_seg_of_facets (m₁ := 0) (m₂ := 3)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨1 - q 1, by linarith [hq.1, hq.2.2.1], by linarith [hq.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 3 4 (by decide)) (stdEdge_seg_of_facets (m₁ := 1) (m₂ := 4)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 0, hq.1, by linarith [hq.2.1, hq.2.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 4 5 (by decide)) (stdEdge_seg_of_facets (m₁ := 2) (m₂ := 4)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 1, hq.2.1, by linarith [hq.1, hq.2.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 5 3 (by decide)) (stdEdge_seg_of_facets (m₁ := 0) (m₂ := 4)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_two]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨1 - q 1, by linarith [hq.1, hq.2.2.1], by linarith [hq.2.1], ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 0 3 (by decide)) (stdEdge_seg_of_facets (m₁ := 0) (m₂ := 1)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one]) fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 2, hq.2.2.2.1, hq.2.2.2.2, ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 1 4 (by decide)) (stdEdge_seg_of_facets (m₁ := 1) (m₂ := 2)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 2, hq.2.2.2.1, hq.2.2.2.2, ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith
  · refine stdEdge_isEdge (hne 2 5 (by decide)) (stdEdge_seg_of_facets (m₁ := 0) (m₂ := 2)
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero])
      (by simp [prismFun_apply, stdPrismVerts, vec3_apply_zero, vec3_apply_one])
      fun q hq hm1 hm2 ↦ ?_)
    simp only [prismFun_apply] at hm1 hm2
    refine ⟨q 2, hq.2.2.2.1, hq.2.2.2.2, ?_⟩
    ext k; fin_cases k <;> simp [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
      linarith

private lemma affineEquiv_image_segment (e : E3 ≃ᵃ[ℝ] E3) (a b : E3) :
    e '' segment ℝ a b = segment ℝ (e a) (e b) := by
  rw [← convexHull_pair, show ⇑e '' convexHull ℝ {a, b} = convexHull ℝ (⇑e '' {a, b}) from
    e.toAffineMap.image_convexHull _, Set.image_pair, convexHull_pair]

private lemma segment_ne_of_ne_pair {a b c d : E3} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : segment ℝ a b ≠ segment ℝ c d := by
  intro heq
  have hex : (segment ℝ a b).extremePoints ℝ = (segment ℝ c d).extremePoints ℝ := by rw [heq]
  have hext (x y : E3) (hxy : x ≠ y) : (segment ℝ x y).extremePoints ℝ = {x, y} := by
    refine Subset.antisymm
      (by rw [← convexHull_pair (𝕜 := ℝ)]; exact extremePoints_convexHull_subset)
      (Set.insert_subset_iff.mpr ⟨⟨left_mem_segment ℝ x y, fun u hu v hv ⟨t, s, ht, hs, hts, h⟩ ↦
        ?_⟩, Set.singleton_subset_iff.mpr ⟨right_mem_segment ℝ x y,
        fun u hu v hv ⟨t, s, ht, hs, hts, h⟩ ↦ ?_⟩⟩)
    · obtain ⟨a1, b1, ha1, hb1, hab1, huq⟩ := hu
      obtain ⟨a2, b2, ha2, hb2, hab2, hvq⟩ := hv
      have hlin : (t * b1 + s * b2) • (y - x) = 0 := by
        have hx : (t * a1 + s * a2) • x + (t * b1 + s * b2) • y = x := by
          rw [← huq, ← hvq] at h; convert h using 1; module
        have hs1 : t * a1 + s * a2 = 1 - (t * b1 + s * b2) := by nlinarith
        rw [← sub_eq_zero.mpr hx, hs1]; module
      have hz := (smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hxy.symm)
      have hb1_0 : b1 = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left ht.ne'
      simp [← huq, show a1 = 1 by linarith, hb1_0]
    · obtain ⟨a1, b1, ha1, hb1, hab1, huq⟩ := hu
      obtain ⟨a2, b2, ha2, hb2, hab2, hvq⟩ := hv
      have hlin : (t * a1 + s * a2) • (x - y) = 0 := by
        have hy : (t * a1 + s * a2) • x + (t * b1 + s * b2) • y = y := by
          rw [← huq, ← hvq] at h; convert h using 1; module
        have hs1 : t * b1 + s * b2 = 1 - (t * a1 + s * a2) := by nlinarith
        rw [← sub_eq_zero.mpr hy, hs1]; module
      have hz := (smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hxy)
      have ha1_0 : a1 = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left ht.ne'
      simp [← huq, ha1_0, show b1 = 1 by linarith]
  rw [hext a b hab, hext c d hcd] at hex
  have ha_mem : a ∈ ({c, d} : Set E3) := hex ▸ Set.mem_insert a {b}
  have hb_mem : b ∈ ({c, d} : Set E3) := hex ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
  · exact hab rfl
  · exact hne (Or.inl ⟨rfl, rfl⟩)
  · exact hne (Or.inr ⟨rfl, rfl⟩)
  · exact hab rfl

private lemma not_all_vertices_isSkewVertex_of_isTriangularPrism {P : Set E3}
    (hP : IsTriangularPrism P) :
    ¬ ∀ v ∈ P.extremePoints ℝ, IsSkewVertex P v := by
  intro hall
  obtain ⟨hPs, hPint, _⟩ := isSimplePolytope_of_isTriangularPrism hP
  rcases hP with ⟨b, h, haff, rfl⟩
  obtain ⟨φ, h0, h1, h2, h3, h4, h5, himg⟩ := @affineEquiv_stdPrism_of_basis b h haff
  let V : Fin 6 → E3
    | 0 => b 0
    | 1 => b 1
    | 2 => b 2
    | 3 => b 0 + h
    | 4 => b 1 + h
    | 5 => b 2 + h
  have hV_eq (k : Fin 6) : φ (stdPrismVerts k) = V k := by
    fin_cases k <;> simp [V, stdPrismVerts, h0, h1, h2, h3, h4, h5]
  have hV_ext (k : Fin 6) :
      V k ∈ (convexHull ℝ (Set.range b ∪ Set.range (fun i ↦ b i + h))).extremePoints ℝ := by
    rw [← himg]
    have hmem : stdPrismVerts k ∈ stdPrism.extremePoints ℝ :=
      stdPrism_extremePoints_eq ▸ ⟨k, rfl⟩
    change (⇑φ.toAffineEquiv '' stdPrism).extremePoints ℝ |> fun S ↦ V k ∈ S
    rw [← affineEquiv_image_extremePoints φ.toAffineEquiv stdPrism]
    exact ⟨stdPrismVerts k, hmem, hV_eq k⟩
  have hV_inj : Function.Injective V := fun i j hij ↦ by
    have hij0 : φ (stdPrismVerts i) = φ (stdPrismVerts j) := by
      rw [hV_eq i, hV_eq j]; exact hij
    have hij' := φ.injective hij0
    have c0 := congrArg (fun v : E3 ↦ v 0) hij'
    have c1 := congrArg (fun v : E3 ↦ v 1) hij'
    have c2 := congrArg (fun v : E3 ↦ v 2) hij'
    fin_cases i <;> fin_cases j <;>
      simp only [stdPrismVerts, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at c0 c1 c2 <;>
      first | rfl | exact False.elim (by linarith)
  have hV_ne (i j : Fin 6) (hij : i ≠ j) : V i ≠ V j := hV_inj.ne hij
  have he_map {i j : Fin 6}
      (he : Convex.IsEdge stdPrism (segment ℝ (stdPrismVerts i) (stdPrismVerts j))) :
      Convex.IsEdge (convexHull ℝ (Set.range b ∪ Set.range (fun i ↦ b i + h)))
        (segment ℝ (V i) (V j)) := by
    rw [← himg]
    change Convex.IsEdge (⇑φ.toAffineEquiv '' stdPrism) (segment ℝ (V i) (V j))
    rw [← hV_eq i, ← hV_eq j]
    change Convex.IsEdge (⇑φ.toAffineEquiv '' stdPrism)
      (segment ℝ (φ.toAffineEquiv (stdPrismVerts i)) (φ.toAffineEquiv (stdPrismVerts j)))
    rw [← affineEquiv_image_segment φ.toAffineEquiv]
    exact (Convex.isEdge_image_affineEquiv_iff φ.toAffineEquiv stdPrism _).mpr he
  obtain ⟨e01s, e12s, e20s, e34s, e45s, e53s, e03s, e14s, e25s⟩ := isEdge_stdPrism_pairs
  have e01 := he_map e01s; have e12 := he_map e12s; have e20 := he_map e20s
  have e34 := he_map e34s; have e45 := he_map e45s; have e53 := he_map e53s
  have e03 := he_map e03s; have e14 := he_map e14s; have e25 := he_map e25s
  have hseg_ne (i j k l : Fin 6) (hij : i ≠ j) (hkl : k ≠ l)
      (hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
      segment ℝ (V i) (V j) ≠ segment ℝ (V k) (V l) :=
    segment_ne_of_ne_pair (hV_ne i j hij) (hV_ne k l hkl) (by
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact hne (Or.inl ⟨hV_inj h1', hV_inj h2'⟩)
      · exact hne (Or.inr ⟨hV_inj h1', hV_inj h2'⟩))
  have ⟨⟨hn_b0, hn_01h, hn_02h⟩, hc0⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 0)
    (hall _ (hV_ext 0)) ⟨e01, left_mem_segment ℝ _ _⟩
    ⟨e20, right_mem_segment ℝ _ _⟩ ⟨e03, left_mem_segment ℝ _ _⟩
    (hseg_ne 0 1 2 0 (by decide) (by decide) (by decide))
    (hseg_ne 2 0 0 3 (by decide) (by decide) (by decide))
    (hseg_ne 0 3 0 1 (by decide) (by decide) (by decide))
    (hV_ne 1 0 (by decide)) rfl (hV_ne 2 0 (by decide)) (segment_symm ℝ _ _)
    (hV_ne 3 0 (by decide)) rfl
  have ⟨⟨hn_b1, hn_12h, hn_10h⟩, hc1⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 1)
    (hall _ (hV_ext 1)) ⟨e01, right_mem_segment ℝ _ _⟩
    ⟨e12, left_mem_segment ℝ _ _⟩ ⟨e14, left_mem_segment ℝ _ _⟩
    (hseg_ne 0 1 1 2 (by decide) (by decide) (by decide))
    (hseg_ne 1 2 1 4 (by decide) (by decide) (by decide))
    (hseg_ne 1 4 0 1 (by decide) (by decide) (by decide))
    (hV_ne 0 1 (by decide)) (segment_symm ℝ _ _) (hV_ne 2 1 (by decide)) rfl
    (hV_ne 4 1 (by decide)) rfl
  have ⟨⟨hn_b2, hn_20h, hn_21h⟩, hc2⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 2)
    (hall _ (hV_ext 2)) ⟨e12, right_mem_segment ℝ _ _⟩
    ⟨e20, left_mem_segment ℝ _ _⟩ ⟨e25, left_mem_segment ℝ _ _⟩
    (hseg_ne 1 2 2 0 (by decide) (by decide) (by decide))
    (hseg_ne 2 0 2 5 (by decide) (by decide) (by decide))
    (hseg_ne 2 5 1 2 (by decide) (by decide) (by decide))
    (hV_ne 1 2 (by decide)) (segment_symm ℝ _ _) (hV_ne 0 2 (by decide)) rfl
    (hV_ne 5 2 (by decide)) rfl
  have ⟨_, hc3⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 3)
    (hall _ (hV_ext 3)) ⟨e34, left_mem_segment ℝ _ _⟩
    ⟨e53, right_mem_segment ℝ _ _⟩ ⟨e03, right_mem_segment ℝ _ _⟩
    (hseg_ne 3 4 5 3 (by decide) (by decide) (by decide))
    (hseg_ne 5 3 0 3 (by decide) (by decide) (by decide))
    (hseg_ne 0 3 3 4 (by decide) (by decide) (by decide))
    (hV_ne 4 3 (by decide)) rfl (hV_ne 5 3 (by decide)) (segment_symm ℝ _ _)
    (hV_ne 0 3 (by decide)) (segment_symm ℝ _ _)
  have ⟨_, hc4⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 4)
    (hall _ (hV_ext 4)) ⟨e34, right_mem_segment ℝ _ _⟩
    ⟨e45, left_mem_segment ℝ _ _⟩ ⟨e14, right_mem_segment ℝ _ _⟩
    (hseg_ne 3 4 4 5 (by decide) (by decide) (by decide))
    (hseg_ne 4 5 1 4 (by decide) (by decide) (by decide))
    (hseg_ne 1 4 3 4 (by decide) (by decide) (by decide))
    (hV_ne 3 4 (by decide)) (segment_symm ℝ _ _) (hV_ne 5 4 (by decide)) rfl
    (hV_ne 1 4 (by decide)) (segment_symm ℝ _ _)
  have ⟨_, hc5⟩ := skewVertex_acute_inner_count hPs hPint (hV_ext 5)
    (hall _ (hV_ext 5)) ⟨e45, right_mem_segment ℝ _ _⟩
    ⟨e53, left_mem_segment ℝ _ _⟩ ⟨e25, right_mem_segment ℝ _ _⟩
    (hseg_ne 4 5 5 3 (by decide) (by decide) (by decide))
    (hseg_ne 5 3 2 5 (by decide) (by decide) (by decide))
    (hseg_ne 2 5 4 5 (by decide) (by decide) (by decide))
    (hV_ne 4 5 (by decide)) (segment_symm ℝ _ _) (hV_ne 3 5 (by decide)) rfl
    (hV_ne 2 5 (by decide)) (segment_symm ℝ _ _)
  dsimp only [V]
    at hn_b0 hn_01h hn_02h hc0 hn_b1 hn_12h hn_10h hc1 hn_b2 hn_20h hn_21h hc2 hc3 hc4 hc5
  have htri_bot := triangle_two_acute_inner (hV_ne 0 1 (by decide))
    (hV_ne 1 2 (by decide)) (hV_ne 2 0 (by decide))
  have htri_top := triangle_two_acute_inner (hV_ne 3 4 (by decide))
    (hV_ne 4 5 (by decide)) (hV_ne 5 3 (by decide))
  dsimp only [V] at htri_bot htri_top
  simp only [add_sub_cancel_left] at hn_02h hn_12h hn_20h hc0 hc1 hc2
  have hp_pair (x y : E3) (hne : ⟪x - y, h⟫ ≠ 0) :
      1 ≤ (if 0 < ⟪x - y, h⟫ then (1 : ℕ) else 0) + if 0 < ⟪y - x, h⟫ then 1 else 0 := by
    have hsum : ⟪x - y, h⟫ + ⟪y - x, h⟫ = 0 := by
      rw [show y - x = -(x - y) by abel, inner_neg_left]; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt2 : 0 < ⟪y - x, h⟫ := by linarith
      split_ifs <;> linarith
    · split_ifs <;> linarith
  have hp01 := hp_pair (b 1) (b 0) (by simpa only [real_inner_comm] using hn_02h)
  have hp12 := hp_pair (b 2) (b 1) hn_12h
  have hp20 := hp_pair (b 0) (b 2) hn_20h
  rw [real_inner_comm (b 1 - b 0) h] at hc0
  rw [real_inner_comm (b 0 - b 1) h] at hc1
  rw [real_inner_comm (b 1 - b 2) h] at hc2
  omega

/-- The standard **right triangular prism** in $\mathbb{R}^3$ (`ConcNormals.tex`, line 856):
$\{q \in \mathbb{R}^3 \mid q_0 \ge 0,\, q_1 \ge 0,\, q_0 + q_1 \le 1,\, 0 \le q_2 \le 1\}$. -/
def rightTriangularPrism : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1}

/-- Membership characterization of `rightTriangularPrism`. -/
theorem rightTriangularPrism_def (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ rightTriangularPrism ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1 := by
  rfl

/-- Concrete `rightTriangularPrism` satisfies `IsTriangularPrism` and is a 3D simple convex
polytope with nonempty interior and 6 vertices. -/
theorem rightTriangularPrism_isSimplePolytope :
    IsTriangularPrism rightTriangularPrism ∧ Convex.IsSimplePolytope rightTriangularPrism ∧
      (interior rightTriangularPrism).Nonempty ∧
      (rightTriangularPrism.extremePoints ℝ).ncard = 6 := by
  change IsTriangularPrism stdPrism ∧ Convex.IsSimplePolytope stdPrism ∧
    (interior stdPrism).Nonempty ∧ (stdPrism.extremePoints ℝ).ncard = 6
  have haff : AffineIndependent ℝ
      ![vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 0 + vec3 0 0 1] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have huniv : (Finset.univ : Finset {i : Fin 4 // i ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hg
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val,
      vsub_eq_sub] at hg
    have h0 : g ⟨1, by decide⟩ = 0 := by
      have hc := congrArg (fun v : E3 ↦ v 0) hg
      simpa [vec3_apply_zero, vec3_apply_one, vec3_apply_two] using hc
    have h1 : g ⟨2, by decide⟩ = 0 := by
      have hc := congrArg (fun v : E3 ↦ v 1) hg
      simpa [vec3_apply_zero, vec3_apply_one, vec3_apply_two] using hc
    have h2 : g ⟨3, by decide⟩ = 0 := by
      have hc := congrArg (fun v : E3 ↦ v 2) hg
      simpa [vec3_apply_zero, vec3_apply_one, vec3_apply_two] using hc
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h0
    · exact h1
    · exact h2
  have hprism : IsTriangularPrism stdPrism := by
    refine ⟨![vec3 0 0 0, vec3 1 0 0, vec3 0 1 0], vec3 0 0 1, haff, ?_⟩
    rw [stdPrism_eq_convexHull]; congr 1; ext y
    simp only [mem_range, mem_union]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨0, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
          vec3_apply_one, vec3_apply_two]⟩
      · exact Or.inr ⟨1, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
          vec3_apply_one, vec3_apply_two]⟩
      · exact Or.inr ⟨2, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
          vec3_apply_one, vec3_apply_two]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · fin_cases i
        · exact ⟨3, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two]⟩
        · exact ⟨4, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two]⟩
        · exact ⟨5, by ext c; fin_cases c <;> simp [stdPrismVerts, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two]⟩
  exact ⟨hprism, isSimplePolytope_of_isTriangularPrism hprism⟩

end TriangularPrismTenNormals

section TetrahedronTenNormals

private lemma mem_extremePoints_simplex_fin4 {v : Fin 4 → E3} (hv : AffineIndependent ℝ v)
    (i : Fin 4) : v i ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by
  refine isExtreme_singleton.mp ?_
  simpa only [Set.image_singleton, convexHull_singleton] using hv.isExtreme_convexHull {i}

private lemma not_all_vertices_isSkewVertex_of_isSimplex {v : Fin 4 → E3}
    (hv : AffineIndependent ℝ v) :
    ¬ ∀ w ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ,
      IsSkewVertex (convexHull ℝ (Set.range v)) w := by
  intro hall
  let P := convexHull ℝ (Set.range v)
  have hPs := Convex.IsSimplex.isSimplePolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hPint := (isSimplex_of_affineIndependent_fin4 hv).nonempty_interior
  have hv_ext (i : Fin 4) : v i ∈ P.extremePoints ℝ := mem_extremePoints_simplex_fin4 hv i
  have hv_ne {i j : Fin 4} (hij : i ≠ j) : v i ≠ v j := hv.injective.ne hij
  have he {i j : Fin 4} (hij : i ≠ j) : Convex.IsEdge P (segment ℝ (v i) (v j)) :=
    (isEdge_simplex_iff hv).mpr ⟨i, j, hij, rfl⟩
  have hseg_ne {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
      (hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
      segment ℝ (v i) (v j) ≠ segment ℝ (v k) (v l) :=
    segment_ne_of_ne_pair (hv_ne hij) (hv_ne hkl) (by
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact hne (Or.inl ⟨hv.injective h1', hv.injective h2'⟩)
      · exact hne (Or.inr ⟨hv.injective h1', hv.injective h2'⟩))
  have ⟨_, hc0⟩ := skewVertex_acute_inner_count hPs hPint (hv_ext 0) (hall _ (hv_ext 0))
    ⟨he (by decide : (0 : Fin 4) ≠ 1), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (0 : Fin 4) ≠ 2), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (0 : Fin 4) ≠ 3), left_mem_segment ℝ _ _⟩
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl
  have ⟨_, hc1⟩ := skewVertex_acute_inner_count hPs hPint (hv_ext 1) (hall _ (hv_ext 1))
    ⟨he (by decide : (1 : Fin 4) ≠ 0), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (1 : Fin 4) ≠ 2), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (1 : Fin 4) ≠ 3), left_mem_segment ℝ _ _⟩
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl
  have ⟨_, hc2⟩ := skewVertex_acute_inner_count hPs hPint (hv_ext 2) (hall _ (hv_ext 2))
    ⟨he (by decide : (2 : Fin 4) ≠ 0), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (2 : Fin 4) ≠ 1), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (2 : Fin 4) ≠ 3), left_mem_segment ℝ _ _⟩
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl
  have ⟨_, hc3⟩ := skewVertex_acute_inner_count hPs hPint (hv_ext 3) (hall _ (hv_ext 3))
    ⟨he (by decide : (3 : Fin 4) ≠ 0), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (3 : Fin 4) ≠ 1), left_mem_segment ℝ _ _⟩
    ⟨he (by decide : (3 : Fin 4) ≠ 2), left_mem_segment ℝ _ _⟩
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hseg_ne (by decide) (by decide) (by decide))
    (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl (hv_ne (by decide)) rfl
  have ht0 := triangle_two_acute_inner (hv_ne (by decide : (1 : Fin 4) ≠ 2))
    (hv_ne (by decide : (2 : Fin 4) ≠ 3)) (hv_ne (by decide : (3 : Fin 4) ≠ 1))
  have ht1 := triangle_two_acute_inner (hv_ne (by decide : (0 : Fin 4) ≠ 2))
    (hv_ne (by decide : (2 : Fin 4) ≠ 3)) (hv_ne (by decide : (3 : Fin 4) ≠ 0))
  have ht2 := triangle_two_acute_inner (hv_ne (by decide : (0 : Fin 4) ≠ 1))
    (hv_ne (by decide : (1 : Fin 4) ≠ 3)) (hv_ne (by decide : (3 : Fin 4) ≠ 0))
  have ht3 := triangle_two_acute_inner (hv_ne (by decide : (0 : Fin 4) ≠ 1))
    (hv_ne (by decide : (1 : Fin 4) ≠ 2)) (hv_ne (by decide : (2 : Fin 4) ≠ 0))
  rw [real_inner_comm (v 1 - v 0) (v 3 - v 0)] at hc0
  rw [real_inner_comm (v 0 - v 1) (v 3 - v 1)] at hc1
  rw [real_inner_comm (v 1 - v 2) (v 0 - v 2), real_inner_comm (v 0 - v 2) (v 3 - v 2)] at hc2
  rw [real_inner_comm (v 1 - v 3) (v 0 - v 3), real_inner_comm (v 2 - v 3) (v 1 - v 3)] at hc3
  omega

private lemma not_all_vertices_isSkewVertex_of_isSimplex_dual {v : Fin 4 → E3}
    (hv : AffineIndependent ℝ v) :
    ¬ ∀ w ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ,
      IsSkewVertex (convexHull ℝ (Set.range v)) w := by
  intro hall
  let P := convexHull ℝ (Set.range v)
  have hPs := Convex.IsSimplex.isSimplePolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hPint := (isSimplex_of_affineIndependent_fin4 hv).nonempty_interior
  let F : Fin 4 → Set E3 := fun i ↦ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
  have hF (i : Fin 4) : Convex.IsFacet P (F i) := (isFacet_simplex_iff hv).mpr ⟨i, rfl⟩
  have hu_ex (i : Fin 4) : ∃ u : E3, ‖u‖ = 1 ∧ u ∈ Convex.normalCone P (F i) := by
    obtain ⟨u, hu, -⟩ := hPs.isPolytope.existsUnique_unit_normal_of_isFacet hPint (hF i)
    exact ⟨u, hu⟩
  let u : Fin 4 → E3 := fun i ↦ (hu_ex i).choose
  have hu_norm (i : Fin 4) : ‖u i‖ = 1 := (hu_ex i).choose_spec.1
  have hu_mem (i : Fin 4) : u i ∈ Convex.normalCone P (F i) := (hu_ex i).choose_spec.2
  have hF_ne {i j : Fin 4} (hij : i ≠ j) : F i ≠ F j := fun heq ↦ by
    have hvj : v j ∈ F i := subset_convexHull ℝ _ ⟨j, hij.symm, rfl⟩
    rw [heq] at hvj
    let s : Affine.Simplex ℝ E3 3 := ⟨v, hv⟩
    have hmem := (s.point_mem_faceSet_iff (K := ({j} : Finset (Fin 4))ᶜ) (i := j)).mp
      (by simpa [F, Affine.Simplex.faceSet_def] using hvj)
    simp at hmem
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hp_ne : pairs.Nonempty := ⟨(0, 1), by simp [pairs]⟩
  obtain ⟨⟨i₀, j₀⟩, hp_mem, hp_min⟩ := pairs.exists_min_image (fun p ↦ ⟪u p.1, u p.2⟫) hp_ne
  have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hp_mem).2
  have hmin_le : ∀ a b : Fin 4, a ≠ b → ⟪u i₀, u j₀⟫ ≤ ⟪u a, u b⟫ := fun a b hab ↦
    hp_min (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  let rem : Finset (Fin 4) := Finset.univ.filter fun m : Fin 4 ↦ m ≠ i₀ ∧ m ≠ j₀
  have hrem_card : rem.card = 2 := by
    have h1 : rem = ({i₀, j₀}ᶜ : Finset (Fin 4)) := by
      ext m; simp [rem, Finset.mem_compl]
    rw [h1, Finset.card_compl, Finset.card_pair hij₀, Fintype.card_fin]
  obtain ⟨k₀, l₀, hkl_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hk_mem : k₀ ∈ rem := by rw [hrem_eq]; simp
  have hl_mem : l₀ ∈ rem := by rw [hrem_eq]; simp
  have hki : k₀ ≠ i₀ := (Finset.mem_filter.mp hk_mem).2.1
  have hkj : k₀ ≠ j₀ := (Finset.mem_filter.mp hk_mem).2.2
  have hli : l₀ ≠ i₀ := (Finset.mem_filter.mp hl_mem).2.1
  have hlj : l₀ ≠ j₀ := (Finset.mem_filter.mp hl_mem).2.2
  have hv_pos (k m : Fin 4) (hki' : k ≠ i₀) (hkj' : k ≠ j₀) (hkm' : k ≠ m)
      (hmi' : m ≠ i₀) (hmj' : m ≠ j₀) :
      0 < ⟪u m, u i₀ + u j₀⟫ ∧ 0 < ⟪u i₀, u i₀ + u j₀⟫ ∧ 0 < ⟪u j₀, u i₀ + u j₀⟫ := by
    have hvk_ext := mem_extremePoints_simplex_fin4 hv k
    have hvk_sk : IsSkewVertex P (v k) := hall (v k) hvk_ext
    have hvk_Fi : v k ∈ F i₀ := subset_convexHull ℝ _ ⟨k, hki', rfl⟩
    have hvk_Fj : v k ∈ F j₀ := subset_convexHull ℝ _ ⟨k, hkj', rfl⟩
    have hvk_Fm : v k ∈ F m := subset_convexHull ℝ _ ⟨k, hkm', rfl⟩
    have hfac_eq : {F' : Set E3 | Convex.IsFacet P F' ∧ v k ∈ F'} = {F i₀, F j₀, F m} := by
      have hfin : {F' : Set E3 | Convex.IsFacet P F' ∧ v k ∈ F'}.Finite :=
        hPs.isPolytope.finite_facets.subset fun _ h ↦ h.1
      have hcard3 := (exists_three_facets_of_isSimplePolytope hPs hPint hvk_ext).1
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ hfin).symm
      · rintro G (rfl | rfl | rfl) <;>
          [exact ⟨hF i₀, hvk_Fi⟩; exact ⟨hF j₀, hvk_Fj⟩; exact ⟨hF m, hvk_Fm⟩]
      · rw [hcard3, Set.ncard_insert_of_notMem (by simp [hF_ne hij₀, hF_ne hmi'.symm]),
          Set.ncard_pair (hF_ne hmj'.symm)]
    obtain ⟨he₀, he₁, he₂, h01, h12, h20, -⟩ := exists_three_edges_of_isSimplePolytope hPs hPint
      hvk_ext (hF_ne hij₀) (hF_ne hmj'.symm) (hF_ne hmi') hfac_eq
    have hpol := polarDual_vertexSphericalTriangle hPs hPint hvk_ext he₀ he₁ he₂ h01 h12 h20
      (hF i₀) (hF j₀) (hF m) (hF_ne hij₀) (hF_ne hmj'.symm) (hF_ne hmi')
      hvk_Fi hvk_Fj hvk_Fm rfl rfl rfl
      (hu_norm i₀) (hu_mem i₀) (hu_norm j₀) (hu_mem j₀) (hu_norm m) (hu_mem m)
    have hpol_neg := polarDual_vertexSphericalTriangle_eq_neg_outerNormalTriangle hPs hPint hvk_ext
      he₀ he₁ he₂ h01 h12 h20 (hF i₀) (hF j₀) (hF m) (hF_ne hij₀) (hF_ne hmj'.symm) (hF_ne hmi')
      hvk_Fi hvk_Fj hvk_Fm rfl rfl rfl
      (hu_norm i₀) (hu_mem i₀) (hu_norm j₀) (hu_mem j₀) (hu_norm m) (hu_mem m)
    let T := outerNormalTriangle hPs hPint hvk_ext (hF i₀) (hF j₀) (hF m)
      (hF_ne hij₀) (hF_ne hmj'.symm) (hF_ne hmi') hvk_Fi hvk_Fj hvk_Fm
      (hu_norm i₀) (hu_mem i₀) (hu_norm j₀) (hu_mem j₀) (hu_norm m) (hu_mem m)
    have hTA : T.A.1 = u i₀ := neg_injective <| by
      rw [← negSphericalTriangle_A, ← congrArg (fun S : SphericalTriangle ↦ S.A.1) hpol_neg,
        hpol.1]
    have hTB : T.B.1 = u j₀ := neg_injective <| by
      rw [← negSphericalTriangle_B, ← congrArg (fun S : SphericalTriangle ↦ S.B.1) hpol_neg,
        hpol.2.1]
    have hTC : T.C.1 = u m := neg_injective <| by
      rw [← negSphericalTriangle_C, ← congrArg (fun S : SphericalTriangle ↦ S.C.1) hpol_neg,
        hpol.2.2]
    have hT_sk : T.IsSkew :=
      (isSkew_outerNormalTriangle_iff_isSkewVertex hPs hPint hvk_ext (hF i₀) (hF j₀) (hF m)
        (hF_ne hij₀) (hF_ne hmj'.symm) (hF_ne hmi') hvk_Fi hvk_Fj hvk_Fm
        (hu_norm i₀) (hu_mem i₀) (hu_norm j₀) (hu_mem j₀) (hu_norm m) (hu_mem m)).mpr hvk_sk
    obtain ⟨hp1, hp2, hp3⟩ := isSkew_mid_inner_pos_of_AB_min T hT_sk
      (by rw [hTA, hTB, hTC]; exact hmin_le j₀ m hmj'.symm)
      (by rw [hTA, hTB, hTC]; exact hmin_le m i₀ hmi')
    simp only [hTA, hTB, hTC] at hp1 hp2 hp3
    exact ⟨hp3, hp1, hp2⟩
  obtain ⟨hl_pos, hi_pos, hj_pos⟩ := hv_pos k₀ l₀ hki hkj hkl_ne hli hlj
  obtain ⟨hk_pos, -, -⟩ := hv_pos l₀ k₀ hli hlj hkl_ne.symm hki hkj
  have hall_pos : ∀ m : Fin 4, 0 < ⟪u m, u i₀ + u j₀⟫ := fun m ↦ by
    by_cases hmi : m = i₀
    · exact hmi ▸ hi_pos
    · by_cases hmj : m = j₀
      · exact hmj ▸ hj_pos
      · have hm_mem : m ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi, hmj⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hm_mem
        rcases hm_mem with rfl | rfl
        · exact hk_pos
        · exact hl_pos
  obtain ⟨horth_f, hneg_f, -⟩ := simplex_biorthogonal_facts hv hu_norm hu_mem
  let base : Fin 4 → Fin 4 := fun m ↦ if m = 0 then 1 else 0
  have hbase_ne (m : Fin 4) : base m ≠ m := by fin_cases m <;> decide
  obtain ⟨hmem_P, -, -, -, -⟩ := simplex_halfspace_criteria hv u base hbase_ne
    (fun m j hjm ↦ horth_f m j (base m) hjm (hbase_ne m)) (fun m ↦ hneg_f m (base m) (hbase_ne m))
  let w : E3 := u i₀ + u j₀
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := hi_pos; rw [show u i₀ + u j₀ = w from rfl, h0, inner_zero_right] at this
    exact lt_irrefl 0 this
  have hray_mem : ∀ t : ℝ, 0 ≤ t → v 0 - t • w ∈ P := fun t ht ↦
    (hmem_P (v 0 - t • w)).mpr fun m ↦ by
      have hv0_le : ⟪v 0 - v (base m), u m⟫ ≤ 0 :=
        (hmem_P (v 0)).mp (subset_convexHull ℝ _ ⟨0, rfl⟩) m
      have hwm : 0 < ⟪w, u m⟫ := by rw [real_inner_comm]; exact hall_pos m
      rw [show (v 0 - t • w) - v (base m) = (v 0 - v (base m)) - t • w by abel,
        inner_sub_left, real_inner_smul_left]
      nlinarith [mul_nonneg ht hwm.le]
  obtain ⟨r, hr⟩ := hPs.isPolytope.isCompact.isBounded.subset_closedBall (v 0)
  have hbound : ∀ t : ℝ, 0 ≤ t → t * ‖w‖ ≤ r := fun t ht ↦ by
    have hm := Metric.mem_closedBall.mp (hr (hray_mem t ht))
    rwa [dist_eq_norm, show (v 0 - t • w) - v 0 = -(t • w) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht] at hm
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have := hbound ((|r| + 1) / ‖w‖) (div_nonneg (by positivity) hwn.le)
  rw [div_mul_cancel₀ _ hwn.ne'] at this
  linarith [le_abs_self r]

/-- **Proposition `\label{PropTetrPrism}`(1)** (`ConcNormals.tex`, lines 856 and 863): every
nondegenerate triangular prism `P` in `ℝ³` satisfies `10 ≤ maxNormalCount P`. -/
theorem maxNormalCount_triangularPrism_ge_ten {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsTriangularPrism P) : 10 ≤ maxNormalCount P := by
  obtain ⟨hPs, hPint, _⟩ := isSimplePolytope_of_isTriangularPrism hP
  by_contra hlt
  push Not at hlt
  exact not_all_vertices_isSkewVertex_of_isTriangularPrism hP fun v hv ↦
    all_vertices_isSkewVertex_of_maxNormalCount_lt_ten hPs hPint hlt hv

/-- Concrete witness combining `rightTriangularPrism_isSimplePolytope` and
`maxNormalCount_triangularPrism_ge_ten`: `rightTriangularPrism` is a 3D simple convex polytope
with nonempty interior, 6 vertices, and `10 ≤ maxNormalCount rightTriangularPrism`. -/
theorem rightTriangularPrism_witness :
    IsTriangularPrism rightTriangularPrism ∧ Convex.IsSimplePolytope rightTriangularPrism ∧
      (interior rightTriangularPrism).Nonempty ∧
      (rightTriangularPrism.extremePoints ℝ).ncard = 6 ∧
      10 ≤ maxNormalCount rightTriangularPrism :=
  let h := rightTriangularPrism_isSimplePolytope
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, maxNormalCount_triangularPrism_ge_ten h.1⟩

/-- **Proposition `\label{PropTetrPrism}`(2), proof (a)** (`ConcNormals.tex`, lines 857 and 867):
every nondegenerate tetrahedron `convexHull ℝ (range v)` in `ℝ³` satisfies `10 ≤ maxNormalCount P`,
proved by planar angle counting. -/
theorem maxNormalCount_tetrahedron_ge_ten {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) :
    10 ≤ maxNormalCount (convexHull ℝ (Set.range v)) := by
  have hPs := Convex.IsSimplex.isSimplePolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hPint := (isSimplex_of_affineIndependent_fin4 hv).nonempty_interior
  by_contra hlt
  push Not at hlt
  exact not_all_vertices_isSkewVertex_of_isSimplex hv fun w hw ↦
    all_vertices_isSkewVertex_of_maxNormalCount_lt_ten hPs hPint hlt hw

/-- **Proposition `\label{PropTetrPrism}`(2), proof (b)** (`ConcNormals.tex`, lines 857 and
869–870): every nondegenerate tetrahedron `convexHull ℝ (range v)` in `ℝ³` satisfies
`10 ≤ maxNormalCount P`, proved via the outer normal fan midpoint-hemisphere argument. -/
theorem maxNormalCount_tetrahedron_ge_ten_dual {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) :
    10 ≤ maxNormalCount (convexHull ℝ (Set.range v)) := by
  have hPs := Convex.IsSimplex.isSimplePolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hPint := (isSimplex_of_affineIndependent_fin4 hv).nonempty_interior
  by_contra hlt
  push Not at hlt
  exact not_all_vertices_isSkewVertex_of_isSimplex_dual hv fun w hw ↦
    all_vertices_isSkewVertex_of_maxNormalCount_lt_ten hPs hPint hlt hw

/-- Coordinate-free `Convex.IsSimplex` form of **Proposition `\label{PropTetrPrism}`(2)**: every
3-dimensional simplex `P ⊂ ℝ³` satisfies `10 ≤ maxNormalCount P`. -/
theorem maxNormalCount_isSimplex_ge_ten {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplex P) : 10 ≤ maxNormalCount P := by
  obtain ⟨_, s, rfl⟩ := hP
  let e : Fin 4 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := s.points ∘ e
  have hv : AffineIndependent ℝ v := s.independent.comp_embedding e.toEmbedding
  have hPeq : convexHull ℝ (Set.range v) = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hPeq]
  exact maxNormalCount_tetrahedron_ge_ten hv

end TetrahedronTenNormals

end Papers.arxiv_2406_01773
