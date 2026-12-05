module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import Papers.arxiv_2412_01475.Defs

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# General-Position Polygonization and Hausdorff Approximation in the Plane

This module formalizes the general-position chord condition, cyclic extreme-point polygonization,
and Hausdorff-metric approximation of arbitrary planar convex bodies by convex polygons whose
pairwise vertex chords are non-parallel, as needed for the limiting step in the proof of the main
theorem of J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`).

- **Pairwise non-parallel chords (`Papers.arxiv_2412_01475.HasPairwiseNonParallelChords`)**: the
  general-position
  condition asserting that distinct unordered pairs of vertices `{i, j} ≠ {a, b}` determine
  non-parallel chords $\langle L(q_i - q_j), q_a - q_b \rangle \ne 0$, together with
  non-collinearity of distinct triples
  (`Papers.arxiv_2412_01475.HasPairwiseNonParallelChords.not_collinear_three`)
  and absence of opposite parallel sides
  (`Papers.arxiv_2412_01475.HasPairwiseNonParallelChords.hasNoOppositeParallelSides`).
- **Convex-hull polygonization (`Papers.arxiv_2412_01475.exists_isPolygonBoundary_convexHull`)**:
  every finite
  planar point set in pairwise non-parallel chord general position whose convex hull has nonempty
  interior admits a cyclic counterclockwise enumeration of its extreme points forming an
  `IsPolygonBoundary` with pairwise non-parallel chords.
- **Hausdorff approximation by general-position polygons
  (`Papers.arxiv_2412_01475.exists_generalPolygon_hausdorffDist_lt`,
  `Papers.arxiv_2412_01475.exists_tendsto_generalPolygon`)**:
  every planar full-dimensional convex body $K \subseteq \mathbb{R}^2$ can be approximated
  arbitrarily closely (and hence by a convergent sequence) in the Hausdorff metric by convex
  polygons with pairwise non-parallel chords and no opposite parallel sides.

## Main declarations

- `Papers.arxiv_2412_01475.HasPairwiseNonParallelChords`,
  `Papers.arxiv_2412_01475.hasPairwiseNonParallelChords_def`,
  `Papers.arxiv_2412_01475.hasPairwiseNonParallelChords_iff`,
  `Papers.arxiv_2412_01475.HasPairwiseNonParallelChords.not_collinear_three`,
  `Papers.arxiv_2412_01475.HasPairwiseNonParallelChords.hasNoOppositeParallelSides`.
- `Papers.arxiv_2412_01475.exists_isPolygonBoundary_convexHull`.
- `Papers.arxiv_2412_01475.exists_generalPolygon_hausdorffDist_lt`,
  `Papers.arxiv_2412_01475.exists_tendsto_generalPolygon`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, proof of Theorem `\label{thm_main}`: general-position chord
  condition (`Papers.arxiv_2412_01475.HasPairwiseNonParallelChords`) and Hausdorff approximation
  of an arbitrary
  planar convex body by general-position convex polygons
  (`Papers.arxiv_2412_01475.exists_generalPolygon_hausdorffDist_lt`,
  `Papers.arxiv_2412_01475.exists_tendsto_generalPolygon`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Pairwise non-parallel chords -/

section NonParallelChords

/-- A finite planar vertex sequence $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ has *pairwise
non-parallel chords* if any two distinct unordered pairs $\{i, j\} \ne \{a, b\}$ of distinct
indices satisfy $\langle L(q_i - q_j),\, q_a - q_b \rangle \ne 0$. -/
def HasPairwiseNonParallelChords {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ⦃i j a b : Fin k⦄, i ≠ j → a ≠ b → ({i, j} : Finset (Fin k)) ≠ {a, b} →
    ⟪rotLeft (q i - q j), q a - q b⟫ ≠ 0

/-- Definitional unfolding of `HasPairwiseNonParallelChords`. -/
theorem hasPairwiseNonParallelChords_def {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin 2)) :
    HasPairwiseNonParallelChords q =
      ∀ ⦃i j a b : Fin k⦄, i ≠ j → a ≠ b → ({i, j} : Finset (Fin k)) ≠ {a, b} →
        ⟪rotLeft (q i - q j), q a - q b⟫ ≠ 0 :=
  rfl

/-- Logical characterization of `HasPairwiseNonParallelChords`. -/
@[simp, grind =]
theorem hasPairwiseNonParallelChords_iff {k : ℕ} {q : Fin k → EuclideanSpace ℝ (Fin 2)} :
    HasPairwiseNonParallelChords q ↔
      ∀ ⦃i j a b : Fin k⦄, i ≠ j → a ≠ b → ({i, j} : Finset (Fin k)) ≠ {a, b} →
        ⟪rotLeft (q i - q j), q a - q b⟫ ≠ 0 :=
  Iff.rfl

/-- Under `HasPairwiseNonParallelChords`, no three vertices with distinct indices are
collinear: $\langle L(q_j - q_i),\, q_l - q_i \rangle \ne 0$. -/
theorem HasPairwiseNonParallelChords.not_collinear_three {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hq : HasPairwiseNonParallelChords q)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⟪rotLeft (q j - q i), q l - q i⟫ ≠ 0 := by
  refine hq hij.symm hil.symm fun heq ↦ ?_
  have hj : j ∈ ({l, i} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self j {i}
  rcases Finset.mem_insert.mp hj with h1 | h2
  · exact hjl h1
  · exact hij (Finset.mem_singleton.mp h2).symm

private lemma inner_rotLeft_eq_zero_of_inner_eq_zero {d₁ d₂ u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (h1 : ⟪d₁, u⟫ = 0) (h2 : ⟪d₂, u⟫ = 0) :
    ⟪rotLeft d₁, d₂⟫ = 0 := by
  rw [inner_rotLeft_eq_det]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1 h2
  simp only [star_trivial] at h1 h2
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1'
  · exact mul_left_cancel₀ h0 (by linear_combination d₂ 1 * h1 - d₁ 1 * h2)
  · exact mul_left_cancel₀ h1' (by linear_combination d₁ 0 * h2 - d₂ 0 * h1)

private lemma exists_two_verts_in_supportFace {P : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hconv : P = convexHull ℝ (range q))
    (u : EuclideanSpace ℝ (Fin 2))
    (hns : ¬ ({x ∈ P | ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton) :
    ∃ i j : Fin k, i ≠ j ∧
      q i ∈ {x ∈ P | ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫} ∧
      q j ∈ {x ∈ P | ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫} := by
  classical
  set F : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ P | ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫}
  have hF_sub : F ⊆ convexHull ℝ (q '' {i : Fin k | q i ∈ F}) := by
    intro x hx
    have hxP : x ∈ convexHull ℝ (range q) := hconv ▸ hx.1
    rw [convexHull_range_eq_exists_affineCombination] at hxP
    obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hxP
    have hqP : ∀ i : Fin k, q i ∈ P := fun i ↦ hconv.symm ▸ subset_convexHull ℝ (range q) ⟨i, rfl⟩
    have hcomb_eq : s.affineCombination ℝ q w = ∑ i ∈ s, w i • q i :=
      s.affineCombination_eq_linear_combination q w hw_sum
    have hM_eq : ⟪s.affineCombination ℝ q w, u⟫ = ∑ i ∈ s, w i * ⟪q i, u⟫ := by
      rw [hcomb_eq, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left (q i) u (w i)
    set M : ℝ := ⟪s.affineCombination ℝ q w, u⟫
    have hdiff_sum : ∑ i ∈ s, w i * (M - ⟪q i, u⟫) = 0 := by
      calc ∑ i ∈ s, w i * (M - ⟪q i, u⟫)
          = (∑ i ∈ s, w i) * M - ∑ i ∈ s, w i * ⟪q i, u⟫ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 * M - M := by rw [hw_sum, ← hM_eq]
        _ = 0 := by ring
    have hdiff_nn : ∀ i ∈ s, 0 ≤ w i * (M - ⟪q i, u⟫) := fun i hi ↦
      mul_nonneg (hw_nn i hi) (sub_nonneg.mpr (hx.2 (q i) (hqP i)))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum
    let s' : Finset (Fin k) := s.filter (fun i ↦ 0 < w i)
    have hs'_sum : ∑ i ∈ s', w i = 1 := by
      rw [← hw_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      exact le_antisymm (not_lt.mp fun hp ↦ hni (Finset.mem_filter.mpr ⟨hi, hp⟩)) (hw_nn i hi)
    have hs'_eq : s'.centerMass w q = s.affineCombination ℝ q w := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hs'_sum, hcomb_eq]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      simp [le_antisymm (not_lt.mp fun hp ↦ hni (Finset.mem_filter.mpr ⟨hi, hp⟩)) (hw_nn i hi)]
    rw [← hs'_eq]
    refine Finset.centerMass_mem_convexHull s' (fun i hi ↦ (Finset.mem_filter.mp hi).2.le)
      (by rw [hs'_sum]; exact zero_lt_one) fun i hi ↦ ?_
    obtain ⟨his, hw_pos⟩ := Finset.mem_filter.mp hi
    have hqi_M : ⟪q i, u⟫ = M := by
      rcases mul_eq_zero.mp (hzero i his) with h0 | hsub <;> linarith
    exact ⟨i, ⟨hqP i, fun y hy ↦ by rw [hqi_M]; exact hx.2 y hy⟩, rfl⟩
  by_contra hnone; push Not at hnone
  have hsub_img : (q '' {i : Fin k | q i ∈ F}).Subsingleton := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact if hij : i = j then hij ▸ rfl else False.elim (hnone i j hij hi hj)
  have hconv_sub : (convexHull ℝ (q '' {i : Fin k | q i ∈ F})).Subsingleton := by
    rcases hsub_img.eq_empty_or_singleton with hempty | ⟨p, hp⟩
    · rw [hempty, convexHull_empty]; exact subsingleton_empty
    · rw [hp, convexHull_singleton]; exact subsingleton_singleton
  exact hns (hconv_sub.anti hF_sub)

/-- Every planar convex polygon whose vertices satisfy `HasPairwiseNonParallelChords` has
no opposite parallel sides (`HasNoOppositeParallelSides`). -/
theorem HasPairwiseNonParallelChords.hasNoOppositeParallelSides
    {P : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hP : IsPolygonBoundary P q) (hnp : HasPairwiseNonParallelChords q) :
    HasNoOppositeParallelSides P := by
  intro u hu
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨i, j, hij, hi_pos, hj_pos⟩ := exists_two_verts_in_supportFace hP.eq_convexHull u hboth.1
  obtain ⟨a, b, hab, ha_neg, hb_neg⟩ :=
    exists_two_verts_in_supportFace hP.eq_convexHull (-u) hboth.2
  have hdisj : ({i, j} : Finset (Fin k)) ≠ {a, b} := by
    intro heq
    have ha_in : a ∈ ({i, j} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self a {b}
    have ha_pos : q a ∈ {x ∈ P | ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫} := by
      rcases Finset.mem_insert.mp ha_in with rfl | hmem
      · exact hi_pos
      · rw [Finset.mem_singleton.mp hmem]; exact hj_pos
    obtain ⟨c, hc⟩ := hP.isConvexBody.nonempty_interior
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let z : EuclideanSpace ℝ (Fin 2) := c + (r / (2 * ‖u‖)) • u
    have hzP : z ∈ P := (hball.trans interior_subset) <| by
      rw [mem_ball, dist_eq_norm, show z - c = (r / (2 * ‖u‖)) • u by simp [z],
        norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hu_norm.ne']
      linarith
    have hc_le : ⟪c, u⟫ ≤ ⟪q a, u⟫ := ha_pos.2 c (interior_subset hc)
    have hc_ge : ⟪q a, u⟫ ≤ ⟪c, u⟫ := by
      have h : ⟪c, -u⟫ ≤ ⟪q a, -u⟫ := ha_neg.2 c (interior_subset hc)
      rw [inner_neg_right, inner_neg_right] at h; linarith
    have hz_le : ⟪z, u⟫ ≤ ⟪q a, u⟫ := ha_pos.2 z hzP
    have hz_val : ⟪z, u⟫ = ⟪c, u⟫ + (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by
      rw [show z = c + (r / (2 * ‖u‖)) • u from rfl, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hpos : 0 < (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
    linarith
  have h1 : ⟪q i - q j, u⟫ = 0 := by
    rw [inner_sub_left]; linarith [hi_pos.2 (q j) hj_pos.1, hj_pos.2 (q i) hi_pos.1]
  have h2 : ⟪q a - q b, u⟫ = 0 := by
    rw [inner_sub_left]
    have h1' : ⟪q b, -u⟫ ≤ ⟪q a, -u⟫ := ha_neg.2 (q b) hb_neg.1
    have h2' : ⟪q a, -u⟫ ≤ ⟪q b, -u⟫ := hb_neg.2 (q a) ha_neg.1
    rw [inner_neg_right, inner_neg_right] at h1' h2'; linarith
  exact hnp hij hab hdisj (inner_rotLeft_eq_zero_of_inner_eq_zero hu h1 h2)

end NonParallelChords

/-! ### Convex-hull polygonization of general-position planar point sets -/

section Polygonization

private def toComplex2 (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨x 0, x 1⟩

private noncomputable def polarArg (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (toComplex2 x)

private lemma toComplex2_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; apply Complex.ext <;> simp [toComplex2]⟩
  ext i; fin_cases i
  · simpa [toComplex2] using congrArg Complex.re h
  · simpa [toComplex2] using congrArg Complex.im h

private lemma norm_toComplex2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex2 x‖ = ‖x‖ := by
  have h1 : ‖toComplex2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [toComplex2, sq]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (toComplex2 x), norm_nonneg x]

private lemma coord_zero_eq_norm_mul_cos_polarArg (x : EuclideanSpace ℝ (Fin 2)) :
    x 0 = ‖x‖ * Real.cos (polarArg x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hzc : toComplex2 x ≠ 0 := (toComplex2_eq_zero_iff x).not.mpr hx
    rw [polarArg, ← norm_toComplex2, Complex.cos_arg hzc,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hzc)]
    rfl

private lemma coord_one_eq_norm_mul_sin_polarArg (x : EuclideanSpace ℝ (Fin 2)) :
    x 1 = ‖x‖ * Real.sin (polarArg x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hzc : toComplex2 x ≠ 0 := (toComplex2_eq_zero_iff x).not.mpr hx
    rw [polarArg, ← norm_toComplex2, Complex.sin_arg (toComplex2 x),
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hzc)]
    rfl

private lemma inner_rotLeft_eq_norm_mul_sin_polarArg (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotLeft x, y⟫ = ‖x‖ * ‖y‖ * Real.sin (polarArg y - polarArg x) := by
  rw [inner_rotLeft_eq_det, Real.sin_sub,
    coord_zero_eq_norm_mul_cos_polarArg x, coord_one_eq_norm_mul_sin_polarArg x,
    coord_zero_eq_norm_mul_cos_polarArg y, coord_one_eq_norm_mul_sin_polarArg y]
  ring

private lemma eq_pos_smul_of_polarArg_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (harg : polarArg x = polarArg y) :
    y = (‖y‖ / ‖x‖) • x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [coord_zero_eq_norm_mul_cos_polarArg y, coord_zero_eq_norm_mul_cos_polarArg x, harg]
    field_simp [hnx]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [coord_one_eq_norm_mul_sin_polarArg y, coord_one_eq_norm_mul_sin_polarArg x, harg]
    field_simp [hnx]

private lemma planar_basis_decomp {u v : EuclideanSpace ℝ (Fin 2)}
    (hD : ⟪rotLeft u, v⟫ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    x = (⟪rotLeft x, v⟫ / ⟪rotLeft u, v⟫) • u +
        (⟪rotLeft u, x⟫ / ⟪rotLeft u, v⟫) • v := by
  set D : ℝ := ⟪rotLeft u, v⟫
  have hD_eq : D = u 0 * v 1 - u 1 * v 0 := inner_rotLeft_eq_det u v
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;>
    apply mul_right_cancel₀ hD <;>
    rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hD,
      div_mul_eq_mul_div, div_mul_cancel₀ _ hD, inner_rotLeft_eq_det x v,
      inner_rotLeft_eq_det u x, hD_eq] <;>
    ring

private lemma notMem_interior_of_mem_extremePoints {P : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P.extremePoints ℝ) :
    x ∉ interior P := by
  intro hx_int
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hsub : ball x r ⊆ P := hball.trans interior_subset
  let e : EuclideanSpace ℝ (Fin 2) := (r / 2) • WithLp.toLp 2 ![1, 0]
  have he_norm : ‖e‖ = r / 2 := by
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have h1 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), h1, mul_one]
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; linarith
  have hplus : x + e ∈ P := hsub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]; linarith
  have hminus : x - e ∈ P := hsub <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]; linarith
  have hopen : x ∈ openSegment ℝ (x - e) (x + e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring⟩
  exact he_ne (sub_eq_self.mp (hx.2 hminus hplus hopen))

private lemma eq_of_extremePoints_eq_pos_smul {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP_conv : Convex ℝ P) (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ)
    {t : ℝ} (ht : 0 < t) (hyx : y = t • x) :
    x = y := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hy_int : y ∈ interior P := by
      have hcomb : (1 - t) • (0 : EuclideanSpace ℝ (Fin 2)) + t • x = y := by
        rw [smul_zero, zero_add, hyx]
      rw [← hcomb]
      exact hP_conv.combo_interior_self_mem_interior h0_int hx.1 (by linarith) ht.le (by ring)
    exact False.elim (notMem_interior_of_mem_extremePoints hy hy_int)
  · simp [hyx]
  · have hx_int : x ∈ interior P := by
      have hcomb : (1 - t⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) + t⁻¹ • y = x := by
        rw [smul_zero, zero_add, hyx, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [← hcomb]
      have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
      have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
      exact hP_conv.combo_interior_self_mem_interior h0_int hy.1 (by linarith) ht_inv_pos.le
        (by ring)
    exact False.elim (notMem_interior_of_mem_extremePoints hx hx_int)

private lemma three_le_card_of_zero_mem_interior_convexHull
    {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (E : Set _))) :
    3 ≤ E.card := by
  by_contra hlt
  have hle2 : E.card ≤ 2 := by omega
  have hex_line : ∃ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), n ≠ 0 ∧ ∀ x ∈ E, ⟪x, n⟫ = c := by
    by_cases h0 : E = ∅
    · subst h0
      refine ⟨WithLp.toLp 2 ![1, 0], 0, ?_, by simp⟩
      intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases h1 : E.erase a = ∅
      · refine ⟨WithLp.toLp 2 ![1, 0], ⟪a, WithLp.toLp 2 ![1, 0]⟫, ?_, fun x hx ↦ ?_⟩
        · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
        · have hxa : x = a := by
            by_contra hne
            have hmem : x ∈ E.erase a := Finset.mem_erase.mpr ⟨hne, hx⟩
            simp [h1] at hmem
          rw [hxa]
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hcard_er : (E.erase a).card ≤ 1 := by
          have := Finset.card_erase_of_mem ha; omega
        have hsub_ab : ∀ x ∈ E, x = a ∨ x = b := fun x hx ↦
          if hxa : x = a then Or.inl hxa else
            Or.inr (@Finset.card_le_one_iff _ (E.erase a) |>.mp hcard_er
              (Finset.mem_erase.mpr ⟨hxa, hx⟩) hb)
        refine ⟨rotLeft (b - a), ⟪a, rotLeft (b - a)⟫,
          fun hz ↦ hba (sub_eq_zero.mp (by simpa using congrArg rotRight hz)), fun x hx ↦ ?_⟩
        rcases hsub_ab x hx with hxa | hxb
        · rw [hxa]
        · rw [hxb]
          have h0' : ⟪b - a, rotLeft (b - a)⟫ = 0 := by
            rw [real_inner_comm]; exact inner_rotLeft_self (b - a)
          rw [inner_sub_left] at h0'; linarith
  obtain ⟨n, c, hn, hE_line⟩ := hex_line
  have hconv_line : convexHull ℝ (E : Set _) ⊆ {x | ⟪x, n⟫ = c} := by
    refine convexHull_min hE_line ?_
    intro x hx y hy a b _ _ hab
    change ⟪a • x + b • y, n⟫ = c
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
    linear_combination c * hab
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior
    (0 : EuclideanSpace ℝ (Fin 2)) h0_int
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ convexHull ℝ (E : Set _) :=
    hball.trans interior_subset
  have h0_val : (0 : ℝ) = c := by simpa using hconv_line (interior_subset h0_int)
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let z : EuclideanSpace ℝ (Fin 2) := (r / (2 * ‖n‖)) • n
  have hz_mem : z ∈ convexHull ℝ (E : Set _) := hsub <| by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hn_pos.ne']
    linarith
  have hz_val : ⟪z, n⟫ = c := hconv_line hz_mem
  rw [show z = (r / (2 * ‖n‖)) • n from rfl, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← h0_val] at hz_val
  have hpos : 0 < (r / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
  linarith

private lemma exists_strictMono_polarArg_enum {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn polarArg (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q : Fin E.card → EuclideanSpace ℝ (Fin 2),
      Set.range q = (E : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Function.Injective q ∧
      StrictMono (fun i : Fin E.card ↦ polarArg (q i)) := by
  classical
  let Θ : Finset ℝ := E.image polarArg
  have hcard : Θ.card = E.card := Finset.card_image_of_injOn hinj
  let emb : Fin E.card ↪o ℝ := Θ.orderEmbOfFin hcard
  have hex : ∀ i : Fin E.card, ∃ x ∈ E, polarArg x = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Θ hcard i)
  let q : Fin E.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ (hex i).choose
  have hq_mem : ∀ i, q i ∈ E := fun i ↦ (hex i).choose_spec.1
  have hq_arg : ∀ i, polarArg (q i) = emb i := fun i ↦ (hex i).choose_spec.2
  have hmono : StrictMono (fun i : Fin E.card ↦ polarArg (q i)) := fun i j hij ↦ by
    dsimp only; rw [hq_arg i, hq_arg j]; exact emb.strictMono hij
  have hq_inj : Function.Injective q := fun i j hij ↦
    hmono.injective (congrArg polarArg hij)
  refine ⟨q, ?_, hq_inj, hmono⟩
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hq_mem i, fun hx ↦ ?_⟩
  have hx_range : polarArg x ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem polarArg hx)
  obtain ⟨i, hi⟩ := hx_range
  exact ⟨i, hinj (hq_mem i) hx (by rw [hq_arg, hi])⟩

private lemma inner_edge_normal_left (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, rotRight (y - x)⟫ = ⟪rotLeft x, y⟫ := by
  rw [real_inner_comm, inner_rotRight_left, inner_sub_left, real_inner_comm (rotLeft x) x,
    inner_rotLeft_self, sub_zero, real_inner_comm]

private lemma inner_edge_normal_right (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, rotRight (y - x)⟫ = ⟪rotLeft x, y⟫ := by
  have h0 : ⟪y - x, rotRight (y - x)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_rotRight_self (y - x)
  rw [inner_sub_left] at h0
  linarith [inner_edge_normal_left x y]

private lemma cyclic_gap_bounds {k : ℕ} (hk : 3 ≤ k)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq_ne : ∀ i, q i ≠ 0)
    (hmono : StrictMono (fun i : Fin k ↦ polarArg (q i)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)))
    (i : Fin k) :
    let hk0 : 0 < k := by omega
    let j := nextFin hk0 i
    let Δ := if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
             else polarArg (q j) + 2 * Real.pi - polarArg (q i)
    0 < Δ ∧ Δ < Real.pi := by
  intro hk0 j Δ
  have harg_gt : ∀ l : Fin k, -Real.pi < polarArg (q l) := fun l ↦ Complex.neg_pi_lt_arg _
  have harg_le : ∀ l : Fin k, polarArg (q l) ≤ Real.pi := fun l ↦ Complex.arg_le_pi _
  have hΔ_pos : 0 < Δ := by
    by_cases hlt : i.1 + 1 < k
    · have hij : i < j := by
        change i.1 < (i.1 + 1) % k; rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [Δ, hlt, ↓reduceIte]; linarith [hmono hij]
    · simp only [Δ, hlt, ↓reduceIte]; linarith [harg_gt j, harg_le i]
  refine ⟨hΔ_pos, ?_⟩
  by_contra hge; push Not at hge
  have hno_half : ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      (∀ l : Fin k, ⟪q l, n⟫ ≤ 0) → False := fun n hn hle ↦ by
    have hconv_le : convexHull ℝ (range q) ⊆ {x | ⟪x, n⟫ ≤ 0} := by
      refine convexHull_min (by rintro _ ⟨l, rfl⟩; exact hle l) ?_
      intro x hx y hy a b ha hb _
      have hx' : ⟪x, n⟫ ≤ 0 := hx
      have hy' : ⟪y, n⟫ ≤ 0 := hy
      change ⟪a • x + b • y, n⟫ ≤ 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior
      (0 : EuclideanSpace ℝ (Fin 2)) h0_int
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    let z : EuclideanSpace ℝ (Fin 2) := (r / (2 * ‖n‖)) • n
    have hz_mem : z ∈ convexHull ℝ (range q) := (hball.trans interior_subset) <| by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hn_pos.ne']
      linarith
    have hz_le : ⟪z, n⟫ ≤ 0 := hconv_le hz_mem
    rw [show z = (r / (2 * ‖n‖)) • n from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hz_le
    have hpos : 0 < (r / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
    linarith
  by_cases hlt : i.1 + 1 < k
  · simp only [Δ, hlt, ↓reduceIte] at hge
    have hj_val : j.1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
    refine hno_half (rotLeft (q i))
      (fun h0 ↦ hq_ne i (by simpa using congrArg rotRight h0)) fun l ↦ ?_
    rw [real_inner_comm, inner_rotLeft_eq_norm_mul_sin_polarArg]
    have hsin : Real.sin (polarArg (q l) - polarArg (q i)) ≤ 0 := by
      by_cases hli : l ≤ i
      · have hle_arg : polarArg (q l) ≤ polarArg (q i) := hmono.monotone hli
        have hqi_nonpos : polarArg (q i) ≤ 0 := by linarith [harg_le j]
        have hnonneg : 0 ≤ Real.sin (-(polarArg (q l) - polarArg (q i))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [harg_gt l])
        rw [Real.sin_neg] at hnonneg; linarith
      · have hjl : j ≤ l := by
          change j.1 ≤ l.1; rw [hj_val]; exact Nat.succ_le_of_lt (not_le.mp hli)
        have hge_arg : polarArg (q j) ≤ polarArg (q l) := hmono.monotone hjl
        have hnonneg : 0 ≤ Real.sin (2 * Real.pi - (polarArg (q l) - polarArg (q i))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [harg_le l, harg_gt i]) (by linarith)
        rw [Real.sin_two_pi_sub] at hnonneg; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
  · simp only [Δ, hlt, ↓reduceIte] at hge
    have hi_last : i.1 = k - 1 := by omega
    have hj_val0 : j.1 = 0 := by
      change (i.1 + 1) % k = 0; rw [hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
    refine hno_half (-rotLeft (q j))
      (fun h0 ↦ hq_ne j (by simpa using congrArg rotRight (neg_eq_zero.mp h0))) fun l ↦ ?_
    rw [inner_neg_right, real_inner_comm, inner_rotLeft_eq_norm_mul_sin_polarArg]
    have hjl : j ≤ l := by change j.1 ≤ l.1; rw [hj_val0]; exact Nat.zero_le _
    have hli : l ≤ i := by change l.1 ≤ i.1; rw [hi_last]; omega
    have hsin : 0 ≤ Real.sin (polarArg (q l) - polarArg (q j)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmono.monotone hjl])
        (by linarith [hmono.monotone hli])
    have hprod : 0 ≤ ‖q j‖ * ‖q l‖ * Real.sin (polarArg (q l) - polarArg (q j)) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
    linarith

private lemma inner_rotLeft_next_pos {k : ℕ} (hk : 3 ≤ k)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq_ne : ∀ i, q i ≠ 0)
    (hmono : StrictMono (fun i : Fin k ↦ polarArg (q i)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)))
    (i : Fin k) :
    0 < ⟪rotLeft (q i), q (nextFin (by omega) i)⟫ := by
  have hgap := cyclic_gap_bounds hk hq_ne hmono h0_int i
  set j := nextFin (by omega : 0 < k) i
  rw [inner_rotLeft_eq_norm_mul_sin_polarArg]
  have hsin : 0 < Real.sin (polarArg (q j) - polarArg (q i)) := by
    by_cases hlt : i.1 + 1 < k
    · simp only [hlt, ↓reduceIte] at hgap
      exact Real.sin_pos_of_pos_of_lt_pi hgap.1 hgap.2
    · simp only [hlt, ↓reduceIte] at hgap
      have heq : polarArg (q j) - polarArg (q i) =
          (polarArg (q j) + 2 * Real.pi - polarArg (q i)) - 2 * Real.pi := by ring
      rw [heq, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi hgap.1 hgap.2
  exact mul_pos (mul_pos (norm_pos_iff.mpr (hq_ne i)) (norm_pos_iff.mpr (hq_ne j))) hsin

private lemma not_in_open_sector_of_ne_endpoints {k : ℕ} (hk : 3 ≤ k)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq_ne : ∀ i, q i ≠ 0)
    (hmono : StrictMono (fun i : Fin k ↦ polarArg (q i)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)))
    {i l : Fin k} (hli : l ≠ i) (hlj : l ≠ nextFin (by omega) i) :
    ¬ (0 < ⟪rotLeft (q i), q l⟫ ∧ 0 < ⟪rotLeft (q l), q (nextFin (by omega) i)⟫) := by
  rintro ⟨h1, h2⟩
  set j := nextFin (by omega : 0 < k) i
  have hgap := cyclic_gap_bounds hk hq_ne hmono h0_int i
  change 0 < (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
    else polarArg (q j) + 2 * Real.pi - polarArg (q i)) ∧
    (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
    else polarArg (q j) + 2 * Real.pi - polarArg (q i)) < Real.pi at hgap
  rw [inner_rotLeft_eq_norm_mul_sin_polarArg] at h1 h2
  have hsin1 : 0 < Real.sin (polarArg (q l) - polarArg (q i)) :=
    pos_of_mul_pos_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsin2 : 0 < Real.sin (polarArg (q j) - polarArg (q l)) :=
    pos_of_mul_pos_right h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have harg_gt : ∀ m : Fin k, -Real.pi < polarArg (q m) := fun m ↦ Complex.neg_pi_lt_arg _
  have harg_le : ∀ m : Fin k, polarArg (q m) ≤ Real.pi := fun m ↦ Complex.arg_le_pi _
  by_cases hlt : i.1 + 1 < k
  · simp only [hlt, ↓reduceIte] at hgap
    have hj_val : j.1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have hcase : l < i ∨ j < l := by
      have hne1 : l.1 ≠ i.1 := fun h ↦ hli (Fin.ext h)
      have hne2 : l.1 ≠ i.1 + 1 := fun h ↦ hlj (Fin.ext (by rw [hj_val]; exact h))
      exact if hli' : l.1 < i.1 then Or.inl hli' else Or.inr (by change j.1 < l.1; omega)
    rcases hcase with hli' | hjl'
    · have harg_lt : polarArg (q l) < polarArg (q i) := hmono hli'
      have hgt_pi : Real.pi < polarArg (q i) - polarArg (q l) := by
        by_contra hle; push Not at hle
        have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        have hneg : polarArg (q l) - polarArg (q i) = -(polarArg (q i) - polarArg (q l)) := by ring
        rw [hneg, Real.sin_neg] at hsin1; linarith
      have hnonneg : 0 ≤ Real.sin (2 * Real.pi - (polarArg (q j) - polarArg (q l))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [harg_le j, harg_gt l])
          (by linarith [hgap.1])
      rw [Real.sin_two_pi_sub] at hnonneg; linarith
    · have harg_lt : polarArg (q j) < polarArg (q l) := hmono hjl'
      have hgt_pi : Real.pi < polarArg (q l) - polarArg (q j) := by
        by_contra hle; push Not at hle
        have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        have hneg : polarArg (q j) - polarArg (q l) = -(polarArg (q l) - polarArg (q j)) := by ring
        rw [hneg, Real.sin_neg] at hsin2; linarith
      have hnonneg : 0 ≤ Real.sin (2 * Real.pi - (polarArg (q l) - polarArg (q i))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [harg_le l, harg_gt i])
          (by linarith [hgap.1])
      rw [Real.sin_two_pi_sub] at hnonneg; linarith
  · simp only [hlt, ↓reduceIte] at hgap
    have hi_last : i.1 = k - 1 := by omega
    have hj_val0 : j.1 = 0 := by
      change (i.1 + 1) % k = 0; rw [hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
    have hjl' : j < l := by
      have hne : l.1 ≠ 0 := fun h ↦ hlj (Fin.ext (by rw [hj_val0]; exact h))
      change j.1 < l.1; rw [hj_val0]; omega
    have hli' : l < i := by
      have hne : l.1 ≠ k - 1 := fun h ↦ hli (Fin.ext (by rw [hi_last]; exact h))
      change l.1 < i.1; rw [hi_last]; omega
    have harg1 : polarArg (q j) < polarArg (q l) := hmono hjl'
    have harg2 : polarArg (q l) < polarArg (q i) := hmono hli'
    rcases le_or_gt (polarArg (q l) - polarArg (q j)) Real.pi with hle | hgt
    · have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
      have hneg : polarArg (q j) - polarArg (q l) = -(polarArg (q l) - polarArg (q j)) := by ring
      rw [hneg, Real.sin_neg] at hsin2; linarith
    · have hle : polarArg (q i) - polarArg (q l) ≤ Real.pi := by linarith [hgap.2]
      have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
      have hneg : polarArg (q l) - polarArg (q i) = -(polarArg (q i) - polarArg (q l)) := by ring
      rw [hneg, Real.sin_neg] at hsin1; linarith

private lemma extreme_contradiction_of_decomp {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP_conv : Convex ℝ P) (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P)
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ)
    (hwu : w ≠ u) {a b : ℝ} (ha_neg : a < 0) (hab_ge : 1 ≤ a + b)
    (hdecomp : w = a • u + b • v) : False := by
  have hb_pos : 0 < b := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have hna_pos : 0 < -a := by linarith
  rcases eq_or_lt_of_le hab_ge with hab_eq | hab_gt
  · have hopen : v ∈ openSegment ℝ w u :=
      ⟨1 / b, (-a) / b, div_pos one_pos hb_pos, div_pos hna_pos hb_pos,
        by field_simp [hb_pos.ne']; linarith, by
          ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdecomp]
          field_simp [hb_pos.ne']; ring⟩
    have hwv : w = v := hv.2 hw.1 hu.1 hopen
    have hb1 : b = 1 - a := by linarith
    have hau : a • (u - v) = 0 := by
      have hv_eq : v = a • u + (1 - a) • v := by
        calc v = w := hwv.symm
          _ = a • u + b • v := hdecomp
          _ = a • u + (1 - a) • v := by rw [hb1]
      calc a • (u - v) = a • u + (1 - a) • v - v := by rw [smul_sub, sub_smul, one_smul]; abel
        _ = 0 := sub_eq_zero.mpr hv_eq.symm
    exact hwu (hwv.trans (sub_eq_zero.mp ((smul_eq_zero.mp hau).resolve_left ha_neg.ne)).symm)
  · have hab1_pos : 0 < a + b - 1 := by linarith
    have hcomb_P : (1 / (1 - a)) • w + ((-a) / (1 - a)) • u ∈ P :=
      hP_conv hw.1 hu.1 (div_nonneg zero_le_one h1a_pos.le) (div_nonneg hna_pos.le h1a_pos.le)
        (by field_simp [h1a_pos.ne']; ring)
    have hv_int : v ∈ interior P := by
      have hrepr : ((a + b - 1) / b) • (0 : EuclideanSpace ℝ (Fin 2)) +
          ((1 - a) / b) • ((1 / (1 - a)) • w + ((-a) / (1 - a)) • u) = v := by
        ext r; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hdecomp]
        field_simp [hb_pos.ne', h1a_pos.ne']; ring
      rw [← hrepr]
      exact hP_conv.combo_interior_self_mem_interior h0_int hcomb_P
        (div_pos hab1_pos hb_pos) (div_nonneg h1a_pos.le hb_pos.le)
        (by field_simp [hb_pos.ne']; ring)
    exact notMem_interior_of_mem_extremePoints hv hv_int

private lemma edge_normal_strict_lt {k : ℕ} (hk : 3 ≤ k)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq_inj : Function.Injective q)
    (hmono : StrictMono (fun i : Fin k ↦ polarArg (q i)))
    (hq_ext : ∀ l, q l ∈ (convexHull ℝ (range q)).extremePoints ℝ)
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)))
    {hk0 : 0 < k} (i l : Fin k) (hli : l ≠ i) (hlj : l ≠ nextFin hk0 i) :
    ⟪q l, rotRight (q (nextFin hk0 i) - q i)⟫ < ⟪rotLeft (q i), q (nextFin hk0 i)⟫ := by
  set j := nextFin hk0 i
  set P := convexHull ℝ (range q)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hq_ne : ∀ m, q m ≠ 0 := fun m hm ↦
    notMem_interior_of_mem_extremePoints (hq_ext m) (hm ▸ h0_int)
  set D : ℝ := ⟪rotLeft (q i), q j⟫
  have hD_pos : 0 < D := inner_rotLeft_next_pos hk hq_ne hmono h0_int i
  set a : ℝ := ⟪rotLeft (q l), q j⟫ / D
  set b : ℝ := ⟪rotLeft (q i), q l⟫ / D
  have hdecomp : q l = a • q i + b • q j := planar_basis_decomp hD_pos.ne' (q l)
  set n : EuclideanSpace ℝ (Fin 2) := rotRight (q j - q i)
  have hql_n : ⟪q l, n⟫ = (a + b) * D := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_edge_normal_left, inner_edge_normal_right]; ring
  have hnot_both_nn : a < 0 ∨ b < 0 := by
    by_contra hboth; push Not at hboth
    rcases eq_or_lt_of_le hboth.1 with ha0 | ha_pos
    · have hb_pos : 0 < b :=
        (eq_or_lt_of_le hboth.2).elim
          (fun hb0 ↦ False.elim (hq_ne l (by simp [hdecomp, ← ha0, ← hb0]))) id
      exact hlj (hq_inj (eq_of_extremePoints_eq_pos_smul hP_conv h0_int (hq_ext j) (hq_ext l)
        hb_pos (by rw [hdecomp, ← ha0, zero_smul, zero_add])).symm)
    · rcases eq_or_lt_of_le hboth.2 with hb0 | hb_pos
      · exact hli (hq_inj (eq_of_extremePoints_eq_pos_smul hP_conv h0_int (hq_ext i) (hq_ext l)
          ha_pos (by rw [hdecomp, ← hb0, zero_smul, add_zero])).symm)
      · exact not_in_open_sector_of_ne_endpoints hk hq_ne hmono h0_int hli hlj
          ⟨(div_pos_iff_of_pos_right hD_pos).mp hb_pos,
           (div_pos_iff_of_pos_right hD_pos).mp ha_pos⟩
  by_contra hge; push Not at hge
  have hab_ge : 1 ≤ a + b := by nlinarith [hql_n, hD_pos]
  rcases hnot_both_nn with ha_neg | hb_neg
  · exact extreme_contradiction_of_decomp hP_conv h0_int (hq_ext i) (hq_ext j) (hq_ext l)
      (hq_inj.ne hli) ha_neg hab_ge hdecomp
  · exact extreme_contradiction_of_decomp (a := b) (b := a) hP_conv h0_int
      (hq_ext j) (hq_ext i) (hq_ext l) (hq_inj.ne hlj) hb_neg (by linarith)
      (by rw [add_comm]; exact hdecomp)

private lemma exists_sector_covering {k : ℕ} (hk : 3 ≤ k)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq_ne : ∀ i, q i ≠ 0)
    (hmono : StrictMono (fun i : Fin k ↦ polarArg (q i)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin k,
      0 ≤ ⟪rotLeft (q i), x⟫ ∧ 0 ≤ ⟪rotLeft x, q (nextFin (by omega) i)⟫ := by
  classical
  have hk0 : 0 < k := by omega
  have harg_gt_x : -Real.pi < polarArg x := Complex.neg_pi_lt_arg _
  have harg_le_x : polarArg x ≤ Real.pi := Complex.arg_le_pi _
  let s : Finset (Fin k) := Finset.univ.filter (fun l ↦ polarArg (q l) ≤ polarArg x)
  by_cases hs : s.Nonempty
  · let i : Fin k := s.max' hs
    have hi_le : polarArg (q i) ≤ polarArg x := (Finset.mem_filter.mp (s.max'_mem hs)).2
    set j := nextFin hk0 i
    have hgap := cyclic_gap_bounds hk hq_ne hmono h0_int i
    change 0 < (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
      else polarArg (q j) + 2 * Real.pi - polarArg (q i)) ∧
      (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
      else polarArg (q j) + 2 * Real.pi - polarArg (q i)) < Real.pi at hgap
    refine ⟨i, ?_, ?_⟩
    · rw [inner_rotLeft_eq_norm_mul_sin_polarArg]
      refine mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) ?_)
      by_cases hlt : i.1 + 1 < k
      · simp only [hlt, ↓reduceIte] at hgap
        have hj_not : j ∉ s := fun hj_s ↦ by
          have hij : i < j := by
            change i.1 < (i.1 + 1) % k; rw [Nat.mod_eq_of_lt hlt]; omega
          exact not_le_of_gt hij (s.le_max' j hj_s)
        have hx_lt : polarArg x < polarArg (q j) :=
          not_le.mp fun hge ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
        linarith [hgap.2]
      · simp only [hlt, ↓reduceIte] at hgap
        have hqj_gt : -Real.pi < polarArg (q j) := Complex.neg_pi_lt_arg _
        linarith [hgap.2]
    · rw [inner_rotLeft_eq_norm_mul_sin_polarArg]
      refine mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      by_cases hlt : i.1 + 1 < k
      · simp only [hlt, ↓reduceIte] at hgap
        have hj_not : j ∉ s := fun hj_s ↦ by
          have hij : i < j := by
            change i.1 < (i.1 + 1) % k; rw [Nat.mod_eq_of_lt hlt]; omega
          exact not_le_of_gt hij (s.le_max' j hj_s)
        have hx_lt : polarArg x < polarArg (q j) :=
          not_le.mp fun hge ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hgap.2])
      · simp only [hlt, ↓reduceIte] at hgap
        have hqj_gt : -Real.pi < polarArg (q j) := Complex.neg_pi_lt_arg _
        have heq : polarArg (q j) - polarArg x =
            (polarArg (q j) + 2 * Real.pi - polarArg x) - 2 * Real.pi := by ring
        rw [heq, Real.sin_sub_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hgap.2])
  · let i : Fin k := ⟨k - 1, by omega⟩
    set j := nextFin hk0 i
    have hgap := cyclic_gap_bounds hk hq_ne hmono h0_int i
    change 0 < (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
      else polarArg (q j) + 2 * Real.pi - polarArg (q i)) ∧
      (if i.1 + 1 < k then polarArg (q j) - polarArg (q i)
      else polarArg (q j) + 2 * Real.pi - polarArg (q i)) < Real.pi at hgap
    have hnot_lt : ¬ (i.1 + 1 < k) := by simp [i]; omega
    simp only [hnot_lt, ↓reduceIte] at hgap
    have hx_lt : polarArg x < polarArg (q j) :=
      not_le.mp fun hge ↦ hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩⟩
    have hqi_le : polarArg (q i) ≤ Real.pi := Complex.arg_le_pi _
    refine ⟨i, ?_, ?_⟩
    · rw [inner_rotLeft_eq_norm_mul_sin_polarArg]
      refine mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      have heq : polarArg x - polarArg (q i) =
          (polarArg x + 2 * Real.pi - polarArg (q i)) - 2 * Real.pi := by ring
      rw [heq, Real.sin_sub_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hgap.2])
    · rw [inner_rotLeft_eq_norm_mul_sin_polarArg]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hgap.2]))

private lemma exists_isPolygonBoundary_of_zero_mem_interior
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)),
      3 ≤ k ∧
      Function.Injective q ∧
      IsPolygonBoundary (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) q ∧
      (∀ i, q i ∈ extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      Set.range q ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (S : Set _)
  have hP_body : IsConvexBody P :=
    ⟨convex_convexHull ℝ _, S.finite_toSet.isCompact_convexHull ℝ, ⟨0, h0_int⟩⟩
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := S.filter (fun x ↦ x ∈ P.extremePoints ℝ)
  have hE_eq : (E : Set (EuclideanSpace ℝ (Fin 2))) = P.extremePoints ℝ := by
    ext x
    simp only [E, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨And.right, fun hx ↦ ⟨extremePoints_convexHull_subset hx, hx⟩⟩
  have hP_eq_E : P = convexHull ℝ (E : Set _) := by
    rw [hE_eq, hP_body.isCompact.convexHull_extremePoints hP_body.convex]
  have hcard3 : 3 ≤ E.card :=
    three_le_card_of_zero_mem_interior_convexHull (hP_eq_E ▸ h0_int)
  have hinj_arg : Set.InjOn polarArg (E : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy harg
    have hx_ext : x ∈ P.extremePoints ℝ := hE_eq ▸ hx
    have hy_ext : y ∈ P.extremePoints ℝ := hE_eq ▸ hy
    have hx_ne : x ≠ 0 := fun h0 ↦ notMem_interior_of_mem_extremePoints hx_ext (h0 ▸ h0_int)
    have hy_ne : y ≠ 0 := fun h0 ↦ notMem_interior_of_mem_extremePoints hy_ext (h0 ▸ h0_int)
    exact eq_of_extremePoints_eq_pos_smul hP_body.convex h0_int hx_ext hy_ext
      (div_pos (norm_pos_iff.mpr hy_ne) (norm_pos_iff.mpr hx_ne))
      (eq_pos_smul_of_polarArg_eq hx_ne harg)
  obtain ⟨q, hq_range, hq_inj, hmono⟩ := exists_strictMono_polarArg_enum hinj_arg
  have hP_eq_q : P = convexHull ℝ (range q) := by rw [hq_range, ← hP_eq_E]
  have h0_int_q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (range q)) :=
    hP_eq_q ▸ h0_int
  have hq_ext_q : ∀ i, q i ∈ (convexHull ℝ (range q)).extremePoints ℝ := fun i ↦ by
    rw [← hP_eq_q, ← hE_eq, ← hq_range]; exact mem_range_self i
  have hq_ne : ∀ i, q i ≠ 0 := fun i hi ↦
    notMem_interior_of_mem_extremePoints (hq_ext_q i) (hi ▸ h0_int_q)
  have hpos : 0 < E.card := by omega
  have hle_P : ∀ (i : Fin E.card) (y : EuclideanSpace ℝ (Fin 2)), y ∈ P →
      ⟪y, rotRight (q (nextFin hpos i) - q i)⟫ ≤ ⟪rotLeft (q i), q (nextFin hpos i)⟫ := by
    intro i y hy
    set j := nextFin hpos i
    set n := rotRight (q j - q i)
    set D := ⟪rotLeft (q i), q j⟫
    have hverts : ∀ l : Fin E.card, ⟪q l, n⟫ ≤ D := fun l ↦ by
      by_cases hli : l = i
      · rw [hli, inner_edge_normal_left]
      · by_cases hlj : l = j
        · rw [hlj, inner_edge_normal_right]
        · exact (edge_normal_strict_lt hcard3 hq_inj hmono hq_ext_q h0_int_q i l hli hlj).le
    rw [hP_eq_q] at hy
    have hconv_sub : convexHull ℝ (range q) ⊆ {z : EuclideanSpace ℝ (Fin 2) | ⟪z, n⟫ ≤ D} := by
      refine convexHull_min (by rintro _ ⟨l, rfl⟩; exact hverts l) ?_
      intro x hx z hz a b ha hb hab
      have hx' : ⟪x, n⟫ ≤ D := hx
      have hz' : ⟪z, n⟫ ≤ D := hz
      change ⟪a • x + b • z, n⟫ ≤ D
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * ⟪x, n⟫ + b * ⟪z, n⟫ ≤ a * D + b * D :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hz' hb)
        _ = D := by linear_combination D * hab
    exact hconv_sub hy
  refine ⟨E.card, q, hcard3, hq_inj, ⟨hcard3, hP_body, hP_eq_q, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i heq
    have h2 : i.1 = (i.1 + 1) % E.card := congrArg Fin.val (hq_inj heq)
    by_cases hlt : i.1 + 1 < E.card
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · rw [show i.1 + 1 = E.card by omega, Nat.mod_self] at h2; omega
  · refine Subset.antisymm ?_ ?_
    · intro x hx
      have hxP : x ∈ P := hP_body.isClosed.closure_eq ▸ hx.1
      have hx_not_int : x ∉ interior P := hx.2
      have hx_ne : x ≠ 0 := fun h0 ↦ hx_not_int (h0 ▸ h0_int)
      obtain ⟨i, h1, h2⟩ := exists_sector_covering hcard3 hq_ne hmono h0_int_q x
      set j := nextFin hpos i
      set D : ℝ := ⟪rotLeft (q i), q j⟫
      have hD_pos : 0 < D := inner_rotLeft_next_pos hcard3 hq_ne hmono h0_int_q i
      set a : ℝ := ⟪rotLeft x, q j⟫ / D
      set b : ℝ := ⟪rotLeft (q i), x⟫ / D
      have ha_nn : 0 ≤ a := div_nonneg h2 hD_pos.le
      have hb_nn : 0 ≤ b := div_nonneg h1 hD_pos.le
      have hdecomp : x = a • q i + b • q j := planar_basis_decomp hD_pos.ne' x
      set n := rotRight (q j - q i)
      have hx_n : ⟪x, n⟫ = (a + b) * D := by
        rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_edge_normal_left, inner_edge_normal_right]; ring
      have hab_le : a + b ≤ 1 := by nlinarith [hle_P i x hxP, hx_n, hD_pos]
      have hab_eq : a + b = 1 := by
        by_contra hne
        have hab_lt : a + b < 1 := lt_of_le_of_ne hab_le hne
        have hab_pos : 0 < a + b :=
          (eq_or_lt_of_le (add_nonneg ha_nn hb_nn)).elim
            (fun h0 ↦ False.elim (hx_ne (by
              rw [hdecomp, show a = 0 by linarith, show b = 0 by linarith]; simp))) id
        set s := a + b
        have hyP : (a / s) • q i + (b / s) • q j ∈ P :=
          hP_body.convex (hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self i))
            (hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self j))
            (div_nonneg ha_nn hab_pos.le) (div_nonneg hb_nn hab_pos.le)
            (by rw [← add_div, div_self hab_pos.ne'])
        have hrepr : (1 - s) • (0 : EuclideanSpace ℝ (Fin 2)) +
            s • ((a / s) • q i + (b / s) • q j) = x := by
          rw [smul_zero, zero_add, smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ a hab_pos.ne', mul_div_cancel₀ b hab_pos.ne', ← hdecomp]
        exact hx_not_int (hrepr ▸ hP_body.convex.combo_interior_self_mem_interior h0_int hyP
          (by linarith) hab_pos.le (by ring))
      exact mem_iUnion.mpr ⟨i, a, b, ha_nn, hb_nn, hab_eq, hdecomp.symm⟩
    · refine iUnion_subset fun i x ⟨a, b, ha, hb, hab, hx_eq⟩ ↦ ?_
      subst hx_eq
      set j := nextFin hpos i
      have hqiP : q i ∈ P := hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self i)
      have hqjP : q j ∈ P := hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self j)
      refine ⟨subset_closure (hP_body.convex hqiP hqjP ha hb hab), fun hx_int ↦ ?_⟩
      set n := rotRight (q j - q i)
      set D := ⟪rotLeft (q i), q j⟫
      have hD_pos : 0 < D := inner_rotLeft_next_pos hcard3 hq_ne hmono h0_int_q i
      have hn_ne : n ≠ 0 := fun h0 ↦ by
        have hqj_eq : q j = q i := sub_eq_zero.mp (by simpa [n] using congrArg rotLeft h0)
        have hD0 : D = 0 := by dsimp [D]; rw [hqj_eq, inner_rotLeft_self]
        linarith
      have hx_n : ⟪a • q i + b • q j, n⟫ = D := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_edge_normal_left, inner_edge_normal_right]
        linear_combination D * hab
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx_int
      have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
      let z := (a • q i + b • q j) + (r / (2 * ‖n‖)) • n
      have hzP : z ∈ P := (hball.trans interior_subset) <| by
        rw [mem_ball, dist_eq_norm, show z - (a • q i + b • q j) = (r / (2 * ‖n‖)) • n by simp [z],
          norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          mul_div_mul_right _ _ hn_pos.ne']
        linarith
      have hz_le := hle_P i z hzP
      rw [show z = (a • q i + b • q j) + (r / (2 * ‖n‖)) • n from rfl, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hx_n] at hz_le
      have hpos' : 0 < (r / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
      linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, hEq⟩
    set i' := nextFin hpos i
    set j' := nextFin hpos j
    set n := rotRight (q i' - q i)
    set D := ⟪rotLeft (q i), q i'⟫
    have hlhs : ⟪a • q i + b • q i', n⟫ = D := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_edge_normal_left, inner_edge_normal_right]
      linear_combination D * hab
    have hrhs : ⟪c • q j + d • q j', n⟫ = c * ⟪q j, n⟫ + d * ⟪q j', n⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hqj_le : ⟪q j, n⟫ ≤ D :=
      hle_P i (q j) (hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self j))
    have hqj'_le : ⟪q j', n⟫ ≤ D :=
      hle_P i (q j') (hP_eq_q.symm ▸ subset_convexHull ℝ (range q) (mem_range_self j'))
    have hmod_step : ∀ m : ℕ, m < E.card → (m + 1) % E.card = if m + 1 < E.card then m + 1 else 0 :=
      fun m hm ↦ by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show m + 1 = E.card by omega, Nat.mod_self]
    have hnot_both : (j ≠ i ∧ j ≠ i') ∨ (j' ≠ i ∧ j' ≠ i') := by
      by_cases hj_i' : j = i'
      · right
        have hvj : j.1 = (i.1 + 1) % E.card := congrArg Fin.val hj_i'
        have hvj' : j'.1 = (j.1 + 1) % E.card := rfl
        rw [hmod_step i.1 i.2] at hvj
        rw [hmod_step j.1 j.2] at hvj'
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hv3 : j'.1 = i.1 := congrArg Fin.val h1
          split_ifs at hvj hvj' <;> omega
        · have hv3 : j'.1 = j.1 := congrArg Fin.val (h2.trans hj_i'.symm)
          split_ifs at hvj' <;> omega
      · exact Or.inl ⟨hij.symm, hj_i'⟩
    have hstrict : c * ⟪q j, n⟫ + d * ⟪q j', n⟫ < D := by
      rcases hnot_both with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : ⟪q j, n⟫ < D :=
          edge_normal_strict_lt hcard3 hq_inj hmono hq_ext_q h0_int_q i j h1 h2
        calc c * ⟪q j, n⟫ + d * ⟪q j', n⟫
            < c * D + d * D := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hc)
              (mul_le_mul_of_nonneg_left hqj'_le hd.le)
          _ = D := by linear_combination D * hcd
      · have hlt : ⟪q j', n⟫ < D :=
          edge_normal_strict_lt hcard3 hq_inj hmono hq_ext_q h0_int_q i j' h1 h2
        calc c * ⟪q j, n⟫ + d * ⟪q j', n⟫
            < c * D + d * D := add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left hqj_le hc.le) (mul_lt_mul_of_pos_left hlt hd)
          _ = D := by linear_combination D * hcd
    rw [hEq] at hrhs; linarith
  · intro i; exact hP_eq_q.symm ▸ hq_ext_q i
  · rw [hq_range]
    exact Finset.coe_subset.mpr (Finset.filter_subset _ _)

/-- **Convex-hull polygonization of general-position planar point sets**: given a finite set
`S : Finset (EuclideanSpace ℝ (Fin 2))` whose convex hull has nonempty interior and whose chords
between distinct unordered pairs are pairwise non-parallel, there exists a cyclic enumeration
`q : Fin k → EuclideanSpace ℝ (Fin 2)` ($k \ge 3$) of the extreme points of `convexHull ℝ S`
forming an `IsPolygonBoundary` with `HasPairwiseNonParallelChords q` and `range q ⊆ S`. -/
theorem exists_isPolygonBoundary_convexHull
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty)
    (hgp : ∀ ⦃x y a b : EuclideanSpace ℝ (Fin 2)⦄,
      x ∈ S → y ∈ S → a ∈ S → b ∈ S → x ≠ y → a ≠ b →
      ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {a, b} →
      ⟪rotLeft (x - y), a - b⟫ ≠ 0) :
    ∃ (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)),
      3 ≤ k ∧
      IsPolygonBoundary (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) q ∧
      HasPairwiseNonParallelChords q ∧
      (∀ i, q i ∈ extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      Set.range q ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  obtain ⟨c, hc⟩ := hint
  let S₀ : Finset (EuclideanSpace ℝ (Fin 2)) := S.image (fun x ↦ (-c) + x)
  have hS₀_coe : (S₀ : Set (EuclideanSpace ℝ (Fin 2))) = (-c) +ᵥ (S : Set _) := by
    ext x; simp only [S₀, Finset.coe_image, mem_image, Finset.mem_coe, mem_vadd_set, vadd_eq_add]
  have hconv_vadd : ∀ (a : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))),
      convexHull ℝ (a +ᵥ A) = a +ᵥ convexHull ℝ A := fun a A ↦ by
    let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      AffineMap.const ℝ _ a + AffineMap.id ℝ _
    have hfv : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), a +ᵥ s = f '' s := fun s ↦ by
      ext y; simp [f, mem_vadd_set, mem_image]
    rw [hfv, hfv, f.image_convexHull]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S₀ : Set _)) := by
    rw [hS₀_coe, hconv_vadd]
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Homeomorph.addLeft (-c)) ''
        interior (convexHull ℝ (S : Set _)) := ⟨c, hc, neg_add_cancel c⟩
    rw [Homeomorph.image_interior] at hmem
    simpa [← image_vadd] using hmem
  obtain ⟨k, q₀, hk3, hq₀_inj, hpoly₀, hq₀_ext, hq₀_sub⟩ :=
    exists_isPolygonBoundary_of_zero_mem_interior S₀ h0_int
  let q : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ c + q₀ i
  have hq_inj : Function.Injective q := fun i j h ↦ hq₀_inj (add_left_cancel h)
  have hP_eq : c +ᵥ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hS₀_coe, hconv_vadd, vadd_vadd, add_neg_cancel, zero_vadd]
  have hpoly : IsPolygonBoundary (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) q := by
    rw [← hP_eq]; exact hpoly₀.vadd c
  have hq_sub : Set.range q ⊆ (S : Set _) := by
    rintro _ ⟨i, rfl⟩
    have hmem : q₀ i ∈ (S₀ : Set _) := hq₀_sub (mem_range_self i)
    rw [hS₀_coe] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    simp only [vadd_eq_add] at hy_eq
    have hqy : q i = y := by dsimp [q]; rw [← hy_eq, add_neg_cancel_left]
    rwa [hqy]
  have hnp : HasPairwiseNonParallelChords q := by
    intro i j a b hij hab hpair
    have hqi : q i ∈ S := Finset.mem_coe.mp (hq_sub (mem_range_self i))
    have hqj : q j ∈ S := Finset.mem_coe.mp (hq_sub (mem_range_self j))
    have hqa : q a ∈ S := Finset.mem_coe.mp (hq_sub (mem_range_self a))
    have hqb : q b ∈ S := Finset.mem_coe.mp (hq_sub (mem_range_self b))
    have hpair' : ({q i, q j} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {q a, q b} := fun heq ↦
      hpair <| by
        ext l
        have h1 : q l ∈ ({q i, q j} : Finset _) ↔ q l ∈ ({q a, q b} : Finset _) := by rw [heq]
        simpa only [Finset.mem_insert, Finset.mem_singleton, hq_inj.eq_iff] using h1
    exact hgp hqi hqj hqa hqb (hq_inj.ne hij) (hq_inj.ne hab) hpair'
  have hq_ext : ∀ i, q i ∈ extremePoints ℝ (convexHull ℝ (S : Set _)) := fun i ↦ by
    have h0 := hq₀_ext i
    rw [← hP_eq]
    refine ⟨⟨q₀ i, h0.1, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨s, t, hs, ht, hst, hcomb⟩
    have hcomb₀ : s • x₁ + t • x₂ = q₀ i := add_left_cancel <| by
      calc c + (s • x₁ + t • x₂)
          = (s + t) • c + (s • x₁ + t • x₂) := by rw [hst, one_smul]
        _ = s • (c + x₁) + t • (c + x₂) := by rw [add_smul, smul_add, smul_add]; abel
        _ = c + q₀ i := hcomb
    have heq := h0.2 hx₁ hx₂ ⟨s, t, hs, ht, hst, hcomb₀⟩
    simp [q, heq]
  exact ⟨k, q, hk3, hpoly, hnp, hq_ext, hq_sub⟩

end Polygonization

/-! ### Hausdorff approximation by general-position convex polygons -/

section HausdorffApproximation

private lemma exists_mem_ball_avoiding_lines
    (x₀ : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ)
    (L : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) (hL : ∀ p ∈ L, p.1 ≠ 0) :
    ∃ y ∈ Metric.ball x₀ δ, ∀ p ∈ L, ⟪y, p.1⟫ ≠ p.2 := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨x₀, mem_ball_self hδ, by simp⟩
  | insert p L' _ ih =>
    have hL' : ∀ q ∈ L', q.1 ≠ 0 := fun q hq ↦ hL q (Finset.mem_insert_of_mem hq)
    have hp_ne : p.1 ≠ 0 := hL p (Finset.mem_insert_self p L')
    obtain ⟨y, hy_ball, hy_L'⟩ := ih hL'
    by_cases hyp : ⟪y, p.1⟫ ≠ p.2
    · exact ⟨y, hy_ball, fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ hyp) (hy_L' q)⟩
    · push Not at hyp
      let U : Set (EuclideanSpace ℝ (Fin 2)) :=
        Metric.ball x₀ δ ∩ ⋂ q ∈ L', {x | ⟪x, q.1⟫ ≠ q.2}
      have hU_open : IsOpen U := isOpen_ball.inter (isOpen_biInter_finset fun q _ ↦
        isOpen_compl_singleton.preimage (continuous_id.inner continuous_const))
      obtain ⟨r, hr_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open y ⟨hy_ball, mem_iInter₂.mpr hy_L'⟩
      have hnp : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
      let t : ℝ := r / (2 * ‖p.1‖)
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos hnp)
      let y' : EuclideanSpace ℝ (Fin 2) := y + t • p.1
      have hy'_U : y' ∈ U := hball_U <| by
        rw [mem_ball, dist_eq_norm, show y' - y = t • p.1 by simp [y'],
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have : t * ‖p.1‖ = r / 2 := by
          dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnp.ne']
        linarith
      refine ⟨y', hy'_U.1, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with hqp | hq'
      · rw [hqp]
        have hval : ⟪y', p.1⟫ = p.2 + t * ‖p.1‖ ^ 2 := by
          change ⟪y + t • p.1, p.1⟫ = _
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hyp]
        have hpos : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnp)
        linarith
      · exact (mem_iInter₂.mp hy'_U.2) q hq'

private lemma exists_perturb_pairwiseNonParallelChords :
    ∀ (N : ℕ) (p : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : Fin N → ℝ),
      (∀ i, 0 < δ i) →
      ∃ y : Fin N → EuclideanSpace ℝ (Fin 2),
        (∀ i, dist (y i) (p i) < δ i) ∧
        Function.Injective y ∧
        HasPairwiseNonParallelChords y := by
  classical
  intro N
  induction N with
  | zero =>
    intro p δ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro p δ hδ
    obtain ⟨y₀, hdist₀, hinj₀, hnp₀⟩ :=
      ih (fun i : Fin n ↦ p i.castSucc) (fun i : Fin n ↦ δ i.castSucc)
        (fun i ↦ hδ i.castSucc)
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e₀] at this
    let L₁ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      Finset.univ.image (fun l : Fin n ↦ (e₀, ⟪y₀ l, e₀⟫))
    let pairs : Finset (Fin n × Fin n) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun ab ↦ ab.1 ≠ ab.2)
    let L₂ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (pairs ×ˢ Finset.univ).image (fun abl : (Fin n × Fin n) × Fin n ↦
        (rotLeft (y₀ abl.1.1 - y₀ abl.1.2), ⟪y₀ abl.2, rotLeft (y₀ abl.1.1 - y₀ abl.1.2)⟫))
    have hL_ne : ∀ r ∈ L₁ ∪ L₂, r.1 ≠ 0 := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr1 | hr2
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr1; exact he₀
      · obtain ⟨⟨⟨a, b⟩, l⟩, habl, rfl⟩ := Finset.mem_image.mp hr2
        have hab : a ≠ b := (Finset.mem_filter.mp (Finset.mem_product.mp habl).1).2
        exact fun h0 ↦ hab (hinj₀ (sub_eq_zero.mp (by simpa using congrArg rotRight h0)))
    obtain ⟨ym, hym_ball, hym_avoid⟩ :=
      exists_mem_ball_avoiding_lines (p (Fin.last n)) (hδ (Fin.last n)) (L₁ ∪ L₂) hL_ne
    let y : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := Fin.snoc y₀ ym
    have hy_cast : ∀ i : Fin n, y i.castSucc = y₀ i := fun i ↦ by simp [y]
    have hy_last : y (Fin.last n) = ym := by simp [y]
    have hym_ne : ∀ l : Fin n, ym ≠ y₀ l := fun l heq ↦
      hym_avoid (e₀, ⟪y₀ l, e₀⟫)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
        (by rw [heq])
    have hym_line : ∀ (a b l : Fin n), a ≠ b →
        ⟪rotLeft (y₀ a - y₀ b), ym - y₀ l⟫ ≠ 0 := fun a b l hab h0 ↦ by
      have hmem : (rotLeft (y₀ a - y₀ b), ⟪y₀ l, rotLeft (y₀ a - y₀ b)⟫) ∈ L₁ ∪ L₂ :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((a, b), l),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩,
            Finset.mem_univ l⟩, rfl⟩)
      rw [real_inner_comm, inner_sub_left] at h0
      exact hym_avoid _ hmem (sub_eq_zero.mp h0)
    have hdist : ∀ i : Fin (n + 1), dist (y i) (p i) < δ i :=
      Fin.lastCases (by rw [hy_last]; exact mem_ball.mp hym_ball)
        (fun j ↦ by rw [hy_cast]; exact hdist₀ j)
    have hinj : Function.Injective y := by
      intro i j hij
      refine Fin.lastCases (motive := fun i ↦ y i = y j → i = j) ?_ (fun i' ↦ ?_) i hij
      · refine Fin.lastCases (motive := fun j ↦ y (Fin.last n) = y j → Fin.last n = j)
          (fun _ ↦ rfl) (fun j' h ↦ ?_) j
        rw [hy_last, hy_cast] at h; exact False.elim (hym_ne j' h)
      · refine Fin.lastCases (motive := fun j ↦ y i'.castSucc = y j → i'.castSucc = j)
          (fun h ↦ ?_) (fun j' h ↦ ?_) j
        · rw [hy_last, hy_cast] at h; exact False.elim (hym_ne i' h.symm)
        · rw [hy_cast, hy_cast] at h; exact congrArg Fin.castSucc (hinj₀ h)
    have hnp : HasPairwiseNonParallelChords y := by
      intro i j a b hij hab hpair
      have hcast : ∀ (u v : Fin (n + 1)), u ≠ v →
          (∃ u' v' : Fin n, u = u'.castSucc ∧ v = v'.castSucc ∧ u' ≠ v') ∨
          (∃ w' : Fin n, (u = Fin.last n ∧ v = w'.castSucc) ∨
            (u = w'.castSucc ∧ v = Fin.last n)) := fun u v huv ↦ by
        by_cases hu : u = Fin.last n
        · obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr (hu ▸ huv.symm)
          exact Or.inr ⟨v', Or.inl ⟨hu, rfl⟩⟩
        · obtain ⟨u', rfl⟩ := Fin.exists_castSucc_eq.mpr hu
          by_cases hv : v = Fin.last n
          · exact Or.inr ⟨u', Or.inr ⟨rfl, hv⟩⟩
          · obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr hv
            exact Or.inl ⟨u', v', rfl, rfl, fun h ↦ huv (congrArg Fin.castSucc h)⟩
      rcases hcast i j hij with ⟨i', j', rfl, rfl, hij'⟩ | ⟨w₁, hw₁⟩
      · rcases hcast a b hab with ⟨a', b', rfl, rfl, hab'⟩ | ⟨w₂, hw₂⟩
        · have hpair' : ({i', j'} : Finset (Fin n)) ≠ {a', b'} := fun heq ↦ hpair <| by
            have hmap := congrArg (Finset.image Fin.castSucc) heq
            simpa only [Finset.image_insert, Finset.image_singleton] using hmap
          simpa [hy_cast] using hnp₀ hij' hab' hpair'
        · rcases hw₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [hy_cast, hy_last] using hym_line i' j' w₂ hij'
          · rw [hy_cast, hy_cast, hy_cast, hy_last,
              show y₀ w₂ - ym = -(ym - y₀ w₂) by abel, inner_neg_right, neg_ne_zero]
            exact hym_line i' j' w₂ hij'
      · rcases hcast a b hab with ⟨a', b', rfl, rfl, hab'⟩ | ⟨w₂, hw₂⟩
        · rw [inner_rotLeft_left, neg_ne_zero, real_inner_comm]
          rcases hw₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [hy_cast, hy_last] using hym_line a' b' w₁ hab'
          · rw [hy_cast, hy_cast, hy_cast, hy_last,
              show y₀ w₁ - ym = -(ym - y₀ w₁) by abel, inner_neg_right, neg_ne_zero]
            exact hym_line a' b' w₁ hab'
        · have hw12 : w₁ ≠ w₂ := fun heq ↦ by
            subst heq
            rcases hw₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hw₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hpair (by simp [Finset.pair_comm])
          have hcore : ⟪rotLeft (ym - y₀ w₁), ym - y₀ w₂⟫ ≠ 0 := by
            have hident : ⟪rotLeft (ym - y₀ w₁), ym - y₀ w₂⟫ =
                ⟪rotLeft (y₀ w₂ - y₀ w₁), ym - y₀ w₁⟫ := by
              have h1 : ym - y₀ w₂ = (ym - y₀ w₁) - (y₀ w₂ - y₀ w₁) := by abel
              rw [h1, inner_sub_right, inner_rotLeft_self, zero_sub, inner_rotLeft_left,
                neg_neg, real_inner_comm]
            rw [hident]
            exact hym_line w₂ w₁ w₁ hw12.symm
          rcases hw₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hw₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [hy_cast, hy_last] using hcore
          · rw [hy_last, hy_cast, hy_cast, show y₀ w₂ - ym = -(ym - y₀ w₂) by abel,
              inner_neg_right, neg_ne_zero]; exact hcore
          · rw [hy_last, hy_cast, hy_cast, show y₀ w₁ - ym = -(ym - y₀ w₁) by abel,
              map_neg, inner_neg_left, neg_ne_zero]; exact hcore
          · rw [hy_last, hy_cast, hy_cast, show y₀ w₁ - ym = -(ym - y₀ w₁) by abel,
              show y₀ w₂ - ym = -(ym - y₀ w₂) by abel, map_neg, inner_neg_left, inner_neg_right,
              neg_neg]; exact hcore
    exact ⟨y, hdist, hinj, hnp⟩

private lemma ball_subset_convexHull_perturbed_triangle
    (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h0 : dist v₀ (c + s • WithLp.toLp 2 ![1, 0]) < s / 16)
    (h1 : dist v₁ (c + s • WithLp.toLp 2 ![0, 1]) < s / 16)
    (h2 : dist v₂ (c + s • WithLp.toLp 2 ![-1, -1]) < s / 16) :
    Metric.ball c (s / 16) ⊆ convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro w hw
  have hc_lt : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ), dist x y < r →
      |x 0 - y 0| < r ∧ |x 1 - y 1| < r := fun x y r hxy ↦ by
    have hnorm : ‖x - y‖ < r := dist_eq_norm x y ▸ hxy
    have h0' : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    have h1' : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    exact ⟨h0'.trans_lt hnorm, h1'.trans_lt hnorm⟩
  obtain ⟨ha0, hb0⟩ := hc_lt _ _ _ h0; obtain ⟨ha1, hb1⟩ := hc_lt _ _ _ h1
  obtain ⟨ha2, hb2⟩ := hc_lt _ _ _ h2; obtain ⟨hw0, hw1⟩ := hc_lt _ _ _ (mem_ball.mp hw)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, mul_neg] at ha0 hb0 ha1 hb1 ha2 hb2
  rw [abs_lt] at ha0 hb0 ha1 hb1 ha2 hb2 hw0 hw1
  set x₀ : ℝ := v₀ 0 - v₂ 0; set y₀ : ℝ := v₀ 1 - v₂ 1
  set x₁ : ℝ := v₁ 0 - v₂ 0; set y₁ : ℝ := v₁ 1 - v₂ 1
  set rx : ℝ := w 0 - v₂ 0; set ry : ℝ := w 1 - v₂ 1
  have hs_pos : 0 < s := by linarith
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hx₀_lo : (15 / 8 : ℝ) * s < x₀ := by linarith
  have hy₀_lo : (7 / 8 : ℝ) * s < y₀ := by linarith
  have hy₀_hi : y₀ < (9 / 8 : ℝ) * s := by linarith
  have hx₁_lo : (7 / 8 : ℝ) * s < x₁ := by linarith
  have hx₁_hi : x₁ < (9 / 8 : ℝ) * s := by linarith
  have hy₁_lo : (15 / 8 : ℝ) * s < y₁ := by linarith
  have hrx_lo : (7 / 8 : ℝ) * s < rx := by linarith
  have hrx_hi : rx < (9 / 8 : ℝ) * s := by linarith
  have hry_lo : (7 / 8 : ℝ) * s < ry := by linarith
  have hry_hi : ry < (9 / 8 : ℝ) * s := by linarith
  set D : ℝ := x₀ * y₁ - y₀ * x₁
  set N₀ : ℝ := rx * y₁ - ry * x₁
  set N₁ : ℝ := x₀ * ry - y₀ * rx
  set N₂ : ℝ := (x₀ - rx) * (y₁ - ry) - (y₀ - ry) * (x₁ - rx)
  have hprod_lo : ∀ {a b u v : ℝ}, 0 < a → 0 < b → a < u → b < v → a * b < u * v :=
    fun ha hb hu hv ↦ mul_lt_mul'' hu hv ha.le hb.le
  have hprod_hi : ∀ {a b u v : ℝ}, 0 < u → 0 < v → u < a → v < b → u * v < a * b :=
    fun hu hv ha hb ↦ mul_lt_mul'' ha hb hu.le hv.le
  have hD_pos : 0 < D := by
    have h1 := hprod_lo (by positivity) (by positivity) hx₀_lo hy₁_lo
    have h2 := hprod_hi (by linarith) (by linarith) hy₀_hi hx₁_hi
    have h1' : (225 / 64 : ℝ) * s ^ 2 < x₀ * y₁ := by linear_combination h1
    have h2' : y₀ * x₁ < (81 / 64 : ℝ) * s ^ 2 := by linear_combination h2
    change 0 < x₀ * y₁ - y₀ * x₁; linarith [hs2_pos]
  have hN₀_pos : 0 < N₀ := by
    have h1 := hprod_lo (by positivity) (by positivity) hrx_lo hy₁_lo
    have h2 := hprod_hi (by linarith) (by linarith) hry_hi hx₁_hi
    have h1' : (105 / 64 : ℝ) * s ^ 2 < rx * y₁ := by linear_combination h1
    have h2' : ry * x₁ < (81 / 64 : ℝ) * s ^ 2 := by linear_combination h2
    change 0 < rx * y₁ - ry * x₁; linarith [hs2_pos]
  have hN₁_pos : 0 < N₁ := by
    have h1 := hprod_lo (by positivity) (by positivity) hx₀_lo hry_lo
    have h2 := hprod_hi (by linarith) (by linarith) hy₀_hi hrx_hi
    have h1' : (105 / 64 : ℝ) * s ^ 2 < x₀ * ry := by linear_combination h1
    have h2' : y₀ * rx < (81 / 64 : ℝ) * s ^ 2 := by linear_combination h2
    change 0 < x₀ * ry - y₀ * rx; linarith [hs2_pos]
  have hN₂_pos : 0 < N₂ := by
    have hp1 := hprod_lo (by positivity) (by positivity)
      (show (5 / 8 : ℝ) * s < x₀ - rx by linarith) (show (5 / 8 : ℝ) * s < y₁ - ry by linarith)
    have hp1' : (25 / 64 : ℝ) * s ^ 2 < (x₀ - rx) * (y₁ - ry) := by linear_combination hp1
    have hp2 : (y₀ - ry) * (x₁ - rx) < (4 / 64 : ℝ) * s ^ 2 := by
      have ha_abs : |y₀ - ry| < (1 / 4 : ℝ) * s := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hb_abs : |x₁ - rx| < (1 / 4 : ℝ) * s := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hab := mul_lt_mul'' ha_abs hb_abs (abs_nonneg _) (abs_nonneg _)
      have hle := le_abs_self ((y₀ - ry) * (x₁ - rx))
      rw [abs_mul] at hle
      have hab' : |y₀ - ry| * |x₁ - rx| < (4 / 64 : ℝ) * s ^ 2 := by linear_combination hab
      linarith
    change 0 < (x₀ - rx) * (y₁ - ry) - (y₀ - ry) * (x₁ - rx); linarith [hs2_pos]
  have hN_sum : N₀ + N₁ + N₂ = D := by dsimp only [N₀, N₁, N₂, D]; ring
  set lam₀ : ℝ := N₀ / D; set lam₁ : ℝ := N₁ / D; set lam₂ : ℝ := N₂ / D
  have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := mul_right_cancel₀ hD_pos.ne' <| by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne',
      div_mul_cancel₀ _ hD_pos.ne', hN_sum, one_mul]
  have hw_eq : lam₀ • v₀ + lam₁ • v₁ + lam₂ • v₂ = w := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      apply mul_right_cancel₀ hD_pos.ne' <;>
      (rw [add_mul, add_mul, mul_right_comm lam₀, mul_right_comm lam₁, mul_right_comm lam₂,
        div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne'];
       dsimp only [N₀, N₁, N₂, D, x₀, y₀, x₁, y₁, rx, ry]; ring)
  have h01_pos : 0 < lam₀ + lam₁ := add_pos (div_pos hN₀_pos hD_pos) (div_pos hN₁_pos hD_pos)
  have hv0 : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set _) := subset_convexHull ℝ _ (by simp)
  have hv1 : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set _) := subset_convexHull ℝ _ (by simp)
  have hv2 : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set _) := subset_convexHull ℝ _ (by simp)
  have hm := convex_convexHull ℝ _ hv0 hv1
    (div_nonneg (div_pos hN₀_pos hD_pos).le h01_pos.le)
    (div_nonneg (div_pos hN₁_pos hD_pos).le h01_pos.le) (by rw [← add_div, div_self h01_pos.ne'])
  have hcomb := convex_convexHull ℝ _ hm hv2 h01_pos.le (div_pos hN₂_pos hD_pos).le hlam_sum
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01_pos.ne',
    mul_div_cancel₀ _ h01_pos.ne', hw_eq] at hcomb

/-- **Hausdorff approximation by general-position planar convex polygons**: for every planar
full-dimensional convex body $K \subseteq \mathbb{R}^2$ and every $\varepsilon > 0$, there exists a
convex polygon $P$ with boundary vertex sequence $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ having
pairwise non-parallel chords, no opposite parallel sides, and Hausdorff distance strictly less than
$\varepsilon$ from $K$. -/
theorem exists_generalPolygon_hausdorffDist_lt
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (hP : IsConvexBody P)
      (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)),
      IsPolygonBoundary P q ∧ HasPairwiseNonParallelChords q ∧ HasNoOppositeParallelSides P ∧
      dist hK.toConvexBody hP.toConvexBody < ε := by
  classical
  obtain ⟨c, hc⟩ := hK.nonempty_interior
  obtain ⟨r₀, hr₀_pos, hball_c⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hcov : K ⊆ ⋃ z : interior K, Metric.ball (z : EuclideanSpace ℝ (Fin 2)) (ε / 4) := by
    intro x hx
    let t : ℝ := min 1 (ε / (8 * (dist x c + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    let z : EuclideanSpace ℝ (Fin 2) := t • c + (1 - t) • x
    have hz_int : z ∈ interior K := hK.convex.combo_interior_self_mem_interior hc hx ht_pos
      (sub_nonneg.mpr (min_le_left _ _)) (by ring)
    refine mem_iUnion.mpr ⟨⟨z, hz_int⟩, mem_ball.mpr ?_⟩
    rw [dist_eq_norm, show x - z = t • (x - c) by simp only [z, sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
    have hden : 0 < dist x c + 1 := by positivity
    calc t * dist x c ≤ (ε / (8 * (dist x c + 1))) * dist x c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ < (ε / (8 * (dist x c + 1))) * (dist x c + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 8 := by field_simp [hden.ne']
      _ < ε / 4 := by linarith
  obtain ⟨F₀, hF₀_cov⟩ := hK.isCompact.elim_finite_subcover
    (fun z : interior K ↦ Metric.ball (z : EuclideanSpace ℝ (Fin 2)) (ε / 4))
    (fun _ ↦ isOpen_ball) hcov
  let s : ℝ := r₀ / 4
  have hs_pos : 0 < s := by positivity
  let tTri : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => c + s • WithLp.toLp 2 ![1, 0]
    | ⟨1, _⟩ => c + s • WithLp.toLp 2 ![0, 1]
    | ⟨2, _⟩ => c + s • WithLp.toLp 2 ![-1, -1]
  have htTri_int : ∀ i : Fin 3, tTri i ∈ interior K := fun i ↦ hball_c <| by
    rw [mem_ball, dist_eq_norm]
    have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 < r₀ ^ 2 → ‖v‖ < r₀ :=
      fun v hv ↦ by
        have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg v]
    fin_cases i <;> (apply hsq; simp [tTri, s]; nlinarith)
  let eF₀ : Fin F₀.card ≃ F₀ := F₀.equivFin.symm
  let N : ℕ := 3 + F₀.card
  let p : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if h : i.1 < 3 then tTri ⟨i.1, h⟩ else ((eF₀ ⟨i.1 - 3, by omega⟩).1 : EuclideanSpace ℝ (Fin 2))
  have hp_int : ∀ i : Fin N, p i ∈ interior K := fun i ↦ by
    dsimp only [p]; split_ifs with h
    · exact htTri_int ⟨i.1, h⟩
    · exact (eF₀ ⟨i.1 - 3, by omega⟩).1.2
  have hδ_ex : ∀ i : Fin N, ∃ d > 0, Metric.ball (p i) d ⊆ K ∧ d ≤ ε / 4 ∧ d ≤ s / 16 := fun i ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (p i) (hp_int i)
    exact ⟨min r (min (ε / 4) (s / 16)), lt_min hr_pos (lt_min (by positivity) (by positivity)),
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hr_ball.trans interior_subset),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  choose δ hδ_pos hδ_sub hδ_eps hδ_s using hδ_ex
  obtain ⟨y, hy_dist, -, hy_np⟩ := exists_perturb_pairwiseNonParallelChords N p δ hδ_pos
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image y
  let P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (S : Set _)
  have hP_sub_K : P ⊆ K := convexHull_min
    (fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hδ_sub i (mem_ball.mpr (hy_dist i)))
    hK.convex
  have hc_int_P : c ∈ interior P := by
    have htri_sub :
        ({y ⟨0, by omega⟩, y ⟨1, by omega⟩, y ⟨2, by omega⟩} : Set _) ⊆ (S : Set _) := by
      rintro x (rfl | rfl | rfl) <;>
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ _))
    exact interior_maximal ((ball_subset_convexHull_perturbed_triangle c
      (lt_of_lt_of_le (hy_dist ⟨0, by omega⟩) (hδ_s ⟨0, by omega⟩))
      (lt_of_lt_of_le (hy_dist ⟨1, by omega⟩) (hδ_s ⟨1, by omega⟩))
      (lt_of_lt_of_le (hy_dist ⟨2, by omega⟩) (hδ_s ⟨2, by omega⟩))).trans
        (convexHull_mono htri_sub))
      isOpen_ball (mem_ball_self (by positivity))
  have hS_gp : ∀ ⦃x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin 2)⦄,
      x₁ ∈ S → x₂ ∈ S → x₃ ∈ S → x₄ ∈ S → x₁ ≠ x₂ → x₃ ≠ x₄ →
      ({x₁, x₂} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {x₃, x₄} →
      ⟪rotLeft (x₁ - x₂), x₃ - x₄⟫ ≠ 0 := by
    intro x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ h12 h34 hpair
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx₂
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx₃; obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx₄
    refine hy_np (fun h ↦ h12 (congrArg y h)) (fun h ↦ h34 (congrArg y h)) (fun heq ↦ hpair ?_)
    have hmap : ({i, j} : Finset (Fin N)).image y = ({a, b} : Finset (Fin N)).image y :=
      congrArg (Finset.image y) heq
    simpa only [Finset.image_insert, Finset.image_singleton] using hmap
  obtain ⟨k, q, _, hpoly, hq_np, -, -⟩ :=
    exists_isPolygonBoundary_convexHull S ⟨c, hc_int_P⟩ hS_gp
  have hP_body : IsConvexBody P := hpoly.isConvexBody
  refine ⟨P, hP_body, k, q, hpoly, hq_np, hq_np.hasNoOppositeParallelSides hpoly, ?_⟩
  have hle : dist hK.toConvexBody hP_body.toConvexBody ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_
      (fun x hx ↦ ⟨x, hP_sub_K hx, by rw [dist_self]; positivity⟩)
    intro x hx
    obtain ⟨z, hzF₀, hxz⟩ := mem_iUnion₂.mp (hF₀_cov hx)
    let j₀ : Fin F₀.card := eF₀.symm ⟨z, hzF₀⟩
    let idx : Fin N := ⟨3 + j₀.1, by omega⟩
    have hp_idx : p idx = (z : EuclideanSpace ℝ (Fin 2)) := by
      have hnot : ¬ (idx.1 < 3) := by simp [idx]
      have hfin_eq : (⟨idx.1 - 3, by omega⟩ : Fin F₀.card) = j₀ := by ext; simp [idx]
      simp only [p, hnot, ↓reduceDIte, hfin_eq]
      change ((eF₀ (eF₀.symm ⟨z, hzF₀⟩)).1 : EuclideanSpace ℝ (Fin 2)) = _
      rw [Equiv.apply_symm_apply]
    have hy_in_P : y idx ∈ P := subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ idx)))
    refine ⟨y idx, hP_body.mem_toConvexBody_iff.mpr hy_in_P, ?_⟩
    have h2 : dist (z : EuclideanSpace ℝ (Fin 2)) (y idx) < ε / 4 := by
      rw [dist_comm, ← hp_idx]; exact lt_of_lt_of_le (hy_dist idx) (hδ_eps idx)
    linarith [mem_ball.mp hxz, dist_triangle x (z : EuclideanSpace ℝ (Fin 2)) (y idx)]
  linarith

/-- **Sequential Hausdorff approximation by general-position planar convex polygons**: every planar
full-dimensional convex body $K \subseteq \mathbb{R}^2$ is the Hausdorff-metric limit of a sequence
of convex polygons whose vertex sets have pairwise non-parallel chords and no opposite parallel
sides. -/
theorem exists_tendsto_generalPolygon
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) :
    ∃ (Pseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
      (hPseq : ∀ m, IsConvexBody (Pseq m))
      (kseq : ℕ → ℕ)
      (qseq : ∀ m, Fin (kseq m) → EuclideanSpace ℝ (Fin 2)),
      (∀ m, IsPolygonBoundary (Pseq m) (qseq m)) ∧
      (∀ m, HasPairwiseNonParallelChords (qseq m)) ∧
      (∀ m, HasNoOppositeParallelSides (Pseq m)) ∧
      Filter.Tendsto (fun m ↦ (hPseq m).toConvexBody) Filter.atTop (𝓝 hK.toConvexBody) := by
  have hex : ∀ m : ℕ,
      ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (hP : IsConvexBody P)
        (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)),
        IsPolygonBoundary P q ∧
        HasPairwiseNonParallelChords q ∧
        HasNoOppositeParallelSides P ∧
        dist hK.toConvexBody hP.toConvexBody < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_generalPolygon_hausdorffDist_lt hK (by positivity)
  choose Pseq hPseq kseq qseq hpoly hnp hno hdist using hex
  refine ⟨Pseq, hPseq, kseq, qseq, hpoly, hnp, hno, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_comm]
  calc dist hK.toConvexBody (hPseq m).toConvexBody
      < 1 / ((m : ℝ) + 1) := hdist m
    _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := hN

end HausdorffApproximation

end Papers.arxiv_2412_01475
