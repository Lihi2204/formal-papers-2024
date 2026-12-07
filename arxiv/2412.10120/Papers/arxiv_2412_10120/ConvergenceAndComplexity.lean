module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "An $O(N)$ Algorithm for
   Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies",
   arXiv:2412.10120 (v1), https://arxiv.org/abs/2412.10120v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10120.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convergence, Symmetric Plane Bounds, and Computational Complexity

This module formalizes the asymptotic convergence of the projected extreme-point subset $P_s$ to
the convex hull vertex set $P_{ch}$, exclusion of interior points from $P_s$, practical bounds on
the plane count $K$, exact six-plane capture for symmetric cubical and octahedral point clouds,
and the $O(K N)$ / $O(N)$ complexity analysis for Netzer Moriya's Smallest Enclosing Sphere (SES)
preprocessing algorithm under standard Lean axioms.

## Main declarations

- `unique_maximizer_mem_convexHullVertices`, `exists_maximizer_mem_convexHullVertices`,
  `exists_unit_strict_maximizer_of_mem_convexHullVertices`
- `IsAsymptoticallyDenseFrames`, `isAsymptoticallyDenseFrames_def`,
  `exists_isAsymptoticallyDenseFrames`
- `projectedSubset_eventually_eq_convexHullVertices`,
  `projectedSubset_eventuallyEq_convexHullVertices`,
  `projectedSubset_tendsto_convexHullVertices`, `hausdorffDist_projectedSubset_tendsto_zero`,
  `ses_projectedSubset_eventually_eq`
- `planeProj_mem_interior_of_mem_interior`, `not_mem_extremePoints_planeProj_of_mem_interior`,
  `not_isPlaneCoordExtreme_of_mem_interior`, `not_mem_projectedSubset_of_strict_interior`
- `unitCubeVertices`, `unitCubeVertices_nonempty`, `card_unitCubeVertices`,
  `convexHullVertices_unitCubeVertices`, `projectedSubset_unitCube_sixSymmetricFrames`,
  `projectedSubset_cubical_sixSymmetricFrames`
- `octahedronVertices`, `octahedronVertices_nonempty`, `card_octahedronVertices`,
  `convexHullVertices_octahedronVertices`, `projectedSubset_octahedron_sixSymmetricFrames`
- `min_planes_lower_bound`, `kMinRegular`, `kMinRegular_def`, `kMaxRegular`, `kMaxRegular_def`,
  `kMinRegular_le_kMaxRegular`, `kMinRegular_isBigO_kMaxRegular`,
  `vertex_bound_from_kMaxRegular`, `not_capture_of_le_kMinRegular_of_sqrt_vertices`
- `projectCloudOps`, `projectCloudOps_def`, `extremeScanOps`, `extremeScanOps_def`,
  `collectSubsetOps`, `collectSubsetOps_def`, `totalAlgorithmOps`, `totalAlgorithmOps_def`,
  `totalAlgorithmOps_eq`, `totalAlgorithmOps_le_mul_of_one_le`,
  `totalAlgorithmOps_isBigO_fixed_K`, `totalAlgorithmOps_isBigO_prod`
- `exists_intendedDomain_ses_benchmark`

## Source correspondence

Read against `main.tex` (`arXiv:2412.10120v1`):

- Section 6.1 (`\subsection{Converges to the Convex Hull $P_{ch}$ of $P$ as $K \to \infty$}`,
  Lemma 5): `unique_maximizer_mem_convexHullVertices`,
  `exists_maximizer_mem_convexHullVertices`,
  `exists_unit_strict_maximizer_of_mem_convexHullVertices`.
- Section 6.1 (`\subsection{Converges to the Convex Hull $P_{ch}$ of $P$ as $K \to \infty$}`,
  Theorem 2): `IsAsymptoticallyDenseFrames`, `exists_isAsymptoticallyDenseFrames`,
  `projectedSubset_eventually_eq_convexHullVertices`,
  `projectedSubset_tendsto_convexHullVertices`, `hausdorffDist_projectedSubset_tendsto_zero`,
  `ses_projectedSubset_eventually_eq`.
- Section 6.1 (`\paragraph{Analysis of Internal Points}`, Lemma 6):
  `planeProj_mem_interior_of_mem_interior`, `not_mem_extremePoints_planeProj_of_mem_interior`,
  `not_isPlaneCoordExtreme_of_mem_interior`, `not_mem_projectedSubset_of_strict_interior`.
- Section 6.2 (`\subsection{Practical Bounds for $K_{min}$ and $K_{max}$}`):
  `unitCubeVertices`, `projectedSubset_unitCube_sixSymmetricFrames`,
  `projectedSubset_cubical_sixSymmetricFrames`, `octahedronVertices`,
  `projectedSubset_octahedron_sixSymmetricFrames`, `min_planes_lower_bound`,
  `kMinRegular`, `kMaxRegular`, `kMinRegular_le_kMaxRegular`, `kMinRegular_isBigO_kMaxRegular`,
  `vertex_bound_from_kMaxRegular`, `not_capture_of_le_kMinRegular_of_sqrt_vertices`.
- Section 7 (`\section{Complexity Analysis of the Process}`):
  `projectCloudOps`, `extremeScanOps`, `collectSubsetOps`, `totalAlgorithmOps`,
  `totalAlgorithmOps_eq`, `totalAlgorithmOps_isBigO_fixed_K`, `totalAlgorithmOps_isBigO_prod`,
  `exists_intendedDomain_ses_benchmark`.

## Formalization Notes

1. In Section 6.2 (`main.tex`, line 433), `sixSymmetricFrames` uses the three principal planes
   and the three diagonal planes `x = y`, `y = z`, `z = x` with `45°`-rotated in-plane orthonormal
   axes so all eight vertices of `unitCubeVertices` are captured without edge-tie collapse.
2. In Section 6.2 (`main.tex`, lines 437–441), the heuristic `K_min = c₁ N^(1/4)` cannot capture
   all vertices when `|P_{ch}| ≥ c₀ √N` (`c₀ > 0`) since `|P_s| ≤ 4K` (`min_planes_lower_bound`,
   `not_capture_of_le_kMinRegular_of_sqrt_vertices`).
3. Section 7 (`main.tex`, lines 469–516) is formalized via explicit stage operation counts.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2412_10120

/-! ### 1. Directional Extremality and Supporting Hyperplanes -/

private lemma inner_le_of_forall_mem_le (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {d : EuclideanSpace ℝ (Fin 3)} {m : ℝ} (hm : ∀ q ∈ P, inner ℝ q d ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ convexHullSet P) :
    inner ℝ z d ≤ m := by
  obtain ⟨w, hw0, hw1, hwz⟩ := (mem_convexHullSet_iff_exists_sum P z).1 hz
  rw [← hwz, sum_inner]
  calc
    ∑ y ∈ P, inner ℝ (w y • y) d
      = ∑ y ∈ P, w y * inner ℝ y d := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real]
    _ ≤ ∑ y ∈ P, w y * m :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hm y hy) (hw0 y hy)
    _ = (∑ y ∈ P, w y) * m := (Finset.sum_mul P w m).symm
    _ = m := by rw [hw1, one_mul]

private lemma convex_comb_inner_eq_of_le (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {p x e : EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_nonneg : ∀ y ∈ P, 0 ≤ w y) (hw_sum : ∑ y ∈ P, w y = 1)
    (hw_vec : ∑ y ∈ P, w y • y = x)
    (hle : ∀ y ∈ P, 0 < w y → inner ℝ y e ≤ inner ℝ p e) :
    inner ℝ x e ≤ inner ℝ p e ∧
      (inner ℝ x e = inner ℝ p e → ∀ y ∈ P, 0 < w y → inner ℝ y e = inner ℝ p e) := by
  have hx_eq_sum : inner ℝ x e = ∑ q ∈ P, w q * inner ℝ q e := by
    rw [← hw_vec, sum_inner]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]
  have hp_eq_sum : ∑ q ∈ P, w q * inner ℝ p e = inner ℝ p e := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hterm_le : ∀ q ∈ P, w q * inner ℝ q e ≤ w q * inner ℝ p e := by
    intro q hq
    rcases eq_or_lt_of_le (hw_nonneg q hq) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hle q hq hpos) hpos.le
  refine ⟨?_, ?_⟩
  · rw [hx_eq_sum]
    exact (Finset.sum_le_sum hterm_le).trans_eq hp_eq_sum
  · intro heq y hy hwy
    by_contra hne
    have hlt : inner ℝ y e < inner ℝ p e := lt_of_le_of_ne (hle y hy hwy) hne
    have hsum_lt : w y * inner ℝ y e + ∑ q ∈ P.erase y, w q * inner ℝ q e <
        w y * inner ℝ p e + ∑ q ∈ P.erase y, w q * inner ℝ p e :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hwy)
        (Finset.sum_le_sum fun q hq ↦ hterm_le q (Finset.mem_of_mem_erase hq))
    rw [Finset.add_sum_erase P (fun q ↦ w q * inner ℝ q e) hy, ← hx_eq_sum,
      Finset.add_sum_erase P (fun q ↦ w q * inner ℝ p e) hy, hp_eq_sum, heq] at hsum_lt
    exact lt_irrefl _ hsum_lt

private lemma eq_of_inner_eq_of_strict_maximizer (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {v d : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P)
    (hstrict : ∀ q ∈ P, q ≠ v → inner ℝ q d < inner ℝ v d)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ convexHullSet P)
    (heq : inner ℝ z d = inner ℝ v d) :
    z = v := by
  obtain ⟨w, hw0, hw1, hwz⟩ := (mem_convexHullSet_iff_exists_sum P z).1 hz
  have hle : ∀ y ∈ P, 0 < w y → inner ℝ y d ≤ inner ℝ v d := by
    intro y hy _
    rcases eq_or_ne y v with rfl | hne
    · exact le_rfl
    · exact (hstrict y hy hne).le
  have h_imp := (convex_comb_inner_eq_of_le P hw0 hw1 hwz hle).2 heq
  have hw_zero : ∀ y ∈ P, y ≠ v → w y = 0 := by
    intro y hy hne
    by_contra hwy_ne
    have hwy_pos : 0 < w y := lt_of_le_of_ne (hw0 y hy) (Ne.symm hwy_ne)
    linarith [h_imp y hy hwy_pos, hstrict y hy hne]
  have hwv : w v = 1 := by
    rw [← hw1, eq_comm]
    exact Finset.sum_eq_single v hw_zero fun hnv ↦ absurd hv hnv
  rw [← hwz]
  calc
    ∑ y ∈ P, w y • y = w v • v :=
      Finset.sum_eq_single v (fun y hy hne ↦ by rw [hw_zero y hy hne, zero_smul])
        (fun hnv ↦ absurd hv hnv)
    _ = v := by rw [hwv, one_smul]

/-- Any point `v ∈ P` that strictly maximizes the linear functional `q ↦ inner ℝ q d` over all
other points of `P` is a convex hull vertex in `convexHullVertices P`. -/
theorem unique_maximizer_mem_convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {v d : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P)
    (hstrict : ∀ q ∈ P, q ≠ v → inner ℝ q d < inner ℝ v d) :
    v ∈ convexHullVertices P := by
  rw [mem_convexHullVertices_iff]
  refine ⟨hv, mem_extremePoints_iff_left.2
    ⟨(convexHullSet_def P).symm ▸ subset_convexHull ℝ _ hv, ?_⟩⟩
  intro x₁ hx₁ x₂ hx₂ hv_seg
  rw [openSegment_eq_image ℝ x₁ x₂] at hv_seg
  obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hv_seg
  have hle : ∀ q ∈ P, inner ℝ q d ≤ inner ℝ v d := by
    intro q hq
    rcases eq_or_ne q v with rfl | hne
    · exact le_rfl
    · exact (hstrict q hq hne).le
  have hx₁_le : inner ℝ x₁ d ≤ inner ℝ v d := inner_le_of_forall_mem_le P hle hx₁
  have hx₂_le : inner ℝ x₂ d ≤ inner ℝ v d := inner_le_of_forall_mem_le P hle hx₂
  have hlin : (1 - t) * inner ℝ x₁ d + t * inner ℝ x₂ d = inner ℝ v d := by
    have h := congrArg (fun z ↦ inner ℝ z d) hcomb
    simpa [inner_add_left, inner_smul_left] using h
  have hx₁_eq : inner ℝ x₁ d = inner ℝ v d := by
    by_contra hne
    have hlt : inner ℝ x₁ d < inner ℝ v d := lt_of_le_of_ne hx₁_le hne
    linarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 ht1),
      mul_le_mul_of_nonneg_left hx₂_le ht0.le]
  exact eq_of_inner_eq_of_strict_maximizer P hv hstrict hx₁ hx₁_eq

/-- For any nonempty finite point set `P` and direction `d`, there exists a convex hull vertex
`v ∈ convexHullVertices P` maximizing `q ↦ inner ℝ q d` over all `q ∈ P`. -/
theorem exists_maximizer_mem_convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (hP : P.Nonempty) (d : EuclideanSpace ℝ (Fin 3)) :
    ∃ v ∈ convexHullVertices P, ∀ q ∈ P, inner ℝ q d ≤ inner ℝ v d := by
  obtain ⟨v, hv, hmax⟩ :=
    (convexHullVertices P).exists_max_image (fun q ↦ inner ℝ q d) (convexHullVertices_nonempty hP)
  refine ⟨v, hv, fun q hq ↦ ?_⟩
  have hq_hull : q ∈ convexHullSet (convexHullVertices P) := by
    rw [convexHullSet_def, convexHull_convexHullVertices P, convexHullSet_def]
    exact subset_convexHull ℝ _ hq
  exact inner_le_of_forall_mem_le (convexHullVertices P) (fun u hu ↦ hmax u hu) hq_hull

/-- Every convex hull vertex `v ∈ convexHullVertices P` admits a unit direction `d` along which
`v` is the unique strict maximizer over the entire convex hull `convexHullSet P`. -/
theorem exists_unit_strict_maximizer_of_mem_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ convexHullVertices P) :
    ∃ d : EuclideanSpace ℝ (Fin 3), ‖d‖ = 1 ∧
      ∀ q ∈ convexHullSet P, q ≠ v → inner ℝ q d < inner ℝ v d := by
  obtain ⟨hvP, hv_ext⟩ := (mem_convexHullVertices_iff P v).1 hv
  let Q := P.erase v
  by_cases hQ : Q.Nonempty
  · have hv_notMem : v ∉ convexHullSet Q := by
      have hsub : (Q : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHullSet P \ {v} := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_erase] at hy
        exact ⟨(convexHullSet_def P).symm ▸ subset_convexHull ℝ _ hy.2, hy.1⟩
      rw [convexHullSet_def] at hv_ext hsub
      have hv_sdiff :=
        (convex_convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))))
          |>.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1 hv_ext
      exact fun hvQ ↦ hv_sdiff.2 (by rw [convexHullSet_def] at hvQ; exact convexHull_mono hsub hvQ)
    obtain ⟨f, u, hfQ, hfv⟩ := geometric_hahn_banach_closed_point
      (by rw [convexHullSet_def]; exact convex_convexHull ℝ _)
      (by rw [convexHullSet_def]; exact (Q.finite_toSet.isCompact.convexHull).isClosed)
      hv_notMem
    let w : EuclideanSpace ℝ (Fin 3) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
    have hfw : ∀ x : EuclideanSpace ℝ (Fin 3), inner ℝ x w = f x := fun x ↦ by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    have hw_ne : w ≠ 0 := by
      intro hw0
      obtain ⟨z₀, hz₀⟩ := hQ
      have h1 : f z₀ < u := hfQ z₀ (by rw [convexHullSet_def]; exact subset_convexHull ℝ _ hz₀)
      rw [← hfw z₀, hw0, inner_zero_right] at h1
      have h2 := hfv
      rw [← hfw v, hw0, inner_zero_right] at h2
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · intro q hq hqv
      obtain ⟨a, ha0, ha1, haq⟩ := (mem_convexHullSet_iff_exists_sum P q).1 hq
      have hsum_a : a v + ∑ y ∈ Q, a y = 1 := by
        simpa [Q, ha1] using Finset.add_sum_erase P a hvP
      have hcomb_a : a v • v + ∑ y ∈ Q, a y • y = q := by
        simpa [Q, haq] using Finset.add_sum_erase P (fun y ↦ a y • y) hvP
      have hav_lt : a v < 1 := by
        by_contra hge
        have hrem_zero : ∑ y ∈ Q, a y = 0 := by
          linarith [not_lt.1 hge,
            Finset.sum_nonneg (s := Q) fun y hy ↦ ha0 y (Finset.mem_of_mem_erase hy)]
        have hay_zero : ∀ y ∈ Q, a y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
            ha0 y (Finset.mem_of_mem_erase hy)).1 hrem_zero
        have hsum_vec : ∑ y ∈ Q, a y • y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by rw [hay_zero y hy, zero_smul]
        have hav_eq : a v = 1 := by linarith
        rw [hav_eq, one_smul, hsum_vec, add_zero] at hcomb_a
        exact hqv hcomb_a.symm
      have h1sub : 0 < 1 - a v := sub_pos.2 hav_lt
      let z : EuclideanSpace ℝ (Fin 3) := ∑ y ∈ Q, (a y / (1 - a v)) • y
      have hz_mem : z ∈ convexHullSet Q := by
        rw [mem_convexHullSet_iff_exists_sum]
        refine ⟨fun y ↦ a y / (1 - a v),
          fun y hy ↦ div_nonneg (ha0 y (Finset.mem_of_mem_erase hy)) h1sub.le, ?_, rfl⟩
        rw [← Finset.sum_div, show ∑ y ∈ Q, a y = 1 - a v by linarith, div_self h1sub.ne']
      have hq_decomp : q = a v • v + (1 - a v) • z := by
        rw [← hcomb_a]; congr 1; dsimp only [z]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ h1sub.ne']
      have hfq_lt : f q < f v := by
        have hlin : f q = a v * f v + (1 - a v) * f z := by
          rw [hq_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left ((hfQ z hz_mem).trans hfv) h1sub]
      rw [inner_smul_right, inner_smul_right, hfw q, hfw v]
      exact mul_lt_mul_of_pos_left hfq_lt (inv_pos.2 hw_pos)
  · refine ⟨xyFrame.u, xyFrame.norm_u, fun q hq hqv ↦ ?_⟩
    have hP_sub : (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {v} := by
      intro y hy
      rw [Set.mem_singleton_iff]
      by_contra hyv
      exact hQ ⟨y, Finset.mem_erase.2 ⟨hyv, hy⟩⟩
    exact absurd (convexHull_min hP_sub (convex_singleton v) (by rwa [← convexHullSet_def])) hqv

private lemma extreme_step_of_weights (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {p x₁ x₂ e : EuclideanSpace ℝ (Fin 3)} {w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hw₁_nonneg : ∀ y ∈ P, 0 ≤ w₁ y) (hw₁_sum : ∑ y ∈ P, w₁ y = 1)
    (hw₁_vec : ∑ y ∈ P, w₁ y • y = x₁)
    (hw₂_nonneg : ∀ y ∈ P, 0 ≤ w₂ y) (hw₂_sum : ∑ y ∈ P, w₂ y = 1)
    (hw₂_vec : ∑ y ∈ P, w₂ y • y = x₂)
    (hcomb : a • x₁ + b • x₂ = p)
    (h₁ : ∀ y ∈ P, 0 < w₁ y → inner ℝ y e ≤ inner ℝ p e)
    (h₂ : ∀ y ∈ P, 0 < w₂ y → inner ℝ y e ≤ inner ℝ p e) :
    inner ℝ x₁ e = inner ℝ p e ∧
      (∀ y ∈ P, 0 < w₁ y → inner ℝ y e = inner ℝ p e) ∧
      (∀ y ∈ P, 0 < w₂ y → inner ℝ y e = inner ℝ p e) := by
  obtain ⟨hx₁_le, h₁_imp⟩ := convex_comb_inner_eq_of_le P hw₁_nonneg hw₁_sum hw₁_vec h₁
  obtain ⟨hx₂_le, h₂_imp⟩ := convex_comb_inner_eq_of_le P hw₂_nonneg hw₂_sum hw₂_vec h₂
  have hlin : a * inner ℝ x₁ e + b * inner ℝ x₂ e = inner ℝ p e := by
    have h := congrArg (fun z ↦ inner ℝ z e) hcomb
    simpa [inner_add_left, inner_smul_left] using h
  have hp_id : a * inner ℝ p e + b * inner ℝ p e = inner ℝ p e := by
    linear_combination hab * inner ℝ p e
  have hx₁_eq : inner ℝ x₁ e = inner ℝ p e := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx₁_le hne) ha,
      mul_le_mul_of_nonneg_left hx₂_le hb.le]
  have hx₂_eq : inner ℝ x₂ e = inner ℝ p e := by
    by_contra hne
    linarith [mul_le_mul_of_nonneg_left hx₁_le ha.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne hx₂_le hne) hb]
  exact ⟨hx₁_eq, h₁_imp hx₁_eq, h₂_imp hx₂_eq⟩

private lemma frameLexKey_le_unpack {u v n x y : EuclideanSpace ℝ (Fin 3)}
    (h : frameLexKey u v n x ≤ frameLexKey u v n y) :
    inner ℝ x u ≤ inner ℝ y u ∧
      (inner ℝ x u = inner ℝ y u → inner ℝ x v ≤ inner ℝ y v) ∧
      (inner ℝ x u = inner ℝ y u → inner ℝ x v = inner ℝ y v → inner ℝ x n ≤ inner ℝ y n) := by
  rw [frameLexKey_def, frameLexKey_def, Prod.Lex.le_iff] at h
  simp only [ofLex_toLex] at h
  rcases h with hlt | ⟨heq, hrest⟩
  · exact ⟨hlt.le, fun h ↦ absurd h hlt.ne, fun h _ ↦ absurd h hlt.ne⟩
  · rw [Prod.Lex.le_iff] at hrest
    simp only [ofLex_toLex] at hrest
    rcases hrest with hlt₂ | ⟨heq₂, hn⟩
    · exact ⟨heq.le, fun _ ↦ hlt₂.le, fun _ h ↦ absurd h hlt₂.ne⟩
    · exact ⟨heq.le, fun _ ↦ heq₂.le, fun _ _ ↦ hn⟩

private lemma lexMaxPoint_frameLexKey_mem_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {u v n : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (huv : inner ℝ u v = 0) (hun : inner ℝ u n = 0) (hvn : inner ℝ v n = 0) :
    lexMaxPoint P hP (frameLexKey u v n) ∈ convexHullVertices P := by
  let p := lexMaxPoint P hP (frameLexKey u v n)
  have hpP : p ∈ P := lexMaxPoint_mem P hP (frameLexKey u v n)
  rw [mem_convexHullVertices_iff]
  refine ⟨hpP, mem_extremePoints_iff_left.2
    ⟨(convexHullSet_def P).symm ▸ subset_convexHull ℝ _ hpP, ?_⟩⟩
  intro x₁ hx₁ x₂ hx₂ hp_seg
  rw [openSegment_eq_image ℝ x₁ x₂] at hp_seg
  obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hp_seg
  obtain ⟨w₁, hw₁_nonneg, hw₁_sum, hw₁_vec⟩ := (mem_convexHullSet_iff_exists_sum P x₁).1 hx₁
  obtain ⟨w₂, hw₂_nonneg, hw₂_sum, hw₂_vec⟩ := (mem_convexHullSet_iff_exists_sum P x₂).1 hx₂
  have hunpack : ∀ y ∈ P, inner ℝ y u ≤ inner ℝ p u ∧
      (inner ℝ y u = inner ℝ p u → inner ℝ y v ≤ inner ℝ p v) ∧
      (inner ℝ y u = inner ℝ p u → inner ℝ y v = inner ℝ p v → inner ℝ y n ≤ inner ℝ p n) :=
    fun y hy ↦ frameLexKey_le_unpack (lexMaxPoint_le P hP (frameLexKey u v n) hy)
  obtain ⟨hx₁_u, hy₁_u, hy₂_u⟩ := extreme_step_of_weights P (sub_pos.2 ht1) ht0
    (sub_add_cancel 1 t) hw₁_nonneg hw₁_sum hw₁_vec hw₂_nonneg hw₂_sum hw₂_vec hcomb
    (fun y hy _ ↦ (hunpack y hy).1) (fun y hy _ ↦ (hunpack y hy).1)
  obtain ⟨hx₁_v, hy₁_v, hy₂_v⟩ := extreme_step_of_weights P (sub_pos.2 ht1) ht0
    (sub_add_cancel 1 t) hw₁_nonneg hw₁_sum hw₁_vec hw₂_nonneg hw₂_sum hw₂_vec hcomb
    (fun y hy hpos ↦ (hunpack y hy).2.1 (hy₁_u y hy hpos))
    (fun y hy hpos ↦ (hunpack y hy).2.1 (hy₂_u y hy hpos))
  obtain ⟨hx₁_n, _, _⟩ := extreme_step_of_weights P (sub_pos.2 ht1) ht0
    (sub_add_cancel 1 t) hw₁_nonneg hw₁_sum hw₁_vec hw₂_nonneg hw₂_sum hw₂_vec hcomb
    (fun y hy hpos ↦ (hunpack y hy).2.2 (hy₁_u y hy hpos) (hy₁_v y hy hpos))
    (fun y hy hpos ↦ (hunpack y hy).2.2 (hy₂_u y hy hpos) (hy₂_v y hy hpos))
  exact (⟨u, v, n, hu, hv, hn, huv, hun, hvn⟩ : PlaneFrame).coord_injective hx₁_u hx₁_v hx₁_n

private lemma planeExtremePoints_subset_convexHullVertices_aux
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) (f : PlaneFrame) :
    planeExtremePoints P hP f ⊆ convexHullVertices P := by
  intro p hp
  rw [mem_planeExtremePoints] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lexMaxPoint_frameLexKey_mem_convexHullVertices P hP
      f.norm_u f.norm_v f.norm_n f.inner_uv f.inner_un f.inner_vn
  · exact lexMaxPoint_frameLexKey_mem_convexHullVertices P hP
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact lexMaxPoint_frameLexKey_mem_convexHullVertices P hP
      f.norm_v f.norm_u f.norm_n f.inner_vu f.inner_vn f.inner_un
  · exact lexMaxPoint_frameLexKey_mem_convexHullVertices P hP
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private lemma projectedSubset_subset_convexHullVertices_aux
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) :
    projectedSubset P hP K F ⊆ convexHullVertices P := by
  intro p hp
  rw [mem_projectedSubset] at hp
  obtain ⟨k, hk⟩ := hp
  exact planeExtremePoints_subset_convexHullVertices_aux P hP (F k) hk

private lemma ses_convexHullVertices_eq
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    sesCenter (convexHullVertices P) (convexHullVertices_nonempty hP) = sesCenter P hP ∧
      sesRadius (convexHullVertices P) (convexHullVertices_nonempty hP) = sesRadius P hP := by
  have h1 := isSmallestEnclosingSphere_sesCenter_sesRadius
    (convexHullVertices P) (convexHullVertices_nonempty hP)
  rw [isSmallestEnclosingSphere_iff_isCircumcenter
    (convexHullVertices_nonempty hP) (convexHullVertices P).finite_toSet.isBounded,
    ← Metric.isCircumcenter_convexHull_iff (convexHullVertices P).finite_toSet.isBounded,
    ← Metric.circumradius_convexHull (convexHullVertices P).finite_toSet.isBounded,
    convexHull_convexHullVertices P, convexHullSet_def,
    Metric.isCircumcenter_convexHull_iff P.finite_toSet.isBounded,
    Metric.circumradius_convexHull P.finite_toSet.isBounded,
    ← isSmallestEnclosingSphere_iff_isCircumcenter hP P.finite_toSet.isBounded] at h1
  exact eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere hP h1

/-! ### 2. Asymptotic Convergence of $P_s$ to $P_{ch}$ as $K \to \infty$ -/

/-- A sequence of plane-frame families `F K : Fin K → PlaneFrame` is asymptotically dense in
in-plane coordinate directions if for every unit direction `d` and every `ε > 0`, for all
sufficiently large `K` at least one signed frame axis `±(F K k).u` or `±(F K k).v` lies within
Euclidean distance `ε` of `d`. -/
def IsAsymptoticallyDenseFrames (F : (K : ℕ) → Fin K → PlaneFrame) : Prop :=
  ∀ d : EuclideanSpace ℝ (Fin 3), ‖d‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ k : Fin K,
        ∃ e ∈ ({(F K k).u, -(F K k).u, (F K k).v, -(F K k).v} :
          Set (EuclideanSpace ℝ (Fin 3))),
          ‖e - d‖ < ε

/-- Definitional unfolding of `IsAsymptoticallyDenseFrames`. -/
theorem isAsymptoticallyDenseFrames_def (F : (K : ℕ) → Fin K → PlaneFrame) :
    IsAsymptoticallyDenseFrames F =
      (∀ d : EuclideanSpace ℝ (Fin 3), ‖d‖ = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          ∃ k : Fin K,
            ∃ e ∈ ({(F K k).u, -(F K k).u, (F K k).v, -(F K k).v} :
              Set (EuclideanSpace ℝ (Fin 3))),
              ‖e - d‖ < ε) := by
  rfl

private noncomputable def denseGridFrame (K : ℕ) (k : Fin K) : PlaneFrame :=
  let m := Nat.sqrt K
  if _ : k.1 < m * m then
    let i := k.1 / m
    let j := k.1 % m
    let α := Real.pi * (i : ℝ) / (m : ℝ)
    let β := -Real.pi + 2 * Real.pi * (j : ℝ) / (m : ℝ)
    sphericalFrame (α - Real.pi / 2) β
  else
    xyFrame

private lemma abs_sin_mul_sub_sin_mul_le {f : ℝ → ℝ}
    (hf_one : ∀ x, |f x| ≤ 1) (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|)
    (α β α₀ β₀ : ℝ) :
    |Real.sin α * f β - Real.sin α₀ * f β₀| ≤ |α - α₀| + |β - β₀| := by
  calc
    |Real.sin α * f β - Real.sin α₀ * f β₀|
      = |(Real.sin α - Real.sin α₀) * f β + Real.sin α₀ * (f β - f β₀)| := by ring_nf
    _ ≤ |(Real.sin α - Real.sin α₀) * f β| + |Real.sin α₀ * (f β - f β₀)| := abs_add_le _ _
    _ = |Real.sin α - Real.sin α₀| * |f β| + |Real.sin α₀| * |f β - f β₀| := by
          rw [abs_mul, abs_mul]
    _ ≤ |Real.sin α - Real.sin α₀| * 1 + 1 * |f β - f β₀| :=
          add_le_add (mul_le_mul_of_nonneg_left (hf_one β) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one α₀) (abs_nonneg _))
    _ ≤ |α - α₀| + |β - β₀| := by
          rw [mul_one, one_mul]
          exact add_le_add (Real.abs_sin_sub_sin_le α α₀) (hf_lip β β₀)

private lemma sphericalFrame_shifted_u_norm_sub_le (α β α₀ β₀ : ℝ) :
    ‖(sphericalFrame (α - Real.pi / 2) β).u -
      (WithLp.toLp 2 ![Real.sin α₀ * Real.cos β₀,
        Real.sin α₀ * Real.sin β₀, Real.cos α₀] : EuclideanSpace ℝ (Fin 3))‖ ≤
      2 * (|α - α₀| + |β - β₀|) := by
  have hcos_shift : Real.cos (α - Real.pi / 2) = Real.sin α := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hsin_shift : -Real.sin (α - Real.pi / 2) = Real.cos α := by
    rw [← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
  have h0 : |((sphericalFrame (α - Real.pi / 2) β).u 0) - Real.sin α₀ * Real.cos β₀| ≤
      |α - α₀| + |β - β₀| := by
    rw [sphericalFrame_u_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, hcos_shift]
    exact abs_sin_mul_sub_sin_mul_le Real.abs_cos_le_one Real.abs_cos_sub_cos_le α β α₀ β₀
  have h1 : |((sphericalFrame (α - Real.pi / 2) β).u 1) - Real.sin α₀ * Real.sin β₀| ≤
      |α - α₀| + |β - β₀| := by
    rw [sphericalFrame_u_apply]
    simp only [Fin.isValue, Matrix.cons_val_one, hcos_shift]
    exact abs_sin_mul_sub_sin_mul_le Real.abs_sin_le_one Real.abs_sin_sub_sin_le α β α₀ β₀
  have h2 : |((sphericalFrame (α - Real.pi / 2) β).u 2) - Real.cos α₀| ≤
      |α - α₀| + |β - β₀| := by
    rw [sphericalFrame_u_apply]
    have hu2 : (![Real.cos (α - Real.pi / 2) * Real.cos β,
        Real.cos (α - Real.pi / 2) * Real.sin β, -Real.sin (α - Real.pi / 2)] :
        Fin 3 → ℝ) 2 = Real.cos α := by
      simp [hsin_shift]
    rw [hu2]
    linarith [Real.abs_cos_sub_cos_le α α₀, abs_nonneg (β - β₀)]
  let diff := (sphericalFrame (α - Real.pi / 2) β).u -
    (WithLp.toLp 2 ![Real.sin α₀ * Real.cos β₀,
      Real.sin α₀ * Real.sin β₀, Real.cos α₀] : EuclideanSpace ℝ (Fin 3))
  let M := |α - α₀| + |β - β₀|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs0 : diff 0 ^ 2 ≤ M ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h0
    simpa [diff, M, sq, abs_mul_abs_self] using this
  have hs1 : diff 1 ^ 2 ≤ M ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h1
    simpa [diff, M, sq, abs_mul_abs_self] using this
  have hs2 : diff 2 ^ 2 ≤ M ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h2
    simpa [diff, M, sq, abs_mul_abs_self] using this
  have hsq : ‖diff‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg M]
  nlinarith [norm_nonneg diff]

private lemma exists_grid_idx_approx {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ i : ℕ, i < m ∧ |t - (i : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
  let i := min (Nat.floor (t * (m : ℝ))) (m - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  refine ⟨i, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one), ?_⟩
  have hbounds : (-1 : ℝ) ≤ t * (m : ℝ) - (i : ℝ) ∧ t * (m : ℝ) - (i : ℝ) ≤ 1 := by
    by_cases hle : Nat.floor (t * (m : ℝ)) ≤ m - 1
    · have hi : i = Nat.floor (t * (m : ℝ)) := min_eq_left hle
      rw [hi]
      exact ⟨by linarith [Nat.floor_le (mul_nonneg ht0 hm_pos.le)],
        by linarith [Nat.lt_floor_add_one (t * (m : ℝ))]⟩
    · have hgt : m ≤ Nat.floor (t * (m : ℝ)) := by omega
      have hi : i = m - 1 := min_eq_right (by omega)
      rw [hi, show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simp [Nat.cast_sub hm]]
      have hm_le : (m : ℝ) ≤ ((Nat.floor (t * (m : ℝ)) : ℕ) : ℝ) := Nat.cast_le.2 hgt
      have hfl1 := Nat.floor_le (mul_nonneg ht0 hm_pos.le)
      have htm_le : t * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right ht1 hm_pos.le
      exact ⟨by linarith, by linarith⟩
  rw [abs_le]
  exact ⟨by have h2 := div_le_div_of_nonneg_right hbounds.1 hm_pos.le
            simpa [neg_div, sub_div, mul_div_cancel_right₀ _ hm_pos.ne'] using h2,
         by have h2 := div_le_div_of_nonneg_right hbounds.2 hm_pos.le
            simpa [sub_div, mul_div_cancel_right₀ _ hm_pos.ne'] using h2⟩

private lemma abs_scale_grid_err {x i m s : ℝ} (hs : 0 < s)
    (h : |x / s - i / m| ≤ 1 / m) : |s * i / m - x| ≤ s / m := by
  have h1 := mul_le_mul_of_nonneg_right h hs.le
  have h2 : |x / s - i / m| * s = |s * i / m - x| := by
    calc
      |x / s - i / m| * s = |(x / s - i / m) * s| := by rw [abs_mul, abs_of_pos hs]
      _ = |-(s * i / m - x)| := by congr 1; field_simp [hs.ne']; ring
      _ = |s * i / m - x| := abs_neg _
  rw [h2] at h1
  simpa [div_eq_mul_inv, mul_comm] using h1

/-- There exists an asymptotically dense sequence of plane-frame families, constructed explicitly
from uniform spherical-angle grids `(α, β) ∈ [0, π] × [-π, π]`. -/
theorem exists_isAsymptoticallyDenseFrames :
    ∃ F : (K : ℕ) → Fin K → PlaneFrame, IsAsymptoticallyDenseFrames F := by
  refine ⟨denseGridFrame, fun d hd ε hε ↦ ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  let K₀ := (Nat.floor (6 * Real.pi / ε) + 1) ^ 2
  refine ⟨K₀, fun K hK ↦ ?_⟩
  let m := Nat.sqrt K
  have hm_ge : Nat.floor (6 * Real.pi / ε) + 1 ≤ m := by
    simpa [m, K₀, Nat.sqrt_eq] using Nat.sqrt_le_sqrt hK
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm1
  have hm_gt : 6 * Real.pi / ε < (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (6 * Real.pi / ε)
    have h2 : ((Nat.floor (6 * Real.pi / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_ge
    push_cast at h2; linarith
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
    have hnorm : ‖d‖ ^ 2 = 1 := by rw [hd, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have hd2_le1 : d 2 ≤ 1 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have hd2_ge_neg1 : -1 ≤ d 2 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  let α₀ := Real.arccos (d 2)
  let z : ℂ := ⟨d 0, d 1⟩
  let β₀ := Complex.arg z
  have hsin_α₀ : Real.sin α₀ = ‖z‖ := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_apply]
    have hsub : 1 - d 2 ^ 2 = d 0 * d 0 + d 1 * d 1 := by linarith [sq (d 0), sq (d 1), sq (d 2)]
    simp [z, hsub]
  have hd_eq : d = (WithLp.toLp 2 ![Real.sin α₀ * Real.cos β₀,
      Real.sin α₀ * Real.sin β₀, Real.cos α₀] : EuclideanSpace ℝ (Fin 3)) := by
    ext idx
    fin_cases idx
    · simp only [hsin_α₀]; exact (Complex.norm_mul_cos_arg z).symm
    · simp only [hsin_α₀]; exact (Complex.norm_mul_sin_arg z).symm
    · exact (Real.cos_arccos hd2_ge_neg1 hd2_le1).symm
  obtain ⟨i, hi_lt, hi_approx⟩ := exists_grid_idx_approx
    (div_nonneg (Real.arccos_nonneg _) hpi.le)
    ((div_le_one hpi).2 (Real.arccos_le_pi _)) hm1
  have hβ_num : 0 ≤ β₀ + Real.pi := by linarith [Complex.neg_pi_lt_arg z]
  obtain ⟨j, hj_lt, hj_approx⟩ := exists_grid_idx_approx
    (div_nonneg hβ_num h2pi.le) ((div_le_one h2pi).2 (by linarith [Complex.arg_le_pi z])) hm1
  have hij_lt_mm : i * m + j < m * m := by
    calc
      i * m + j < i * m + m := Nat.add_lt_add_left hj_lt (i * m)
      _ = (i + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi_lt)
  let k : Fin K := ⟨i * m + j, lt_of_lt_of_le hij_lt_mm (Nat.sqrt_le K)⟩
  have hk_div : k.1 / m = i := by
    dsimp only [k]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm1, Nat.div_eq_of_lt hj_lt, zero_add]
  have hk_mod : k.1 % m = j := by
    dsimp only [k]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
  have hk_lt : k.1 < Nat.sqrt K * Nat.sqrt K := hij_lt_mm
  have hk_frame : denseGridFrame K k =
      sphericalFrame (Real.pi * (i : ℝ) / (m : ℝ) - Real.pi / 2)
        (-Real.pi + 2 * Real.pi * (j : ℝ) / (m : ℝ)) := by
    dsimp only [denseGridFrame]; rw [dite_eq_left hk_lt, hk_div, hk_mod]
  let α := Real.pi * (i : ℝ) / (m : ℝ)
  let β := -Real.pi + 2 * Real.pi * (j : ℝ) / (m : ℝ)
  have hα_err : |α - α₀| ≤ Real.pi / (m : ℝ) := abs_scale_grid_err hpi hi_approx
  have hβ_err : |β - β₀| ≤ 2 * Real.pi / (m : ℝ) := by
    have h := abs_scale_grid_err h2pi hj_approx
    rwa [show 2 * Real.pi * (j : ℝ) / (m : ℝ) - (β₀ + Real.pi) = β - β₀ by dsimp only [β]; ring]
      at h
  refine ⟨k, (denseGridFrame K k).u, by simp, ?_⟩
  rw [hk_frame, hd_eq]
  have hbound : 2 * (|α - α₀| + |β - β₀|) ≤ 6 * Real.pi / (m : ℝ) := by
    calc
      2 * (|α - α₀| + |β - β₀|) ≤ 2 * (Real.pi / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by linarith
      _ = 6 * Real.pi / (m : ℝ) := by ring
  have hlt_eps : 6 * Real.pi / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]; linarith [(div_lt_iff₀ hε).1 hm_gt]
  exact lt_of_le_of_lt ((sphericalFrame_shifted_u_norm_sub_le α β α₀ β₀).trans hbound) hlt_eps

private lemma finset_exists_nat_bound {α : Type*} (S : Finset α) (Φ : α → ℕ → Prop)
    (h : ∀ v ∈ S, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Φ v K) :
    ∃ K₀ : ℕ, ∀ v ∈ S, ∀ K : ℕ, K₀ ≤ K → Φ v K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨K₁, hK₁⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨K₂, hK₂⟩ := ih (fun v hv ↦ h v (Finset.mem_insert_of_mem hv))
      refine ⟨max K₁ K₂, fun v hv K hK ↦ ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hK₁ K ((le_max_left K₁ K₂).trans hK)
      · exact hK₂ v hv K ((le_max_right K₁ K₂).trans hK)

/-- For any nonempty finite point set `P` and any asymptotically dense sequence of plane frames
`F`, the projected subset `projectedSubset P hP K (F K)` equals the convex hull vertex set
`convexHullVertices P` for all sufficiently large `K`. -/
theorem projectedSubset_eventually_eq_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {F : (K : ℕ) → Fin K → PlaneFrame} (hF : IsAsymptoticallyDenseFrames F) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → projectedSubset P hP K (F K) = convexHullVertices P := by
  have hvert : ∀ v ∈ convexHullVertices P,
      ∃ K_v : ℕ, ∀ K : ℕ, K_v ≤ K → v ∈ projectedSubset P hP K (F K) := by
    intro v hv
    have hvP : v ∈ P := convexHullVertices_subset P hv
    by_cases hErase : (P.erase v).Nonempty
    · obtain ⟨d, hd_norm, hd_max⟩ := exists_unit_strict_maximizer_of_mem_convexHullVertices P hv
      obtain ⟨q_min, hq_min, hmin⟩ :=
        (P.erase v).exists_min_image (fun q ↦ inner ℝ v d - inner ℝ q d) hErase
      obtain ⟨q_max, hq_max, hmax⟩ := (P.erase v).exists_max_image (fun q ↦ ‖v - q‖) hErase
      let δ := inner ℝ v d - inner ℝ q_min d
      let R := ‖v - q_max‖
      have hδ_pos : 0 < δ := by
        rw [Finset.mem_erase] at hq_min
        have hlt := hd_max q_min ((convexHullSet_def P).symm ▸ subset_convexHull ℝ _ hq_min.2)
          hq_min.1
        dsimp only [δ]; linarith
      have hR_pos : 0 < R := by
        rw [Finset.mem_erase] at hq_max
        exact norm_pos_iff.2 (sub_ne_zero.2 hq_max.1.symm)
      obtain ⟨K_v, hK_v⟩ := hF d hd_norm (δ / (2 * R)) (by positivity)
      refine ⟨K_v, fun K hK ↦ ?_⟩
      obtain ⟨k, e, he_mem, he_dist⟩ := hK_v K hK
      have he_strict : ∀ q ∈ P, q ≠ v → inner ℝ q e < inner ℝ v e := by
        intro q hq hqv
        have hq_erase : q ∈ P.erase v := Finset.mem_erase.2 ⟨hqv, hq⟩
        have hcs : |inner ℝ (v - q) (e - d)| ≤ R * ‖e - d‖ :=
          (abs_real_inner_le_norm (v - q) (e - d)).trans
            (mul_le_mul_of_nonneg_right (hmax q hq_erase) (norm_nonneg _))
        have hR_dist : R * ‖e - d‖ < δ / 2 := by
          calc
            R * ‖e - d‖ < R * (δ / (2 * R)) := mul_lt_mul_of_pos_left he_dist hR_pos
            _ = δ / 2 := by field_simp [hR_pos.ne']
        have hdecomp : inner ℝ (v - q) e = inner ℝ (v - q) d + inner ℝ (v - q) (e - d) := by
          rw [← inner_add_right, add_sub_cancel]
        have hδ_le : δ ≤ inner ℝ (v - q) d := by rw [inner_sub_left]; exact hmin q hq_erase
        have hdiff_pos : 0 < inner ℝ (v - q) e := by linarith [(abs_le.1 hcs).1]
        rw [inner_sub_left] at hdiff_pos; linarith
      rw [mem_projectedSubset]; refine ⟨k, ?_⟩; rw [mem_planeExtremePoints]
      let f := F K k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he_mem
      rcases he_mem with rfl | rfl | rfl | rfl
      · exact Or.inl (lexMaxPoint_eq_of_strict_fst hP (φ := frameLexKey f.u f.v f.n) hvP
          (fun q hq hne ↦ by simpa only [ofLex_frameLexKey_fst] using he_strict q hq hne)).symm
      · exact Or.inr (Or.inl (lexMaxPoint_eq_of_strict_fst hP
          (φ := frameLexKey (-f.u) (-f.v) (-f.n)) hvP (fun q hq hne ↦ by
            simpa only [ofLex_frameLexKey_fst, inner_neg_right, neg_lt_neg_iff] using
              he_strict q hq hne)).symm)
      · exact Or.inr (Or.inr (Or.inl (lexMaxPoint_eq_of_strict_fst hP
          (φ := frameLexKey f.v f.u f.n) hvP
          (fun q hq hne ↦ by simpa only [ofLex_frameLexKey_fst] using he_strict q hq hne)).symm))
      · exact Or.inr (Or.inr (Or.inr (lexMaxPoint_eq_of_strict_fst hP
          (φ := frameLexKey (-f.v) (-f.u) (-f.n)) hvP (fun q hq hne ↦ by
            simpa only [ofLex_frameLexKey_fst, inner_neg_right, neg_lt_neg_iff] using
              he_strict q hq hne)).symm))
    · refine ⟨1, fun K hK ↦ ?_⟩
      obtain ⟨w, hw⟩ := projectedSubset_nonempty P hP (Nat.succ_le_iff.1 hK) (F K)
      have hwv : w = v := by
        by_contra hne
        exact hErase ⟨w, Finset.mem_erase.2 ⟨hne, projectedSubset_subset P hP K (F K) hw⟩⟩
      rwa [← hwv]
  obtain ⟨K₀, hK₀⟩ := finset_exists_nat_bound (convexHullVertices P)
    (fun v K ↦ v ∈ projectedSubset P hP K (F K)) hvert
  refine ⟨K₀, fun K hK ↦ Finset.Subset.antisymm
    (projectedSubset_subset_convexHullVertices_aux P hP K (F K))
    (fun v hv ↦ hK₀ v hv K hK)⟩

/-- Eventually-equal filter formulation of `projectedSubset_eventually_eq_convexHullVertices`
along `Filter.atTop`. -/
theorem projectedSubset_eventuallyEq_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {F : (K : ℕ) → Fin K → PlaneFrame} (hF : IsAsymptoticallyDenseFrames F) :
    Filter.EventuallyEq Filter.atTop
      (fun K ↦ projectedSubset P hP K (F K)) (fun _ ↦ convexHullVertices P) := by
  obtain ⟨K₀, hK₀⟩ := projectedSubset_eventually_eq_convexHullVertices P hP hF
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨K₀, hK₀⟩

/-- Under an asymptotically dense sequence of plane frames, `projectedSubset P hP K (F K)`
converges to `convexHullVertices P` as `K → ∞` in the discrete topology on finite subsets. -/
theorem projectedSubset_tendsto_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {F : (K : ℕ) → Fin K → PlaneFrame} (hF : IsAsymptoticallyDenseFrames F) :
    @Filter.Tendsto ℕ (Finset (EuclideanSpace ℝ (Fin 3)))
      (fun K ↦ projectedSubset P hP K (F K))
      Filter.atTop
      (@nhds _ (⊥ : TopologicalSpace (Finset (EuclideanSpace ℝ (Fin 3))))
        (convexHullVertices P)) := by
  obtain ⟨K₀, hK₀⟩ := projectedSubset_eventually_eq_convexHullVertices P hP hF
  rw [Filter.tendsto_def]
  intro s hs
  have hxs : convexHullVertices P ∈ s := @mem_of_mem_nhds _ ⊥ _ _ hs
  rw [Filter.mem_atTop_sets]
  exact ⟨K₀, fun K hK ↦ by rw [Set.mem_preimage, hK₀ K hK]; exact hxs⟩

/-- Under an asymptotically dense sequence of plane frames, the Hausdorff distance between
`projectedSubset P hP K (F K)` and `convexHullVertices P` converges to `0` as `K → ∞`. -/
theorem hausdorffDist_projectedSubset_tendsto_zero
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {F : (K : ℕ) → Fin K → PlaneFrame} (hF : IsAsymptoticallyDenseFrames F) :
    Filter.Tendsto
      (fun K ↦ Metric.hausdorffDist
        (projectedSubset P hP K (F K) : Set (EuclideanSpace ℝ (Fin 3)))
        (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))))
      Filter.atTop (nhds 0) := by
  obtain ⟨K₀, hK₀⟩ := projectedSubset_eventually_eq_convexHullVertices P hP hF
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [hK₀ K hK, Metric.hausdorffDist_self_zero]

/-- For all sufficiently large `K` under an asymptotically dense sequence of plane frames, the
Smallest Enclosing Sphere center and radius of `projectedSubset P hP K (F K)` coincide with
those of `P`. -/
theorem ses_projectedSubset_eventually_eq
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {F : (K : ℕ) → Fin K → PlaneFrame} (hF : IsAsymptoticallyDenseFrames F) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∀ (hPs : (projectedSubset P hP K (F K)).Nonempty),
        sesCenter (projectedSubset P hP K (F K)) hPs = sesCenter P hP ∧
          sesRadius (projectedSubset P hP K (F K)) hPs = sesRadius P hP := by
  obtain ⟨K₀, hK₀⟩ := projectedSubset_eventually_eq_convexHullVertices P hP hF
  obtain ⟨hvc, hvr⟩ := ses_convexHullVertices_eq P hP
  refine ⟨K₀, fun K hK hPs ↦ ?_⟩
  refine ⟨Eq.trans ?_ hvc, Eq.trans ?_ hvr⟩ <;> (congr 1; exact hK₀ K hK)

/-! ### 3. Exclusion of Interior Points -/

/-- Orthogonal 2D plane projection maps any point in the topological interior of `convexHullSet P`
into the topological interior of the projected 2D convex hull. -/
theorem planeProj_mem_interior_of_mem_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {p_new : EuclideanSpace ℝ (Fin 3)} (hp : p_new ∈ interior (convexHullSet P)) :
    planeProj f p_new ∈
      interior (convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3))))) := by
  have hsub : planeProj f '' interior (convexHullSet P) ⊆
      convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [← image_convexHull_planeProj, ← convexHullSet_def]
    exact Set.image_mono interior_subset
  exact interior_maximal hsub ((isOpenMap_planeProj f) _ isOpen_interior) ⟨p_new, hp, rfl⟩

/-- No point in the topological interior of `convexHullSet P` projects to an extreme point of
the 2D projected convex hull. -/
theorem not_mem_extremePoints_planeProj_of_mem_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {p_new : EuclideanSpace ℝ (Fin 3)} (hp : p_new ∈ interior (convexHullSet P)) :
    planeProj f p_new ∉
      (convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints ℝ :=
  Set.disjoint_left.1 (disjoint_interior_extremePoints _)
    (planeProj_mem_interior_of_mem_interior P f hp)

private lemma not_forall_inner_le_of_mem_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {p_new w : EuclideanSpace ℝ (Fin 3)} (hp : p_new ∈ interior (convexHullSet P))
    (hw : ‖w‖ = 1) :
    ¬ ∀ q ∈ P, inner ℝ q w ≤ inner ℝ p_new w := by
  intro hmax
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  let z := p_new + (ε / 2) • w
  have hz_ball : z ∈ Metric.ball p_new ε := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z - p_new = (ε / 2) • w from add_sub_cancel_left p_new ((ε / 2) • w),
      norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz_le : inner ℝ z w ≤ inner ℝ p_new w :=
    inner_le_of_forall_mem_le P hmax (hball hz_ball)
  have hz_eq : inner ℝ z w = inner ℝ p_new w + ε / 2 := by
    dsimp only [z]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw]
    ring
  linarith

/-- No point in the topological interior of `convexHullSet P` can be a raw coordinate extremum
along any plane frame `f`. -/
theorem not_isPlaneCoordExtreme_of_mem_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {p_new : EuclideanSpace ℝ (Fin 3)} (hp : p_new ∈ interior (convexHullSet P)) :
    ¬ IsPlaneCoordExtreme P f p_new := by
  rw [isPlaneCoordExtreme_def]
  rintro ⟨_, h | h | h | h⟩
  · exact not_forall_inner_le_of_mem_interior P hp f.norm_u h
  · refine not_forall_inner_le_of_mem_interior P hp (w := -f.u) (by simp) fun q hq ↦ ?_
    simpa [inner_neg_right] using h q hq
  · exact not_forall_inner_le_of_mem_interior P hp f.norm_v h
  · refine not_forall_inner_le_of_mem_interior P hp (w := -f.v) (by simp) fun q hq ↦ ?_
    simpa [inner_neg_right] using h q hq

/-- No point in the strict topological interior of `convexHullSet P` ever belongs to
`projectedSubset P hP K F`, for any number of planes `K` and any plane-frame family `F`. -/
theorem not_mem_projectedSubset_of_strict_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame)
    {p_new : EuclideanSpace ℝ (Fin 3)} (hp : p_new ∈ interior (convexHullSet P)) :
    p_new ∉ projectedSubset P hP K F := by
  intro hmem
  rw [mem_projectedSubset] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact not_isPlaneCoordExtreme_of_mem_interior P (F k) hp
    (isPlaneCoordExtreme_of_mem_planeExtremePoints P hP (F k) hk)

/-! ### 4. Six-Plane Symmetric Capture and Bounds on $K_{\min}$ and $K_{\max}$ -/

private lemma one_ne_neg_one_real : (1 : ℝ) ≠ -1 := by norm_num
private lemma neg_one_ne_one_real : (-1 : ℝ) ≠ 1 := by norm_num

private lemma frameLexKey_neg_injective (f : PlaneFrame) :
    Function.Injective (frameLexKey (-f.u) (-f.v) (-f.n)) :=
  frameLexKey_injective_of_orthonormal (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private lemma mem_proj_of_lex_eq {P : Finset (EuclideanSpace ℝ (Fin 3))} {hP : P.Nonempty}
    {K : ℕ} {F : Fin K → PlaneFrame} (k : Fin K)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ}
    (hφ : φ = frameLexKey (F k).u (F k).v (F k).n ∨
          φ = frameLexKey (-(F k).u) (-(F k).v) (-(F k).n) ∨
          φ = frameLexKey (F k).v (F k).u (F k).n ∨
          φ = frameLexKey (-(F k).v) (-(F k).u) (-(F k).n))
    {p : EuclideanSpace ℝ (Fin 3)} (heq : lexMaxPoint P hP φ = p) :
    p ∈ projectedSubset P hP K F := by
  rw [mem_projectedSubset]
  refine ⟨k, ?_⟩
  rw [mem_planeExtremePoints]
  rcases hφ with rfl | rfl | rfl | rfl
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inl heq.symm)
  · exact Or.inr (Or.inr (Or.inl heq.symm))
  · exact Or.inr (Or.inr (Or.inr heq.symm))

private lemma frameLexKey_le_of_le {u v n p q : EuclideanSpace ℝ (Fin 3)}
    (hu : inner ℝ q u ≤ inner ℝ p u)
    (hv : inner ℝ q u = inner ℝ p u → inner ℝ q v ≤ inner ℝ p v)
    (hn : inner ℝ q u = inner ℝ p u → inner ℝ q v = inner ℝ p v → inner ℝ q n ≤ inner ℝ p n) :
    frameLexKey u v n q ≤ frameLexKey u v n p := by
  rw [frameLexKey_def, frameLexKey_def, Prod.Lex.le_iff]
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [Prod.Lex.le_iff]
    rcases lt_or_eq_of_le (hv heq) with hlt₂ | heq₂
    · exact Or.inl hlt₂
    · exact Or.inr ⟨heq₂, hn heq heq₂⟩

private lemma lexMaxPoint_diag_cube_eq
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {u v n p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P)
    (hbox : ∀ q ∈ P, ∀ m : Fin 3, |q m| ≤ 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {si sj sk : ℝ} (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) (hsk : sk = 1 ∨ sk = -1)
    (hpi : si * p i = 1) (hpj : sj * p j = 1) (hpk : sk * p k = 1)
    (hu_eq : ∀ q : EuclideanSpace ℝ (Fin 3),
      inner ℝ q u = (si * q i + sj * q j) / 2 + sk * q k * (1 / √2)) :
    lexMaxPoint P hP (frameLexKey u v n) = p := by
  have hsqrt_pos : 0 < 1 / √2 := by positivity
  have hsign_le : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (x : ℝ), |x| ≤ 1 → s * x ≤ 1 := fun s hs x hx ↦
    by have := abs_le.1 hx; rcases hs with rfl | rfl <;> linarith
  have hsign_lt : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (x px : ℝ),
      |x| ≤ 1 → s * px = 1 → x ≠ px → s * x < 1 := by
    intro s hs x px hx hpx hne
    refine lt_of_le_of_ne (hsign_le s hs x hx) fun heq ↦ hne ?_
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact mul_left_cancel₀ hs_ne (heq.trans hpx.symm)
  refine lexMaxPoint_eq_of_strict_fst hP (φ := frameLexKey u v n) hp fun q hq hne ↦ ?_
  simp only [ofLex_frameLexKey_fst, hu_eq, hpi, hpj, hpk]
  have hqi_le := hsign_le si hsi (q i) (hbox q hq i)
  have hqj_le := hsign_le sj hsj (q j) (hbox q hq j)
  have hqk_le := hsign_le sk hsk (q k) (hbox q hq k)
  have hdiff : q i ≠ p i ∨ q j ≠ p j ∨ q k ≠ p k := by
    by_contra h; push Not at h; apply hne; ext m
    have hm : m = i ∨ m = j ∨ m = k := by omega
    rcases hm with rfl | rfl | rfl <;> tauto
  rcases hdiff with hne_i | hne_j | hne_k
  · have := hsign_lt si hsi (q i) (p i) (hbox q hq i) hpi hne_i; nlinarith
  · have := hsign_lt sj hsj (q j) (p j) (hbox q hq j) hpj hne_j; nlinarith
  · have := hsign_lt sk hsk (q k) (p k) (hbox q hq k) hpk hne_k; nlinarith

/-- The eight vertices `(±1, ±1, ±1)` of the unit cube `[-1, 1]³` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitCubeVertices : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact {WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, -1], WithLp.toLp 2 ![1, -1, 1],
    WithLp.toLp 2 ![1, -1, -1], WithLp.toLp 2 ![-1, 1, 1], WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-1, -1, 1], WithLp.toLp 2 ![-1, -1, -1]}

/-- `unitCubeVertices` is nonempty. -/
theorem unitCubeVertices_nonempty : unitCubeVertices.Nonempty := by
  classical exact ⟨WithLp.toLp 2 ![1, 1, 1], by simp [unitCubeVertices]⟩

/-- The unit cube vertex finset has cardinality `8`. -/
theorem card_unitCubeVertices : unitCubeVertices.card = 8 := by
  classical
    unfold unitCubeVertices
    simp [one_ne_neg_one_real, neg_one_ne_one_real]

private lemma mem_convexHullSet_unitCubeVertices_of_abs_le_one
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| ≤ 1) :
    x ∈ convexHullSet unitCubeVertices := by
  classical
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := abs_le.1 (hx 0)
  have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := abs_le.1 (hx 1)
  have hx2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := abs_le.1 (hx 2)
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    ((1 + v 0 * x 0) / 2) * ((1 + v 1 * x 1) / 2) * ((1 + v 2 * x 2) / 2)
  have hv_coords : ∀ v ∈ unitCubeVertices,
      (v 0 = 1 ∨ v 0 = -1) ∧ (v 1 = 1 ∨ v 1 = -1) ∧ (v 2 = 1 ∨ v 2 = -1) := by
    intro v hv
    dsimp only [unitCubeVertices] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hw0 : ∀ v ∈ unitCubeVertices, 0 ≤ w v := by
    intro v hv
    obtain ⟨h0, h1, h2⟩ := hv_coords v hv
    have f0 : 0 ≤ (1 + v 0 * x 0) / 2 := by rcases h0 with h | h <;> rw [h] <;> linarith
    have f1 : 0 ≤ (1 + v 1 * x 1) / 2 := by rcases h1 with h | h <;> rw [h] <;> linarith
    have f2 : 0 ≤ (1 + v 2 * x 2) / 2 := by rcases h2 with h | h <;> rw [h] <;> linarith
    exact mul_nonneg (mul_nonneg f0 f1) f2
  have hw_eval : ∀ a b c : ℝ,
      w (WithLp.toLp 2 ![a, b, c]) =
        ((1 + a * x 0) / 2) * ((1 + b * x 1) / 2) * ((1 + c * x 2) / 2) := by
    intro a b c; dsimp only [w]; simp
  have hw1 : ∑ v ∈ unitCubeVertices, w v = 1 := by
    dsimp only [unitCubeVertices]
    simp [Finset.sum_insert, one_ne_neg_one_real, neg_one_ne_one_real, hw_eval]
    ring
  have hw_vec : ∑ v ∈ unitCubeVertices, w v • v = x := by
    ext idx
    fin_cases idx <;>
      (dsimp only [unitCubeVertices]
       simp [Finset.sum_insert, one_ne_neg_one_real, neg_one_ne_one_real, hw_eval]
       ring)
  exact (mem_convexHullSet_iff_exists_sum unitCubeVertices x).2 ⟨w, hw0, hw1, hw_vec⟩

private lemma unitCubeVertices_subset_projectedSubset_cubical
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (hsub : unitCubeVertices ⊆ P) (hbox : ∀ p ∈ P, ∀ i : Fin 3, |p i| ≤ 1) :
    unitCubeVertices ⊆ projectedSubset P hP 6 sixSymmetricFrames := by
  intro v hv
  dsimp only [unitCubeVertices] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mem_proj_of_lex_eq 0 (Or.inl rfl) ?_
    rw [sixSymmetricFrames_apply]
    refine lexMaxPoint_eq_of_injective_le hP (frameLexKey_injective xyFrame)
      (hsub (by simp [unitCubeVertices])) fun q hq ↦ ?_
    refine frameLexKey_le_of_le ?_ (fun _ ↦ ?_) (fun _ _ ↦ ?_)
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply, (abs_le.1 (hbox q hq 0)).2]
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply, (abs_le.1 (hbox q hq 1)).2]
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply, (abs_le.1 (hbox q hq 2)).2]
  · refine mem_proj_of_lex_eq 3 (Or.inr (Or.inr (Or.inl rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (si := 1) (sj := 1)
        (sk := -1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring))
  · refine mem_proj_of_lex_eq 5 (Or.inr (Or.inr (Or.inl rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) (si := 1) (sj := 1)
        (sk := -1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring))
  · refine mem_proj_of_lex_eq 4 (Or.inr (Or.inr (Or.inr rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (si := -1) (sj := -1)
        (sk := 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring))
  · refine mem_proj_of_lex_eq 4 (Or.inr (Or.inr (Or.inl rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (si := 1) (sj := 1)
        (sk := -1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring))
  · refine mem_proj_of_lex_eq 5 (Or.inr (Or.inr (Or.inr rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) (si := -1) (sj := -1)
        (sk := 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring))
  · refine mem_proj_of_lex_eq 3 (Or.inr (Or.inr (Or.inr rfl))) (by
      rw [sixSymmetricFrames_apply]
      exact lexMaxPoint_diag_cube_eq P hP (hsub (by simp [unitCubeVertices])) hbox
        (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (si := -1) (sj := -1)
        (sk := 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by simp) (by simp) (by simp)
        (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring))
  · refine mem_proj_of_lex_eq 0 (Or.inr (Or.inl rfl)) ?_
    rw [sixSymmetricFrames_apply]
    refine lexMaxPoint_eq_of_injective_le hP (frameLexKey_neg_injective xyFrame)
      (hsub (by simp [unitCubeVertices])) fun q hq ↦ ?_
    have hq0 := (abs_le.1 (hbox q hq 0)).1
    have hq1 := (abs_le.1 (hbox q hq 1)).1
    have hq2 := (abs_le.1 (hbox q hq 2)).1
    refine frameLexKey_le_of_le ?_ (fun _ ↦ ?_) (fun _ _ ↦ ?_)
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply]; linarith
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply]; linarith
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply]; linarith

private lemma convexHullVertices_eq_unitCubeVertices_of_cubical
    (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (hsub : unitCubeVertices ⊆ P) (hbox : ∀ p ∈ P, ∀ i : Fin 3, |p i| ≤ 1) :
    convexHullVertices P = unitCubeVertices := by
  have hP : P.Nonempty := unitCubeVertices_nonempty.mono hsub
  have h_hull_eq : convexHullSet P = convexHullSet unitCubeVertices := by
    apply Set.Subset.antisymm
    · rw [convexHullSet_def]
      exact convexHull_min
        (fun p hp ↦ mem_convexHullSet_unitCubeVertices_of_abs_le_one (hbox p hp))
        (by rw [convexHullSet_def]; exact convex_convexHull ℝ _)
    · rw [convexHullSet_def, convexHullSet_def]
      exact convexHull_mono (Finset.coe_subset.2 hsub)
  have hcap := unitCubeVertices_subset_projectedSubset_cubical P hP hsub hbox
  have hsub1 : unitCubeVertices ⊆ convexHullVertices P :=
    hcap.trans (projectedSubset_subset_convexHullVertices_aux P hP 6 sixSymmetricFrames)
  have hsub2 : convexHullVertices P ⊆ unitCubeVertices := by
    intro v hv
    have hv_ext : v ∈ (convexHullSet P).extremePoints ℝ :=
      (mem_convexHullVertices_iff P v).1 hv |>.2
    rw [h_hull_eq, convexHullSet_def] at hv_ext
    exact extremePoints_convexHull_subset hv_ext
  exact Finset.Subset.antisymm hsub2 hsub1

private lemma abs_le_one_of_mem_unitCubeVertices
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unitCubeVertices) (i : Fin 3) : |p i| ≤ 1 := by
  dsimp only [unitCubeVertices] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp

/-- Every vertex of the unit cube is an extreme point of its convex hull, so
`convexHullVertices unitCubeVertices = unitCubeVertices`. -/
theorem convexHullVertices_unitCubeVertices :
    convexHullVertices unitCubeVertices = unitCubeVertices :=
  convexHullVertices_eq_unitCubeVertices_of_cubical unitCubeVertices Finset.Subset.rfl
    (fun _ hp i ↦ abs_le_one_of_mem_unitCubeVertices hp i)

/-- For any point cloud `P` contained in `[-1, 1]³` and containing all eight unit-cube vertices,
six-plane projection onto `sixSymmetricFrames` captures the entire convex hull vertex set
`convexHullVertices P`. -/
theorem projectedSubset_cubical_sixSymmetricFrames
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (hsub : unitCubeVertices ⊆ P) (hbox : ∀ p ∈ P, ∀ i : Fin 3, |p i| ≤ 1) :
    projectedSubset P hP 6 sixSymmetricFrames = convexHullVertices P := by
  apply Finset.Subset.antisymm
    (projectedSubset_subset_convexHullVertices_aux P hP 6 sixSymmetricFrames)
  rw [convexHullVertices_eq_unitCubeVertices_of_cubical P hsub hbox]
  exact unitCubeVertices_subset_projectedSubset_cubical P hP hsub hbox

/-- Six-plane projection onto `sixSymmetricFrames` captures all eight vertices of
`unitCubeVertices`. -/
theorem projectedSubset_unitCube_sixSymmetricFrames (hCube : unitCubeVertices.Nonempty) :
    projectedSubset unitCubeVertices hCube 6 sixSymmetricFrames = unitCubeVertices := by
  conv_rhs => rw [← convexHullVertices_unitCubeVertices]
  exact projectedSubset_cubical_sixSymmetricFrames unitCubeVertices hCube Finset.Subset.rfl
    (fun _ hp i ↦ abs_le_one_of_mem_unitCubeVertices hp i)

/-- The six vertices `{±e₀, ±e₁, ±e₂}` of the regular octahedron in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def octahedronVertices : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact {WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, -1, 0], WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]}

/-- `octahedronVertices` is nonempty. -/
theorem octahedronVertices_nonempty : octahedronVertices.Nonempty := by
  classical
  exact ⟨WithLp.toLp 2 ![1, 0, 0], by simp [octahedronVertices]⟩

/-- The regular octahedron vertex finset has cardinality `6`. -/
theorem card_octahedronVertices : octahedronVertices.card = 6 := by
  classical
  unfold octahedronVertices
  simp [one_ne_neg_one_real]

private lemma lexMaxPoint_octahedron_eq (hOct : octahedronVertices.Nonempty)
    {u v n p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ octahedronVertices)
    {i : Fin 3} {s : ℝ} (hs : s = 1 ∨ s = -1) (hpi : s * p i = 1)
    (hu_eq : ∀ q : EuclideanSpace ℝ (Fin 3), inner ℝ q u = s * q i) :
    lexMaxPoint octahedronVertices hOct (frameLexKey u v n) = p := by
  refine lexMaxPoint_eq_of_strict_fst hOct (φ := frameLexKey u v n) hp fun q hq hne ↦ ?_
  have hp_or : p = WithLp.toLp 2 ![1, 0, 0] ∨ p = WithLp.toLp 2 ![-1, 0, 0] ∨
      p = WithLp.toLp 2 ![0, 1, 0] ∨ p = WithLp.toLp 2 ![0, -1, 0] ∨
      p = WithLp.toLp 2 ![0, 0, 1] ∨ p = WithLp.toLp 2 ![0, 0, -1] := by
    dsimp only [octahedronVertices] at hp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp
  have hq_or : q = WithLp.toLp 2 ![1, 0, 0] ∨ q = WithLp.toLp 2 ![-1, 0, 0] ∨
      q = WithLp.toLp 2 ![0, 1, 0] ∨ q = WithLp.toLp 2 ![0, -1, 0] ∨
      q = WithLp.toLp 2 ![0, 0, 1] ∨ q = WithLp.toLp 2 ![0, 0, -1] := by
    dsimp only [octahedronVertices] at hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hq
  simp only [ofLex_frameLexKey_fst, hu_eq, hpi]
  rcases hs with rfl | rfl <;> fin_cases i <;>
    (rcases hp_or with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq_or with rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    first
    | exact absurd rfl hne
    | { exfalso; simp at hpi }
    | { exfalso; simp at hpi; norm_num at hpi }
    | simp

private lemma octahedronVertices_subset_projectedSubset (hOct : octahedronVertices.Nonempty) :
    octahedronVertices ⊆ projectedSubset octahedronVertices hOct 6 sixSymmetricFrames := by
  intro v hv
  dsimp only [octahedronVertices] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine mem_proj_of_lex_eq 0 (Or.inl rfl) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 0) (s := 1)
      (Or.inl rfl) (by simp) (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp)
  · refine mem_proj_of_lex_eq 0 (Or.inr (Or.inl rfl)) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 0) (s := -1)
      (Or.inr rfl) (by simp)
      (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp)
  · refine mem_proj_of_lex_eq 0 (Or.inr (Or.inr (Or.inl rfl))) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 1) (s := 1)
      (Or.inl rfl) (by simp) (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp)
  · refine mem_proj_of_lex_eq 0 (Or.inr (Or.inr (Or.inr rfl))) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 1) (s := -1)
      (Or.inr rfl) (by simp)
      (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp)
  · refine mem_proj_of_lex_eq 1 (Or.inr (Or.inr (Or.inl rfl))) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 2) (s := 1)
      (Or.inl rfl) (by simp) (fun q ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp)
  · refine mem_proj_of_lex_eq 1 (Or.inr (Or.inr (Or.inr rfl))) ?_
    rw [sixSymmetricFrames_apply]
    exact lexMaxPoint_octahedron_eq hOct (by simp [octahedronVertices]) (i := 2) (s := -1)
      (Or.inr rfl) (by simp)
      (fun q ↦ by rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]; simp)

/-- Every vertex of the regular octahedron is an extreme point of its convex hull, so
`convexHullVertices octahedronVertices = octahedronVertices`. -/
theorem convexHullVertices_octahedronVertices :
    convexHullVertices octahedronVertices = octahedronVertices :=
  Finset.Subset.antisymm (convexHullVertices_subset octahedronVertices)
    ((octahedronVertices_subset_projectedSubset octahedronVertices_nonempty).trans
      (projectedSubset_subset_convexHullVertices_aux
        octahedronVertices octahedronVertices_nonempty 6 sixSymmetricFrames))

/-- Six-plane projection onto `sixSymmetricFrames` captures all six vertices of
`octahedronVertices`. -/
theorem projectedSubset_octahedron_sixSymmetricFrames (hOct : octahedronVertices.Nonempty) :
    projectedSubset octahedronVertices hOct 6 sixSymmetricFrames = octahedronVertices :=
  Finset.Subset.antisymm
    ((projectedSubset_subset_convexHullVertices_aux
      octahedronVertices hOct 6 sixSymmetricFrames).trans
      (convexHullVertices_subset octahedronVertices))
    (octahedronVertices_subset_projectedSubset hOct)

/-- Any `K`-plane projection family capturing the entire convex hull vertex set
`convexHullVertices P` must satisfy `(convexHullVertices P).card ≤ 4 * K`. -/
theorem min_planes_lower_bound (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame)
    (h : projectedSubset P hP K F = convexHullVertices P) :
    (convexHullVertices P).card ≤ 4 * K := by
  rw [← h]
  exact card_projectedSubset_le P hP K F

/-- Regular-regime lower scaling bound $K_{\min}(N) = c_1 N^{1/4}$ for the number of projection
planes required on $N$ points. -/
noncomputable def kMinRegular (c₁ : ℝ) (N : ℕ) : ℝ := c₁ * (N : ℝ) ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `kMinRegular`. -/
theorem kMinRegular_def (c₁ : ℝ) (N : ℕ) :
    kMinRegular c₁ N = c₁ * (N : ℝ) ^ ((1 : ℝ) / 4) := by rfl

/-- Regular-regime upper scaling bound $K_{\max}(N) = c_2 \sqrt{N}$ for the number of projection
planes required on $N$ points. -/
noncomputable def kMaxRegular (c₂ : ℝ) (N : ℕ) : ℝ := c₂ * Real.sqrt N

/-- Definitional unfolding of `kMaxRegular`. -/
theorem kMaxRegular_def (c₂ : ℝ) (N : ℕ) : kMaxRegular c₂ N = c₂ * Real.sqrt N := by rfl

/-- Whenever `0 ≤ c₁ ≤ c₂`, the lower scaling bound `kMinRegular c₁ N` does not exceed
`kMaxRegular c₂ N` for any `N : ℕ`. -/
theorem kMinRegular_le_kMaxRegular {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (N : ℕ) :
    kMinRegular c₁ N ≤ kMaxRegular c₂ N := by
  rw [kMinRegular_def, kMaxRegular_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.zero_rpow]
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
    have hrpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hr_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    calc
      c₁ * (N : ℝ) ^ ((1 : ℝ) / 4)
        ≤ c₂ * (N : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hc hr_nonneg
      _ ≤ c₂ * Real.sqrt N := mul_le_mul_of_nonneg_left hrpow (hc₁.trans hc)

/-- Asymptotically as `N → ∞`, `kMinRegular c₁ N = O(kMaxRegular c₂ N)` whenever `c₂ ≠ 0`. -/
theorem kMinRegular_isBigO_kMaxRegular (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (fun N ↦ kMinRegular c₁ N) =O[Filter.atTop] (fun N ↦ kMaxRegular c₂ N) := by
  refine Asymptotics.IsBigO.of_bound (|c₁| / |c₂|) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hr_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hc₂_pos : 0 < |c₂| := abs_pos.2 hc₂
  rw [kMinRegular_def, kMaxRegular_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg hr_nonneg, abs_of_nonneg (Real.sqrt_nonneg N)]
  calc
    |c₁| * (N : ℝ) ^ ((1 : ℝ) / 4)
      ≤ |c₁| * Real.sqrt N := mul_le_mul_of_nonneg_left hrpow (abs_nonneg c₁)
    _ = (|c₁| / |c₂|) * (|c₂| * Real.sqrt N) := by
          field_simp [hc₂_pos.ne']

/-- When `K ≤ kMaxRegular c₂ P.card` projection planes capture `convexHullVertices P`, the
number of convex hull vertices satisfies `|P_{ch}| ≤ 4 c₂ √|P|`. -/
theorem vertex_bound_from_kMaxRegular (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) (c₂ : ℝ)
    (hcap : projectedSubset P hP K F = convexHullVertices P)
    (hK : (K : ℝ) ≤ kMaxRegular c₂ P.card) :
    ((convexHullVertices P).card : ℝ) ≤ 4 * c₂ * Real.sqrt P.card := by
  have hcard : ((convexHullVertices P).card : ℝ) ≤ 4 * (K : ℝ) := by
    exact_mod_cast min_planes_lower_bound P hP K F hcap
  rw [kMaxRegular_def] at hK
  linarith

/-- Whenever a point cloud `P` has at least `c₀ * √|P|` convex hull vertices (`0 < c₀`), for
sufficiently large `P.card` no `K ≤ kMinRegular c₁ P.card` planes can capture all vertices of
`convexHullVertices P`, because each plane contributes at most `4` points. -/
theorem not_capture_of_le_kMinRegular_of_sqrt_vertices
    {c₀ : ℝ} (hc₀ : 0 < c₀) (c₁ : ℝ) :
    ∃ N₀ : ℕ, ∀ (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty),
      N₀ ≤ P.card →
      c₀ * Real.sqrt P.card ≤ ((convexHullVertices P).card : ℝ) →
      ∀ (K : ℕ) (F : Fin K → PlaneFrame),
        (K : ℝ) ≤ kMinRegular c₁ P.card →
        projectedSubset P hP K F ≠ convexHullVertices P := by
  let M : ℝ := max (4 * c₁ / c₀) 0 + 1
  refine ⟨Nat.ceil (M ^ 4) + 1, fun P hP hN hvert K F hK hcap ↦ ?_⟩
  have hM_pos : 0 < M := by positivity
  have hN_gt : M ^ 4 < (P.card : ℝ) := by
    have : (Nat.ceil (M ^ 4) : ℝ) + 1 ≤ (P.card : ℝ) := by exact_mod_cast hN
    linarith [Nat.le_ceil (M ^ 4)]
  have hN_pos : (0 : ℝ) < (P.card : ℝ) := lt_trans (pow_pos hM_pos 4) hN_gt
  have hq_pos : 0 < (P.card : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hN_pos _
  have hq_gt : M < (P.card : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp : (M ^ ((4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) < (P.card : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_natCast]; exact Real.rpow_lt_rpow (pow_nonneg hM_pos.le 4) hN_gt (by norm_num)
    rw [← Real.rpow_mul hM_pos.le] at hp; norm_num at hp; exact hp
  have hc₁_lt : 4 * c₁ < c₀ * (P.card : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [mul_comm c₀]
    exact (div_lt_iff₀ hc₀).1 <|
      lt_of_le_of_lt ((le_max_left _ _).trans (by dsimp [M]; linarith)) hq_gt
  have hsqrt_eq : Real.sqrt P.card =
      (P.card : ℝ) ^ ((1 : ℝ) / 4) * (P.card : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
  have hcard : ((convexHullVertices P).card : ℝ) ≤ 4 * (K : ℝ) := by
    exact_mod_cast min_planes_lower_bound P hP K F hcap
  rw [kMinRegular_def] at hK
  have hbound : 4 * (c₁ * (P.card : ℝ) ^ ((1 : ℝ) / 4)) < c₀ * Real.sqrt P.card := by
    rw [hsqrt_eq]; nlinarith [mul_lt_mul_of_pos_right hc₁_lt hq_pos]
  linarith

/-! ### 5. Computational Complexity Analysis and Intended-Domain Benchmark -/

/-- Operation count for projecting `N` points onto `K` orthonormal plane frames (`6 * K * N`). -/
def projectCloudOps (K N : ℕ) : ℕ := 6 * K * N

/-- Definitional unfolding of `projectCloudOps`. -/
theorem projectCloudOps_def (K N : ℕ) : projectCloudOps K N = 6 * K * N := by rfl

/-- Operation count for scanning `N` projected points to find four directional extrema across
`K` planes (`4 * K * N`). -/
def extremeScanOps (K N : ℕ) : ℕ := 4 * K * N

/-- Definitional unfolding of `extremeScanOps`. -/
theorem extremeScanOps_def (K N : ℕ) : extremeScanOps K N = 4 * K * N := by rfl

/-- Operation count for collecting the four selected extreme points per plane across `K` planes
(`4 * K`). -/
def collectSubsetOps (K : ℕ) : ℕ := 4 * K

/-- Definitional unfolding of `collectSubsetOps`. -/
theorem collectSubsetOps_def (K : ℕ) : collectSubsetOps K = 4 * K := by rfl

/-- Total preprocessing operation count across all three stages of the projection algorithm. -/
def totalAlgorithmOps (K N : ℕ) : ℕ :=
  projectCloudOps K N + extremeScanOps K N + collectSubsetOps K

/-- Definitional unfolding of `totalAlgorithmOps`. -/
theorem totalAlgorithmOps_def (K N : ℕ) :
    totalAlgorithmOps K N = projectCloudOps K N + extremeScanOps K N + collectSubsetOps K := by rfl

/-- Closed-form polynomial expression `totalAlgorithmOps K N = 10 * K * N + 4 * K`. -/
theorem totalAlgorithmOps_eq (K N : ℕ) : totalAlgorithmOps K N = 10 * K * N + 4 * K := by
  rw [totalAlgorithmOps_def, projectCloudOps_def, extremeScanOps_def, collectSubsetOps_def]; ring

/-- For `1 ≤ N`, the total preprocessing operation count is bounded by `14 * (K * N)`. -/
theorem totalAlgorithmOps_le_mul_of_one_le {K N : ℕ} (hN : 1 ≤ N) :
    totalAlgorithmOps K N ≤ 14 * (K * N) := by rw [totalAlgorithmOps_eq]; nlinarith

/-- For any fixed number of projection planes `K`, `totalAlgorithmOps K N` has linear complexity
`O(N)` as `N → ∞`. -/
theorem totalAlgorithmOps_isBigO_fixed_K (K : ℕ) :
    (fun N ↦ (totalAlgorithmOps K N : ℝ)) =O[Filter.atTop] (fun N ↦ (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (14 * (K : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hle : ((totalAlgorithmOps K N : ℕ) : ℝ) ≤ ((14 * (K * N) : ℕ) : ℝ) :=
    Nat.cast_le.2 (totalAlgorithmOps_le_mul_of_one_le hN)
  push_cast at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-- Jointly in `(K, N)` along `Filter.atTop ×ˢ Filter.atTop`, `totalAlgorithmOps K N` has
bilinear complexity `O(K * N)`. -/
theorem totalAlgorithmOps_isBigO_prod :
    (fun p : ℕ × ℕ ↦ (totalAlgorithmOps p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  refine ((Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
    (Filter.eventually_ge_atTop (1 : ℕ))).mono fun p hp ↦ ?_
  have hle : ((totalAlgorithmOps p.1 p.2 : ℕ) : ℝ) ≤ ((14 * (p.1 * p.2) : ℕ) : ℝ) :=
    Nat.cast_le.2 (totalAlgorithmOps_le_mul_of_one_le hp.2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simpa [Nat.cast_mul] using hle

/-- Intended-domain end-to-end benchmark on a 10-point degenerate cubical cloud containing the
origin (an interior point), a face center `(1, 0, 0)`, and the eight unit-cube vertices:
verifies jointly that the convex hull has nonempty interior, `convexHullVertices P` and
`projectedSubset P hP 6 sixSymmetricFrames` both equal `unitCubeVertices`, interior and
face-center degeneracies are excluded, `|P_s| ≤ 4 * 6`, and the SES center and radius are
preserved identically across `P`, `P_{ch}`, and `P_s`. -/
theorem exists_intendedDomain_ses_benchmark :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty),
      P.card = 10 ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ P ∧
      WithLp.toLp 2 ![1, 0, 0] ∈ P ∧
      unitCubeVertices ⊆ P ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHullSet P) ∧
      (interior (convexHullSet P)).Nonempty ∧
      convexHullVertices P = unitCubeVertices ∧
      projectedSubset P hP 6 sixSymmetricFrames = unitCubeVertices ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ projectedSubset P hP 6 sixSymmetricFrames ∧
      WithLp.toLp 2 ![1, 0, 0] ∉ projectedSubset P hP 6 sixSymmetricFrames ∧
      (projectedSubset P hP 6 sixSymmetricFrames).card ≤ 4 * 6 ∧
      sesCenter P hP = 0 ∧
      sesRadius P hP = Real.sqrt 3 ∧
      ∀ (hVert : (convexHullVertices P).Nonempty)
        (hProj : (projectedSubset P hP 6 sixSymmetricFrames).Nonempty),
        sesCenter (projectedSubset P hP 6 sixSymmetricFrames) hProj = sesCenter P hP ∧
        sesRadius (projectedSubset P hP 6 sixSymmetricFrames) hProj = sesRadius P hP ∧
        sesCenter (convexHullVertices P) hVert = sesCenter P hP ∧
        sesRadius (convexHullVertices P) hVert = sesRadius P hP := by
  classical
  let fc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := insert 0 (insert fc unitCubeVertices)
  have hP : P.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  have hfc_notMem : fc ∉ unitCubeVertices := by dsimp only [fc, unitCubeVertices]; simp
  have h0_notMem_cube : (0 : EuclideanSpace ℝ (Fin 3)) ∉ unitCubeVertices := by
    intro h; dsimp only [unitCubeVertices] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h <;>
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h) (by simp)
  have h0_ne_fc : (0 : EuclideanSpace ℝ (Fin 3)) ≠ fc := fun h ↦
    absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h) (by simp [fc])
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 3)) ∉ insert fc unitCubeVertices := by
    rw [Finset.mem_insert, not_or]; exact ⟨h0_ne_fc, h0_notMem_cube⟩
  have hcard : P.card = 10 := by
    dsimp only [P]
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_insert_of_notMem hfc_notMem, card_unitCubeVertices]
  have hsub : unitCubeVertices ⊆ P :=
    (Finset.subset_insert fc unitCubeVertices).trans (Finset.subset_insert 0 _)
  have hbox : ∀ p ∈ P, ∀ i : Fin 3, |p i| ≤ 1 := by
    intro p hp i; dsimp only [P] at hp; rw [Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · simp
    · fin_cases i <;> simp [fc]
    · exact abs_le_one_of_mem_unitCubeVertices hp i
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHullSet P) := by
    refine interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx_cube : x ∈ convexHullSet unitCubeVertices :=
      mem_convexHullSet_unitCubeVertices_of_abs_le_one
        fun i ↦ by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx.le
    rw [convexHullSet_def] at hx_cube ⊢; exact (convexHull_mono (Finset.coe_subset.2 hsub)) hx_cube
  have hvert_eq := convexHullVertices_eq_unitCubeVertices_of_cubical P hsub hbox
  have hproj_eq : projectedSubset P hP 6 sixSymmetricFrames = unitCubeVertices := by
    rw [projectedSubset_cubical_sixSymmetricFrames P hP hsub hbox, hvert_eq]
  have hses : IsSmallestEnclosingSphere (P : Set (EuclideanSpace ℝ (Fin 3))) 0 (Real.sqrt 3) := by
    rw [isSmallestEnclosingSphere_def]
    refine ⟨Real.sqrt_nonneg 3, fun p hp ↦ ?_, fun c' r' hr' hc' ↦ ?_⟩
    · rw [dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)]
        have hp_sq : ∀ i : Fin 3, p i ^ 2 ≤ 1 := fun i ↦ by
          simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg (p i)) (hbox p hp i)
        linarith [hp_sq 0, hp_sq 1, hp_sq 2]
      nlinarith [norm_nonneg p, Real.sqrt_nonneg 3]
    · let u1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
      let u2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -1, -1]
      have hd1 : dist u1 c' ≤ r' := hc' u1 (hsub (by simp [unitCubeVertices, u1]))
      have hd2 : dist c' u2 ≤ r' := by
        rw [dist_comm]; exact hc' u2 (hsub (by simp [unitCubeVertices, u2]))
      have hdist_u : dist u1 u2 = 2 * Real.sqrt 3 := by
        rw [dist_eq_norm]
        have hsq : ‖u1 - u2‖ ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hc : ∀ i : Fin 3, (u1 - u2) i = 2 := fun i ↦ by
            fin_cases i <;> (simp [u1, u2]; norm_num)
          rw [hc 0, hc 1, hc 2]; linarith
        nlinarith [norm_nonneg (u1 - u2), Real.sqrt_nonneg 3]
      linarith [dist_triangle u1 c' u2]
  obtain ⟨hc_eq, hr_eq⟩ := eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere hP hses
  refine ⟨P, hP, hcard, Finset.mem_insert_self 0 _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self fc _), hsub, h0_int, ⟨0, h0_int⟩,
    hvert_eq, hproj_eq, by rw [hproj_eq]; exact h0_notMem_cube, by rw [hproj_eq]; exact hfc_notMem,
    (card_projectedSubset_le P hP 6 sixSymmetricFrames).trans (by norm_num),
    hc_eq.symm, hr_eq.symm, fun hVert hProj ↦ ?_⟩
  obtain ⟨hvc, hvr⟩ := ses_convexHullVertices_eq P hP
  refine ⟨Eq.trans ?_ hvc, Eq.trans ?_ hvr, hvc, hvr⟩ <;>
    (congr 1; exact hproj_eq.trans hvert_eq.symm)

end Papers.arxiv_2412_10120
