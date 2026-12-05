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

public import Papers.arxiv_2412_01475.AlternatingChain

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Height-Chain Alternating Vector Sequences on Planar Polygons

This module defines the height-indexed boundary chain `altChainPoint` / `altChainVec` along a unit
direction $u_0$ for a planar convex polygon $K'$, proves the frontier-segment interpolation lemma
between adjacent height levels, and shows that any admissible alternating height sequence yields an
alternating family `IsAlternating (altChainVec K' u₀ ts m)`.

## Main declarations

- `Papers.arxiv_2412_01475.support_halfplane_of_frontier_point`.
- `Papers.arxiv_2412_01475.frontier_segment_of_no_vertex_in_Ioo`.
- `Papers.arxiv_2412_01475.altChainPoint`, `Papers.arxiv_2412_01475.altChainVec`.
- `Papers.arxiv_2412_01475.altChain_isAlternating`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Propositions `\label{prop_convexinsomecone}`,
  `\label{prop_cone_union_tangent}` (subdividing polygon sides
  to obtain alternating generating families).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Frame, support half-plane, and boundary segment helpers -/

section SubdivisionHelpers

private lemma inner_self_rotRight (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rotRight x⟫ = 0 := by
  rw [real_inner_comm, inner_rotRight_self]

private lemma inner_rotLeft_frame {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    (a' b' a b : ℝ) :
    ⟪rotLeft (a' • rotRight u₀ + b' • u₀), a • rotRight u₀ + b • u₀⟫ = a' * b - b' * a := by
  have huu : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hrr : ⟪rotRight u₀, rotRight u₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotRight, hu₀, one_pow]
  have hlr : rotLeft u₀ = -rotRight u₀ := by rw [rotRight_eq_neg_rotLeft, neg_neg]
  simp only [map_add, map_smul, rotLeft_rotRight, hlr, smul_neg, inner_add_left,
    inner_add_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
    huu, hrr, inner_self_rotRight, inner_rotRight_self]
  ring

private lemma exists_between_avoiding_finset (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ S := by
  induction S using Finset.induction_on generalizing a b with
  | empty => exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, Finset.notMem_empty _⟩
  | @insert x S' _ ih =>
    obtain ⟨t, ht, htS'⟩ := ih hab
    by_cases htx : t = x
    · obtain ⟨t', ht', ht'S'⟩ := ih ht.1
      exact ⟨t', ⟨ht'.1, ht'.2.trans ht.2⟩, fun hmem ↦
        (Finset.mem_insert.mp hmem).elim (fun h ↦ by linarith [ht'.2]) ht'S'⟩
    · exact ⟨t, ht, fun hmem ↦ (Finset.mem_insert.mp hmem).elim (fun h ↦ htx h) htS'⟩

/-- Bijectivity of `altSideCycleIdx hm : Fin (m + 1) → Fin (m + 1)` onto cyclic polygon sides. -/
theorem bijective_altSideCycleIdx {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective (altSideCycleIdx hm) := by
  rw [Finite.injective_iff_bijective.symm]
  intro r₁ r₂ h
  have h1 : r₁.1 < m + 1 := r₁.2
  have h2 : r₂.1 < m + 1 := r₂.2
  simp only [altSideCycleIdx_def] at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

/-- Existence of a supporting half-plane at any boundary point $x \in \partial K$ of a convex body
$K \subseteq \mathbb{R}^2$. -/
theorem support_halfplane_of_frontier_point {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier K) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ ∀ y ∈ K, ⟪y, w⟫ ≤ ⟪x, w⟫ := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    hK.convex.interior isOpen_interior hx.2
  set w : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hfw : ∀ y, f y = ⟪y, w⟫ := fun y ↦ by
    rw [real_inner_comm]
    exact ((InnerProductSpace.toDual ℝ _).apply_symm_apply f ▸ rfl :
      f y = InnerProductSpace.toDual ℝ _ w y)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hK.nonempty_interior
    have hlt := hf y₀ hy₀
    rw [hfw y₀, hfw x, hw0, inner_zero_right, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨w, hw_ne, fun y hy ↦ ?_⟩
  have hcl : closure (interior K) = K := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
      hK.isClosed.closure_eq]
  rw [← hcl] at hy
  exact closure_minimal
    (fun z hz ↦ by have hlt := hf z hz; rw [hfw z, hfw x] at hlt; exact hlt.le)
    (isClosed_le (continuous_id.inner continuous_const) continuous_const) hy

private lemma support_halfplane_of_segment {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q) (i : Fin k) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      (∀ y ∈ K, ⟪y, w⟫ ≤ ⟪q i, w⟫) ∧ ⟪q (nextFin hpoly.pos_k i), w⟫ = ⟪q i, w⟫ := by
  set i' := nextFin hpoly.pos_k i
  set mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q i'
  have hmid_front : mid ∈ frontier K := by
    rw [hpoly.frontier_eq]
    exact mem_iUnion.mpr ⟨i, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩⟩
  obtain ⟨w, hw_ne, hle⟩ := support_halfplane_of_frontier_point hpoly.isConvexBody hmid_front
  have hqi_K : q i ∈ K := hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i, rfl⟩
  have hqi'_K : q i' ∈ K := hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i', rfl⟩
  have h1 := hle (q i) hqi_K
  have h2 := hle (q i') hqi'_K
  have hmid_eq : ⟪mid, w⟫ = (1 / 2 : ℝ) * ⟪q i, w⟫ + (1 / 2 : ℝ) * ⟪q i', w⟫ := by
    simp only [mid, inner_add_left, real_inner_smul_left]
  have hq_eq : ⟪q i', w⟫ = ⟪q i, w⟫ := by linarith
  refine ⟨w, hw_ne, fun y hy ↦ ?_, hq_eq⟩
  have h := hle y hy; linarith

/-- If no vertex of a convex polygon $K'$ lies on the lower (`isHi = false`) or upper
(`isHi = true`) boundary graph over the open height interval $(a, b)$, then the segment joining the
boundary graph points at heights $a$ and $b$ lies in $\partial K'$ and contains the entire boundary
graph over $[a, b]$. -/
theorem frontier_segment_of_no_vertex_in_Ioo {K' : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K' q')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K')
    {i_max : Fin k} (hH_pos : 0 < ⟪q' i_max, rotRight u₀⟫)
    (hht_mem : ∀ y ∈ K', ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫)
    (isHi : Bool) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbH : b ≤ ⟪q' i_max, rotRight u₀⟫)
    (hno_vert : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo a b →
      q' i ≠ ⟪q' i, rotRight u₀⟫ • rotRight u₀ +
        (if isHi then sliceHi K' u₀ ⟪q' i, rotRight u₀⟫
         else sliceLo K' u₀ ⟪q' i, rotRight u₀⟫) • u₀) :
    let sliceFn : ℝ → ℝ := fun t ↦ if isHi then sliceHi K' u₀ t else sliceLo K' u₀ t
    segment ℝ (a • rotRight u₀ + sliceFn a • u₀) (b • rotRight u₀ + sliceFn b • u₀) ⊆
      frontier K' ∧
    ∀ t ∈ Icc a b, t • rotRight u₀ + sliceFn t • u₀ ∈
      segment ℝ (a • rotRight u₀ + sliceFn a • u₀) (b • rotRight u₀ + sliceFn b • u₀) := by
  intro sliceFn
  have hpMax_mem : q' i_max ∈ K' :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
  let S : Finset ℝ := Finset.univ.image fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫
  obtain ⟨t_mid, ht_mid_Ioo, ht_mid_notMem⟩ := exists_between_avoiding_finset S hab
  have ht_mid_0H : t_mid ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ :=
    ⟨by linarith [ha0, ht_mid_Ioo.1], by linarith [hbH, ht_mid_Ioo.2]⟩
  obtain ⟨hlo_lt_hi, hfront_iff⟩ := sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
    hpMax_mem hH_pos hht_mem ht_mid_0H
  obtain ⟨hle_mid, hS_mid⟩ := sliceSet_eq_Icc hpoly.isConvexBody hu₀ h0_mem hpMax_mem
    ht_mid_0H.1.le ht_mid_0H.2.le hH_pos
  let x_mid : EuclideanSpace ℝ (Fin 2) := t_mid • rotRight u₀ + sliceFn t_mid • u₀
  let oppFn : ℝ → ℝ := fun t ↦ if isHi then sliceLo K' u₀ t else sliceHi K' u₀ t
  let x_opp : EuclideanSpace ℝ (Fin 2) := t_mid • rotRight u₀ + oppFn t_mid • u₀
  have hx_mid_front : x_mid ∈ frontier K' :=
    ((hfront_iff x_mid).mpr (by cases isHi <;> simp [x_mid, sliceFn])).1
  have hx_opp_mem : x_opp ∈ K' := hS_mid.ge <| by
    cases isHi <;> simp only [oppFn, Bool.false_eq_true, ↓reduceIte]
    · exact right_mem_Icc.mpr hle_mid
    · exact left_mem_Icc.mpr hle_mid
  rw [hpoly.frontier_eq] at hx_mid_front
  obtain ⟨i, hi_seg⟩ := mem_iUnion.mp hx_mid_front
  set i' : Fin k := nextFin hpoly.pos_k i
  obtain ⟨w, hw_ne, hw_le, hw_eq⟩ := support_halfplane_of_segment hpoly i
  have hseg_w : ∀ y ∈ segment ℝ (q' i) (q' i'), ⟪y, w⟫ = ⟪q' i, w⟫ := by
    rintro y ⟨u, v, hu, hv, huv, rfl⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw_eq]
    linear_combination ⟪q' i, w⟫ * huv
  have hx_mid_w : ⟪x_mid, w⟫ = ⟪q' i, w⟫ := hseg_w x_mid hi_seg
  have hux_ne : ⟪u₀, w⟫ ≠ 0 := by
    intro huw0
    have hdw0 : ⟪q' i' - q' i, w⟫ = 0 := by rw [inner_sub_left, hw_eq, sub_self]
    have h0 : ⟪q' i' - q' i, rotRight u₀⟫ = 0 := by
      have h0' := inner_rotLeft_eq_zero_of_ortho hw_ne
        (a := rotRight (q' i' - q' i)) (b := rotRight u₀)
        (by rw [rotLeft_rotRight, real_inner_comm]; exact hdw0)
        (by rw [rotLeft_rotRight, real_inner_comm]; exact huw0)
      rwa [rotLeft_rotRight] at h0'
    have hht_eq : ⟪q' i', rotRight u₀⟫ = ⟪q' i, rotRight u₀⟫ := by
      rw [inner_sub_left] at h0; linarith
    rcases hi_seg with ⟨u, v, _, _, huv, hpt⟩
    have ht_eq : t_mid = ⟪q' i, rotRight u₀⟫ := by
      have hx_ht : ⟪x_mid, rotRight u₀⟫ = t_mid := (inner_add_smul_rotRight hu₀ t_mid _).1
      rw [← hx_ht, ← hpt, inner_add_left, real_inner_smul_left, real_inner_smul_left, hht_eq]
      linear_combination ⟪q' i, rotRight u₀⟫ * huv
    exact ht_mid_notMem (ht_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hux_sign : if isHi then 0 < ⟪u₀, w⟫ else ⟪u₀, w⟫ < 0 := by
    have hdiff_le : ⟪x_opp - x_mid, w⟫ ≤ 0 := by
      rw [inner_sub_left, hx_mid_w]; exact sub_nonpos.mpr (hw_le x_opp hx_opp_mem)
    have hdiff_eq : x_opp - x_mid = (oppFn t_mid - sliceFn t_mid) • u₀ := by
      simp only [x_opp, x_mid]; module
    rw [hdiff_eq, real_inner_smul_left] at hdiff_le
    cases isHi
    · simp only [oppFn, sliceFn, Bool.false_eq_true, ↓reduceIte] at hdiff_le ⊢
      have hpos : 0 < sliceHi K' u₀ t_mid - sliceLo K' u₀ t_mid := sub_pos.mpr hlo_lt_hi
      exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right hdiff_le hpos) hux_ne
    · simp only [oppFn, sliceFn, ↓reduceIte] at hdiff_le ⊢
      have hneg : sliceLo K' u₀ t_mid - sliceHi K' u₀ t_mid < 0 := sub_neg.mpr hlo_lt_hi
      have hnn : 0 ≤ ⟪u₀, w⟫ := by nlinarith
      exact lt_of_le_of_ne hnn hux_ne.symm
  have hne_ht : ⟪q' i, rotRight u₀⟫ ≠ ⟪q' i', rotRight u₀⟫ := by
    intro heq
    rcases hi_seg with ⟨u, v, _, _, huv, hpt⟩
    have hx_ht : ⟪x_mid, rotRight u₀⟫ = t_mid := (inner_add_smul_rotRight hu₀ t_mid _).1
    have ht_eq : t_mid = ⟪q' i, rotRight u₀⟫ := by
      rw [← hx_ht, ← hpt, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← heq]
      linear_combination ⟪q' i, rotRight u₀⟫ * huv
    exact ht_mid_notMem (ht_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let iA : Fin k := if ⟪q' i, rotRight u₀⟫ ≤ ⟪q' i', rotRight u₀⟫ then i else i'
  let iB : Fin k := if ⟪q' i, rotRight u₀⟫ ≤ ⟪q' i', rotRight u₀⟫ then i' else i
  let A : EuclideanSpace ℝ (Fin 2) := q' iA
  let B : EuclideanSpace ℝ (Fin 2) := q' iB
  let hA : ℝ := ⟪A, rotRight u₀⟫
  let hB : ℝ := ⟪B, rotRight u₀⟫
  have hAB_seg : segment ℝ A B = segment ℝ (q' i) (q' i') := by
    dsimp only [A, B, iA, iB]; split_ifs
    · rfl
    · exact segment_symm ℝ (q' i') (q' i)
  have hAB_front : segment ℝ A B ⊆ frontier K' := by
    rw [hAB_seg, hpoly.frontier_eq]
    exact subset_iUnion (fun j ↦ segment ℝ (q' j) (q' (nextFin hpoly.pos_k j))) i
  have hAB_lt : hA < hB := by
    dsimp only [hA, hB, A, B, iA, iB]; split_ifs with hle
    · exact lt_of_le_of_ne hle hne_ht
    · exact not_le.mp hle
  have hA_ge0 : 0 ≤ hA :=
    (hht_mem A (hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ _ ⟨iA, rfl⟩)).1
  have hB_leH : hB ≤ ⟪q' i_max, rotRight u₀⟫ :=
    (hht_mem B (hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ _ ⟨iB, rfl⟩)).2
  have ht_mid_AB : hA < t_mid ∧ t_mid < hB := by
    rw [← hAB_seg] at hi_seg
    rcases hi_seg with ⟨u, v, hu, hv, huv, hpt⟩
    have hx_ht : ⟪x_mid, rotRight u₀⟫ = t_mid := (inner_add_smul_rotRight hu₀ t_mid _).1
    have ht_eq : t_mid = u * hA + v * hB := by
      rw [← hx_ht, ← hpt, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have htm_A : t_mid ≠ hA := fun h ↦
      ht_mid_notMem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ iA))
    have htm_B : t_mid ≠ hB := fun h ↦
      ht_mid_notMem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ iB))
    have hu0 : 0 < u := lt_of_le_of_ne hu fun hu0' ↦ htm_B (by
      have hv1 : v = 1 := by linarith
      rw [ht_eq, ← hu0', hv1, zero_mul, zero_add, one_mul])
    have hv0 : 0 < v := lt_of_le_of_ne hv fun hv0' ↦ htm_A (by
      have hu1 : u = 1 := by linarith
      rw [ht_eq, ← hv0', hu1, zero_mul, add_zero, one_mul])
    exact ⟨by nlinarith, by nlinarith⟩
  have hAB_w : ∀ y ∈ segment ℝ A B, ⟪y, w⟫ = ⟪q' i, w⟫ := fun y hy ↦ hseg_w y (hAB_seg ▸ hy)
  let y_lin : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (1 - (t - hA) / (hB - hA)) • A + ((t - hA) / (hB - hA)) • B
  have hy_lin_mem_seg : ∀ {t : ℝ}, t ∈ Icc hA hB → y_lin t ∈ segment ℝ A B := fun {t} ht ↦
    ⟨1 - (t - hA) / (hB - hA), (t - hA) / (hB - hA),
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr hAB_lt)).mpr (by linarith [ht.2])),
      div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hAB_lt).le, sub_add_cancel _ _, rfl⟩
  have hy_lin_ht : ∀ t : ℝ, ⟪y_lin t, rotRight u₀⟫ = t := fun t ↦ by
    dsimp only [y_lin]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hden : hB - hA ≠ 0 := (sub_pos.mpr hAB_lt).ne'
    change (1 - (t - hA) / (hB - hA)) * hA + ((t - hA) / (hB - hA)) * hB = t
    field_simp [hden]; ring
  have hy_lin_eq_slice : ∀ {t : ℝ}, t ∈ Icc hA hB →
      t • rotRight u₀ + sliceFn t • u₀ = y_lin t := fun {t} ht ↦ by
    have hyt_seg := hy_lin_mem_seg ht
    have hyt_K : y_lin t ∈ K' := (hAB_front.trans frontier_subset_closure) hyt_seg |> fun h ↦ by
      rwa [hpoly.isConvexBody.isClosed.closure_eq] at h
    have hyt_de : y_lin t = t • rotRight u₀ + ⟪y_lin t, u₀⟫ • u₀ := by
      conv_lhs => rw [eq_inner_smul_add_rotRight hu₀ (y_lin t), hy_lin_ht t, add_comm]
    have ht0H : 0 ≤ t ∧ t ≤ ⟪q' i_max, rotRight u₀⟫ :=
      ⟨hA_ge0.trans ht.1, ht.2.trans hB_leH⟩
    obtain ⟨_, hSt⟩ :=
      sliceSet_eq_Icc hpoly.isConvexBody hu₀ h0_mem hpMax_mem ht0H.1 ht0H.2 hH_pos
    have hyt_S : ⟪y_lin t, u₀⟫ ∈ Icc (sliceLo K' u₀ t) (sliceHi K' u₀ t) :=
      hSt.subset (by change t • rotRight u₀ + ⟪y_lin t, u₀⟫ • u₀ ∈ K'; rwa [← hyt_de])
    have hbound : ∀ s ∈ Icc (sliceLo K' u₀ t) (sliceHi K' u₀ t),
        (s - ⟪y_lin t, u₀⟫) * ⟪u₀, w⟫ ≤ 0 := fun s hs ↦ by
      have hsK : t • rotRight u₀ + s • u₀ ∈ K' := hSt.ge hs
      have hle' := hw_le _ hsK
      rw [← hAB_w (y_lin t) hyt_seg] at hle'
      have hdiff : (t • rotRight u₀ + s • u₀) - y_lin t = (s - ⟪y_lin t, u₀⟫) • u₀ := by
        conv_lhs => rhs; rw [hyt_de]
        module
      rw [← real_inner_smul_left, ← hdiff, inner_sub_left]; linarith
    have hslice_eq : sliceFn t = ⟪y_lin t, u₀⟫ := by
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte] at hux_sign ⊢
        have h1 := hbound (sliceLo K' u₀ t) (left_mem_Icc.mpr (hyt_S.1.trans hyt_S.2))
        have hle_y : ⟪y_lin t, u₀⟫ ≤ sliceLo K' u₀ t := by nlinarith
        exact le_antisymm hyt_S.1 hle_y
      · simp only [↓reduceIte] at hux_sign ⊢
        have h1 := hbound (sliceHi K' u₀ t) (right_mem_Icc.mpr (hyt_S.1.trans hyt_S.2))
        have hy_le : sliceHi K' u₀ t ≤ ⟪y_lin t, u₀⟫ := by nlinarith
        exact le_antisymm hy_le hyt_S.2
    rw [hslice_eq, ← hyt_de]
  have ha_le : hA ≤ a := by
    by_contra hlt; push Not at hlt
    have hA_Ioo : hA ∈ Ioo a b := ⟨hlt, ht_mid_AB.1.trans ht_mid_Ioo.2⟩
    have hA_eq := hy_lin_eq_slice (left_mem_Icc.mpr hAB_lt.le)
    have hyl_A : y_lin hA = A := by simp [y_lin]
    rw [hyl_A] at hA_eq
    exact hno_vert iA hA_Ioo hA_eq.symm
  have hb_le : b ≤ hB := by
    by_contra hlt; push Not at hlt
    have hB_Ioo : hB ∈ Ioo a b := ⟨ht_mid_Ioo.1.trans ht_mid_AB.2, hlt⟩
    have hB_eq := hy_lin_eq_slice (right_mem_Icc.mpr hAB_lt.le)
    have hyl_B : y_lin hB = B := by
      simp only [y_lin, sub_self, div_self (sub_pos.mpr hAB_lt).ne', zero_smul, one_smul, zero_add]
    rw [hyl_B] at hB_eq
    exact hno_vert iB hB_Ioo hB_eq.symm
  have ha_mem : a • rotRight u₀ + sliceFn a • u₀ = y_lin a :=
    hy_lin_eq_slice ⟨ha_le, hab.le.trans hb_le⟩
  have hb_mem : b • rotRight u₀ + sliceFn b • u₀ = y_lin b :=
    hy_lin_eq_slice ⟨ha_le.trans hab.le, hb_le⟩
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [ha_mem, hb_mem]
    have hseg_sub : segment ℝ (y_lin a) (y_lin b) ⊆ segment ℝ A B :=
      (convex_segment A B).segment_subset
        (hy_lin_mem_seg ⟨ha_le, hab.le.trans hb_le⟩) (hy_lin_mem_seg ⟨ha_le.trans hab.le, hb_le⟩)
    exact hseg_sub.trans hAB_front
  · rw [hy_lin_eq_slice ⟨ha_le.trans ht.1, ht.2.trans hb_le⟩, ha_mem, hb_mem]
    set θ : ℝ := (t - a) / (b - a)
    refine ⟨1 - θ, θ, sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])),
      div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le, sub_add_cancel _ _, ?_⟩
    dsimp only [y_lin]
    have hden1 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hden2 : hB - hA ≠ 0 := (sub_pos.mpr hAB_lt).ne'
    have hca : (1 - θ) * (1 - (a - hA) / (hB - hA)) + θ * (1 - (b - hA) / (hB - hA)) =
        1 - (t - hA) / (hB - hA) := by dsimp only [θ]; field_simp [hden1, hden2]; ring
    have hcb : (1 - θ) * ((a - hA) / (hB - hA)) + θ * ((b - hA) / (hB - hA)) =
        (t - hA) / (hB - hA) := by dsimp only [θ]; field_simp [hden1, hden2]; ring
    calc (1 - θ) • ((1 - (a - hA) / (hB - hA)) • A + ((a - hA) / (hB - hA)) • B) +
          θ • ((1 - (b - hA) / (hB - hA)) • A + ((b - hA) / (hB - hA)) • B)
        = ((1 - θ) * (1 - (a - hA) / (hB - hA)) + θ * (1 - (b - hA) / (hB - hA))) • A +
          ((1 - θ) * ((a - hA) / (hB - hA)) + θ * ((b - hA) / (hB - hA))) • B := by module
      _ = _ := by rw [hca, hcb]

end SubdivisionHelpers

/-! ### Alternating height-chain points, vectors, and alternation proof -/

section HeightChain

/-- Boundary chain point at index $r$ of a height list `ts`: on the lower slice graph if $r$ is
even and on the upper slice graph if $r$ is odd. -/
noncomputable def altChainPoint (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (ts : List ℝ) (r : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let t := ts[r]!
  t • rotRight u₀ + (if r % 2 = 0 then sliceLo K u₀ t else sliceHi K u₀ t) • u₀

/-- Definitional unfolding of `altChainPoint`. -/
theorem altChainPoint_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (ts : List ℝ) (r : ℕ) :
    altChainPoint K u₀ ts r =
      ts[r]! • rotRight u₀ +
        (if r % 2 = 0 then sliceLo K u₀ ts[r]! else sliceHi K u₀ ts[r]!) • u₀ :=
  rfl

/-- Difference vector $p_{j+1} - p_j$ between consecutive points of `altChainPoint`. -/
noncomputable def altChainVec (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (ts : List ℝ) (m : ℕ) (j : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  altChainPoint K u₀ ts (j.1 + 1) - altChainPoint K u₀ ts j.1

/-- Definitional unfolding of `altChainVec`. -/
theorem altChainVec_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (ts : List ℝ) (m : ℕ) (j : Fin m) :
    altChainVec K u₀ ts m j =
      altChainPoint K u₀ ts (j.1 + 1) - altChainPoint K u₀ ts j.1 :=
  rfl

/-- Cumulative vertices `altVertex (altChainVec K u₀ ts m) r` recover `altChainPoint K u₀ ts r`. -/
theorem altVertex_altChainVec {K : Set (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2)} {ts : List ℝ} (m : ℕ)
    (hp0 : altChainPoint K u₀ ts 0 = 0) (r : Fin (m + 1)) :
    altVertex (altChainVec K u₀ ts m) r = altChainPoint K u₀ ts r.1 := by
  have haux : ∀ n : ℕ, (hn : n < m + 1) →
      altVertex (altChainVec K u₀ ts m) ⟨n, hn⟩ = altChainPoint K u₀ ts n := by
    intro n
    induction n with
    | zero => intro _; simpa [altVertex_zero] using hp0.symm
    | succ n ih =>
      intro hn
      rw [altVertex_succ (altChainVec K u₀ ts m) (j := n) (by omega), ih (by omega), altChainVec]
      dsimp only
      abel
  exact haux r.1 r.2

/-- Every point `altChainPoint K' u₀ ts r` ($r \le m$) lies in $K'$ when `ts[r]! ∈ [0, H]`. -/
theorem altChainPoint_mem_K {K' : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {pMax : EuclideanSpace ℝ (Fin 2)}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K') (hpMax_mem : pMax ∈ K')
    (hH_pos : 0 < ⟪pMax, rotRight u₀⟫) {ts : List ℝ} (m : ℕ)
    (hts_mem : ∀ r ≤ m, ts[r]! ∈ Icc 0 ⟪pMax, rotRight u₀⟫) {r : ℕ} (hr : r ≤ m) :
    altChainPoint K' u₀ ts r ∈ K' := by
  have htr := hts_mem r hr
  obtain ⟨hle, hS_eq⟩ := sliceSet_eq_Icc hK hu₀ h0_mem hpMax_mem htr.1 htr.2 hH_pos
  dsimp only [altChainPoint]
  split_ifs
  · exact hS_eq.ge (left_mem_Icc.mpr hle)
  · exact hS_eq.ge (right_mem_Icc.mpr hle)

/-- Index-level monotonicity `ts[i]! ≤ ts[j]!` from `ts.Pairwise (· ≤ ·)`. -/
theorem list_pairwise_le_getElem {ts : List ℝ} (hp : ts.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < ts.length) : ts[i]! ≤ ts[j]! := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [getElem!_pos ts i (by omega), getElem!_pos ts j hj]
    exact List.pairwise_iff_getElem.mp hp i j (by omega) hj hlt

/-- Any admissible alternating height list `ts` produces an alternating family `altChainVec`. -/
theorem altChain_isAlternating {K' : Set (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K' q')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {i_max : Fin k}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K')
    (hH_pos : 0 < ⟪q' i_max, rotRight u₀⟫)
    (hht_mem : ∀ y ∈ K', ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫)
    (huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = ⟪q' i_max, rotRight u₀⟫ → y = q' i_max)
    (hlo0 : sliceLo K' u₀ 0 = 0) {ts : List ℝ} (hts_len : ts.length = m + 1) (hm : 2 ≤ m)
    (hts0 : ts[0]! = 0) (htsm : ts[m]! = ⟪q' i_max, rotRight u₀⟫)
    (hts_pair : ts.Pairwise (· ≤ ·))
    (hts_lt2 : ∀ j : ℕ, j + 2 < ts.length → ts[j]! < ts[j + 2]!)
    (hts_lt_H : ∀ j : ℕ, j < m → ts[j]! < ⟪q' i_max, rotRight u₀⟫)
    (hts_side0 : (ts[1]! = 0 ∧ 0 < sliceHi K' u₀ 0) ∨
      ((0 : ℝ) < ts[1]! ∧ sliceHi K' u₀ 0 = 0))
    (hts_adj : ∀ j : ℕ, j + 1 < ts.length → ts[j]! = ts[j + 1]! → j % 2 = 0)
    (hts_lo : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 0 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_hi : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 1 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_zero_uniq : sliceHi K' u₀ 0 = 0 → ∀ y ∈ K', ⟪y, rotRight u₀⟫ = 0 → y = 0) :
    IsAlternating (altChainVec K' u₀ ts m) := by
  have hpMax_mem : q' i_max ∈ K' :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
  let s : ℕ → ℝ := fun r ↦ if r % 2 = 0 then sliceLo K' u₀ ts[r]! else sliceHi K' u₀ ts[r]!
  have hts_Icc : ∀ r ≤ m, ts[r]! ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫ := fun r hr ↦
    ⟨hts0 ▸ list_pairwise_le_getElem hts_pair (Nat.zero_le r) (by omega),
      htsm ▸ list_pairwise_le_getElem hts_pair hr (by omega)⟩
  have hlo_lt_hi_0H : ∀ {t : ℝ}, t ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      sliceLo K' u₀ t < sliceHi K' u₀ t := fun ht ↦
    (sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem hpMax_mem hH_pos hht_mem ht).1
  have hmax_s : sliceLo K' u₀ ⟪q' i_max, rotRight u₀⟫ = ⟪q' i_max, u₀⟫ ∧
      sliceHi K' u₀ ⟪q' i_max, rotRight u₀⟫ = ⟪q' i_max, u₀⟫ := by
    have hset : {s_1 : ℝ | ⟪q' i_max, rotRight u₀⟫ • rotRight u₀ + s_1 • u₀ ∈ K'} =
        {⟪q' i_max, u₀⟫} := by
      ext v; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · have heq := huniq_max _ hv (inner_add_smul_rotRight hu₀ _ v).1
        simpa [(inner_add_smul_rotRight hu₀ _ v).2] using congrArg (fun x ↦ ⟪x, u₀⟫) heq
      · rw [hv, add_comm, ← eq_inner_smul_add_rotRight hu₀ (q' i_max)]; exact hpMax_mem
    exact ⟨by rw [sliceLo_def, hset, csInf_singleton],
      by rw [sliceHi_def, hset, csSup_singleton]⟩
  have hvec_eq : ∀ j : Fin m,
      altChainVec K' u₀ ts m j =
        (ts[j.1 + 1]! - ts[j.1]!) • rotRight u₀ + (s (j.1 + 1) - s j.1) • u₀ := fun j ↦ by
    simp only [altChainVec, altChainPoint, s]; module
  refine ⟨fun j h0 ↦ ?_, fun j hj ↦ ?_⟩
  · have hr_le : ts[j.1]! ≤ ts[j.1 + 1]! :=
      list_pairwise_le_getElem hts_pair (Nat.le_succ _) (by omega)
    rcases hr_le.lt_or_eq with hlt | heq
    · have hht : ⟪altChainVec K' u₀ ts m j, rotRight u₀⟫ = ts[j.1 + 1]! - ts[j.1]! := by
        rw [hvec_eq]; exact (inner_add_smul_rotRight hu₀ _ _).1
      rw [h0, inner_zero_left] at hht; linarith
    · have hj_ev : j.1 % 2 = 0 := hts_adj j.1 (by omega) heq
      have hj1_odd : (j.1 + 1) % 2 ≠ 0 := by omega
      have hs0 : s j.1 = sliceLo K' u₀ ts[j.1]! := by simp [s, hj_ev]
      have hs1 : s (j.1 + 1) = sliceHi K' u₀ ts[j.1]! := by
        simp only [s, hj1_odd, ↓reduceIte]; rw [← heq]
      have hcoord : ⟪altChainVec K' u₀ ts m j, u₀⟫ =
          sliceHi K' u₀ ts[j.1]! - sliceLo K' u₀ ts[j.1]! := by
        rw [hvec_eq, hs0, hs1]; exact (inner_add_smul_rotRight hu₀ _ _).2
      rw [h0, inner_zero_left] at hcoord
      rcases (hts_Icc j.1 (by omega)).1.eq_or_lt with htj0 | htj_pos
      · rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hts1, _⟩
        · rw [← htj0, hlo0, sub_zero] at hcoord; linarith
        · have hj_ne0 : j.1 ≠ 0 := fun h0' ↦ by
            have h01' : ts[0]! = ts[1]! := by simpa [h0'] using heq
            linarith [hts0, hts1, h01']
          have : ts[1]! ≤ ts[j.1]! :=
            list_pairwise_le_getElem hts_pair (by omega : 1 ≤ j.1) (by omega)
          linarith
      · have hlt_H := hts_lt_H j.1 j.2
        linarith [hlo_lt_hi_0H ⟨htj_pos, hlt_H⟩]
  · rw [hvec_eq, hvec_eq, inner_rotLeft_frame hu₀]
    set t0 := ts[j]!; set t1 := ts[j + 1]!; set t2 := ts[j + 2]!
    have ht02 : t0 < t2 := hts_lt2 j (by omega)
    have hΔ : 0 < t2 - t0 := sub_pos.mpr ht02
    have ht01 : t0 ≤ t1 := list_pairwise_le_getElem hts_pair (Nat.le_succ j) (by omega)
    have ht12 : t1 ≤ t2 := list_pairwise_le_getElem hts_pair (Nat.le_succ (j + 1)) (by omega)
    set α : ℝ := (t2 - t1) / (t2 - t0)
    set β : ℝ := (t1 - t0) / (t2 - t0)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht12) hΔ.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht01) hΔ.le
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hΔ.ne']; ring
    have ht1_comb : α * t0 + β * t2 = t1 := by dsimp only [α, β]; field_simp [hΔ.ne']; ring
    have hdet_fac : (t2 - t1) * (s (j + 1) - s j) - (s (j + 2) - s (j + 1)) * (t1 - t0) =
        (t2 - t0) * (s (j + 1) - (α * s j + β * s (j + 2))) := by
      dsimp only [α, β]; field_simp [hΔ.ne']; ring
    have ht0_Icc := hts_Icc j (by omega)
    have ht2_Icc := hts_Icc (j + 2) (by omega)
    have hcc := sliceLo_convex_sliceHi_concave hpoly.isConvexBody hu₀ h0_mem hpMax_mem hH_pos
      ht0_Icc ht2_Icc hα hβ hαβ
    rw [ht1_comb] at hcc
    have hle0 : sliceLo K' u₀ t0 ≤ sliceHi K' u₀ t0 := (sliceSet_eq_Icc hpoly.isConvexBody hu₀
      h0_mem hpMax_mem ht0_Icc.1 ht0_Icc.2 hH_pos).1
    have hle2 : sliceLo K' u₀ t2 ≤ sliceHi K' u₀ t2 := (sliceSet_eq_Icc hpoly.isConvexBody hu₀
      h0_mem hpMax_mem ht2_Icc.1 ht2_Icc.2 hH_pos).1
    rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hj_ev : j % 2 = 0 := by omega
      have hj1_odd : (j + 1) % 2 ≠ 0 := by omega
      have hj2_ev : (j + 2) % 2 = 0 := by omega
      have hpow : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj_ev).neg_one_pow
      rw [hpow, one_mul, hdet_fac]
      refine mul_pos hΔ ?_
      have hsj : s j = sliceLo K' u₀ t0 := by simp [s, hj_ev, t0]
      have hsj1 : s (j + 1) = sliceHi K' u₀ t1 := by simp [s, hj1_odd, t1]
      have hsj2 : s (j + 2) = sliceLo K' u₀ t2 := by simp [s, hj2_ev, t2]
      rw [hsj, hsj1, hsj2]
      have hle_chain : α * sliceLo K' u₀ t0 + β * sliceLo K' u₀ t2 ≤ sliceHi K' u₀ t1 :=
        (add_le_add (mul_le_mul_of_nonneg_left hle0 hα)
          (mul_le_mul_of_nonneg_left hle2 hβ)).trans hcc.2
      rcases lt_or_eq_of_le hle_chain with hlt | heq_chain
      · exact sub_pos.mpr hlt
      · exfalso
        have hα_pos : 0 < α := by
          rcases ht12.lt_or_eq with h12 | h12
          · exact div_pos (sub_pos.mpr h12) hΔ
          · exfalso
            have := hts_adj (j + 1) (by omega) h12
            omega
        have hβ_pos : 0 < β := by
          rcases ht01.lt_or_eq with h01 | h01
          · exact div_pos (sub_pos.mpr h01) hΔ
          · exfalso
            have ht0_lt_H : t0 < ⟪q' i_max, rotRight u₀⟫ := hts_lt_H j (by omega)
            have hα1 : α = 1 := by dsimp only [α]; rw [← h01]; exact div_self hΔ.ne'
            have hβ0 : β = 0 := by dsimp only [β]; rw [← h01, sub_self, zero_div]
            have heq_t0 : sliceLo K' u₀ t0 = sliceHi K' u₀ t0 := by
              rw [hα1, hβ0, one_mul, zero_mul, add_zero, ← h01] at heq_chain; exact heq_chain
            rcases ht0_Icc.1.eq_or_lt with ht0_0 | ht0_pos
            · have ht0_eq : t0 = 0 := ht0_0.symm
              rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hts1, _⟩
              · rw [ht0_eq, hlo0] at heq_t0; exact hhi0.ne heq_t0
              · have hj_ne0 : j ≠ 0 := fun h0 ↦ by
                  have htsj1 : ts[0]! = ts[1]! := by simpa [t0, t1, h0] using h01
                  exact hts1.ne' (htsj1.symm.trans hts0)
                have hle1j : ts[1]! ≤ ts[j]! :=
                  list_pairwise_le_getElem hts_pair (by omega : 1 ≤ j) (by omega)
                exact hts1.not_ge (hle1j.trans ht0_eq.le)
            · exact (hlo_lt_hi_0H ⟨ht0_pos, ht0_lt_H⟩).ne heq_t0
        have heq0 : sliceLo K' u₀ t0 = sliceHi K' u₀ t0 := by
          have h_aux : α * sliceLo K' u₀ t0 ≤ α * sliceHi K' u₀ t0 :=
            mul_le_mul_of_nonneg_left hle0 hα
          have h_aux2 : β * sliceLo K' u₀ t2 ≤ β * sliceHi K' u₀ t2 :=
            mul_le_mul_of_nonneg_left hle2 hβ
          have : α * sliceLo K' u₀ t0 = α * sliceHi K' u₀ t0 := by
            linarith only [heq_chain, hcc.2, h_aux, h_aux2]
          exact mul_left_cancel₀ hα_pos.ne' this
        have heq2 : sliceLo K' u₀ t2 = sliceHi K' u₀ t2 := by
          have h_aux : α * sliceLo K' u₀ t0 ≤ α * sliceHi K' u₀ t0 :=
            mul_le_mul_of_nonneg_left hle0 hα
          have h_aux2 : β * sliceLo K' u₀ t2 ≤ β * sliceHi K' u₀ t2 :=
            mul_le_mul_of_nonneg_left hle2 hβ
          have : β * sliceLo K' u₀ t2 = β * sliceHi K' u₀ t2 := by
            linarith only [heq_chain, hcc.2, h_aux, h_aux2]
          exact mul_left_cancel₀ hβ_pos.ne' this
        have ht0_0 : t0 = 0 := by
          by_contra hne0
          have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_Icc.1 (Ne.symm hne0)
          exact (hlo_lt_hi_0H ⟨ht0_pos, hts_lt_H j (by omega)⟩).ne heq0
        have ht2_H : t2 = ⟪q' i_max, rotRight u₀⟫ := by
          by_contra hneH
          have ht2_lt : t2 < ⟪q' i_max, rotRight u₀⟫ := lt_of_le_of_ne ht2_Icc.2 hneH
          exact (hlo_lt_hi_0H ⟨lt_of_le_of_lt ht0_Icc.1 ht02, ht2_lt⟩).ne heq2
        have hj_zero : j = 0 := by
          by_contra hj0
          have h2j : ts[2]! ≤ ts[j]! :=
            list_pairwise_le_getElem hts_pair (by omega : 2 ≤ j) (by omega)
          have h02 : ts[0]! < ts[2]! := hts_lt2 0 (by omega)
          have ht0_rfl : t0 = ts[j]! := rfl
          linarith only [hts0, h02, h2j, ht0_0, ht0_rfl]
        have hm_eq2 : m = 2 := by
          by_contra hm2
          have hj2_lt : j + 2 < m := by omega
          have ht2_rfl : t2 = ts[j + 2]! := rfl
          exact (hts_lt_H (j + 2) hj2_lt).ne (ht2_rfl.symm.trans ht2_H)
        subst hj_zero; subst hm_eq2
        have hhi0_eq : sliceHi K' u₀ 0 = 0 := by rw [← ht0_0, ← heq0, ht0_0, hlo0]
        have hts1_0 : 0 < t1 := by
          rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hts1, _⟩
          · exact False.elim (hhi0.ne hhi0_eq.symm)
          · exact hts1
        have ht1_0H : t1 ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ := ⟨hts1_0, hts_lt_H 1 (by omega)⟩
        let p₁ : EuclideanSpace ℝ (Fin 2) := t1 • rotRight u₀ + sliceHi K' u₀ t1 • u₀
        have hp₁_front : p₁ ∈ frontier K' :=
          (((sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem hpMax_mem hH_pos
            hht_mem ht1_0H).2 p₁).mpr (Or.inr rfl)).1
        obtain ⟨w, hw_ne, hw_le⟩ :=
          support_halfplane_of_frontier_point hpoly.isConvexBody hp₁_front
        have hβ_ht : β * ⟪q' i_max, rotRight u₀⟫ = t1 := by
          rw [← ht1_comb, ht0_0, ht2_H, mul_zero, zero_add]
        have hβ_lo : β * ⟪q' i_max, u₀⟫ = sliceHi K' u₀ t1 := by
          have h0c : sliceLo K' u₀ t0 = 0 := by rw [ht0_0, hlo0]
          have h2c : sliceLo K' u₀ t2 = ⟪q' i_max, u₀⟫ := by rw [ht2_H, hmax_s.1]
          rw [← heq_chain, h0c, h2c, mul_zero, zero_add]
        have hp₁_eq_comb : p₁ = α • (0 : EuclideanSpace ℝ (Fin 2)) + β • q' i_max := by
          rw [smul_zero, zero_add]
          conv_rhs => rw [eq_inner_smul_add_rotRight hu₀ (q' i_max), add_comm, smul_add,
            smul_smul, smul_smul, hβ_ht, hβ_lo]
        have h0_le : 0 ≤ ⟪p₁, w⟫ := by simpa [inner_zero_left] using hw_le 0 h0_mem
        have hmax_le : ⟪q' i_max, w⟫ ≤ ⟪p₁, w⟫ := hw_le (q' i_max) hpMax_mem
        have hp1w : ⟪p₁, w⟫ = β * ⟪q' i_max, w⟫ := by
          rw [hp₁_eq_comb, inner_add_left, real_inner_smul_left, inner_zero_left, mul_zero,
            zero_add, real_inner_smul_left]
        have hp1w_le_β : ⟪p₁, w⟫ ≤ β * ⟪p₁, w⟫ := by
          conv_lhs => rw [hp1w]
          exact mul_le_mul_of_nonneg_left hmax_le hβ_pos.le
        have hαp1_le : α * ⟪p₁, w⟫ ≤ 0 := by
          have hsum : (α + β) * ⟪p₁, w⟫ = ⟪p₁, w⟫ := by rw [hαβ, one_mul]
          linarith only [hp1w_le_β, hsum]
        have hp₁w_0 : ⟪p₁, w⟫ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hαp1_le hα_pos) h0_le
        have hmaxw_eq : ⟪q' i_max, w⟫ = 0 :=
          mul_left_cancel₀ hβ_pos.ne' (by rw [← hp1w, hp₁w_0, mul_zero])
        obtain ⟨c, hc_int⟩ := hpoly.isConvexBody.nonempty_interior
        have hex_lt : ∃ i : Fin k, ⟪q' i, w⟫ < 0 := by
          by_contra hge; push Not at hge
          have hge_K : ∀ y ∈ K', 0 ≤ ⟪y, w⟫ := by
            intro y hy
            rw [hpoly.eq_convexHull] at hy
            refine convexHull_min (s := range q') (t := {z | 0 ≤ ⟪z, w⟫}) ?_ ?_ hy
            · rintro _ ⟨i, rfl⟩; exact hge i
            · intro a ha b hb u v hu hv _
              change 0 ≤ ⟪a, w⟫ at ha
              change 0 ≤ ⟪b, w⟫ at hb
              change 0 ≤ ⟪u • a + v • b, w⟫
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
              exact add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
          have hall0 : ∀ y ∈ K', ⟪y, w⟫ = 0 := fun y hy ↦
            le_antisymm (by linarith only [hw_le y hy, hp₁w_0]) (hge_K y hy)
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc_int
          have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
          have hmem := (hball.trans interior_subset) (by
            rw [mem_ball, dist_eq_norm,
              show c + (ε / (2 * ‖w‖)) • w - c = (ε / (2 * ‖w‖)) • w by abel,
              norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
              mul_div_mul_right _ _ hw_norm.ne']
            exact half_lt_self hε)
          have hc0 := hall0 c (interior_subset hc_int)
          have hm0 := hall0 _ hmem
          rw [inner_add_left, hc0, zero_add, real_inner_smul_left,
            real_inner_self_eq_norm_sq] at hm0
          have hpos_m : 0 < (ε / (2 * ‖w‖)) * ‖w‖ ^ 2 := by positivity
          linarith only [hm0, hpos_m]
        obtain ⟨i_bad, hi_bad⟩ := hex_lt
        have hqi_K : q' i_bad ∈ K' :=
          hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_bad, rfl⟩
        have hqi_front : q' i_bad ∈ frontier K' := by
          rw [hpoly.frontier_eq]
          exact mem_iUnion.mpr ⟨i_bad, left_mem_segment ℝ _ _⟩
        have hqi_ht := hht_mem (q' i_bad) hqi_K
        rcases hqi_ht.1.eq_or_lt with hbot | hpos_i
        · have heq0' := hts_zero_uniq hhi0_eq (q' i_bad) hqi_K hbot.symm
          rw [heq0', inner_zero_left] at hi_bad; exact lt_irrefl 0 hi_bad
        · rcases hqi_ht.2.eq_or_lt with htop | hlt_i
          · have heqM := huniq_max (q' i_bad) hqi_K htop
            rw [heqM, hmaxw_eq] at hi_bad; exact lt_irrefl 0 hi_bad
          · have hclass := ((sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
              hpMax_mem hH_pos hht_mem ⟨hpos_i, hlt_i⟩).2 (q' i_bad)).1 ⟨hqi_front, rfl⟩
            rcases hclass with hlo_case | hhi_case
            · obtain ⟨r, hr_len, hr_ev, htsr⟩ := hts_lo i_bad ⟨hpos_i, hlt_i⟩ hlo_case
              have hr_opts : r = 0 ∨ r = 2 := by omega
              rcases hr_opts with rfl | rfl
              · rw [← htsr, hts0] at hpos_i; exact lt_irrefl 0 hpos_i
              · rw [← htsr, htsm] at hlt_i; exact lt_irrefl _ hlt_i
            · obtain ⟨r, hr_len, hr_odd, htsr⟩ := hts_hi i_bad ⟨hpos_i, hlt_i⟩ hhi_case
              have hr1 : r = 1 := by omega
              subst hr1
              have hts1_eq : ⟪q' i_bad, rotRight u₀⟫ = t1 := htsr.symm
              have hqi_eq_p1 : q' i_bad = p₁ := by rw [hhi_case, hts1_eq]
              rw [hqi_eq_p1, hp₁w_0] at hi_bad; exact lt_irrefl 0 hi_bad
    · have hj_odd : j % 2 = 1 := by omega
      have hj1_ev : (j + 1) % 2 = 0 := by omega
      have hj2_odd : (j + 2) % 2 = 1 := by omega
      have hpow : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr hj_odd).neg_one_pow
      rw [hpow, neg_one_mul, hdet_fac, neg_mul_eq_mul_neg]
      refine mul_pos hΔ ?_
      have hsj : s j = sliceHi K' u₀ t0 := by simp [s, hj_odd, t0]
      have hsj1 : s (j + 1) = sliceLo K' u₀ t1 := by simp [s, hj1_ev, t1]
      have hsj2 : s (j + 2) = sliceHi K' u₀ t2 := by simp [s, hj2_odd, t2]
      rw [hsj, hsj1, hsj2, neg_sub]
      have hj1_pos : 1 ≤ j := by omega
      rcases ht12.lt_or_eq with h12 | h12
      · have hα_pos : 0 < α := div_pos (sub_pos.mpr h12) hΔ
        have hlt0_strict : sliceLo K' u₀ t0 < sliceHi K' u₀ t0 := by
          have ht0_lt_H : t0 < ⟪q' i_max, rotRight u₀⟫ := hts_lt_H j (by omega)
          rcases ht0_Icc.1.eq_or_lt with ht0_0 | ht0_pos
          · rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hts1, _⟩
            · change sliceLo K' u₀ ts[j]! < sliceHi K' u₀ ts[j]!
              rw [← ht0_0, hlo0]; exact hhi0
            · have hj_eq1 : j = 1 := by
                by_contra hj1'
                have h1j : ts[1]! ≤ ts[j]! :=
                  list_pairwise_le_getElem hts_pair (by omega : 1 ≤ j) (by omega)
                linarith only [hts1, h1j, ht0_0]
              subst hj_eq1
              change (0 : ℝ) < ts[1]! at hts1
              have ht0_rfl : ts[1]! = 0 := ht0_0.symm
              exact False.elim (hts1.ne' ht0_rfl)
          · exact hlo_lt_hi_0H ⟨ht0_pos, ht0_lt_H⟩
        have hstrict : α * sliceLo K' u₀ t0 + β * sliceLo K' u₀ t2 <
            α * sliceHi K' u₀ t0 + β * sliceHi K' u₀ t2 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt0_strict hα_pos)
            (mul_le_mul_of_nonneg_left hle2 hβ)
        exact sub_pos.mpr (hcc.1.trans_lt hstrict)
      · have ht1_Ioo : t1 ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ := by
          have h02' : ts[0]! < ts[j + 1]! := by
            rcases Nat.eq_or_lt_of_le hj1_pos with rfl | hj2
            · exact hts_lt2 0 (by omega)
            · exact lt_of_lt_of_le (hts_lt2 0 (by omega))
                (list_pairwise_le_getElem hts_pair (by omega) (by omega))
          exact ⟨by linarith only [hts0, h02'], hts_lt_H (j + 1) (by omega)⟩
        have ha0' : α = 0 := by dsimp only [α]; rw [← h12, sub_self, zero_div]
        have hb1 : β = 1 := by linarith only [hαβ, ha0']
        rw [ha0', hb1, zero_mul, one_mul, zero_add, ← h12]
        exact sub_pos.mpr (hlo_lt_hi_0H ht1_Ioo)

end HeightChain

end Papers.arxiv_2412_01475
