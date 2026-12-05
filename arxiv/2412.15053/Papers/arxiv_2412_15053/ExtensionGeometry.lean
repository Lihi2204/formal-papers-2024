module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.VisibilityPerturbation

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-extensions, vertex-extensions, and interior-arc blocking

This module establishes the `rayExtent`, `edgeExtensionSeg`, `vertexExtensionSeg`, collinear-chain,
interior-arc blocking, and transverse-intersection membership lemmas for `candidateSetQ poly`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-- Basic lower bound on `rayExtent`: if `Sees poly p (p + t • d)` with `0 ≤ t`, then
`t ≤ rayExtent poly p d`. -/
theorem le_rayExtent_of_sees {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {p d : ℂ} (hd : d ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hsees : Sees poly p (p + t • d)) :
    t ≤ rayExtent poly p d := by
  rw [rayExtent_eq]
  refine le_csSup ?_ ⟨ht, hsees⟩
  obtain ⟨R, hR⟩ := (isCompact_polyRegion hs).isBounded.subset_closedBall p
  refine ⟨R / ‖d‖, fun s hs' => ?_⟩
  have hmem : p + s • d ∈ Metric.closedBall p R := hR hs'.2.right_mem
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs'.1] at hmem
  exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr hmem

/-- `rayExtent` is attained inside `polyRegion poly` when `p ∈ polyRegion poly` and `d ≠ 0`. -/
theorem sees_rayExtent {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {p d : ℂ} (hp : p ∈ polyRegion poly) (hd : d ≠ 0) :
    0 ≤ rayExtent poly p d ∧ Sees poly p (p + rayExtent poly p d • d) := by
  set S := {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa [sees_self_iff] using hp⟩
  have hbdd : BddAbove S := by
    obtain ⟨R, hR⟩ := (isCompact_polyRegion hs).isBounded.subset_closedBall p
    refine ⟨R / ‖d‖, fun s hs' => ?_⟩
    have hmem : p + s • d ∈ Metric.closedBall p R := hR hs'.2.right_mem
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs'.1] at hmem
    exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr hmem
  have hcl : IsClosed S := by
    have hcl_vis : IsClosed (visibilityRegion poly p) := by
      have heq : visibilityRegion poly p = coveringRegion poly {p} := by
        ext z
        simp only [mem_visibilityRegion_iff, mem_coveringRegion_iff, mem_singleton_iff, forall_eq]
        exact ⟨fun h => ⟨h.right_mem, h.symm⟩, fun h => h.2.symm⟩
      rw [heq]; exact isClosed_coveringRegion hs {p}
    have hcont : Continuous (fun t : ℝ => p + t • d) := by fun_prop
    have hS_eq : S = Ici (0 : ℝ) ∩ (fun t : ℝ => p + t • d) ⁻¹' visibilityRegion poly p :=
      Set.ext fun t => by simp [S, mem_visibilityRegion_iff]
    rw [hS_eq]
    exact isClosed_Ici.inter (hcl_vis.preimage hcont)
  have hmem : sSup S ∈ S := hcl.csSup_mem ⟨0, h0⟩ hbdd
  rw [rayExtent_eq]
  exact ⟨hmem.1, hmem.2⟩

/-- If `g` sees a reflex vertex `r₁` and `r₂ ≠ r₁` lies on `openSegment ℝ g (poly r₁)`, then
`g ∈ vertexExtensionSeg poly r₁ r₂` (and `Sees poly (poly r₁) (poly r₂)`). -/
theorem mem_vertexExtensionSeg_of_openSegment {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {g : ℂ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hsees : Sees poly g (poly r₁)) (hr₂ : poly r₂ ∈ openSegment ℝ g (poly r₁)) :
    Sees poly (poly r₁) (poly r₂) ∧ g ∈ vertexExtensionSeg poly r₁ r₂ := by
  have hmem_seg := openSegment_subset_segment ℝ g (poly r₁) hr₂
  have hvis12 : Sees poly (poly r₁) (poly r₂) :=
    sees_iff.mpr (((convex_segment g (poly r₁)).segment_subset
      (right_mem_segment ℝ g (poly r₁)) hmem_seg).trans
      hsees.segment_subset)
  refine ⟨hvis12, ?_⟩
  rw [vertexExtensionSeg_eq]
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hr₂
  set d := poly r₂ - poly r₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun heq => hne (Fin.ext (by
    have := hs.injOn_boundaryParam
      (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
      (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩)
      (by rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq.symm)
    exact_mod_cast this))
  have hg_eq : g = poly r₂ + (β / α) • d := by
    have h1 : α • (g - poly r₂) = β • (poly r₂ - poly r₁) := by
      have h0 : α • g + β • poly r₁ = (α + β) • poly r₂ := by rw [hαβ, one_smul]; exact hcomb
      have hsub : α • (g - poly r₂) - β • (poly r₂ - poly r₁) =
          (α • g + β • poly r₁) - (α + β) • poly r₂ := by module
      rw [h0, sub_self] at hsub
      exact sub_eq_zero.mp hsub
    have h2 : g - poly r₂ = (β / α) • d := by
      rw [show (β / α) • d = α⁻¹ • (β • d) by rw [smul_smul, inv_mul_eq_div]]
      rw [← h1, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [← h2]; abel
  have hsees_r2g : Sees poly (poly r₂) g :=
    sees_iff.mpr (((convex_segment g (poly r₁)).segment_subset
      hmem_seg (left_mem_segment ℝ g (poly r₁))).trans
      hsees.segment_subset)
  have ht_le : β / α ≤ rayExtent poly (poly r₂) d :=
    le_rayExtent_of_sees hs hd_ne (div_nonneg hβ.le hα.le) (hg_eq ▸ hsees_r2g)
  set t1 := rayExtent poly (poly r₁) (-d)
  set t2 := rayExtent poly (poly r₂) d
  have ht1_nn : 0 ≤ t1 :=
    (sees_rayExtent hs (vertex_mem_polyRegion poly r₁) (neg_ne_zero.mpr hd_ne)).1
  set y := poly r₁ + t1 • (-d)
  set z := poly r₂ + t2 • d
  have hden : 0 < 1 + t1 + t2 := by linarith [div_nonneg hβ.le hα.le]
  set s := (1 + t1 + β / α) / (1 + t1 + t2)
  refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
  · have : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  · exact div_nonneg (by linarith [div_nonneg hβ.le hα.le]) hden.le
  · have hy : y = poly r₂ + (-(1 + t1)) • d := by dsimp only [y, d]; module
    rw [hy, hg_eq]
    have hcalc : (1 - s) • (poly r₂ + (-(1 + t1)) • d) + s • (poly r₂ + t2 • d) =
        poly r₂ + ((1 - s) * (-(1 + t1)) + s * t2) • d := by module
    rw [hcalc]; congr 1; congr 1
    dsimp only [s]; field_simp [hden.ne']; ring

/-- If `g` sees `poly r` and lies on the forward extension of edge `(u, r)` past reflex vertex `r`
(where `u = poly (prevVertex r)` if `dir = true` else `poly (nextVertex r)`), then
`g ∈ edgeExtensionSeg poly r dir`. -/
theorem mem_edgeExtensionSeg_of_pos_smul {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {g : ℂ} (r : Fin n) (dir : Bool)
    (hsees : Sees poly (poly r) g)
    {t : ℝ} (ht : 0 ≤ t)
    (hg : g = poly r + t • (poly r - if dir then poly (prevVertex r) else poly (nextVertex r))) :
    g ∈ edgeExtensionSeg poly r dir := by
  rw [edgeExtensionSeg_eq, rayExtensionSeg_eq]
  set u := if dir then poly (prevVertex r) else poly (nextVertex r)
  set d := poly r - u
  have hd_ne : d ≠ 0 := by
    cases dir with
    | true =>
      dsimp only [d, u]; simp only [↓reduceIte]
      have hnd := hs.hasNondegenerateEdges (prevVertex r)
      change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
      rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
    | false =>
      dsimp only [d, u]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact sub_ne_zero.mpr (hs.hasNondegenerateEdges r)
  have ht_le : t ≤ rayExtent poly (poly r) d := le_rayExtent_of_sees hs hd_ne ht (hg ▸ hsees)
  rcases eq_or_lt_of_le (le_trans ht ht_le) with h0 | hpos
  · have ht0 : t = 0 := le_antisymm (by linarith) ht
    rw [hg, ht0, zero_smul, add_zero]; exact left_mem_segment ℝ _ _
  · refine ⟨1 - t / rayExtent poly (poly r) d, t / rayExtent poly (poly r) d,
      sub_nonneg.mpr ((div_le_one hpos).mpr ht_le), div_nonneg ht hpos.le, by ring, ?_⟩
    rw [hg]
    have hcalc : (1 - t / rayExtent poly (poly r) d) • poly r +
        (t / rayExtent poly (poly r) d) • (poly r + rayExtent poly (poly r) d • d) =
        poly r + (t / rayExtent poly (poly r) d * rayExtent poly (poly r) d) • d := by module
    rw [hcalc, div_mul_cancel₀ _ hpos.ne']

private theorem segment_subset_edgeSet_self {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    segment ℝ (poly i) (poly (nextVertex i)) ⊆ poly.edgeSet ℝ i := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rw [Polygon.edgeSet_eq_image_edgePath]
  refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
  have hl : poly.edgePath ℝ i b = (1 - b) • poly i + b • poly (nextVertex i) :=
    AffineMap.lineMap_apply_module _ _ _
  rw [hl, show a = 1 - b by linarith]

private theorem exists_smul_of_cross_eq_zero {a b : ℂ} (ha : a ≠ 0) (h0 : cross a b = 0) :
    ∃ s : ℝ, b = s • a := by
  by_cases hre : a.re ≠ 0
  · refine ⟨b.re / a.re, Complex.ext ?_ ?_⟩
    · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
    · simp only [Complex.smul_im, smul_eq_mul]
      simp only [cross_eq_re_im] at h0; field_simp [hre]; linarith
  · push Not at hre
    have him : a.im ≠ 0 := fun him => ha (Complex.ext hre him)
    refine ⟨b.im / a.im, Complex.ext ?_ ?_⟩
    · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
      simp only [cross_eq_re_im] at h0; rw [hre, zero_mul, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left him
    · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm

private theorem mem_Icc_min_max_union {t₀ t₁ a b t : ℝ} (ht₁ : t₁ ∈ Icc a b)
    (ht : t ∈ Icc (min t₀ a) (max t₀ b)) :
    t ∈ Icc a b ∨ t ∈ Icc (min t₀ t₁) (max t₀ t₁) := by
  by_cases htab : t ∈ Icc a b
  · exact Or.inl htab
  · right
    have hlo : min t₀ t₁ ≤ t := by
      rcases le_total t₀ a with h1 | h1
      · exact le_trans (min_le_left _ _) (by rw [min_eq_left h1] at ht; exact ht.1)
      · rw [min_eq_right h1] at ht
        have : b < t := by by_contra hle; exact htab ⟨ht.1, not_lt.mp hle⟩
        exact le_trans (min_le_right _ _) (le_trans ht₁.2 this.le)
    have hhi : t ≤ max t₀ t₁ := by
      rcases le_total b t₀ with h1 | h1
      · exact le_trans (by rw [max_eq_left h1] at ht; exact ht.2) (le_max_left _ _)
      · rw [max_eq_right h1] at ht
        have : t < a := by by_contra hle; exact htab ⟨not_lt.mp hle, ht.2⟩
        exact le_trans (le_trans this.le ht₁.1) (le_max_right _ _)
    exact ⟨hlo, hhi⟩

/-- Stepping `+1` along `boundaryParam` from any parameter representing vertex `v` traverses edge
`v` to `nextVertex v`. -/
theorem boundaryParam_add_one_of_eq_vertex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {t : ℝ} {v : Fin n} (ht : poly.boundaryParam t = poly v) :
    poly.boundaryParam (t + 1) = poly (nextVertex v) ∧
      (∀ s ∈ Icc t (t + 1), poly.boundaryParam s ∈ segment ℝ (poly v) (poly (nextVertex v))) ∧
      poly.edgeSet ℝ v ⊆ boundaryArc poly t (t + 1) := by
  obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp
    ((poly.boundaryParam_natCast v).trans ht.symm)
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, poly.boundaryParam (t + u) = poly.edgePath ℝ v u := by
    intro u hu
    rw [show t + u = ((v.val : ℝ) + u) + (c : ℝ) * (n : ℝ) by linarith,
      boundaryParam_add_int_period, poly.boundaryParam_natCast_add v hu]
  refine ⟨by rw [hval 1 ⟨zero_le_one, le_rfl⟩]; simp [Polygon.edgePath, nextVertex_eq_finRotate],
    fun s hsI => ?_, fun z hz => ?_⟩
  · have hu : s - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have h1 := hval (s - t) hu
    rw [add_sub_cancel] at h1
    rw [h1]
    have hl : poly.edgePath ℝ v (s - t) = (1 - (s - t)) • poly v + (s - t) • poly (nextVertex v) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]; exact ⟨1 - (s - t), s - t, sub_nonneg.mpr hu.2, hu.1, by ring, rfl⟩
  · rw [Polygon.edgeSet_eq_image_edgePath] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact mem_boundaryArc_iff.mpr ⟨t + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hval u hu⟩

/-- Stepping `-1` along `boundaryParam` from any parameter representing vertex `v` traverses edge
`prevVertex v` back to `prevVertex v`. -/
theorem boundaryParam_sub_one_of_eq_vertex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {t : ℝ} {v : Fin n} (ht : poly.boundaryParam t = poly v) :
    poly.boundaryParam (t - 1) = poly (prevVertex v) ∧
      (∀ s ∈ Icc (t - 1) t, poly.boundaryParam s ∈ segment ℝ (poly (prevVertex v)) (poly v)) ∧
      poly.edgeSet ℝ (prevVertex v) ⊆ boundaryArc poly (t - 1) t := by
  obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp
    ((poly.boundaryParam_natCast v).trans ht.symm)
  have hprev : poly.boundaryParam (t - 1) = poly (prevVertex v) := by
    rw [show t - 1 = ((v.val : ℝ) - 1) + (c : ℝ) * (n : ℝ) by linarith,
      boundaryParam_add_int_period]
    rcases Nat.eq_zero_or_pos v.val with hv0 | hvpos
    · have hpv : (prevVertex v).val = n - 1 := by
        have hrot := nextVertex_prevVertex v
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        subst hn'
        have hval := congrArg Fin.val hrot
        change ((finRotate (n' + 1)) (prevVertex v)).val = v.val at hval
        rw [finRotate_apply, Fin.val_add_one] at hval
        split_ifs at hval with hlast
        · rw [congrArg Fin.val hlast]; simp [Fin.val_last]
        · omega
      have hcast : ((prevVertex v).val : ℝ) = (n : ℝ) - 1 := by
        rw [hpv, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one]
      rw [hv0, Nat.cast_zero, ← poly.periodic_boundaryParam ((0 : ℝ) - 1),
        show (0 : ℝ) - 1 + (n : ℝ) = ((prevVertex v).val : ℝ) by linarith,
        poly.boundaryParam_natCast]
    · have hpv : (prevVertex v).val = v.val - 1 := by
        have hrot := nextVertex_prevVertex v
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        subst hn'
        have hval := congrArg Fin.val hrot
        change ((finRotate (n' + 1)) (prevVertex v)).val = v.val at hval
        rw [finRotate_apply, Fin.val_add_one] at hval
        split_ifs at hval with hlast <;> omega
      have hcast : ((prevVertex v).val : ℝ) = (v.val : ℝ) - 1 := by
        rw [hpv, Nat.cast_sub hvpos, Nat.cast_one]
      rw [← hcast, poly.boundaryParam_natCast]
  obtain ⟨_, hseg, hsub⟩ := boundaryParam_add_one_of_eq_vertex hs hprev
  rw [sub_add_cancel] at hseg hsub; rw [nextVertex_prevVertex] at hseg
  exact ⟨hprev, hseg, hsub⟩

private theorem collinear_step_ge_one {n : ℕ} {poly : Polygon ℂ n}
    {g : ℂ} {v : Fin n} {dir : Bool} {s : ℝ} (hs1 : 1 ≤ s)
    (hvec : (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
      s • (g - poly v)) :
    ∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧ cross (g - poly v) (poly (nextVertex i) - poly i) = 0 := by
  have hs_pos : 0 < s := by linarith
  set e := if dir then v else prevVertex v
  refine ⟨e, ?_, ?_⟩
  · rw [Polygon.edgeSet_eq_image_edgePath]
    cases dir with
    | true =>
      dsimp only [e] at hvec ⊢; simp only [↓reduceIte] at hvec ⊢
      refine ⟨1 / s, ⟨div_nonneg zero_le_one hs_pos.le, (div_le_one hs_pos).mpr hs1⟩, ?_⟩
      have hl : poly.edgePath ℝ v (1 / s) = poly v + (1 / s) • (poly (nextVertex v) - poly v) := by
        have := AffineMap.lineMap_apply_module (poly v) (poly (nextVertex v)) (1 / s)
        change poly.edgePath ℝ v (1 / s) = _ at this; rw [this]; module
      dsimp only; rw [hl, hvec, smul_smul, one_div_mul_cancel hs_pos.ne', one_smul]; abel
    | false =>
      dsimp only [e] at hvec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hvec ⊢
      refine ⟨1 - 1 / s, ⟨sub_nonneg.mpr ((div_le_one hs_pos).mpr hs1),
        by linarith [div_pos one_pos hs_pos]⟩, ?_⟩
      have hl : poly.edgePath ℝ (prevVertex v) (1 - 1 / s) =
          poly v + (1 / s) • (poly (prevVertex v) - poly v) := by
        have := AffineMap.lineMap_apply_module (poly (prevVertex v))
          (poly (nextVertex (prevVertex v))) (1 - 1 / s)
        change poly.edgePath ℝ (prevVertex v) (1 - 1 / s) = _ at this
        rw [nextVertex_prevVertex] at this; rw [this]; module
      dsimp only; rw [hl, hvec, smul_smul, one_div_mul_cancel hs_pos.ne', one_smul]; abel
  · cases dir with
    | true =>
      dsimp only [e] at hvec ⊢; simp only [↓reduceIte] at hvec ⊢
      rw [hvec, cross_smul_right, cross_self, mul_zero]
    | false =>
      dsimp only [e] at hvec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hvec ⊢
      rw [nextVertex_prevVertex]
      have : poly v - poly (prevVertex v) = -(poly (prevVertex v) - poly v) := by abel
      rw [this, hvec, cross_neg_right, cross_smul_right, cross_self, mul_zero, neg_zero]

/-- Walking from a vertex `v` (at parameter `t_v`) along a collinear chain of polygon edges inside
`segment ℝ g (poly v)` toward a non-vertex point `g`: either `g` lies on a collinear edge, or `g`
lies on an `edgeExtensionSeg poly r' dir'` whose corresponding edge is connected to `t_v` by a
visible boundary arc. -/
theorem collinear_chain_to_edge_or_extension_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i) :
    ∀ (v : Fin n) (dir : Bool) (t_v : ℝ),
      poly.boundaryParam t_v = poly v →
      Sees poly g (poly v) →
      (∃ s : ℝ, 0 < s ∧ (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
        s • (g - poly v)) →
      (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧
        cross (g - poly v) (poly (nextVertex i) - poly i) = 0) ∨
      (∃ r : Fin n, ∃ dir' : Bool, IsReflexVertex poly r ∧ g ∈ edgeExtensionSeg poly r dir' ∧
        cross (g - poly v) (poly r - if dir' then poly (prevVertex r) else poly (nextVertex r)) =
          0 ∧
        ∃ a b : ℝ, a ≤ b ∧ t_v ∈ Icc a b ∧
          (∀ t ∈ Icc a b, Sees poly g (poly.boundaryParam t)) ∧
          poly.edgeSet ℝ (if dir' then prevVertex r else r) ⊆ boundaryArc poly a b) := by
  suffices h : ∀ (cnt : ℕ) (v : Fin n) (dir : Bool) (t_v : ℝ),
      ((Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly v‖).card ≤ cnt) →
      poly.boundaryParam t_v = poly v →
      Sees poly g (poly v) →
      (∃ s : ℝ, 0 < s ∧ (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
        s • (g - poly v)) →
      (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧
        cross (g - poly v) (poly (nextVertex i) - poly i) = 0) ∨
      (∃ r : Fin n, ∃ dir' : Bool, IsReflexVertex poly r ∧ g ∈ edgeExtensionSeg poly r dir' ∧
        cross (g - poly v) (poly r - if dir' then poly (prevVertex r) else poly (nextVertex r)) =
          0 ∧
        ∃ a b : ℝ, a ≤ b ∧ t_v ∈ Icc a b ∧
          (∀ t ∈ Icc a b, Sees poly g (poly.boundaryParam t)) ∧
          poly.edgeSet ℝ (if dir' then prevVertex r else r) ⊆ boundaryArc poly a b) by
    intro v dir t_v ht_v hsees hray
    exact h n v dir t_v (le_trans (Finset.card_le_univ _) (by simp)) ht_v hsees hray
  intro cnt
  induction cnt with
  | zero =>
    intro v dir t_v hcard _ hsees ⟨s, hs_pos, hvec⟩
    set w := if dir then nextVertex v else prevVertex v
    have hvec' : poly w - poly v = s • (g - poly v) := by
      cases dir <;> simpa [w] using hvec
    rcases le_or_gt 1 s with hs1 | hs1
    · exact Or.inl (collinear_step_ge_one hs1 hvec)
    · exfalso
      have hgw_norm : ‖g - poly w‖ < ‖g - poly v‖ := by
        have hsub : g - poly w = (1 - s) • (g - poly v) := by
          have : poly w = poly v + s • (g - poly v) := by rw [← hvec']; abel
          rw [this]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hg_ne : 0 < ‖g - poly v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hg_nv v))
        nlinarith
      have hmem : w ∈ Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly v‖ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw_norm⟩
      have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
  | succ cnt ih =>
    intro v dir t_v hcard ht_v hsees ⟨s, hs_pos, hvec⟩
    set w := if dir then nextVertex v else prevVertex v
    have hvec' : poly w - poly v = s • (g - poly v) := by
      cases dir <;> simpa [w] using hvec
    rcases le_or_gt 1 s with hs1 | hs1
    · exact Or.inl (collinear_step_ge_one hs1 hvec)
    · -- `0 < s < 1`: `poly w ∈ openSegment ℝ g (poly v)`!
      have hw_open : poly w ∈ openSegment ℝ g (poly v) := by
        refine ⟨s, 1 - s, hs_pos, by linarith, by ring, ?_⟩
        have : poly w = poly v + s • (g - poly v) := by rw [← hvec']; abel
        rw [this]; module
      have hsees_gw : Sees poly g (poly w) :=
        sees_iff.mpr (((convex_segment g (poly v)).segment_subset (left_mem_segment ℝ g (poly v))
          (openSegment_subset_segment ℝ g (poly v) hw_open)).trans hsees.segment_subset)
      have hgw_eq : g - poly w = (1 - s) • (g - poly v) := by
        have : poly w = poly v + s • (g - poly v) := by rw [← hvec']; abel
        rw [this]; module
      have hstep_arc : ∃ t_w : ℝ, poly.boundaryParam t_w = poly w ∧
          (∀ t ∈ Icc (min t_v t_w) (max t_v t_w), Sees poly g (poly.boundaryParam t)) ∧
          poly.edgeSet ℝ (if dir then prevVertex w else w) ⊆
            boundaryArc poly (min t_v t_w) (max t_v t_w) := by
        cases dir with
        | true =>
          dsimp only [w]; simp only [↓reduceIte, prevVertex_nextVertex]
          obtain ⟨ht1, hseg1, hsub1⟩ := boundaryParam_add_one_of_eq_vertex hs ht_v
          have hmin : min t_v (t_v + 1) = t_v := min_eq_left (by linarith)
          have hmax : max t_v (t_v + 1) = t_v + 1 := max_eq_right (by linarith)
          refine ⟨t_v + 1, ht1, fun t ht => ?_, by rwa [hmin, hmax]⟩
          rw [hmin, hmax] at ht
          have hseg_sub : segment ℝ (poly v) (poly (nextVertex v)) ⊆ polyRegion poly :=
            (segment_subset_edgeSet_self poly v).trans (edgeSet_subset_polyRegion poly v)
          exact (edge_covering_endpoints_obs hseg_sub).mpr
            ⟨hsees, by simpa [w] using hsees_gw⟩ _ (hseg1 t ht)
        | false =>
          dsimp only [w]; simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ht1, hseg1, hsub1⟩ := boundaryParam_sub_one_of_eq_vertex hs ht_v
          have hmin : min t_v (t_v - 1) = t_v - 1 := min_eq_right (by linarith)
          have hmax : max t_v (t_v - 1) = t_v := max_eq_left (by linarith)
          refine ⟨t_v - 1, ht1, fun t ht => ?_, by rwa [hmin, hmax]⟩
          rw [hmin, hmax] at ht
          have hseg_sub : segment ℝ (poly (prevVertex v)) (poly v) ⊆ polyRegion poly := by
            have h1 := segment_subset_edgeSet_self poly (prevVertex v)
            rw [nextVertex_prevVertex] at h1
            exact h1.trans (edgeSet_subset_polyRegion poly (prevVertex v))
          exact (edge_covering_endpoints_obs hseg_sub).mpr
            ⟨by simpa [w] using hsees_gw, hsees⟩ _ (hseg1 t ht)
      obtain ⟨t_w, ht_w, hcov_vw, hedge_vw⟩ := hstep_arc
      by_cases hw_ref : IsReflexVertex poly w
      · -- `w` is reflex: `g` lies on `edgeExtensionSeg poly w dir`!
        right
        refine ⟨w, dir, hw_ref, ?_, ?_, min t_v t_w, max t_v t_w, le_trans (min_le_left _ _)
          (le_max_left _ _), ⟨min_le_left _ _, le_max_left _ _⟩, hcov_vw, hedge_vw⟩
        · have hu_eq : (if dir then poly (prevVertex w) else poly (nextVertex w)) = poly v := by
            cases dir <;> simp [w]
          refine mem_edgeExtensionSeg_of_pos_smul hs w dir hsees_gw.symm
            (t := (1 - s) / s) (div_nonneg (by linarith) hs_pos.le) ?_
          rw [hu_eq, hvec', smul_smul, div_mul_cancel₀ _ hs_pos.ne', ← hgw_eq]; abel
        · have hu_eq : (if dir then poly (prevVertex w) else poly (nextVertex w)) = poly v := by
            cases dir <;> simp [w]
          rw [hu_eq, hvec', cross_smul_right, cross_self, mul_zero]
      · -- `w` is non-reflex: by `nonReflex_notMem_openSegment_sees_unless_collinear`, the next edge
        -- from `w` is also collinear with `g - poly w` and must point toward `g`!
        have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsees w hw_ref
          hw_open
        set w2 := if dir then nextVertex w else prevVertex w
        have hcol_w2 : orient g (poly v) (poly w2) = 0 := by
          cases dir with
          | true => simpa [w2] using hcol.2
          | false => simpa [w2] using hcol.1
        have hdir_pos : ∃ s₂ : ℝ, 0 < s₂ ∧ poly w2 - poly w = s₂ • (g - poly w) := by
          -- `poly w2 - poly w` is parallel to `g - poly v` (and hence to `g - poly w`), and
          -- cannot point backward toward `poly v` (that would overlap edge `(v, w)`!).
          have hgv_ne : g - poly v ≠ 0 := sub_ne_zero.mpr (hg_nv v)
          have hgw_ne : g - poly w ≠ 0 := sub_ne_zero.mpr (hg_nv w)
          have hcr0 : cross (g - poly w) (poly w2 - poly w) = 0 := by
            have h0w : orient g (poly v) (poly w) = 0 := by
              simp only [orient_eq_cross]
              have : poly w - g = (-(1 - s)) • (g - poly v) := by
                rw [← neg_sub g (poly w), hgw_eq]; module
              have hvg : poly v - g = -(g - poly v) := by abel
              rw [hvg, this, cross_neg_left, cross_smul_right, cross_self, mul_zero, neg_zero]
            have hsub : poly w2 - poly w = (poly w2 - g) - (poly w - g) := by abel
            have hvg : poly v - g = -(g - poly v) := by abel
            have h0 : cross (g - poly v) (poly w2 - poly w) = 0 := by
              simp only [orient_eq_cross] at hcol_w2 h0w
              rw [hvg, cross_neg_left, neg_eq_zero] at hcol_w2 h0w
              rw [hsub, cross_sub_right, hcol_w2, h0w, sub_zero]
            rw [hgw_eq, cross_smul_left, h0, mul_zero]
          have hcol_vec : ∃ t : ℝ, poly w2 - poly w = t • (g - poly w) :=
            exists_smul_of_cross_eq_zero hgw_ne hcr0
          obtain ⟨t, ht⟩ := hcol_vec
          have ht_ne : t ≠ 0 := by
            intro h0; rw [h0, zero_smul] at ht
            have hne : poly w2 ≠ poly w := by
              cases dir with
              | true => exact (hs.hasNondegenerateEdges w).symm
              | false =>
                have hnd := hs.hasNondegenerateEdges (prevVertex w)
                change poly (prevVertex w) ≠ poly (nextVertex (prevVertex w)) at hnd
                rw [nextVertex_prevVertex] at hnd; exact hnd
            exact hne (sub_eq_zero.mp ht)
          refine ⟨t, lt_of_le_of_ne ?_ ht_ne.symm, ht⟩
          by_contra hneg; push Not at hneg
          -- If `t < 0`, the two incident edges at `w` overlap in a non-degenerate segment,
          -- contradicting `poly.IsSimple ℝ`!
          set e1 := if dir then v else prevVertex v
          set e2 := if dir then w else prevVertex w
          have he12 : e1 ≠ e2 := by
            cases dir with
            | true =>
              dsimp only [e1, e2, w]; simp only [↓reduceIte]
              intro h; exact (hs.hasNondegenerateEdges v) (congrArg poly h)
            | false =>
              dsimp only [e1, e2, w]; simp only [Bool.false_eq_true, ↓reduceIte]
              intro h
              have h1 := congrArg nextVertex h
              rw [nextVertex_prevVertex, nextVertex_prevVertex] at h1
              have hnd := hs.hasNondegenerateEdges (prevVertex v)
              change poly (prevVertex v) ≠ poly (nextVertex (prevVertex v)) at hnd
              rw [nextVertex_prevVertex] at hnd; exact hnd (by rw [← h1])
          set μ := min (s / (2 * (1 - s))) ((-t) / 2)
          have hμ_pos : 0 < μ := lt_min (div_pos hs_pos (by linarith)) (by linarith)
          set z := poly w - μ • (g - poly w)
          have hz_ne : z ≠ poly w := by
            intro h
            have h1 : (-μ) • (g - poly w) = 0 := by
              have hsub : z - poly w = 0 := sub_eq_zero.mpr h
              dsimp only [z] at hsub
              rw [neg_smul, ← hsub]; abel
            rcases smul_eq_zero.mp h1 with h2 | h2
            · linarith
            · exact hgw_ne h2
          have hz_e1 : z ∈ poly.edgeSet ℝ e1 := by
            rw [Polygon.edgeSet_eq_image_edgePath]
            have hμ1 : μ * (1 - s) / s ≤ 1 / 2 := by
              have h1 : μ ≤ s / (2 * (1 - s)) := min_le_left _ _
              have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - s by linarith)
              have h3 : s / (2 * (1 - s)) * (1 - s) = s / 2 := by
                field_simp [(by linarith : 1 - s ≠ 0)]
              rw [div_le_iff₀ hs_pos]; linarith
            cases dir with
            | true =>
              dsimp only [e1, w] at hvec' hgw_eq z ⊢; simp only [↓reduceIte] at hvec' hgw_eq z ⊢
              refine ⟨1 - μ * (1 - s) / s, ⟨by linarith, by
                have : 0 < μ * (1 - s) / s := div_pos (mul_pos hμ_pos (by linarith)) hs_pos
                linarith⟩, ?_⟩
              have hl : poly.edgePath ℝ v (1 - μ * (1 - s) / s) =
                  poly (nextVertex v) - (μ * (1 - s) / s) • (poly (nextVertex v) - poly v) := by
                have := AffineMap.lineMap_apply_module (poly v) (poly (nextVertex v))
                  (1 - μ * (1 - s) / s)
                change poly.edgePath ℝ v _ = _ at this; rw [this]; module
              dsimp only
              rw [hl, hvec', smul_smul, div_mul_cancel₀ _ hs_pos.ne', ← smul_smul, ← hgw_eq]
              simp [z, w]
            | false =>
              dsimp only [e1, w] at hvec' hgw_eq z ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hvec' hgw_eq z ⊢
              refine ⟨μ * (1 - s) / s, ⟨div_nonneg (mul_nonneg hμ_pos.le (by linarith)) hs_pos.le,
                by linarith⟩, ?_⟩
              have hl : poly.edgePath ℝ (prevVertex v) (μ * (1 - s) / s) =
                  poly (prevVertex v) - (μ * (1 - s) / s) • (poly (prevVertex v) - poly v) := by
                have := AffineMap.lineMap_apply_module (poly (prevVertex v))
                  (poly (nextVertex (prevVertex v))) (μ * (1 - s) / s)
                change poly.edgePath ℝ (prevVertex v) _ = _ at this
                rw [nextVertex_prevVertex] at this; rw [this]; module
              dsimp only
              rw [hl, hvec', smul_smul, div_mul_cancel₀ _ hs_pos.ne', ← smul_smul, ← hgw_eq]
              simp [z, w]
          have hz_e2 : z ∈ poly.edgeSet ℝ e2 := by
            rw [Polygon.edgeSet_eq_image_edgePath]
            have hμ2 : μ / (-t) ≤ 1 / 2 := by
              have h1 : μ ≤ (-t) / 2 := min_le_right _ _
              rw [div_le_iff₀ (by linarith)]; linarith
            cases dir with
            | true =>
              dsimp only [e2, w2] at ht z ⊢; simp only [↓reduceIte] at ht z ⊢
              refine ⟨μ / (-t), ⟨div_nonneg hμ_pos.le (by linarith), by linarith⟩, ?_⟩
              have hl : poly.edgePath ℝ w (μ / (-t)) =
                  poly w + (μ / (-t)) • (poly (nextVertex w) - poly w) := by
                have := AffineMap.lineMap_apply_module (poly w) (poly (nextVertex w)) (μ / (-t))
                change poly.edgePath ℝ w _ = _ at this; rw [this]; module
              dsimp only
              rw [hl, ht, smul_smul]
              have hdiv : μ / (-t) * t = -μ := by field_simp [ht_ne]
              rw [hdiv]; module
            | false =>
              dsimp only [e2, w2] at ht z ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at ht z ⊢
              refine ⟨1 - μ / (-t), ⟨by linarith, by
                have : 0 < μ / (-t) := div_pos hμ_pos (by linarith); linarith⟩, ?_⟩
              have hl : poly.edgePath ℝ (prevVertex w) (1 - μ / (-t)) =
                  poly w + (μ / (-t)) • (poly (prevVertex w) - poly w) := by
                have := AffineMap.lineMap_apply_module (poly (prevVertex w))
                  (poly (nextVertex (prevVertex w))) (1 - μ / (-t))
                change poly.edgePath ℝ (prevVertex w) _ = _ at this
                rw [nextVertex_prevVertex] at this; rw [this]; module
              dsimp only
              rw [hl, ht, smul_smul]
              have hdiv : μ / (-t) * t = -μ := by field_simp [ht_ne]
              rw [hdiv]; module
          rcases hs.eq_vertex_of_mem_edgeSet he12 hz_e1 hz_e2 with ⟨_, hzv⟩ | ⟨_, hzv⟩
          · -- `z = poly e2`
            cases dir with
            | true =>
              dsimp only [e2] at hzv; simp only [↓reduceIte] at hzv; exact hz_ne hzv
            | false =>
              dsimp only [e2, w2] at ht hzv; simp only [Bool.false_eq_true, ↓reduceIte] at ht hzv
              have h0 : (t + μ) • (g - poly w) = 0 := by
                have h1 : z - poly w = (-μ) • (g - poly w) := by dsimp only [z]; module
                rw [hzv] at h1
                have h2 : (t + μ) • (g - poly w) =
                    (poly (prevVertex w) - poly w) - (poly (prevVertex w) - poly w) := by
                  rw [add_smul, ← ht, show μ • (g - poly w) = -(poly (prevVertex w) - poly w) by
                    rw [h1]; module]; abel
                rw [h2, sub_self]
              rcases smul_eq_zero.mp h0 with htm | hgw0
              · linarith [min_le_right (s / (2 * (1 - s))) ((-t) / 2)]
              · exact hgw_ne hgw0
          · -- `z = poly e1`
            cases dir with
            | true =>
              dsimp only [e1] at hzv; simp only [↓reduceIte] at hzv
              have h0 : (s - μ * (1 - s)) • (g - poly v) = 0 := by
                have h1 : poly w - z = (μ * (1 - s)) • (g - poly v) := by
                  dsimp only [z]; rw [hgw_eq]; module
                rw [hzv, hvec'] at h1
                rw [sub_smul, h1, sub_self]
              rcases smul_eq_zero.mp h0 with hsm | hgv0
              · have hle : μ ≤ s / (2 * (1 - s)) := min_le_left _ _
                have hmul : μ * (1 - s) ≤ s / (2 * (1 - s)) * (1 - s) :=
                  mul_le_mul_of_nonneg_right hle (by linarith)
                have hsimp : s / (2 * (1 - s)) * (1 - s) = s / 2 := by
                  field_simp [(by linarith : 1 - s ≠ 0)]
                linarith
              · exact hgv_ne hgv0
            | false =>
              dsimp only [e1, w] at hzv; simp only [Bool.false_eq_true, ↓reduceIte] at hzv
              exact hz_ne hzv
        -- Recurse on `w` (which strictly decreases the cardinality of closer vertices!).
        have hgw_norm : ‖g - poly w‖ < ‖g - poly v‖ := by
          rw [hgw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have : 0 < ‖g - poly v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hg_nv v))
          nlinarith
        have hss : (Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly w‖) ⊂
            (Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly v‖) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact lt_trans hj hgw_norm
          · have hw_in : w ∈ Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly v‖ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw_norm⟩
            rw [← heq] at hw_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_in
            exact lt_irrefl _ hw_in
        have hcard_w : (Finset.univ.filter fun j : Fin n => ‖g - poly j‖ < ‖g - poly w‖).card ≤
            cnt := by
          have := Finset.card_lt_card hss; omega
        have hrec := ih w dir t_w hcard_w ht_w hsees_gw (by cases dir <;> simpa [w2] using hdir_pos)
        have hscale : ∀ z : ℂ, cross (g - poly w) z = 0 → cross (g - poly v) z = 0 := fun z hz => by
          rw [hgw_eq, cross_smul_left] at hz
          exact (mul_eq_zero.mp hz).resolve_left (by linarith)
        rcases hrec with ⟨i, hgi, hcr⟩ | ⟨r, dir', href, hgr, hcr, a, b, hab, htw_in, hcov_ab,
          he_ab⟩
        · exact Or.inl ⟨i, hgi, hscale _ hcr⟩
        · refine Or.inr ⟨r, dir', href, hgr, hscale _ hcr, min t_v a, max t_v b,
            le_trans (min_le_left _ _) (le_max_left _ _),
            ⟨min_le_left _ _, le_max_left _ _⟩, fun t ht =>
              (mem_Icc_min_max_union htw_in ht).elim (hcov_ab t) (hcov_vw t),
            he_ab.trans (fun z hz => ?_)⟩
          rw [mem_boundaryArc_iff] at hz ⊢
          obtain ⟨t, ht, rfl⟩ := hz
          exact ⟨t, ⟨le_trans (min_le_right _ _) ht.1, le_trans ht.2 (le_max_right _ _)⟩, rfl⟩

/-- Walking from a vertex `v` along a collinear chain of polygon edges inside `segment ℝ g (poly v)`
toward a non-vertex point `g`: corollary of `collinear_chain_to_edge_or_extension_arc`. -/
theorem collinear_chain_to_edge_or_extension {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i) :
    ∀ (v : Fin n) (dir : Bool),
      Sees poly g (poly v) →
      (∃ s : ℝ, 0 < s ∧ (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
        s • (g - poly v)) →
      (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧
        cross (g - poly v) (poly (nextVertex i) - poly i) = 0) ∨
      (∃ r : Fin n, ∃ dir' : Bool, IsReflexVertex poly r ∧ g ∈ edgeExtensionSeg poly r dir' ∧
        cross (g - poly v) (poly r - if dir' then poly (prevVertex r) else poly (nextVertex r)) =
          0) := by
  intro v dir hsees hray
  rcases collinear_chain_to_edge_or_extension_arc hs hccw hg_nv v dir (v.val : ℝ)
      (poly.boundaryParam_natCast v) hsees hray with h | ⟨r, dir', href, hgr, hcr, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, dir', href, hgr, hcr⟩

/-- Two edges of a simple polygon incident to a vertex `v` cannot point along the exact same open
ray from `poly v`. -/
theorem adjacent_edges_not_same_ray {n : ℕ} {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (v : Fin n) {d : ℂ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h1 : poly (prevVertex v) - poly v = s₁ • d)
    (h2 : poly (nextVertex v) - poly v = s₂ • d) : False := by
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, smul_zero] at h2
    exact (hs.hasNondegenerateEdges v) (sub_eq_zero.mp h2).symm
  have he12 : prevVertex v ≠ v := by
    intro h
    have hnd := hs.hasNondegenerateEdges (prevVertex v)
    change poly (prevVertex v) ≠ poly (nextVertex (prevVertex v)) at hnd
    rw [nextVertex_prevVertex, h] at hnd; exact hnd rfl
  set μ := min (s₁ / 2) (s₂ / 2)
  have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
  set z := poly v + μ • d
  have hz_ne : z ≠ poly v := by
    intro h
    have h0 : μ • d = 0 := by
      dsimp only [z] at h
      rw [← add_sub_cancel_left (poly v) (μ • d), h, sub_self]
    rcases smul_eq_zero.mp h0 with hμ0 | hd0
    · linarith
    · exact hd_ne hd0
  have hz_e1 : z ∈ poly.edgeSet ℝ (prevVertex v) := by
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hle : μ / s₁ ≤ 1 / 2 := (div_le_iff₀ hs₁).mpr (by linarith [min_le_left (s₁ / 2) (s₂ / 2)])
    refine ⟨1 - μ / s₁, ⟨by linarith, by linarith [div_pos hμ_pos hs₁]⟩, ?_⟩
    have hl : poly.edgePath ℝ (prevVertex v) (1 - μ / s₁) =
        poly v + (μ / s₁) • (poly (prevVertex v) - poly v) := by
      have := AffineMap.lineMap_apply_module (poly (prevVertex v))
        (poly (nextVertex (prevVertex v))) (1 - μ / s₁)
      change poly.edgePath ℝ (prevVertex v) _ = _ at this
      rw [nextVertex_prevVertex] at this; rw [this]; module
    rw [hl, h1, smul_smul, div_mul_cancel₀ _ hs₁.ne']
  have hz_e2 : z ∈ poly.edgeSet ℝ v := by
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hle : μ / s₂ ≤ 1 / 2 :=
      (div_le_iff₀ hs₂).mpr (by linarith [min_le_right (s₁ / 2) (s₂ / 2)])
    refine ⟨μ / s₂, ⟨div_nonneg hμ_pos.le hs₂.le, by linarith⟩, ?_⟩
    have hl : poly.edgePath ℝ v (μ / s₂) = poly v + (μ / s₂) • (poly (nextVertex v) - poly v) := by
      have := AffineMap.lineMap_apply_module (poly v) (poly (nextVertex v)) (μ / s₂)
      change poly.edgePath ℝ v _ = _ at this; rw [this]; module
    rw [hl, h2, smul_smul, div_mul_cancel₀ _ hs₂.ne']
  rcases hs.eq_vertex_of_mem_edgeSet he12 hz_e1 hz_e2 with ⟨_, hzv⟩ | ⟨_, hzv⟩
  · exact hz_ne hzv
  · have hne_prev : z ≠ poly (prevVertex v) := by
      intro h
      have h0 : (μ - s₁) • d = 0 := by
        have hsub : z - poly v = s₁ • d := h ▸ h1
        dsimp only [z] at hsub
        rw [add_sub_cancel_left] at hsub
        rw [sub_smul, hsub, sub_self]
      rcases smul_eq_zero.mp h0 with hms | hd0
      · linarith [min_le_left (s₁ / 2) (s₂ / 2)]
      · exact hd_ne hd0
    exact hne_prev hzv

/-- Strengthened version of `reflex_openSegment_blocks_one_side` that also reports which closed
halfplane of `x - g` contains both edges incident to `r` (the blocked side). -/
theorem reflex_openSegment_blocks_ext_side {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x : ℂ} (hsees : Sees poly g x) (hgx : g ≠ x)
    {r : Fin n} (href : IsReflexVertex poly r) (hr : poly r ∈ openSegment ℝ g x) :
    (0 ≤ cross (x - g) (poly (prevVertex r) - poly r) ∧
      0 ≤ cross (x - g) (poly (nextVertex r) - poly r) ∧
      ∀ w : ℂ, 0 < cross (x - g) w →
        ¬ (∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • w))) ∨
    (cross (x - g) (poly (prevVertex r) - poly r) ≤ 0 ∧
      cross (x - g) (poly (nextVertex r) - poly r) ≤ 0 ∧
      ∀ w : ℂ, cross (x - g) w < 0 →
        ¬ (∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • w))) := by
  obtain ⟨ρ, hρ, hcone_r⟩ := exists_ball_reflex_vertex_cone hs hccw r href
  have hdic := reflex_openSegment_halfplane_dichotomy hs hccw hsees r href hr
  obtain ⟨α, β, hα, hβ, hαβ, hr_eq⟩ := hr
  set d₁ := poly r - poly (prevVertex r)
  set d₂ := poly (nextVertex r) - poly r
  have hd₁₂ : cross d₁ d₂ < 0 := by simpa [isReflexVertex_iff, d₁, d₂] using href
  set wExt := (-d₁) + d₂
  have hw1 : cross d₁ wExt < 0 := by
    dsimp only [wExt]; rw [cross_add_right, cross_neg_right, cross_self, neg_zero, zero_add]
    exact hd₁₂
  have hw2 : cross d₂ wExt < 0 := by
    dsimp only [wExt]; rw [cross_add_right, cross_neg_right, cross_self, add_zero,
      cross_antisymm d₂ d₁, neg_neg]
    exact hd₁₂
  have hw_cr_ne : cross (x - g) wExt ≠ 0 := by
    intro h0
    have hu_ne : x - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgx)
    have hcol : ∃ lam : ℝ, wExt = lam • (x - g) :=
      exists_smul_of_cross_eq_zero hu_ne h0
    obtain ⟨lam, hlam⟩ := hcol
    have hlam_ne : lam ≠ 0 := fun h0 => by
      rw [hlam, h0, zero_smul, cross_zero_right] at hw1; linarith
    rcases hdic with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have h1 : 0 ≤ cross d₁ (x - g) := by
        have : poly (prevVertex r) - poly r = -d₁ := by dsimp only [d₁]; abel
        rw [this, cross_neg_right, cross_antisymm (x - g) d₁, neg_neg] at hp1; exact hp1
      have h2 : cross d₂ (x - g) ≤ 0 := by have := cross_antisymm (x - g) d₂; linarith
      rw [hlam, cross_smul_right] at hw1 hw2
      rcases lt_or_gt_of_ne hlam_ne with hneg | hpos <;> nlinarith
    · have h1 : cross d₁ (x - g) ≤ 0 := by
        have : poly (prevVertex r) - poly r = -d₁ := by dsimp only [d₁]; abel
        rw [this, cross_neg_right, cross_antisymm (x - g) d₁, neg_neg] at hp1; exact hp1
      have h2 : 0 ≤ cross d₂ (x - g) := by have := cross_antisymm (x - g) d₂; linarith
      rw [hlam, cross_smul_right] at hw1 hw2
      rcases lt_or_gt_of_ne hlam_ne with hneg | hpos <;> nlinarith
  have hshoot : ∀ w : ℂ, 0 < cross (x - g) wExt * cross (x - g) w →
      ¬ (∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • w)) := by
    rintro w hsame ⟨η₀, hη₀, hsee_w⟩
    have hc_w_pos : 0 < cross (x - g) w / cross (x - g) wExt := by
      rcases lt_or_gt_of_ne hw_cr_ne with h | h
      · exact div_pos_of_neg_of_neg (by nlinarith) h
      · exact div_pos (by nlinarith) h
    set cw := cross (x - g) w / cross (x - g) wExt
    set cu := cross w wExt / cross (x - g) wExt
    have hdecomp : w = cu • (x - g) + cw • wExt := by
      have h1 : cross (x - g) wExt • w =
          cross w wExt • (x - g) + cross (x - g) w • wExt := by
        apply Complex.ext <;>
        · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
            smul_eq_mul, cross_eq_re_im]; ring
      have h2 := congrArg ((cross (x - g) wExt)⁻¹ • ·) h1
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hw_cr_ne, one_smul, inv_mul_eq_div] at h2
      exact h2
    set η := min (η₀ / 2)
      (min (min α β / (2 * (|cu| + 1))) (ρ / (2 * (cw * ‖wExt‖ + 1))))
    have hη_pos : 0 < η :=
      lt_min (by positivity)
        (lt_min (div_pos (lt_min hα hβ) (by positivity)) (div_pos hρ (by positivity)))
    have hη_lt : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_cu : |η * cu| < min α β / 2 := by
      rw [abs_mul, abs_of_pos hη_pos]
      have h1 : η ≤ min α β / (2 * (|cu| + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ |cu| + 1 by positivity)
      have h3 : min α β / (2 * (|cu| + 1)) * (|cu| + 1) = min α β / 2 := by
        field_simp [(show (|cu| + 1 : ℝ) ≠ 0 by positivity)]
      nlinarith [abs_nonneg cu]
    have hden_pos : 0 < 1 + η * cu := by
      have := neg_abs_le (η * cu)
      have : min α β ≤ 1 := le_trans (min_le_left _ _) (by linarith)
      linarith
    set t := β / (1 + η * cu)
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hβ.le hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      have := neg_abs_le (η * cu)
      have : min α β ≤ α := min_le_left _ _
      linarith
    have hz_seg : (1 - t) • g + t • (x + η • w) ∈ segment ℝ g (x + η • w) :=
      ⟨1 - t, t, sub_nonneg.mpr ht_Icc.2, ht_Icc.1, by ring, rfl⟩
    have hz_eq : (1 - t) • g + t • (x + η • w) = poly r + (t * η * cw) • wExt := by
      rw [hdecomp, ← hr_eq]
      have ht_eq : t * (1 + η * cu) = β := div_mul_cancel₀ _ hden_pos.ne'
      have hcoef : t + t * (η * cu) = β := by linarith
      have hcoef2 : 1 - t - t * (η * cu) = α := by linarith
      have h1 : (1 - t) • g + t • (x + η • (cu • (x - g) + cw • wExt)) - (α • g + β • x) =
          (t * η * cw) • wExt := by
        calc (1 - t) • g + t • (x + η • (cu • (x - g) + cw • wExt)) - (α • g + β • x)
            = (1 - t - t * (η * cu) - α) • g + (t + t * (η * cu) - β) • x +
              (t * η * cw) • wExt := by module
          _ = (t * η * cw) • wExt := by rw [hcoef, hcoef2, sub_self, sub_self, zero_smul,
              zero_smul, zero_add, zero_add]
      rw [← h1]; abel
    have hz_mem : poly r + (t * η * cw) • wExt ∈ polyRegion poly :=
      hz_eq ▸ (hsee_w η ⟨hη_pos, hη_lt⟩).segment_subset hz_seg
    have htηcw : 0 < t * η * cw := mul_pos (mul_pos (div_pos hβ hden_pos) hη_pos) hc_w_pos
    have hz_ball : poly r + (t * η * cw) • wExt ∈ Metric.ball (poly r) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos htηcw]
      have h1 : η ≤ ρ / (2 * (cw * ‖wExt‖ + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ cw * ‖wExt‖ + 1 by positivity)
      have h3 : ρ / (2 * (cw * ‖wExt‖ + 1)) * (cw * ‖wExt‖ + 1) = ρ / 2 := by
        field_simp [(show (cw * ‖wExt‖ + 1 : ℝ) ≠ 0 by positivity)]
      have ht1 : t ≤ 1 := ht_Icc.2
      have h4 : t * η * cw * ‖wExt‖ ≤ 1 * (η * (cw * ‖wExt‖)) := by
        have : 0 ≤ η * (cw * ‖wExt‖) := by positivity
        nlinarith
      nlinarith [mul_pos hη_pos (show 0 < 1 by norm_num)]
    exact (hcone_r _ hz_ball).1
      ⟨by rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg htηcw hw1,
       by rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg htηcw hw2⟩
      hz_mem
  have hw_sum : cross (x - g) wExt =
      cross (x - g) (poly (prevVertex r) - poly r) +
        cross (x - g) (poly (nextVertex r) - poly r) := by
    have : wExt = (poly (prevVertex r) - poly r) + (poly (nextVertex r) - poly r) := by
      dsimp only [wExt, d₁, d₂]; abel
    rw [this, cross_add_right]
  rcases hdic with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hpos : 0 < cross (x - g) wExt :=
      lt_of_le_of_ne (by linarith) hw_cr_ne.symm
    exact Or.inl ⟨hp1, hp2, fun w hw => hshoot w (mul_pos hpos hw)⟩
  · have hneg : cross (x - g) wExt < 0 :=
      lt_of_le_of_ne (by linarith) hw_cr_ne
    exact Or.inr ⟨hp1, hp2, fun w hw => hshoot w (mul_pos_of_neg_of_neg hneg hw)⟩

/-- When a reflex vertex `poly r` lies on `openSegment ℝ g x` for a visible pair `Sees poly g x`,
`r` blocks visibility from `g` to arbitrarily small perturbations of `x` on one entire open
halfplane of `x - g`. -/
theorem reflex_openSegment_blocks_one_side {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x : ℂ} (hsees : Sees poly g x) (hgx : g ≠ x)
    {r : Fin n} (href : IsReflexVertex poly r) (hr : poly r ∈ openSegment ℝ g x) :
    (∀ w : ℂ, 0 < cross (x - g) w →
      ¬ (∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • w))) ∨
    (∀ w : ℂ, cross (x - g) w < 0 →
      ¬ (∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • w))) := by
  rcases reflex_openSegment_blocks_ext_side hs hccw hsees hgx href hr with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **Strengthened interior-arc extension theorem**: suppose `g` is not a vertex of `poly`,
`x = poly.boundaryParam t₀` is an interior point of an arc seen by `g` (i.e. `g` sees
`poly.boundaryParam t` for all `t ∈ Ioo (t₀ - δ) (t₀ + δ)`), and `g ≠ x`. If a reflex vertex `r`
lies on `openSegment ℝ g x`, then either `g` lies on a polygon edge parallel to `x - g`, or `g`
lies on an `edgeExtensionSeg poly r' dir'` parallel to `x - g` whose corresponding polygon edge is
connected to `t₀` by a visible boundary arc. -/
theorem on_edge_or_edgeExtension_of_interior_arc_reflex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {t₀ δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Sees poly g (poly.boundaryParam t))
    (hgx : g ≠ poly.boundaryParam t₀)
    {r : Fin n} (href : IsReflexVertex poly r)
    (hr : poly r ∈ openSegment ℝ g (poly.boundaryParam t₀)) :
    (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧
      cross (poly.boundaryParam t₀ - g) (poly (nextVertex i) - poly i) = 0) ∨
    (∃ r' : Fin n, ∃ dir' : Bool, IsReflexVertex poly r' ∧
      g ∈ edgeExtensionSeg poly r' dir' ∧
      cross (poly.boundaryParam t₀ - g)
        (poly r' - if dir' then poly (prevVertex r') else poly (nextVertex r')) = 0 ∧
      ∃ a b : ℝ, a ≤ b ∧ t₀ ∈ Icc a b ∧
        (∀ t ∈ Icc a b, Sees poly g (poly.boundaryParam t)) ∧
        poly.edgeSet ℝ (if dir' then prevVertex r' else r') ⊆ boundaryArc poly a b) := by
  set x := poly.boundaryParam t₀
  have hsees : Sees poly g x := hcov t₀ ⟨by linarith, by linarith⟩
  have hchain_wrap : ∀ (v : Fin n) (dir : Bool) (t_v : ℝ),
      poly.boundaryParam t_v = poly v → Sees poly g (poly v) →
      cross (x - g) (g - poly v) = 0 →
      (∃ s : ℝ, 0 < s ∧ (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
        s • (g - poly v)) →
      (∀ t ∈ Icc (min t₀ t_v) (max t₀ t_v), Sees poly g (poly.boundaryParam t)) →
      (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧ cross (x - g) (poly (nextVertex i) - poly i) = 0) ∨
      (∃ r' : Fin n, ∃ dir' : Bool, IsReflexVertex poly r' ∧
        g ∈ edgeExtensionSeg poly r' dir' ∧
        cross (x - g)
          (poly r' - if dir' then poly (prevVertex r') else poly (nextVertex r')) = 0 ∧
        ∃ a b : ℝ, a ≤ b ∧ t₀ ∈ Icc a b ∧
          (∀ t ∈ Icc a b, Sees poly g (poly.boundaryParam t)) ∧
          poly.edgeSet ℝ (if dir' then prevVertex r' else r') ⊆ boundaryArc poly a b) := by
    intro v dir t_v ht_v hsees_v hcol_gv hpos_dir hcov_bridge
    have hgv_ne : g - poly v ≠ 0 := sub_ne_zero.mpr (hg_nv v)
    have hpar_transfer : ∀ w : ℂ, cross (g - poly v) w = 0 → cross (x - g) w = 0 := fun w hw => by
      by_cases hre : (g - poly v).re ≠ 0
      · apply mul_left_cancel₀ hre
        simp only [cross_eq_re_im] at hw hcol_gv ⊢; rw [mul_zero]
        linear_combination (x - g).re * hw + w.re * hcol_gv
      · push Not at hre
        have him : (g - poly v).im ≠ 0 := fun him => hgv_ne (Complex.ext hre him)
        apply mul_left_cancel₀ him
        simp only [cross_eq_re_im] at hw hcol_gv ⊢; rw [mul_zero]
        linear_combination (x - g).im * hw + w.im * hcol_gv
    rcases collinear_chain_to_edge_or_extension_arc hs hccw hg_nv v dir t_v ht_v hsees_v hpos_dir
        with ⟨i, hgi, hcr⟩ | ⟨r', dir', href', hgr', hcr, a, b, _, htv_in, hcov_ab, he_ab⟩
    · exact Or.inl ⟨i, hgi, hpar_transfer _ hcr⟩
    · refine Or.inr ⟨r', dir', href', hgr', hpar_transfer _ hcr, min t₀ a, max t₀ b,
        le_trans (min_le_left _ _) (le_max_left _ _), ⟨min_le_left _ _, le_max_left _ _⟩,
        fun t ht => (mem_Icc_min_max_union htv_in ht).elim (hcov_ab t) (hcov_bridge t),
        he_ab.trans (fun z hz => ?_)⟩
      rw [mem_boundaryArc_iff] at hz ⊢
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨t, ⟨le_trans (min_le_right _ _) ht.1, le_trans ht.2 (le_max_right _ _)⟩, rfl⟩
  have hcol_scalar : ∀ {a b : ℂ}, a ≠ 0 → cross a b = 0 → ∃ s : ℝ, b = s • a :=
    fun ha h0 => exists_smul_of_cross_eq_zero ha h0
  -- Case 1: `x = poly v` is a vertex of `poly` (reflex or non-reflex).
  by_cases hx_v : ∃ v : Fin n, x = poly v
  · obtain ⟨v, hxv⟩ := hx_v
    obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp
      ((poly.boundaryParam_natCast v).trans hxv.symm)
    have hprev_eq : ∀ η ∈ Icc (0 : ℝ) 1,
        poly.boundaryParam (t₀ - η) = poly.edgePath ℝ (prevVertex v) (1 - η) := fun η hη => by
      obtain ⟨hprev, _, _⟩ := boundaryParam_sub_one_of_eq_vertex hs hxv
      obtain ⟨c', hc'⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp
        ((poly.boundaryParam_natCast (prevVertex v)).trans hprev.symm)
      rw [show t₀ - η = (((prevVertex v).val : ℝ) + (1 - η)) + (c' : ℝ) * (n : ℝ) by linarith,
        boundaryParam_add_int_period, poly.boundaryParam_natCast_add (prevVertex v)
          ⟨by linarith [hη.2], by linarith [hη.1]⟩]
    have hsee_prev : ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
        Sees poly g (x + η • (poly (prevVertex v) - poly v)) := by
      refine ⟨min δ 1, lt_min hδ one_pos, fun η hη => ?_⟩
      have ht_in : t₀ - η ∈ Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨by linarith [hη.2, min_le_left δ 1], by linarith [hη.1]⟩
      have hbp : poly.boundaryParam (t₀ - η) = x + η • (poly (prevVertex v) - poly v) := by
        rw [hprev_eq η ⟨hη.1.le, le_trans hη.2.le (min_le_right δ 1)⟩, hxv]
        have hl : poly.edgePath ℝ (prevVertex v) (1 - η) =
            (1 - (1 - η)) • poly (prevVertex v) + (1 - η) • poly v := by
          have := AffineMap.lineMap_apply_module (poly (prevVertex v))
            (poly (nextVertex (prevVertex v))) (1 - η)
          change poly.edgePath ℝ (prevVertex v) (1 - η) = _ at this
          rwa [nextVertex_prevVertex] at this
        rw [hl]; module
      exact hbp ▸ hcov (t₀ - η) ht_in
    have hsee_next : ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
        Sees poly g (x + η • (poly (nextVertex v) - poly v)) := by
      refine ⟨min δ 1, lt_min hδ one_pos, fun η hη => ?_⟩
      have ht_in : t₀ + η ∈ Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨by linarith [hη.1], by linarith [hη.2, min_le_left δ 1]⟩
      have hηI : η ∈ Icc (0 : ℝ) 1 := ⟨hη.1.le, le_trans hη.2.le (min_le_right δ 1)⟩
      have hbp : poly.boundaryParam (t₀ + η) = x + η • (poly (nextVertex v) - poly v) := by
        rw [show t₀ + η = ((v.val : ℝ) + η) + (c : ℝ) * (n : ℝ) by linarith,
          boundaryParam_add_int_period, poly.boundaryParam_natCast_add v hηI, hxv]
        have hl : poly.edgePath ℝ v η = (1 - η) • poly v + η • poly (nextVertex v) :=
          AffineMap.lineMap_apply_module _ _ _
        rw [hl]; module
      exact hbp ▸ hcov (t₀ + η) ht_in
    set d₁v := poly v - poly (prevVertex v)
    set d₂v := poly (nextVertex v) - poly v
    have hgv_cone : 0 ≤ cross d₁v (g - poly v) ∧ 0 ≤ cross d₂v (g - poly v) := by
      set η := min (δ / 2) (1 / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
      have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hη_ltδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      constructor
      · have hsee1 : Sees poly g (poly.boundaryParam (((prevVertex v).val : ℝ) + (1 - η))) := by
          rw [poly.boundaryParam_natCast_add (prevVertex v) ⟨by linarith, by linarith⟩,
            ← hprev_eq η ⟨hη_pos.le, hη_lt1.le⟩]
          exact hcov (t₀ - η) ⟨by linarith, by linarith⟩
        have h1 := sees_edgeInterior_implies_cross_nonneg hs hccw (prevVertex v)
          ⟨by linarith, by linarith⟩ hsee1
        rw [nextVertex_prevVertex] at h1
        have hsub : g - poly (prevVertex v) = (g - poly v) + d₁v := by dsimp only [d₁v]; abel
        rw [hsub, cross_add_right, cross_self, add_zero] at h1; exact h1
      · have hsee2 : Sees poly g (poly.boundaryParam ((v.val : ℝ) + η)) := by
          have hbp : poly.boundaryParam (t₀ + η) = poly.boundaryParam ((v.val : ℝ) + η) := by
            rw [show t₀ + η = ((v.val : ℝ) + η) + (c : ℝ) * (n : ℝ) by linarith,
              boundaryParam_add_int_period]
          exact hbp ▸ hcov (t₀ + η) ⟨by linarith, by linarith⟩
        exact sees_edgeInterior_implies_cross_nonneg hs hccw v ⟨by linarith, by linarith⟩ hsee2
    have hcr1 : cross (x - g) (poly (prevVertex v) - poly v) = -cross d₁v (g - poly v) := by
      have h1 : x - g = -(g - poly v) := by rw [hxv]; abel
      have h2 : poly (prevVertex v) - poly v = -d₁v := by dsimp only [d₁v]; abel
      rw [h1, h2, cross_neg_left, cross_neg_right, neg_neg, cross_antisymm (g - poly v) d₁v]
    have hcr2 : cross (x - g) (poly (nextVertex v) - poly v) = cross d₂v (g - poly v) := by
      have h1 : x - g = -(g - poly v) := by rw [hxv]; abel
      rw [h1, cross_neg_left, cross_antisymm (g - poly v) d₂v, neg_neg]
    have hgv_ne : g - poly v ≠ 0 := sub_ne_zero.mpr (hg_nv v)
    have hcol_xg_gv : cross (x - g) (g - poly v) = 0 := by
      have : x - g = -(g - poly v) := by rw [hxv]; abel
      rw [this, cross_neg_left, cross_self, neg_zero]
    have hd₁v_ne : d₁v ≠ 0 := by
      have hnd := hs.hasNondegenerateEdges (prevVertex v)
      change poly (prevVertex v) ≠ poly (nextVertex (prevVertex v)) at hnd
      rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
    have hd₂v_ne : d₂v ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges v).symm
    have hcov_t0 : ∀ t ∈ Icc (min t₀ t₀) (max t₀ t₀), Sees poly g (poly.boundaryParam t) := by
      intro t ht; rw [min_self, max_self] at ht
      have : t = t₀ := le_antisymm ht.2 ht.1
      rw [this]; exact hsees
    rcases reflex_openSegment_blocks_one_side hs hccw hsees hgx href hr with hblk_pos | hblk_neg
    · have h0_d2 : cross d₂v (g - poly v) = 0 := by
        refine le_antisymm ?_ hgv_cone.2
        by_contra hpos; push Not at hpos
        exact hblk_pos _ (hcr2 ▸ hpos) hsee_next
      have h0_cr : cross (g - poly v) d₂v = 0 := by rw [cross_antisymm, h0_d2, neg_zero]
      obtain ⟨s, hs_eq⟩ := hcol_scalar hgv_ne h0_cr
      have hs_ne : s ≠ 0 := fun h0 => hd₂v_ne (by rw [hs_eq, h0, zero_smul])
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · by_cases hv_ref : IsReflexVertex poly v
        · -- `v` is reflex and `(v, nextVertex v)` extends straight back to `g`!
          right
          have hg_ext : g ∈ edgeExtensionSeg poly v false := by
            refine mem_edgeExtensionSeg_of_pos_smul hs v false (hxv ▸ hsees).symm
              (t := -1 / s) (div_nonneg_of_nonpos (by norm_num) hs_neg.le) ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : poly v - poly (nextVertex v) = -d₂v := by dsimp only [d₂v]; abel
            rw [h1, hs_eq, smul_neg, smul_smul]
            have hdiv : -1 / s * s = -1 := by field_simp [hs_ne]
            rw [hdiv, neg_one_smul, neg_neg]; abel
          have hcr_ext : cross (x - g) (poly v - poly (nextVertex v)) = 0 := by
            have h1 : poly v - poly (nextVertex v) = -d₂v := by dsimp only [d₂v]; abel
            rw [h1, hs_eq, cross_neg_right, cross_smul_right, hcol_xg_gv, mul_zero, neg_zero]
          have hsees_next : Sees poly g (poly (nextVertex v)) := by
            refine sees_iff.mpr fun z hz => ?_
            rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
            have hsub : g + t • (poly (nextVertex v) - g) =
                poly v + (1 - t * (1 - s)) • (g - poly v) := by
              have : poly (nextVertex v) = poly v + s • (g - poly v) := by
                dsimp only [d₂v] at hs_eq; rw [← hs_eq]; abel
              rw [this]; module
            rw [hsub]
            rcases le_or_gt (t * (1 - s)) 1 with hle | hgt
            · refine (hxv ▸ hsees).segment_subset ?_
              rw [segment_symm, segment_eq_image']
              exact ⟨1 - t * (1 - s), ⟨by linarith, by nlinarith [ht.1, hs_neg]⟩, rfl⟩
            · refine edgeSet_subset_polyRegion poly v ?_
              refine segment_subset_edgeSet_self poly v ?_
              rw [segment_eq_image']
              refine ⟨(t * (1 - s) - 1) / (-s), ⟨div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by nlinarith [ht.2, hs_neg])⟩, ?_⟩
              dsimp only
              change poly v + ((t * (1 - s) - 1) / -s) • d₂v = _
              rw [hs_eq, smul_smul]
              have hdiv : (t * (1 - s) - 1) / -s * s = 1 - t * (1 - s) := by
                field_simp [hs_ne]; ring
              rw [hdiv]
          obtain ⟨_, hseg1, hsub1⟩ := boundaryParam_add_one_of_eq_vertex hs hxv
          refine ⟨v, false, hv_ref, hg_ext, by simpa using hcr_ext, t₀, t₀ + 1, by linarith,
            ⟨le_rfl, by linarith⟩, fun t ht => ?_, by simpa using hsub1⟩
          have hseg_sub : segment ℝ (poly v) (poly (nextVertex v)) ⊆ polyRegion poly :=
            (segment_subset_edgeSet_self poly v).trans (edgeSet_subset_polyRegion poly v)
          exact (edge_covering_endpoints_obs hseg_sub).mpr ⟨hxv ▸ hsees, hsees_next⟩ _ (hseg1 t ht)
        · have hv_conv : 0 ≤ cross d₁v d₂v := by simpa [isReflexVertex_iff, d₁v, d₂v] using hv_ref
          have h0_d1 : cross d₁v (g - poly v) = 0 := by
            rw [hs_eq, cross_smul_right] at hv_conv
            nlinarith [hgv_cone.1]
          have h0_cr1 : cross (g - poly v) (poly (prevVertex v) - poly v) = 0 := by
            have : poly (prevVertex v) - poly v = -d₁v := by dsimp only [d₁v]; abel
            rw [this, cross_neg_right, cross_antisymm (g - poly v) d₁v, h0_d1, neg_zero, neg_zero]
          obtain ⟨s', hs'_eq⟩ := hcol_scalar hgv_ne h0_cr1
          have hs'_ne : s' ≠ 0 := fun h0 => hd₁v_ne (by
            have : poly (prevVertex v) - poly v = 0 := by rw [hs'_eq, h0, zero_smul]
            dsimp only [d₁v]; linear_combination -this)
          have hs'_pos : 0 < s' := by
            rcases lt_or_gt_of_ne hs'_ne with hs'_neg | hs'_pos
            · exfalso
              refine adjacent_edges_not_same_ray hs v (d := -(g - poly v))
                (by linarith : 0 < -s') (by linarith : 0 < -s) ?_ ?_
              · rw [hs'_eq]; module
              · rw [show poly (nextVertex v) - poly v = d₂v from rfl, hs_eq]; module
            · exact hs'_pos
          exact hchain_wrap v false t₀ hxv (hxv ▸ hsees) hcol_xg_gv
            ⟨s', hs'_pos, by simpa using hs'_eq⟩ hcov_t0
      · exact hchain_wrap v true t₀ hxv (hxv ▸ hsees) hcol_xg_gv
          ⟨s, hs_pos, by simpa using hs_eq⟩ hcov_t0
    · have h0_d1 : cross d₁v (g - poly v) = 0 := by
        refine le_antisymm ?_ hgv_cone.1
        by_contra hpos; push Not at hpos
        exact hblk_neg _ (by rw [hcr1]; linarith) hsee_prev
      have h0_cr1 : cross (g - poly v) (poly (prevVertex v) - poly v) = 0 := by
        have : poly (prevVertex v) - poly v = -d₁v := by dsimp only [d₁v]; abel
        rw [this, cross_neg_right, cross_antisymm (g - poly v) d₁v, h0_d1, neg_zero, neg_zero]
      obtain ⟨s, hs_eq⟩ := hcol_scalar hgv_ne h0_cr1
      have hs_ne : s ≠ 0 := fun h0 => hd₁v_ne (by
        have : poly (prevVertex v) - poly v = 0 := by rw [hs_eq, h0, zero_smul]
        dsimp only [d₁v]; linear_combination -this)
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · by_cases hv_ref : IsReflexVertex poly v
        · -- `v` is reflex and `(prevVertex v, v)` extends straight back to `g`!
          right
          have hg_ext : g ∈ edgeExtensionSeg poly v true := by
            refine mem_edgeExtensionSeg_of_pos_smul hs v true (hxv ▸ hsees).symm
              (t := -1 / s) (div_nonneg_of_nonpos (by norm_num) hs_neg.le) ?_
            simp only [↓reduceIte]
            have h1 : poly v - poly (prevVertex v) = -(poly (prevVertex v) - poly v) := by abel
            rw [h1, hs_eq, smul_neg, smul_smul]
            have hdiv : -1 / s * s = -1 := by field_simp [hs_ne]
            rw [hdiv, neg_one_smul, neg_neg]; abel
          have hcr_ext : cross (x - g) (poly v - poly (prevVertex v)) = 0 := by
            have h1 : poly v - poly (prevVertex v) = -(poly (prevVertex v) - poly v) := by abel
            rw [h1, hs_eq, cross_neg_right, cross_smul_right, hcol_xg_gv, mul_zero, neg_zero]
          have hsees_prev : Sees poly g (poly (prevVertex v)) := by
            refine sees_iff.mpr fun z hz => ?_
            rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
            have hsub : g + t • (poly (prevVertex v) - g) =
                poly v + (1 - t * (1 - s)) • (g - poly v) := by
              have : poly (prevVertex v) = poly v + s • (g - poly v) := by
                rw [← hs_eq]; abel
              rw [this]; module
            rw [hsub]
            rcases le_or_gt (t * (1 - s)) 1 with hle | hgt
            · refine (hxv ▸ hsees).segment_subset ?_
              rw [segment_symm, segment_eq_image']
              exact ⟨1 - t * (1 - s), ⟨by linarith, by nlinarith [ht.1, hs_neg]⟩, rfl⟩
            · refine edgeSet_subset_polyRegion poly (prevVertex v) ?_
              have hss := segment_subset_edgeSet_self poly (prevVertex v)
              rw [nextVertex_prevVertex, segment_symm] at hss
              refine hss ?_
              rw [segment_eq_image']
              refine ⟨(t * (1 - s) - 1) / (-s), ⟨div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by nlinarith [ht.2, hs_neg])⟩, ?_⟩
              dsimp only
              rw [hs_eq, smul_smul]
              have hdiv : (t * (1 - s) - 1) / -s * s = 1 - t * (1 - s) := by
                field_simp [hs_ne]; ring
              rw [hdiv]
          obtain ⟨_, hseg1, hsub1⟩ := boundaryParam_sub_one_of_eq_vertex hs hxv
          refine ⟨v, true, hv_ref, hg_ext, by simpa using hcr_ext, t₀ - 1, t₀, by linarith,
            ⟨by linarith, le_rfl⟩, fun t ht => ?_, by simpa using hsub1⟩
          have hseg_sub : segment ℝ (poly (prevVertex v)) (poly v) ⊆ polyRegion poly := by
            have h1 := segment_subset_edgeSet_self poly (prevVertex v)
            rw [nextVertex_prevVertex] at h1
            exact h1.trans (edgeSet_subset_polyRegion poly (prevVertex v))
          exact (edge_covering_endpoints_obs hseg_sub).mpr ⟨hsees_prev, hxv ▸ hsees⟩ _ (hseg1 t ht)
        · have hv_conv : 0 ≤ cross d₁v d₂v := by simpa [isReflexVertex_iff, d₁v, d₂v] using hv_ref
          have hd1_eq : d₁v = (-s) • (g - poly v) := by
            have : d₁v = -(poly (prevVertex v) - poly v) := by dsimp only [d₁v]; abel
            rw [this, hs_eq]; module
          have h0_d2 : cross d₂v (g - poly v) = 0 := by
            rw [hd1_eq, cross_smul_left, cross_antisymm (g - poly v) d₂v] at hv_conv
            nlinarith [hgv_cone.2]
          have h0_cr2 : cross (g - poly v) d₂v = 0 := by rw [cross_antisymm, h0_d2, neg_zero]
          obtain ⟨s', hs'_eq⟩ := hcol_scalar hgv_ne h0_cr2
          have hs'_ne : s' ≠ 0 := fun h0 => hd₂v_ne (by rw [hs'_eq, h0, zero_smul])
          have hs'_pos : 0 < s' := by
            rcases lt_or_gt_of_ne hs'_ne with hs'_neg | hs'_pos
            · exfalso
              refine adjacent_edges_not_same_ray hs v (d := -(g - poly v))
                (by linarith : 0 < -s) (by linarith : 0 < -s') ?_ ?_
              · rw [hs_eq]; module
              · rw [show poly (nextVertex v) - poly v = d₂v from rfl, hs'_eq]; module
            · exact hs'_pos
          exact hchain_wrap v true t₀ hxv (hxv ▸ hsees) hcol_xg_gv
            ⟨s', hs'_pos, by simpa using hs'_eq⟩ hcov_t0
      · exact hchain_wrap v false t₀ hxv (hxv ▸ hsees) hcol_xg_gv
          ⟨s, hs_pos, by simpa using hs_eq⟩ hcov_t0
  · -- Case 2: `x` is in the open interior of some edge `e`!
    push Not at hx_v
    set k : ℤ := ⌊t₀⌋
    set e : Fin n := (ZMod.finEquiv n).symm k
    set s₀ : ℝ := t₀ - (k : ℝ)
    have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t₀), by linarith [Int.lt_floor_add_one t₀]⟩
    have hx_edge : x = poly.edgePath ℝ e s₀ :=
      poly.boundaryParam_eq_edgePath k ⟨Int.floor_le t₀, (Int.lt_floor_add_one t₀).le⟩
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h0 =>
      hx_v e (by rw [hx_edge, ← h0]; simp [Polygon.edgePath])
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h1 =>
      hx_v (nextVertex e) (by rw [hx_edge, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
    set ue := poly (nextVertex e) - poly e
    have hue_ne : ue ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    have hedge_eq : ∀ s : ℝ, poly.edgePath ℝ e s = poly e + s • ue := fun s => by
      have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
      change poly.edgePath ℝ e s = _ at this; rw [this]; dsimp only [ue]; module
    have hsee_pm : ∀ sgn : ℝ, |sgn| = 1 →
        ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly g (x + η • (sgn • ue)) := fun sgn hsgn => by
      refine ⟨min δ (min s₀ (1 - s₀)), lt_min hδ (lt_min hs₀_pos (by linarith)), fun η hη => ?_⟩
      have hsgn_le : |sgn * η| < min δ (min s₀ (1 - s₀)) := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos hη.1]; exact hη.2
      have habs_lt : ∀ a b : ℝ, |a| < b → -b < a ∧ a < b := fun a b h => abs_lt.mp h
      have h1 := habs_lt (sgn * η) (min δ (min s₀ (1 - s₀))) hsgn_le
      have ht_in : t₀ + sgn * η ∈ Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨by linarith [min_le_left δ (min s₀ (1 - s₀))],
         by linarith [min_le_left δ (min s₀ (1 - s₀))]⟩
      have ht_Icc : t₀ + sgn * η ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
        have hlo : min δ (min s₀ (1 - s₀)) ≤ s₀ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hhi : min δ (min s₀ (1 - s₀)) ≤ 1 - s₀ :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp only [s₀] at hlo hhi; exact ⟨by linarith, by linarith⟩
      have hbp : poly.boundaryParam (t₀ + sgn * η) = x + η • (sgn • ue) := by
        rw [poly.boundaryParam_eq_edgePath k ht_Icc, hedge_eq, hx_edge, hedge_eq]
        have hsub : t₀ + sgn * η - (k : ℝ) = s₀ + sgn * η := by dsimp only [s₀]; ring
        rw [hsub]; module
      exact hbp ▸ hcov (t₀ + sgn * η) ht_in
    have hcr_ue : cross (x - g) ue = 0 := by
      rcases reflex_openSegment_blocks_one_side hs hccw hsees hgx href hr with hblk_pos | hblk_neg
      · rcases lt_trichotomy (cross (x - g) ue) 0 with hneg | h0 | hpos
        · exfalso
          exact hblk_pos ((-1 : ℝ) • ue) (by rw [cross_smul_right]; linarith)
            (hsee_pm (-1) (by norm_num))
        · exact h0
        · exfalso
          exact hblk_pos ((1 : ℝ) • ue) (by rw [one_smul]; exact hpos) (hsee_pm 1 (by norm_num))
      · rcases lt_trichotomy (cross (x - g) ue) 0 with hneg | h0 | hpos
        · exfalso
          exact hblk_neg ((1 : ℝ) • ue) (by rw [one_smul]; exact hneg) (hsee_pm 1 (by norm_num))
        · exact h0
        · exfalso
          exact hblk_neg ((-1 : ℝ) • ue) (by rw [cross_smul_right]; linarith)
            (hsee_pm (-1) (by norm_num))
    have hcr_ue' : cross ue (g - x) = 0 := by
      have : g - x = -(x - g) := by abel
      rw [this, cross_neg_right, cross_antisymm ue (x - g), hcr_ue, neg_zero, neg_zero]
    obtain ⟨lam, hlam⟩ := hcol_scalar hue_ne hcr_ue'
    have hg_eq : g = poly e + (s₀ + lam) • ue := by
      have : g = x + lam • ue := by rw [← hlam]; abel
      rw [this, hx_edge, hedge_eq]; module
    by_cases hg_in : s₀ + lam ∈ Icc (0 : ℝ) 1
    · left
      refine ⟨e, ?_, hcr_ue⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact ⟨s₀ + lam, hg_in, (hedge_eq (s₀ + lam)).trans hg_eq.symm⟩
    · -- Either `s₀ + lam > 1` (`e`, `dir = true`) or `s₀ + lam < 0` (`nextVertex e`, `false`).
      have hsub_edge : ∀ s ∈ Icc (0 : ℝ) 1,
          segment ℝ x (poly.edgePath ℝ e s) ⊆ polyRegion poly := fun s hsI => by
        have hsubE : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
          refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          rw [Polygon.edgeSet_eq_image_edgePath]
          refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
          have hl : poly.edgePath ℝ e b = (1 - b) • poly e + b • poly (nextVertex e) :=
            AffineMap.lineMap_apply_module _ _ _
          rw [hl]; have ha1 : a = 1 - b := by linarith
          rw [ha1]
        have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
            poly.edgePath ℝ e u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
          have hl : poly.edgePath ℝ e u = (1 - u) • poly e + u • poly (nextVertex e) :=
            AffineMap.lineMap_apply_module _ _ _
          rw [hl]; exact ⟨1 - u, u, sub_nonneg.mpr hu.2, hu.1, by ring, rfl⟩
        rw [hx_edge]
        exact ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
          (hpt s₀ hs₀_Icc) (hpt s hsI)).trans hsubE
      have hlam_ne : lam ≠ 0 := fun h0 => hgx (by rw [← sub_eq_zero, hlam, h0, zero_smul])
      rcases (show s₀ + lam < 0 ∨ 1 < s₀ + lam by
        by_contra hnot; push Not at hnot; exact hg_in ⟨hnot.1, hnot.2⟩) with hlt0 | hgt1
      · -- `s₀ + lam < 0`: `g → poly e → x → poly (nextVertex e)`.
        have hsees_next : Sees poly g (poly (nextVertex e)) := by
          refine sees_iff.mpr fun z hz => ?_
          rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
          have hz_eq : g + t • (poly (nextVertex e) - g) =
              poly e + ((1 - t) * (s₀ + lam) + t * 1) • ue := by
            rw [hg_eq]; dsimp only [ue]; module
          rw [hz_eq]
          set μ := (1 - t) * (s₀ + lam) + t * 1
          rcases le_or_gt μ s₀ with hle | hgt
          · refine hsees.segment_subset ?_
            rw [segment_eq_image']
            refine ⟨(μ - (s₀ +
              lam)) / (-lam), ⟨div_nonneg (by nlinarith [ht.1, ht.2]) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            dsimp only; rw [hg_eq, hx_edge, hedge_eq]
            have hcalc : poly e + (s₀ + lam) • ue +
                ((μ - (s₀ + lam)) / -lam) • (poly e + s₀ • ue - (poly e + (s₀ + lam) • ue)) =
                poly e + (s₀ + lam + (μ - (s₀ + lam)) / -lam * (-lam)) • ue := by module
            rw [hcalc, div_mul_cancel₀ _ (by linarith : -lam ≠ 0)]; congr 1; ring_nf
          · refine hsub_edge 1 ⟨zero_le_one, le_rfl⟩ ?_
            rw [hx_edge, hedge_eq, hedge_eq, segment_eq_image']
            refine ⟨(μ - s₀) / (1 - s₀), ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by nlinarith [ht.1, ht.2])⟩, ?_⟩
            dsimp only
            have hcalc : poly e + s₀ • ue +
                ((μ - s₀) / (1 - s₀)) • (poly e + (1 : ℝ) • ue - (poly e + s₀ • ue)) =
                poly e + (s₀ + (μ - s₀) / (1 - s₀) * (1 - s₀)) • ue := by module
            rw [hcalc, div_mul_cancel₀ _ (by linarith : 1 - s₀ ≠ 0)]; congr 1; ring_nf
        have hcol_gv : cross (x - g) (g - poly (nextVertex e)) = 0 := by
          have : g - poly (nextVertex e) = (s₀ + lam - 1) • ue := by
            rw [hg_eq]; dsimp only [ue]; module
          rw [this, cross_smul_right, hcr_ue, mul_zero]
        have hbp_next : poly.boundaryParam ((k : ℝ) + 1) = poly (nextVertex e) := by
          rw [poly.boundaryParam_eq_edgePath k ⟨by linarith, le_rfl⟩, add_sub_cancel_left]
          simp [Polygon.edgePath, nextVertex_eq_finRotate, e]
        have hcov_br : ∀ t ∈ Icc (min t₀ ((k : ℝ) + 1)) (max t₀ ((k : ℝ) + 1)),
            Sees poly g (poly.boundaryParam t) := by
          intro t ht
          have ht_le1 : t₀ ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one t₀).le
          rw [min_eq_left ht_le1, max_eq_right ht_le1] at ht
          have ht_k : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_trans (Int.floor_le t₀) ht.1, ht.2⟩
          rw [poly.boundaryParam_eq_edgePath k ht_k]
          have hseg_sub : segment ℝ x (poly (nextVertex e)) ⊆ polyRegion poly := by
            simpa [Polygon.edgePath, nextVertex_eq_finRotate] using hsub_edge 1 ⟨zero_le_one,
              le_rfl⟩
          refine (edge_covering_endpoints_obs hseg_sub).mpr ⟨hsees, hsees_next⟩ _ ?_
          rw [hx_edge, hedge_eq, hedge_eq, segment_eq_image']
          refine ⟨(t - (k : ℝ) - s₀) / (1 - s₀),
            ⟨div_nonneg (by dsimp only [s₀]; linarith [ht.1]) (by linarith),
             (div_le_one (by linarith)).mpr (by dsimp only [s₀]; linarith [ht.2])⟩, ?_⟩
          dsimp only
          have hcalc : poly e + s₀ • ue +
              ((t - (k : ℝ) - s₀) / (1 - s₀)) • (poly (nextVertex e) - (poly e + s₀ • ue)) =
              poly e + (s₀ + (t - (k : ℝ) - s₀) / (1 - s₀) * (1 - s₀)) • ue := by
            dsimp only [ue]; module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : 1 - s₀ ≠ 0)]
          congr 1; congr 1; dsimp only [s₀]; ring
        refine hchain_wrap (nextVertex e) false ((k : ℝ) + 1) hbp_next hsees_next hcol_gv
          ⟨1 / (1 - (s₀ + lam)), div_pos one_pos (by linarith), ?_⟩ hcov_br
        simp only [Bool.false_eq_true, ↓reduceIte, prevVertex_nextVertex]
        have h1 : g - poly (nextVertex e) = (-(1 - (s₀ + lam))) • ue := by
          rw [hg_eq]; dsimp only [ue]; module
        have h2 : poly e - poly (nextVertex e) = -ue := by dsimp only [ue]; abel
        rw [h1, h2, smul_smul]
        have hdiv : 1 / (1 - (s₀ + lam)) * -(1 - (s₀ + lam)) = -1 := by
          field_simp [(by linarith : 1 - (s₀ + lam) ≠ 0)]
        rw [hdiv, neg_one_smul]
      · -- `1 < s₀ + lam`: `poly e → x → poly (nextVertex e) → g`.
        have hsees_e : Sees poly g (poly e) := by
          refine sees_iff.mpr fun z hz => ?_
          rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
          have hz_eq : g + t • (poly e - g) = poly e + ((1 - t) * (s₀ + lam)) • ue := by
            rw [hg_eq]; module
          rw [hz_eq]
          set μ := (1 - t) * (s₀ + lam)
          rcases le_or_gt s₀ μ with hge | hlt
          · refine hsees.segment_subset ?_
            rw [segment_eq_image']
            refine ⟨(s₀ + lam - μ) / lam, ⟨div_nonneg (by nlinarith [ht.1, ht.2]) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            dsimp only; rw [hg_eq, hx_edge, hedge_eq]
            have hcalc : poly e + (s₀ + lam) • ue +
                ((s₀ + lam - μ) / lam) • (poly e + s₀ • ue - (poly e + (s₀ + lam) • ue)) =
                poly e + (s₀ + lam - (s₀ + lam - μ) / lam * lam) • ue := by module
            rw [hcalc, div_mul_cancel₀ _ (by linarith : lam ≠ 0)]; congr 1; ring_nf
          · refine hsub_edge 0 ⟨le_rfl, zero_le_one⟩ ?_
            rw [hx_edge, hedge_eq, hedge_eq, segment_eq_image']
            refine ⟨(s₀ - μ) / s₀, ⟨div_nonneg (by linarith) hs₀_pos.le,
              (div_le_one hs₀_pos).mpr (by nlinarith [ht.1, ht.2])⟩, ?_⟩
            dsimp only
            have hcalc : poly e + s₀ • ue +
                ((s₀ - μ) / s₀) • (poly e + (0 : ℝ) • ue - (poly e + s₀ • ue)) =
                poly e + (s₀ - (s₀ - μ) / s₀ * s₀) • ue := by module
            rw [hcalc, div_mul_cancel₀ _ hs₀_pos.ne']; congr 1; ring_nf
        have hcol_gv : cross (x - g) (g - poly e) = 0 := by
          have : g - poly e = (s₀ + lam) • ue := by rw [hg_eq]; abel
          rw [this, cross_smul_right, hcr_ue, mul_zero]
        have hbp_e : poly.boundaryParam (k : ℝ) = poly e := by
          rw [poly.boundaryParam_eq_edgePath k ⟨le_rfl, by linarith⟩, sub_self]
          simp [Polygon.edgePath, e]
        have hcov_br : ∀ t ∈ Icc (min t₀ (k : ℝ)) (max t₀ (k : ℝ)),
            Sees poly g (poly.boundaryParam t) := by
          intro t ht
          have hk_le : (k : ℝ) ≤ t₀ := Int.floor_le t₀
          rw [min_eq_right hk_le, max_eq_left hk_le] at ht
          have ht_k : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
            ⟨ht.1, le_trans ht.2 (Int.lt_floor_add_one t₀).le⟩
          rw [poly.boundaryParam_eq_edgePath k ht_k]
          have hseg_sub : segment ℝ (poly e) x ⊆ polyRegion poly := by
            rw [segment_symm]; simpa [Polygon.edgePath] using hsub_edge 0 ⟨le_rfl, zero_le_one⟩
          refine (edge_covering_endpoints_obs hseg_sub).mpr ⟨hsees_e, hsees⟩ _ ?_
          rw [hx_edge, hedge_eq, hedge_eq, segment_eq_image']
          refine ⟨(t - (k : ℝ)) / s₀,
            ⟨div_nonneg (by linarith [ht.1]) hs₀_pos.le,
             (div_le_one hs₀_pos).mpr (by dsimp only [s₀]; linarith [ht.2])⟩, ?_⟩
          dsimp only
          have hcalc : poly e + ((t - (k : ℝ)) / s₀) • (poly e + s₀ • ue - poly e) =
              poly e + ((t - (k : ℝ)) / s₀ * s₀) • ue := by module
          rw [hcalc, div_mul_cancel₀ _ hs₀_pos.ne']
        refine hchain_wrap e true (k : ℝ) hbp_e hsees_e hcol_gv ⟨1 / (s₀ +
          lam), div_pos one_pos (by linarith), ?_⟩ hcov_br
        simp only [↓reduceIte]
        have h1 : g - poly e = (s₀ + lam) • ue := by rw [hg_eq]; abel
        rw [h1, smul_smul, one_div_mul_cancel (by linarith : s₀ + lam ≠ 0), one_smul]

/-- **Interior-arc extension theorem**: corollary of
`on_edge_or_edgeExtension_of_interior_arc_reflex` returning a segment in `allExtensions poly`. -/
theorem on_extension_or_edge_of_interior_arc_reflex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {t₀ δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Sees poly g (poly.boundaryParam t))
    (hgx : g ≠ poly.boundaryParam t₀)
    {r : Fin n} (href : IsReflexVertex poly r)
    (hr : poly r ∈ openSegment ℝ g (poly.boundaryParam t₀)) :
    (∃ i : Fin n, g ∈ poly.edgeSet ℝ i ∧
      cross (poly.boundaryParam t₀ - g) (poly (nextVertex i) - poly i) = 0) ∨
    (∃ s ∈ allExtensions poly, g ∈ s ∧
      ∀ z ∈ s, cross (poly.boundaryParam t₀ - g) (z - g) = 0) := by
  rcases on_edge_or_edgeExtension_of_interior_arc_reflex hs hccw hg_nv hδ hcov hgx href hr with
    h | ⟨r', dir', href', hgr', hcr', _⟩
  · exact Or.inl h
  · refine Or.inr ⟨edgeExtensionSeg poly r' dir',
      mem_allExtensions_iff.mpr (Or.inl ⟨r', dir', href', rfl⟩), hgr', fun z hz => ?_⟩
    rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr' hz
    obtain ⟨tg, _, htg⟩ := hgr'; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
    set d' := poly r' - if dir' then poly (prevVertex r') else poly (nextVertex r')
    have hzg : z - g = ((tz - tg) * rayExtent poly (poly r') d') • d' := by
      rw [← htz, ← htg]; module
    rw [hzg, cross_smul_right, hcr', mul_zero]

/-! ### Transverse segment intersections and `candidateSetQ` membership -/

/-- Two sets `s₁, s₂` lying on non-parallel lines through `q` have unique intersection `{q}`
(`IsProperSegInter s₁ s₂ q`). -/
theorem isProperSegInter_of_lines {s₁ s₂ : Set ℂ} {q d₁ d₂ : ℂ}
    (hq₁ : q ∈ s₁) (hq₂ : q ∈ s₂) (hnc : cross d₁ d₂ ≠ 0)
    (hs₁ : ∀ z ∈ s₁, cross d₁ (z - q) = 0)
    (hs₂ : ∀ z ∈ s₂, cross d₂ (z - q) = 0) :
    IsProperSegInter s₁ s₂ q := by
  rw [isProperSegInter_iff]
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hz₁, hz₂⟩
    have h1 := hs₁ z hz₁
    have h2 := hs₂ z hz₂
    have hre : cross d₁ d₂ * (z - q).re = 0 := by
      simp only [cross_eq_re_im] at h1 h2 ⊢; linear_combination d₂.re * h1 - d₁.re * h2
    have him : cross d₁ d₂ * (z - q).im = 0 := by
      simp only [cross_eq_re_im] at h1 h2 ⊢; linear_combination d₂.im * h1 - d₁.im * h2
    have hre0 : (z - q).re = 0 := (mul_eq_zero.mp hre).resolve_left hnc
    have him0 : (z - q).im = 0 := (mul_eq_zero.mp him).resolve_left hnc
    exact sub_eq_zero.mp (Complex.ext hre0 him0)
  · rintro rfl; exact ⟨hq₁, hq₂⟩

/-- Every polygon edge `poly.edgeSet ℝ i` lies on the line through any point `q ∈ poly.edgeSet ℝ i`
in direction `poly (nextVertex i) - poly i`. -/
theorem edgeSet_on_line {n : ℕ} {poly : Polygon ℂ n} (i : Fin n) {q : ℂ}
    (hq : q ∈ poly.edgeSet ℝ i) :
    ∀ z ∈ poly.edgeSet ℝ i, cross (poly (nextVertex i) - poly i) (z - q) = 0 := by
  intro z hz
  rw [Polygon.edgeSet_eq_image_edgePath] at hq hz
  obtain ⟨sq, _, hsq⟩ := hq
  obtain ⟨sz, _, hsz⟩ := hz
  have hl : ∀ s : ℝ, poly.edgePath ℝ i s = poly i + s • (poly (nextVertex i) - poly i) :=
    fun s => by
    have := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) s
    change poly.edgePath ℝ i s = _ at this; rw [this]; module
  rw [← hsz, ← hsq, hl sz, hl sq]
  have : poly i + sz • (poly (nextVertex i) - poly i) -
      (poly i + sq • (poly (nextVertex i) - poly i)) =
      (sz - sq) • (poly (nextVertex i) - poly i) := by module
  rw [this, cross_smul_right, cross_self, mul_zero]

/-- If `q` lies on two non-collinear extensions in `allExtensions poly`, then
`q ∈ candidateSetQ poly`. -/
theorem mem_candidateSetQ_of_two_extensions {n : ℕ} {poly : Polygon ℂ n} {q d₁ d₂ : ℂ}
    {s₁ s₂ : Set ℂ} (hs₁ : s₁ ∈ allExtensions poly) (hs₂ : s₂ ∈ allExtensions poly)
    (hq₁ : q ∈ s₁) (hq₂ : q ∈ s₂) (hnc : cross d₁ d₂ ≠ 0)
    (hl₁ : ∀ z ∈ s₁, cross d₁ (z - q) = 0) (hl₂ : ∀ z ∈ s₂, cross d₂ (z - q) = 0) :
    q ∈ candidateSetQ poly :=
  mem_candidateSetQ_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨s₁, hs₁, s₂, hs₂, isProperSegInter_of_lines hq₁ hq₂ hnc hl₁ hl₂⟩))))

/-- If `q` lies on an extension `s ∈ allExtensions poly` and a non-collinear polygon edge `i`, then
`q ∈ candidateSetQ poly`. -/
theorem mem_candidateSetQ_of_extension_and_edge {n : ℕ} {poly : Polygon ℂ n} {q d : ℂ}
    {s : Set ℂ} (hs_ext : s ∈ allExtensions poly) (i : Fin n)
    (hq_s : q ∈ s) (hq_e : q ∈ poly.edgeSet ℝ i)
    (hnc : cross d (poly (nextVertex i) - poly i) ≠ 0)
    (hl : ∀ z ∈ s, cross d (z - q) = 0) :
    q ∈ candidateSetQ poly :=
  mem_candidateSetQ_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨s, hs_ext, i, isProperSegInter_of_lines hq_s hq_e hnc hl (edgeSet_on_line i hq_e)⟩))))

end Papers.arxiv_2412_15053
