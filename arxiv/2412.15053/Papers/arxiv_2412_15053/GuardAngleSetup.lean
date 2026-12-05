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

public import Papers.arxiv_2412_15053.PerturbationTools

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guard Angle Lower Bound (`0 < guardAngle g`) and `2π`-Elimination Setup

This module establishes strict guard span positivity (`0 < guardAngle g`) and geometric helpers
(`exists_triangle_extension_of_two_pi`, `onEdgeOrExtLine_of_two_reflex_on_ray`) used to rule out
`guardAngle g = 2 * Real.pi`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Basic guard strictness and `0 < guardAngle g` -/

/-- Every guard `g = Γ.guards i` of a `(guardAngle, span)`-maximal optimal guarding of a
non-star-shaped polygon under `hnoQ` has strictly positive span `< n`, non-vertex position, and
endpoints distinct from `g.pos`. -/
theorem maxAngleSpan_guard_basics {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    (Γ.guards i).pos ∉ candidateSetQ poly ∧
      (∀ v : Fin n, (Γ.guards i).pos ≠ poly v) ∧
      (Γ.guards i).firstEndpoint ≠ (Γ.guards i).pos ∧
      (Γ.guards i).lastEndpoint ≠ (Γ.guards i).pos ∧
      (Γ.guards i).startParam < (Γ.guards i).endParam ∧
      (Γ.guards i).endParam - (Γ.guards i).startParam < (n : ℝ) := by
  set g := Γ.guards i
  have hnotQ : g.pos ∉ candidateSetQ poly := hnoQ m Γ hmax.isOptimal i
  have hnv : ∀ v : Fin n, g.pos ≠ poly v := fun v hv =>
    hnotQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
  obtain ⟨⟨hf_ne, _⟩, ⟨hl_ne, _⟩⟩ := on_ray_lemma hs hccw hnotStar g (hmax.isMaximal i)
  have hspan : g.endParam - g.startParam < (n : ℝ) :=
    guard_span_lt_of_notStarShaped hs hnotStar g
  have hlt : g.startParam < g.endParam := by
    refine lt_of_le_of_ne g.param_le fun heq => ?_
    set k : ℤ := ⌊g.startParam⌋
    set e : Fin n := (ZMod.finEquiv n).symm k
    set p' : ℂ := poly.boundaryParam ((k : ℝ) + 1 / 2)
    have hp'_nv : ∀ v : Fin n, p' ≠ poly v := by
      intro v hv
      have h1 := poly.boundaryParam_eq_edgePath k (show (k : ℝ) + 1 / 2 ∈ Icc (k : ℝ) ((k : ℝ) + 1)
        by constructor <;> linarith)
      have h2 : p' = poly.boundaryParam ((e.val : ℝ) + 1 / 2) := by
        dsimp only [p']; rw [h1, add_sub_cancel_left,
          poly.boundaryParam_natCast_add e ⟨by norm_num, by norm_num⟩]
      have hinj := hs.injOn_boundaryParam
        (show (e.val : ℝ) + 1 / 2 ∈ Ico 0 (n : ℝ) from
          ⟨by positivity, by
            have hle : ((e.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast e.isLt
            push_cast at hle; linarith⟩)
        (show (v.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr v.isLt⟩)
        (by rw [← h2, poly.boundaryParam_natCast]; exact hv)
      have h2eq : (2 * e.val + 1 : ℤ) = (2 * v.val : ℤ) := by
        have hcast : ((2 * e.val + 1 : ℤ) : ℝ) = ((2 * v.val : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast
      omega
    have hp'_cov : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1), Sees poly p' (poly.boundaryParam t) := by
      intro t ht
      have hseg_sub : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
        refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
        rintro z ⟨a, b, ha, hb, hab, rfl⟩
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) b
        change poly.edgePath ℝ e b = _ at hl; rw [hl, show a = 1 - b by linarith]
      have hpt : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          poly.boundaryParam s ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun s hs' => by
        rw [poly.boundaryParam_eq_edgePath k hs']
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
        change poly.edgePath ℝ e _ = _ at hl
        rw [hl]; exact ⟨1 - (s - (k : ℝ)), s - (k : ℝ), by linarith [hs'.2], by linarith [hs'.1],
          by ring, rfl⟩
      exact sees_iff.mpr (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt ((k : ℝ) + 1 / 2) ⟨by linarith, by linarith⟩) (hpt t ht)).trans hseg_sub)
    let g' : ContiguousGuard poly :=
      { pos := p'
        startParam := (k : ℝ)
        endParam := (k : ℝ) + 1
        param_le := by linarith
        span_le := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
          linarith
        pos_mem := (hp'_cov (k : ℝ) ⟨le_rfl, by linarith⟩).left_mem
        covers := hp'_cov }
    have hsub : g.arc ⊆ g'.arc := by
      rintro x hx
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx
      have ht_eq : t = g.startParam := le_antisymm (heq ▸ ht.2) ht.1
      rw [ht_eq]
      exact ⟨g.startParam, ⟨Int.floor_le g.startParam, (Int.lt_floor_add_one g.startParam).le⟩, rfl⟩
    have hga_g : guardAngle g = 0 := by
      have hccw0 : ccwAngle0 (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos) = 0 := by
        have hfl : g.lastEndpoint = g.firstEndpoint := by
          rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.firstEndpoint_eq, ← heq]
        rw [hfl, ccwAngle0_self (sub_ne_zero.mpr hf_ne)]
      refine guardAngle_eq_zero_of_dot_pos hf_ne hl_ne hccw0 fun x hx => ?_
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have ht_eq : t = g.startParam := le_antisymm (heq ▸ ht.2) ht.1
      rw [ht_eq, ← ContiguousGuard.firstEndpoint_eq g]
      have hns : 0 < Complex.normSq (g.firstEndpoint - g.pos) :=
        Complex.normSq_pos.mpr (sub_ne_zero.mpr hf_ne)
      rw [Complex.normSq_apply] at hns; linarith
    have hspan' : g'.endParam - g'.startParam < (n : ℝ) :=
      guard_span_lt_of_notStarShaped hs hnotStar g'
    obtain ⟨hwb0, _, hwa_pi, hga'⟩ := guardAngle_of_pos_mem_arc hs hccw g' hp'_nv hspan'
      (t_g := (k : ℝ) + 1 / 2) ⟨by linarith, by linarith⟩ rfl
    have hle := (hmax.le_of_arc_subset i g' hsub).1
    linarith [Real.pi_pos]
  exact ⟨hnotQ, hnv, hf_ne, hl_ne, hlt, hspan⟩

/-- Every guard `g = Γ.guards i` of a `(guardAngle, span)`-maximal optimal guarding under `hnoQ`
has strictly positive `guardAngle`. -/
theorem guardAngle_pos_of_maxAngleSpan {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    0 < guardAngle (Γ.guards i) := by
  set g := Γ.guards i
  obtain ⟨_, hnv, hf_ne, hl_ne, hlt, hspan⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  refine lt_of_le_of_ne (guardAngle_nonneg g) fun h0 => ?_
  have hga0 : guardAngle g = 0 := h0.symm
  have hp_not_arc : ∀ t ∈ Icc g.startParam g.endParam, poly.boundaryParam t ≠ g.pos := by
    intro t ht heq
    have ht_Ioo : t ∈ Ioo g.startParam g.endParam :=
      ⟨lt_of_le_of_ne ht.1 fun h => hf_ne (by rw [ContiguousGuard.firstEndpoint_eq, h, heq]),
       lt_of_le_of_ne ht.2 fun h => hl_ne (by rw [ContiguousGuard.lastEndpoint_eq, ← h, heq])⟩
    obtain ⟨hwb0, _, hwa_pi, hga'⟩ := guardAngle_of_pos_mem_arc hs hccw g hnv hspan ht_Ioo heq
    linarith [Real.pi_pos]
  have hwind0 : arcWindAngle poly g.pos g.startParam g.endParam = 0 := by
    rw [← guardAngle_eq_arcWindAngle hs hccw g hspan hp_not_arc, hga0]
  set u := g.firstEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hon_ray : ∀ t ∈ Icc g.startParam g.endParam,
      ∃ s : ℝ, 0 < s ∧ poly.boundaryParam t - g.pos = s • u := by
    intro t ht
    have hadd := arcWindAngle_add hs hccw ht.1 ht.2 g.covers hp_not_arc
    have hnn1 := arcWindAngle_nonneg hs hccw
      (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
      (fun s hs' => hp_not_arc s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
    have hnn2 := arcWindAngle_nonneg hs hccw
      (fun s hs' => g.covers s ⟨le_trans ht.1 hs'.1, hs'.2⟩)
      (fun s hs' => hp_not_arc s ⟨le_trans ht.1 hs'.1, hs'.2⟩)
    have hwt0 : arcWindAngle poly g.pos g.startParam t = 0 := by linarith
    have hcoe := arcWindAngle_coe_angle hs hccw ht.1
      (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
      (fun s hs' => hp_not_arc s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
    rw [hwt0, Real.Angle.coe_zero, ← ContiguousGuard.firstEndpoint_eq g] at hcoe
    have hw_ne : poly.boundaryParam t - g.pos ≠ 0 := sub_ne_zero.mpr (hp_not_arc t ht)
    have harg0 : ((poly.boundaryParam t - g.pos) / u).arg = 0 := by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe.symm
      have hk0 : k = 0 := by
        have h1 := Complex.neg_pi_lt_arg ((poly.boundaryParam t - g.pos) / u)
        have h2 := Complex.arg_le_pi ((poly.boundaryParam t - g.pos) / u)
        have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
        have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hk0, Int.cast_zero, mul_zero] at hk; linarith
    have hpos_re : 0 < ((poly.boundaryParam t - g.pos) / u).re ∧
        ((poly.boundaryParam t - g.pos) / u).im = 0 := by
      have h1 := Complex.arg_eq_zero_iff.mp harg0
      refine ⟨lt_of_le_of_ne h1.1 fun hre0 => ?_, h1.2⟩
      exact div_ne_zero hw_ne hu_ne (Complex.ext hre0.symm h1.2)
    refine ⟨((poly.boundaryParam t - g.pos) / u).re, hpos_re.1, ?_⟩
    have hdiv : (poly.boundaryParam t - g.pos) / u =
        (((poly.boundaryParam t - g.pos) / u).re : ℂ) := Complex.ext rfl (by simp [hpos_re.2])
    rw [Complex.real_smul, ← hdiv, div_mul_cancel₀ _ hu_ne]
  set k : ℤ := ⌊g.startParam⌋
  set t_m : ℝ := (g.startParam + min g.endParam ((k : ℝ) + 1)) / 2
  have htm_gt_k : (k : ℝ) < t_m := by
    have h1 : (k : ℝ) ≤ g.startParam := Int.floor_le g.startParam
    have h2 : g.startParam < min g.endParam ((k : ℝ) + 1) :=
      lt_min hlt (Int.lt_floor_add_one g.startParam)
    dsimp only [t_m]; linarith
  have htm_lt_k1 : t_m < (k : ℝ) + 1 := by
    have h1 : g.startParam < (k : ℝ) + 1 := Int.lt_floor_add_one g.startParam
    have h2 : min g.endParam ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := min_le_right _ _
    dsimp only [t_m]; linarith
  have htm_Ioo : t_m ∈ Ioo g.startParam g.endParam := by
    have h1 : g.startParam < min g.endParam ((k : ℝ) + 1) :=
      lt_min hlt (Int.lt_floor_add_one g.startParam)
    have h2 : min g.endParam ((k : ℝ) + 1) ≤ g.endParam := min_le_left _ _
    dsimp only [t_m]; exact ⟨by linarith, by linarith⟩
  set p' := poly.boundaryParam t_m
  have hp'_nv : ∀ v : Fin n, p' ≠ poly v := by
    intro v hv
    set e : Fin n := (ZMod.finEquiv n).symm k
    have h1 : p' = poly.boundaryParam ((e.val : ℝ) + (t_m - (k : ℝ))) := by
      dsimp only [p']
      rw [poly.boundaryParam_eq_edgePath k ⟨htm_gt_k.le, htm_lt_k1.le⟩,
        poly.boundaryParam_natCast_add e ⟨by linarith, by linarith⟩]
    have hinj := hs.injOn_boundaryParam
      (show (e.val : ℝ) + (t_m - (k : ℝ)) ∈ Ico 0 (n : ℝ) from
        ⟨by linarith [show (0 : ℝ) ≤ (e.val : ℝ) by positivity],
         by have hcast : ((e.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast e.isLt
            push_cast at hcast; linarith⟩)
      (show (v.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr v.isLt⟩)
      (by rw [← h1, poly.boundaryParam_natCast]; exact hv)
    have hfrac : t_m - (k : ℝ) = ((v.val : ℤ) - (e.val : ℤ) : ℤ) := by push_cast; linarith
    have hgt0 : (0 : ℤ) < (v.val : ℤ) - (e.val : ℤ) := by
      have : ((0 : ℤ) : ℝ) < (((v.val : ℤ) - (e.val : ℤ) : ℤ) : ℝ) := by
        rw [← hfrac]; push_cast; linarith
      exact_mod_cast this
    have hlt1 : (v.val : ℤ) - (e.val : ℤ) < (1 : ℤ) := by
      have : (((v.val : ℤ) - (e.val : ℤ) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [← hfrac]; push_cast; linarith
      exact_mod_cast this
    omega
  obtain ⟨sm, hsm_pos, hsm_eq⟩ := hon_ray t_m (Ioo_subset_Icc_self htm_Ioo)
  have hp'_cov : ∀ t ∈ Icc g.startParam g.endParam, Sees poly p' (poly.boundaryParam t) := by
    intro t ht
    obtain ⟨st, hst_pos, hst_eq⟩ := hon_ray t ht
    have hp'_eq : p' = g.pos + sm • u := by dsimp only [p']; rw [← hsm_eq]; abel
    have hpt_eq : poly.boundaryParam t = g.pos + st • u := by rw [← hst_eq]; abel
    rcases le_total sm st with hle | hle
    · have hp'_seg : p' ∈ segment ℝ g.pos (poly.boundaryParam t) := by
        rw [segment_eq_image']
        refine ⟨sm / st, ⟨div_nonneg hsm_pos.le hst_pos.le, (div_le_one hst_pos).mpr hle⟩, ?_⟩
        dsimp only; rw [hp'_eq, hpt_eq]
        have : g.pos + (sm / st) • (g.pos + st • u - g.pos) = g.pos + (sm / st * st) • u := by
          module
        rw [this, div_mul_cancel₀ _ hst_pos.ne']
      exact sees_iff.mpr (((convex_segment g.pos (poly.boundaryParam t)).segment_subset hp'_seg
        (right_mem_segment ℝ g.pos (poly.boundaryParam t))).trans (g.covers t ht).segment_subset)
    · have hpt_seg : poly.boundaryParam t ∈ segment ℝ g.pos p' := by
        rw [segment_eq_image']
        refine ⟨st / sm, ⟨div_nonneg hst_pos.le hsm_pos.le, (div_le_one hsm_pos).mpr hle⟩, ?_⟩
        dsimp only; rw [hp'_eq, hpt_eq]
        have : g.pos + (st / sm) • (g.pos + sm • u - g.pos) = g.pos + (st / sm * sm) • u := by
          module
        rw [this, div_mul_cancel₀ _ hsm_pos.ne']
      exact sees_iff.mpr (((convex_segment g.pos p').segment_subset
        (right_mem_segment ℝ g.pos p') hpt_seg).trans
        (g.covers t_m (Ioo_subset_Icc_self htm_Ioo)).segment_subset)
  let g' : ContiguousGuard poly :=
    { pos := p'
      startParam := g.startParam
      endParam := g.endParam
      param_le := g.param_le
      span_le := g.span_le
      pos_mem := (hp'_cov t_m (Ioo_subset_Icc_self htm_Ioo)).left_mem
      covers := hp'_cov }
  obtain ⟨hwb0, _, hwa_pi, hga'⟩ := guardAngle_of_pos_mem_arc hs hccw g' hp'_nv hspan htm_Ioo rfl
  have harc_sub : g.arc ⊆ g'.arc := by rw [ContiguousGuard.arc_eq, ContiguousGuard.arc_eq]
  have hle := (hmax.le_of_arc_subset i g' harc_sub).1
  linarith [Real.pi_pos]

/-! ### Ruling out `guardAngle g = 2π` -/

/-- Symmetric triangle visibility helper for ruling out `guardAngle g = 2π`: when `poly r₁` is
the unique polygon point on `openSegment g_pos x_far` and `d` swings ray `g_τ → poly r₁` into
edge `e_B` past `x_far`, the entire triangle `△ g_τ x_far y_τ` lies in `polyRegion poly` for all
sufficiently small `τ > 0`. -/
theorem exists_triangle_extension_of_two_pi {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g_pos x_far d w_B : ℂ} {r₁ e_B : Fin n} {c sgn τ₁ η_max : ℝ}
    (hc : 1 < c) (hsgn : sgn = 1 ∨ sgn = -1) (hτ₁ : 0 < τ₁) (hη_max : 0 < η_max)
    (hg_nv : ∀ i : Fin n, g_pos ≠ poly i)
    (hg_reg : g_pos ∈ polyRegion poly)
    (hxfar_eq : x_far - g_pos = c • (poly r₁ - g_pos))
    (hopen_uniq : ∀ (j : Fin n) (w : ℂ), w ∈ poly.edgeSet ℝ j →
      w ∈ openSegment ℝ g_pos x_far → w = poly r₁)
    (hr₁_side : 0 < sgn * cross (poly r₁ - g_pos) (poly (prevVertex r₁) - poly r₁) ∧
      0 < sgn * cross (poly r₁ - g_pos) (poly (nextVertex r₁) - poly r₁))
    (hd_ne : d ≠ 0) (hd_side : sgn * cross (poly r₁ - g_pos) d < 0)
    (hwB_side : 0 < sgn * cross (poly r₁ - g_pos) w_B)
    (heB_seg : ∀ η ∈ Icc (0 : ℝ) η_max, x_far + η • w_B ∈ poly.edgeSet ℝ e_B)
    (hxfar_other : ∀ j : Fin n, x_far ∈ poly.edgeSet ℝ j → j ≠ e_B →
      ∀ z ∈ poly.edgeSet ℝ j, z ≠ x_far → sgn * cross (poly r₁ - g_pos) (z - x_far) < 0)
    (hg_edge : ∀ j : Fin n, g_pos ∈ poly.edgeSet ℝ j →
      cross (poly (nextVertex j) - poly j) d = 0 ∧
        0 < cross (poly (nextVertex j) - poly j) (poly r₁ - g_pos)) :
    ∃ τ ∈ Ioo (0 : ℝ) τ₁, ∃ η ∈ Ioo (0 : ℝ) η_max,
      (∃ c_τ : ℝ, 0 < c_τ ∧
        (x_far + η • w_B) - (g_pos + τ • d) = c_τ • (poly r₁ - (g_pos + τ • d))) ∧
      convexHull ℝ ({g_pos + τ • d, x_far, x_far + η • w_B} : Set ℂ) ⊆ polyRegion poly := by
  set u := poly r₁ - g_pos
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set ηfun : ℝ → ℝ := fun τ => (c - 1) * τ * (-(sgn * cross u d)) / (sgn * cross (u - τ • d) w_B)
  have hden_cont : Continuous (fun τ : ℝ => sgn * cross (u - τ • d) w_B) := by
    simp only [cross_eq_re_im]; fun_prop
  have hden0 : sgn * cross (u - (0 : ℝ) • d) w_B = sgn * cross u w_B := by simp
  have hη_tendsto : Tendsto ηfun (𝓝 0) (𝓝 0) := by
    have hnum : Tendsto (fun τ : ℝ => (c - 1) * τ * (-(sgn * cross u d))) (𝓝 0) (𝓝 0) := by
      have hc0 : Continuous (fun τ : ℝ => (c - 1) * τ * (-(sgn * cross u d))) := by fun_prop
      simpa using hc0.tendsto 0
    have hden : Tendsto (fun τ : ℝ => sgn * cross (u -
      τ • d) w_B) (𝓝 0) (𝓝 (sgn * cross u w_B)) := by
      rw [← hden0]; exact hden_cont.tendsto 0
    have hdiv := hnum.div hden hwB_side.ne'
    rw [zero_div] at hdiv; exact hdiv
  have hη_cont : ContinuousAt ηfun 0 := by
    change Tendsto ηfun (𝓝 0) (𝓝 (ηfun 0))
    have h0 : ηfun 0 = 0 := by simp [ηfun]
    rwa [h0]
  have hev_base : ∀ᶠ τ in 𝓝 (0 : ℝ),
      0 < sgn * cross (u - τ • d) w_B ∧ ηfun τ < η_max ∧
      0 < sgn * (c * cross u w_B - τ * cross d w_B) ∧
      0 < sgn * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁) ∧
      0 < sgn * cross (u - τ • d) (poly (nextVertex r₁) - poly r₁) := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < sgn * cross (u - τ • d) w_B :=
      (hden_cont.tendsto 0).eventually (by rw [hden0]; exact lt_mem_nhds hwB_side)
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), ηfun τ < η_max := hη_tendsto.eventually (gt_mem_nhds hη_max)
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < sgn * (c * cross u w_B - τ * cross d w_B) := by
      have hc3 : Continuous (fun τ : ℝ => sgn * (c * cross u w_B - τ * cross d w_B)) := by fun_prop
      refine (hc3.tendsto 0).eventually (lt_mem_nhds ?_)
      simp only [zero_mul, sub_zero]
      have : sgn * (c * cross u w_B) = c * (sgn * cross u w_B) := by ring
      rw [this]; exact mul_pos (by linarith) hwB_side
    have h4 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < sgn * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁) := by
      have hc4 : Continuous (fun τ : ℝ =>
          sgn * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁)) := by
            simp only [cross_eq_re_im]; fun_prop
      refine (hc4.tendsto 0).eventually (lt_mem_nhds ?_)
      simpa using hr₁_side.1
    have h5 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < sgn * cross (u - τ • d) (poly (nextVertex r₁) - poly r₁) := by
      have hc5 : Continuous (fun τ : ℝ =>
          sgn * cross (u - τ • d) (poly (nextVertex r₁) - poly r₁)) := by
            simp only [cross_eq_re_im]; fun_prop
      refine (hc5.tendsto 0).eventually (lt_mem_nhds ?_)
      simpa using hr₁_side.2
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨δ_base, hδ_base, hball_base⟩ := Metric.eventually_nhds_iff.mp hev_base
  set τ_b := min τ₁ δ_base
  have hτ_b : 0 < τ_b := lt_min hτ₁ hδ_base
  have hbase : ∀ τ ∈ Ioo (0 : ℝ) τ_b,
      0 < sgn * cross (u - τ • d) w_B ∧ 0 < ηfun τ ∧ ηfun τ < η_max ∧
      0 < sgn * (c * cross u w_B - τ * cross d w_B) ∧
      0 < sgn * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁) ∧
      0 < sgn * cross (u - τ • d) (poly (nextVertex r₁) - poly r₁) := fun τ hτ => by
    have hball : dist τ 0 < δ_base := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hball_base hball
    have hηp : 0 < ηfun τ := div_pos (mul_pos (mul_pos (by linarith) hτ.1) (by linarith)) h1
    exact ⟨h1, hηp, h2, h3, h4, h5⟩
  have hray_col : ∀ τ ∈ Ioo (0 : ℝ) τ_b,
      ∃ c_τ : ℝ, 0 < c_τ ∧
        (x_far + ηfun τ • w_B) - (g_pos + τ • d) = c_τ • (poly r₁ - (g_pos + τ • d)) := by
    intro τ hτ
    obtain ⟨h1, _, _, h3, _, _⟩ := hbase τ hτ
    set D := sgn * cross (u - τ • d) w_B
    set c_τ := (sgn * (c * cross u w_B - τ * cross d w_B)) / D
    have hc_τ_pos : 0 < c_τ := div_pos h3 h1
    refine ⟨c_τ, hc_τ_pos, ?_⟩
    have hne : cross (u - τ • d) w_B ≠ 0 := by
      intro h0; dsimp only [D] at h1; rw [h0, mul_zero] at h1; linarith
    have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have hcr_zero : cross (u - τ • d) ((x_far + ηfun τ • w_B) - (g_pos + τ • d)) = 0 := by
      have hsub : (x_far + ηfun τ • w_B) - (g_pos + τ • d) =
          (u - τ • d) + ((c - 1) • u + ηfun τ • w_B) := by
        have hx : x_far = g_pos + c • u := by rw [← hxfar_eq]; abel
        rw [hx]; module
      have hcu : cross (u - τ • d) u = τ * cross u d := by
        rw [cross_sub_left, cross_self, zero_sub, cross_smul_left, cross_antisymm d u]; ring
      rw [hsub, cross_add_right, cross_self, zero_add, cross_add_right, cross_smul_right,
        cross_smul_right, hcu]
      have hmul : ηfun τ * cross (u - τ • d) w_B = (c - 1) * τ * (-cross u d) := by
        dsimp only [ηfun]; field_simp [hsgn_ne, hne]
      linarith
    have hdiff_eq : poly r₁ - (g_pos + τ • d) = u - τ • d := by dsimp only [u]; abel
    rw [hdiff_eq]
    have hcr_lhs : cross ((x_far + ηfun τ • w_B) - (g_pos + τ • d)) w_B =
        c_τ * cross (u - τ • d) w_B := by
      have hsub : (x_far + ηfun τ • w_B) - (g_pos + τ • d) =
          c • u - τ • d + ηfun τ • w_B := by
        have hx : x_far = g_pos + c • u := by rw [← hxfar_eq]; abel
        rw [hx]; module
      have hlhs : cross (c • u - τ • d + ηfun τ • w_B) w_B =
          c * cross u w_B - τ * cross d w_B := by
        rw [cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero, cross_sub_left,
          cross_smul_left, cross_smul_left]
      rw [hsub, hlhs]; dsimp only [c_τ, D]; field_simp [hsgn_ne, hne]
    set v_lhs := (x_far + ηfun τ • w_B) - (g_pos + τ • d) - c_τ • (u - τ • d)
    have hv1 : cross (u - τ • d) v_lhs = 0 := by
      dsimp only [v_lhs]; rw [cross_sub_right, hcr_zero, cross_smul_right, cross_self, mul_zero,
        sub_zero]
    have hv2 : cross v_lhs w_B = 0 := by
      dsimp only [v_lhs]; rw [cross_sub_left, hcr_lhs, cross_smul_left, sub_self]
    apply sub_eq_zero.mp; apply Complex.ext
    · have hre : cross (u - τ • d) w_B * v_lhs.re = 0 := by
        simp only [cross_eq_re_im] at hv1 hv2 ⊢; linear_combination w_B.re * hv1 +
          (u - τ • d).re * hv2
      exact (mul_eq_zero.mp hre).resolve_left hne
    · have him : cross (u - τ • d) w_B * v_lhs.im = 0 := by
        simp only [cross_eq_re_im] at hv1 hv2 ⊢; linear_combination w_B.im * hv1 +
          (u - τ • d).im * hv2
      exact (mul_eq_zero.mp him).resolve_left hne
  have horient_tri : ∀ τ ∈ Ioo (0 : ℝ) τ_b,
      sgn * orient x_far (g_pos + τ • d) (x_far + ηfun τ • w_B) < 0 := by
    intro τ hτ
    obtain ⟨_, hηp, _, h3, _, _⟩ := hbase τ hτ
    have hor : orient x_far (g_pos + τ • d) (x_far + ηfun τ • w_B) =
        -ηfun τ * (c * cross u w_B - τ * cross d w_B) := by
      simp only [orient_eq_cross]
      have h1 : g_pos + τ • d - x_far = (-c) • u + τ • d := by
        have hx : x_far = g_pos + c • u := by rw [← hxfar_eq]; abel
        rw [hx]; module
      rw [h1, add_sub_cancel_left, cross_add_left, cross_smul_left, cross_smul_left,
        cross_smul_right, cross_smul_right]; ring
    rw [hor]; nlinarith
  -- Witness `z₀ ∈ interior (△ g_τ x_far y_τ) ∩ polyRegion poly` for all small `τ`.
  have hex_τg : ∃ τg > 0, ∀ τ ∈ Ioo (0 : ℝ) (min τ_b τg),
      ∃ z₀ ∈ interior (convexHull ℝ ({g_pos + τ • d, x_far, x_far + ηfun τ • w_B} : Set ℂ)),
        z₀ ∈ polyRegion poly := by
    have hmk_int : ∀ τ ∈ Ioo (0 : ℝ) τ_b,
        let g_τ := g_pos + τ • d
        let y_τ := x_far + ηfun τ • w_B
        let wdir := (1 / 2 : ℝ) • (x_far - g_τ) + (1 / 2 : ℝ) • (y_τ - g_τ)
        wdir ≠ 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
          g_τ + s • wdir ∈ interior (convexHull ℝ ({g_τ, x_far, y_τ} : Set ℂ)) := fun τ hτ => by
      dsimp only
      set g_τ := g_pos + τ • d
      set y_τ := x_far + ηfun τ • w_B
      set wdir := (1 / 2 : ℝ) • (x_far - g_τ) + (1 / 2 : ℝ) • (y_τ - g_τ)
      have hor_neg := horient_tri τ hτ
      have hdet : orient g_τ x_far y_τ ≠ 0 := by
        have hcyc : orient g_τ x_far y_τ = -orient x_far g_τ y_τ := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        intro h0; rw [h0] at hcyc
        have h0' : orient x_far g_τ y_τ = 0 := by linarith
        rw [h0', mul_zero] at hor_neg; linarith
      refine ⟨fun h0 => hdet (by
        simp only [orient_eq_cross]
        have h2 : (1 / 2 : ℝ) • ((x_far - g_τ) + (y_τ - g_τ)) = 0 := by rw [smul_add]; exact h0
        have hy : y_τ - g_τ = -(x_far - g_τ) :=
          eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h2).resolve_left (by norm_num))
        rw [hy, cross_neg_right, cross_self, neg_zero]), fun s hsI => ?_⟩
      rw [mem_interior_convexHull_triple_iff hdet]
      have hrew : g_τ + s • wdir = (1 - s) • g_τ + (s / 2) • x_far + (s / 2) • y_τ := by
        dsimp only [wdir]; module
      have ho1 : orient (g_τ + s • wdir) x_far y_τ = (1 - s) * orient g_τ x_far y_τ := by
        rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have ho2 : orient g_τ (g_τ + s • wdir) y_τ = (s / 2) * orient g_τ x_far y_τ := by
        rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have ho3 : orient g_τ x_far (g_τ + s • wdir) = (s / 2) * orient g_τ x_far y_τ := by
        rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      simp only [ho1, ho2, ho3, mul_div_cancel_right₀ _ hdet]
      exact ⟨by linarith [hsI.2], by linarith [hsI.1], by linarith [hsI.1]⟩
    by_cases hg_bd : g_pos ∈ poly.boundary ℝ
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hg_bd
      obtain ⟨hd_par, hu_pos⟩ := hg_edge j hj
      set dj := poly (nextVertex j) - poly j
      have hdj_ne : dj ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
      have hcol : ∃ lam : ℝ, d = lam • dj := by
        by_cases hre : dj.re ≠ 0
        · refine ⟨d.re / dj.re, Complex.ext ?_ ?_⟩
          · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
          · simp only [Complex.smul_im,
            smul_eq_mul]; simp only [cross_eq_re_im] at hd_par; field_simp [hre]; linarith
        · push Not at hre
          have him : dj.im ≠ 0 := fun him => hdj_ne (Complex.ext hre him)
          refine ⟨d.im / dj.im, Complex.ext ?_ ?_⟩
          · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
            simp only [cross_eq_re_im] at hd_par; rw [hre, zero_mul, zero_sub,
              neg_eq_zero] at hd_par
            exact (mul_eq_zero.mp hd_par).resolve_left him
          · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
      obtain ⟨lam, hlam⟩ := hcol
      have hlam_ne : lam ≠ 0 := fun h0 => hd_ne (by rw [hlam, h0, zero_smul])
      rw [Polygon.edgeSet_eq_image_edgePath] at hj
      obtain ⟨sg, hsgI, hsg⟩ := hj
      have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
        hg_nv j (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
      have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
        hg_nv (nextVertex j) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
      have hev_y : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d)) := by
        have hcont_y : ContinuousAt (fun τ : ℝ =>
            cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d))) 0 := by
          have : (fun τ : ℝ => cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d))) =
              fun τ => dj.re * ((x_far - g_pos).im + ηfun τ * w_B.im - τ * d.im) -
                dj.im * ((x_far - g_pos).re + ηfun τ * w_B.re - τ * d.re) := by
            funext τ; simp only [cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [this]
          exact ((continuousAt_const.mul ((continuousAt_const.add
            (hη_cont.mul continuousAt_const)).sub (continuousAt_id.mul continuousAt_const))).sub
            (continuousAt_const.mul ((continuousAt_const.add
              (hη_cont.mul continuousAt_const)).sub (continuousAt_id.mul continuousAt_const))))
        refine hcont_y.eventually (lt_mem_nhds ?_)
        have hη0 : ηfun 0 = 0 := by simp [ηfun]
        simp only [hη0, zero_smul, add_zero, hxfar_eq, cross_smul_right]
        exact mul_pos (by linarith) hu_pos
      obtain ⟨δy, hδy, hbally⟩ := Metric.eventually_nhds_iff.mp hev_y
      set τg := min δy (min sg (1 - sg) / (2 * |lam|))
      have hτg : 0 < τg := lt_min hδy (div_pos (lt_min hsg0 (by linarith)) (by positivity))
      refine ⟨τg, hτg, fun τ hτ => ?_⟩
      have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      obtain ⟨hwdir_ne, hz_int⟩ := hmk_int τ hτ_b'
      set g_τ := g_pos + τ • d
      set y_τ := x_far + ηfun τ • w_B
      set wdir := (1 / 2 : ℝ) • (x_far - g_τ) + (1 / 2 : ℝ) • (y_τ - g_τ)
      have hsg_τ : sg + τ * lam ∈ Ioo (0 : ℝ) 1 := by
        have hbound : |τ * lam| < min sg (1 - sg) / 2 := by
          rw [abs_mul, abs_of_pos hτ.1]
          have h1 : τ < min sg (1 - sg) / (2 * |lam|) :=
            lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
          have h2 := mul_lt_mul_of_pos_right h1 (abs_pos.mpr hlam_ne)
          have h3 : min sg (1 - sg) / (2 * |lam|) * |lam| = min sg (1 - sg) / 2 := by
            field_simp [(abs_pos.mpr hlam_ne).ne']
          linarith
        have hab := abs_lt.mp hbound
        exact ⟨by linarith [min_le_left sg (1 - sg)], by linarith [min_le_right sg (1 - sg)]⟩
      have hbp_gτ : poly.boundaryParam ((j.val : ℝ) + (sg + τ * lam)) = g_τ := by
        rw [poly.boundaryParam_natCast_add j (Ioo_subset_Icc_self hsg_τ)]
        have hl : ∀ r : ℝ, poly.edgePath ℝ j r = poly j + r • dj := fun r => by
          have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) r
          change poly.edgePath ℝ j r = _ at this; rw [this]; dsimp only [dj]; module
        dsimp only [g_τ]; rw [hl, ← hsg, hl, hlam]; module
      obtain ⟨ρ, hρ, hleft, _⟩ :=
        exists_ball_edge_halfdisks hs hccw j (show (j.val : ℝ) + (sg + τ * lam) ∈
          Ioo (j.val : ℝ) ((j.val : ℝ) + 1) from ⟨by linarith [hsg_τ.1], by linarith [hsg_τ.2]⟩)
      rw [hbp_gτ] at hleft
      have hgj0 : cross dj (g_τ - poly j) = 0 := by
        have hl : ∀ r : ℝ, poly.edgePath ℝ j r = poly j + r • dj := fun r => by
          have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) r
          change poly.edgePath ℝ j r = _ at this; rw [this]; dsimp only [dj]; module
        have hg_eq : g_τ = poly j + (sg + τ * lam) • dj := by
          dsimp only [g_τ]; rw [← hsg, hl, hlam]; module
        rw [hg_eq, add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
      have hcx_pos : 0 < cross dj (x_far - g_τ) := by
        have : x_far - g_τ = (x_far - g_pos) - τ • d := by dsimp only [g_τ]; abel
        rw [this, cross_sub_right, cross_smul_right, hd_par, mul_zero, sub_zero, hxfar_eq,
          cross_smul_right]
        exact mul_pos (by linarith) hu_pos
      have hcy_pos : 0 < cross dj (y_τ - g_τ) := hbally (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        exact lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hw_pos : 0 < cross dj wdir := by
        dsimp only [wdir]; rw [cross_add_right, cross_smul_right, cross_smul_right]
        exact add_pos (mul_pos (by norm_num) hcx_pos) (mul_pos (by norm_num) hcy_pos)
      set s := min (1 / 2 : ℝ) (ρ / (2 * ‖wdir‖))
      have hsI : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hwdir_ne))),
         lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      refine ⟨g_τ + s • wdir, hz_int s hsI, ?_⟩
      have hball : g_τ + s • wdir ∈ Metric.ball g_τ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hsI.1]
        have h1 : s ≤ ρ / (2 * ‖wdir‖) := min_le_right _ _
        have hmul : ρ / (2 * ‖wdir‖) * ‖wdir‖ = ρ / 2 := by
          field_simp [(norm_pos_iff.mpr hwdir_ne).ne']
        have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg wdir)).trans hmul.le
        linarith
      have hpos_dj : 0 < cross dj (g_τ + s • wdir - poly j) := by
        have hsub : g_τ + s • wdir - poly j = (g_τ - poly j) + s • wdir := by abel
        rw [hsub, cross_add_right, hgj0, zero_add, cross_smul_right]
        exact mul_pos hsI.1 hw_pos
      have hint := hleft ⟨hball, hpos_dj⟩
      rw [polyInterior_eq] at hint; exact interior_subset hint
    · have hg_int : g_pos ∈ polyInterior poly := by
        rw [polyInterior_eq_sdiff hs]; exact ⟨hg_reg, hg_bd⟩
      rw [polyInterior_eq] at hg_int
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g_pos hg_int
      set τg := ρ / (2 * ‖d‖)
      have hτg : 0 < τg := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne))
      refine ⟨τg, hτg, fun τ hτ => ?_⟩
      have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      obtain ⟨hwdir_ne, hz_int⟩ := hmk_int τ hτ_b'
      set g_τ := g_pos + τ • d
      set y_τ := x_far + ηfun τ • w_B
      set wdir := (1 / 2 : ℝ) • (x_far - g_τ) + (1 / 2 : ℝ) • (y_τ - g_τ)
      have hgτ_int : g_τ ∈ interior (polyRegion poly) := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hτ.1]
        have h1 : τ < ρ / (2 * ‖d‖) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
        have h2 := mul_lt_mul_of_pos_right h1 (norm_pos_iff.mpr hd_ne)
        have h3 : ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp [(norm_pos_iff.mpr hd_ne).ne']
        linarith)
      obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.mp isOpen_interior g_τ hgτ_int
      set s := min (1 / 2 : ℝ) (ρ' / (2 * ‖wdir‖))
      have hsI : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hρ' (mul_pos two_pos (norm_pos_iff.mpr hwdir_ne))),
         lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      refine ⟨g_τ + s • wdir, hz_int s hsI, interior_subset (hball' ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsI.1]
      have h1 : s ≤ ρ' / (2 * ‖wdir‖) := min_le_right _ _
      have hmul : ρ' / (2 * ‖wdir‖) * ‖wdir‖ = ρ' / 2 := by
        field_simp [(norm_pos_iff.mpr hwdir_ne).ne']
      have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg wdir)).trans hmul.le
      linarith
  -- For each edge `j : Fin n`, find `τ_j > 0` such that `E_j` misses `interior (△ g_τ x_far y_τ)`.
  have hmiss_edge : ∀ j : Fin n, ∃ τj > 0, ∀ τ ∈ Ioo (0 : ℝ) (min τ_b τj),
      Disjoint (interior (convexHull ℝ ({g_pos + τ • d, x_far, x_far + ηfun τ • w_B} : Set ℂ)))
        (poly.edgeSet ℝ j) := by
    intro j
    by_cases hdisj : Disjoint (poly.edgeSet ℝ j) (segment ℝ g_pos x_far)
    · have hEj_comp : IsCompact (poly.edgeSet ℝ j) := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        have hcont : Continuous (poly.edgePath ℝ j) := by
          have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
              fun s => (1 - s) • poly j + s • poly (nextVertex j) := funext fun s =>
            AffineMap.lineMap_apply_module _ _ _
          rw [hlin]; fun_prop
        exact isCompact_Icc.image hcont
      have hseg_comp : IsCompact (segment ℝ g_pos x_far) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      obtain ⟨⟨a, b⟩, ⟨haE, hbS⟩, hmin⟩ :=
        (hEj_comp.prod hseg_comp).exists_isMinOn
          ⟨⟨poly j, g_pos⟩, poly.apply_mem_edgeSet_self ℝ j, left_mem_segment ℝ _ _⟩
          (continuous_fst.dist continuous_snd).continuousOn
      have hd_pos : 0 < dist a b := dist_pos.mpr fun heq =>
        Set.disjoint_left.mp hdisj haE (heq ▸ hbS)
      have hev_small : ∀ᶠ τ in 𝓝 (0 : ℝ),
          |τ| * ‖d‖ + |ηfun τ| * ‖w_B‖ < dist a b / 2 := by
        have hc_sm : ContinuousAt (fun τ : ℝ => |τ| * ‖d‖ + |ηfun τ| * ‖w_B‖) 0 :=
          ((continuous_abs.continuousAt.mul continuousAt_const).add
            ((continuous_abs.continuousAt.comp hη_cont).mul continuousAt_const))
        refine hc_sm.eventually (gt_mem_nhds ?_)
        have hη0 : ηfun 0 = 0 := by simp [ηfun]
        simpa [hη0] using half_pos hd_pos
      obtain ⟨τj, hτj, hball_j⟩ := Metric.eventually_nhds_iff.mp hev_small
      refine ⟨τj, hτj, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      have hdet : orient (g_pos + τ • d) x_far (x_far + ηfun τ • w_B) ≠ 0 := by
        have h1 := horient_tri τ hτ_b'
        have hcyc : orient (g_pos + τ • d) x_far (x_far + ηfun τ • w_B) =
            -orient x_far (g_pos + τ • d) (x_far + ηfun τ • w_B) := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        intro h0; rw [h0] at hcyc
        have h0' : orient x_far (g_pos + τ • d) (x_far + ηfun τ • w_B) = 0 := by linarith
        rw [h0', mul_zero] at h1; linarith
      obtain ⟨l1, l2, l3, hl1, hl2, hl3, hsum, hcomb⟩ :=
        exists_barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
      set w := l1 • g_pos + (l2 + l3) • x_far
      have hw_seg : w ∈ segment ℝ g_pos x_far :=
        ⟨l1, l2 + l3, hl1, add_nonneg hl2 hl3, by linarith, rfl⟩
      have hdist_le : dist z w ≤ |τ| * ‖d‖ + |ηfun τ| * ‖w_B‖ := by
        rw [dist_eq_norm, ← hcomb]
        have hsub : l1 • (g_pos + τ • d) + l2 • x_far + l3 • (x_far + ηfun τ • w_B) - w =
            (l1 * τ) • d + (l3 * ηfun τ) • w_B := by dsimp only [w]; module
        rw [hsub]
        have htri := norm_add_le ((l1 * τ) • d) ((l3 * ηfun τ) • w_B)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hl1, abs_of_nonneg hl3] at htri
        have h1 : l1 * |τ| * ‖d‖ ≤ 1 * |τ| * ‖d‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg τ))
            (norm_nonneg d)
        have h2 : l3 * |ηfun τ| * ‖w_B‖ ≤ 1 * |ηfun τ| * ‖w_B‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
            (norm_nonneg w_B)
        linarith
      have hmin_zw : dist a b ≤ dist z w :=
        hmin (show (z, w) ∈ poly.edgeSet ℝ j ×ˢ segment ℝ g_pos x_far from ⟨hzE, hw_seg⟩)
      have hsmall := hball_j (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _))
      linarith
    by_cases hr1_E : poly r₁ ∈ poly.edgeSet ℝ j
    · refine ⟨1, one_pos, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      obtain ⟨_, _, _, _, hprev_p, hnext_p⟩ := hbase τ hτ_b'
      obtain ⟨c_τ, hc_τ, hcol_τ⟩ := hray_col τ hτ_b'
      set g_τ := g_pos + τ • d
      set y_τ := x_far + ηfun τ • w_B
      have hor_neg := horient_tri τ hτ_b'
      have hdet : orient x_far g_τ y_τ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hor_neg; linarith
      have hzT' : z ∈ interior (convexHull ℝ ({x_far, g_τ, y_τ} : Set ℂ)) := by
        have hset : ({g_τ, x_far, y_τ} : Set ℂ) = {x_far, g_τ, y_τ} := by ext p; simp [or_left_comm]
        rwa [← hset]
      obtain ⟨h1_pos, _, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT'
      have hmul_pos : 0 < orient z g_τ y_τ * orient x_far g_τ y_τ := by
        have h := mul_pos h1_pos (sq_pos_of_ne_zero hdet)
        have hsimp : orient z g_τ y_τ / orient x_far g_τ y_τ * orient x_far g_τ y_τ ^ 2 =
            orient z g_τ y_τ * orient x_far g_τ y_τ := by field_simp [hdet]
        linarith
      have hcyc : orient z g_τ y_τ = orient g_τ y_τ z := by
        simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
          Complex.sub_im]; ring
      have hrel : orient g_τ y_τ z = c_τ * cross (u - τ • d) (z - poly r₁) := by
        simp only [orient_eq_cross]
        have hsub : z - g_τ = (poly r₁ - g_τ) + (z - poly r₁) := by abel
        have hdiff : poly r₁ - g_τ = u - τ • d := by dsimp only [u, g_τ]; abel
        rw [hcol_τ, hsub, hdiff, cross_smul_left, cross_add_right, cross_self, zero_add]
      have hr1_end : j = r₁ ∨ nextVertex j = r₁ := by
        have hmem_e := poly.apply_mem_edgeSet_self ℝ r₁
        by_cases hjr : j = r₁
        · exact Or.inl hjr
        · rcases hs.eq_vertex_of_mem_edgeSet hjr hr1_E hmem_e with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inr h1.symm
          · exfalso
            have hv := hs.injOn_boundaryParam
              (show (j.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.isLt⟩)
              (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
              (by rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact h2.symm)
            exact hjr (Fin.ext (by exact_mod_cast hv))
      have hcr_z_nn : 0 ≤ sgn * cross (u - τ • d) (z - poly r₁) := by
        rw [Polygon.edgeSet_eq_image_edgePath] at hzE
        obtain ⟨s, hsI, rfl⟩ := hzE
        have hl : poly.edgePath ℝ j s = (1 - s) • poly j + s • poly (nextVertex j) :=
          AffineMap.lineMap_apply_module _ _ _
        rcases hr1_end with rfl | hnj
        · have hsub : poly.edgePath ℝ j s - poly j = s • (poly (nextVertex j) - poly j) := by
            rw [hl]; module
          rw [hsub, cross_smul_right]
          have : sgn * (s * cross (u - τ • d) (poly (nextVertex j) - poly j)) =
              s * (sgn * cross (u - τ • d) (poly (nextVertex j) - poly j)) := by ring
          rw [this]; exact mul_nonneg hsI.1 hnext_p.le
        · have hj_prev : j = prevVertex r₁ := by rw [← hnj, prevVertex_nextVertex]
          rw [hj_prev] at hl ⊢; rw [nextVertex_prevVertex] at hl
          have hsub : poly.edgePath ℝ (prevVertex r₁) s - poly r₁ =
              (1 - s) • (poly (prevVertex r₁) - poly r₁) := by rw [hl]; module
          rw [hsub, cross_smul_right]
          have : sgn * ((1 - s) * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁)) =
              (1 - s) * (sgn * cross (u - τ • d) (poly (prevVertex r₁) - poly r₁)) := by ring
          rw [this]; exact mul_nonneg (sub_nonneg.mpr hsI.2) hprev_p.le
      have hprod : (sgn * orient g_τ y_τ z) * (sgn * orient x_far g_τ y_τ) =
          orient z g_τ y_τ * orient x_far g_τ y_τ := by
        rw [hcyc]; linear_combination (orient g_τ y_τ z * orient x_far g_τ y_τ) * hsgn_sq
      have hgn : 0 ≤ sgn * orient g_τ y_τ z := by
        rw [hrel]; have : sgn * (c_τ * cross (u - τ • d) (z - poly r₁)) =
          c_τ * (sgn * cross (u - τ • d) (z - poly r₁)) := by ring
        rw [this]; exact mul_nonneg hc_τ.le hcr_z_nn
      have hnp : (sgn * orient g_τ y_τ z) * (sgn * orient x_far g_τ y_τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hgn hor_neg.le
      linarith
    have hmeet_end : x_far ∈ poly.edgeSet ℝ j ∨ g_pos ∈ poly.edgeSet ℝ j := by
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨w, hwE, hwS⟩ := hdisj
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hwS
      rcases eq_or_lt_of_le ha with ha0 | ha'
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1, zero_smul, one_smul, zero_add] at hwE
        exact Or.inl hwE
      rcases eq_or_lt_of_le hb with hb0 | hb'
      · have ha1 : a = 1 := by linarith
        rw [← hb0, ha1, zero_smul, one_smul, add_zero] at hwE
        exact Or.inr hwE
      · exact absurd (hopen_uniq j _ hwE ⟨a, b, ha', hb', hab, rfl⟩ ▸ hwE) hr1_E
    rcases hmeet_end with hxE | hgE
    · by_cases hjeB : j = e_B
      · subst hjeB
        refine ⟨1, one_pos, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
        obtain ⟨_, hηp, hηlt, _, _, _⟩ := hbase τ hτ_b'
        set g_τ := g_pos + τ • d
        set y_τ := x_far + ηfun τ • w_B
        have hor_neg := horient_tri τ hτ_b'
        have hdet : orient x_far g_τ y_τ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hor_neg; linarith
        have hzT' : z ∈ interior (convexHull ℝ ({x_far, g_τ, y_τ} : Set ℂ)) := by
          have hset : ({g_τ, x_far, y_τ} : Set ℂ) = {x_far, g_τ, y_τ} := by
            ext p; simp [or_left_comm]
          rwa [← hset]
        obtain ⟨_, h2_pos, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT'
        have hyE : y_τ ∈ poly.edgeSet ℝ j := heB_seg (ηfun τ) ⟨hηp.le, hηlt.le⟩
        have hcr0 : orient x_far z y_τ = 0 := by
          have h1 := edgeSet_on_line j hxE z hzE
          have h2 := edgeSet_on_line j hxE y_τ hyE
          have hdj_ne : poly (nextVertex j) - poly j ≠ 0 :=
            sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
          simp only [orient_eq_cross]
          by_cases hre : (poly (nextVertex j) - poly j).re ≠ 0
          · apply mul_left_cancel₀ hre; simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
            linear_combination (z - x_far).re * h2 - (y_τ - x_far).re * h1
          · push Not at hre
            have him : (poly (nextVertex j) - poly j).im ≠ 0 :=
              fun him => hdj_ne (Complex.ext hre him)
            apply mul_left_cancel₀ him; simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
            linear_combination (z - x_far).im * h2 - (y_τ - x_far).im * h1
        rw [hcr0, zero_div] at h2_pos; linarith
      · have hoth := hxfar_other j hxE hjeB
        have hnext_mem : poly (nextVertex j) ∈ poly.edgeSet ℝ j := by
          rw [Polygon.edgeSet_eq_image_edgePath]
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Polygon.edgePath, nextVertex_eq_finRotate]⟩
        have hex_end : ∃ wj : ℂ, sgn * cross u wj < 0 ∧
            ∀ z ∈ poly.edgeSet ℝ j, ∃ s : ℝ, 0 ≤ s ∧ z - x_far = s • wj := by
          rw [Polygon.edgeSet_eq_image_edgePath] at hxE
          obtain ⟨sx, hsxI, hsx⟩ := hxE
          have hl : ∀ s : ℝ, poly.edgePath ℝ j s =
              poly j + s • (poly (nextVertex j) - poly j) := fun s => by
            have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) s
            change poly.edgePath ℝ j s = _ at this; rw [this]; module
          have hne_end : sx = 0 ∨ sx = 1 := by
            by_contra hnot; push Not at hnot
            have hsx0 : 0 < sx := lt_of_le_of_ne hsxI.1 (Ne.symm hnot.1)
            have hsx1 : sx < 1 := lt_of_le_of_ne hsxI.2 hnot.2
            have h1 := hoth (poly j) (poly.apply_mem_edgeSet_self ℝ j) (fun h => by
              have h0 : sx • (poly (nextVertex j) - poly j) = 0 := by
                have htmp := (hl sx).symm.trans hsx; rw [← h] at htmp
                exact add_left_cancel (htmp.trans (add_zero (poly j)).symm)
              rcases smul_eq_zero.mp h0 with h' | h'
              · linarith
              · exact (hs.hasNondegenerateEdges j) (sub_eq_zero.mp h').symm)
            have h2 := hoth (poly (nextVertex j)) hnext_mem (fun h => by
              have h0 : (1 - sx) • (poly (nextVertex j) - poly j) = 0 := by
                have := (hl sx).symm.trans hsx; rw [← h] at this
                have hsub : poly (nextVertex j) - (poly j + sx • (poly (nextVertex j) - poly j)) =
                    (1 - sx) • (poly (nextVertex j) - poly j) := by module
                rw [this] at hsub; simpa using hsub.symm
              rcases smul_eq_zero.mp h0 with h' | h'
              · linarith
              · exact (hs.hasNondegenerateEdges j) (sub_eq_zero.mp h').symm)
            have hrel1 : poly j - x_far = (-sx) • (poly (nextVertex j) - poly j) := by
              rw [← hsx, hl sx]; module
            have hrel2 : poly (nextVertex j) - x_far =
              (1 - sx) • (poly (nextVertex j) - poly j) := by
              rw [← hsx, hl sx]; module
            rw [hrel1, cross_smul_right] at h1; rw [hrel2, cross_smul_right] at h2
            nlinarith
          rcases hne_end with rfl | rfl
          · have hx0 : x_far = poly j := by rw [← hsx, hl 0, zero_smul, add_zero]
            refine ⟨poly (nextVertex j) - poly j, ?_, fun z hz => ?_⟩
            · have hne : poly (nextVertex j) ≠ x_far := by
                rw [hx0]; exact (hs.hasNondegenerateEdges j).symm
              simpa [hx0] using hoth (poly (nextVertex j)) hnext_mem hne
            · rw [Polygon.edgeSet_eq_image_edgePath] at hz
              obtain ⟨sz, hszI, rfl⟩ := hz
              exact ⟨sz, hszI.1, by rw [hl sz, hx0]; abel⟩
          · have hx1 : x_far = poly (nextVertex j) := by rw [← hsx, hl 1, one_smul]; abel
            refine ⟨poly j - poly (nextVertex j), ?_, fun z hz => ?_⟩
            · have hne : poly j ≠ x_far := by rw [hx1]; exact hs.hasNondegenerateEdges j
              simpa [hx1] using hoth (poly j) (poly.apply_mem_edgeSet_self ℝ j) hne
            · rw [Polygon.edgeSet_eq_image_edgePath] at hz
              obtain ⟨sz, hszI, rfl⟩ := hz
              exact ⟨1 - sz, sub_nonneg.mpr hszI.2, by rw [hl sz, hx1]; module⟩
        obtain ⟨wj, hwj_neg, hwj_rep⟩ := hex_end
        have hev_j : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < sgn * cross ((-c) • u + τ • d) wj := by
          have hc_j : Continuous (fun τ : ℝ => sgn * cross ((-c) • u + τ • d) wj) := by
            simp only [cross_eq_re_im]; fun_prop
          refine (hc_j.tendsto 0).eventually (lt_mem_nhds ?_)
          simp only [zero_smul, add_zero, cross_smul_left]
          have : sgn * (-c * cross u wj) = (-c) * (sgn * cross u wj) := by ring
          rw [this]; nlinarith
        obtain ⟨τj, hτj, hball_j⟩ := Metric.eventually_nhds_iff.mp hev_j
        refine ⟨τj, hτj, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
        set g_τ := g_pos + τ • d
        set y_τ := x_far + ηfun τ • w_B
        have hor_neg := horient_tri τ hτ_b'
        have hdet : orient x_far g_τ y_τ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hor_neg; linarith
        have hzT' : z ∈ interior (convexHull ℝ ({x_far, g_τ, y_τ} : Set ℂ)) := by
          have hset : ({g_τ, x_far, y_τ} : Set ℂ) = {x_far, g_τ, y_τ} := by
            ext p; simp [or_left_comm]
          rwa [← hset]
        obtain ⟨_, _, h3_pos⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT'
        have hmul_pos : 0 < orient x_far g_τ z * orient x_far g_τ y_τ := by
          have h := mul_pos h3_pos (sq_pos_of_ne_zero hdet)
          have hsimp : orient x_far g_τ z / orient x_far g_τ y_τ * orient x_far g_τ y_τ ^ 2 =
              orient x_far g_τ z * orient x_far g_τ y_τ := by field_simp [hdet]
          linarith
        obtain ⟨sz, hsz_nn, hsz_eq⟩ := hwj_rep z hzE
        have hpos_j := hball_j (by
          rw [Real.dist_eq, sub_zero,
            abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _))
        have hor_z : orient x_far g_τ z = sz * cross ((-c) • u + τ • d) wj := by
          simp only [orient_eq_cross]
          have hg_sub : g_τ - x_far = (-c) • u + τ • d := by
            have hx : x_far = g_pos + c • u := by rw [← hxfar_eq]; abel
            dsimp only [g_τ]; rw [hx]; module
          rw [hg_sub, hsz_eq, cross_smul_right]
        have hgn : 0 ≤ sgn * orient x_far g_τ z := by
          rw [hor_z]; have : sgn * (sz * cross ((-c) • u + τ • d) wj) =
            sz * (sgn * cross ((-c) • u + τ • d) wj) := by ring
          rw [this]; exact mul_nonneg hsz_nn hpos_j.le
        have hprod : (sgn * orient x_far g_τ z) * (sgn * orient x_far g_τ y_τ) =
            orient x_far g_τ z * orient x_far g_τ y_τ := by
          linear_combination (orient x_far g_τ z * orient x_far g_τ y_τ) * hsgn_sq
        have hnp : (sgn * orient x_far g_τ z) * (sgn * orient x_far g_τ y_τ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hgn hor_neg.le
        linarith
    · obtain ⟨hd_par, hu_pos⟩ := hg_edge j hgE
      set dj := poly (nextVertex j) - poly j
      have hev_y : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d)) := by
        have hcont_y : ContinuousAt (fun τ : ℝ =>
            cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d))) 0 := by
          have : (fun τ : ℝ => cross dj (x_far + ηfun τ • w_B - (g_pos + τ • d))) =
              fun τ => dj.re * ((x_far - g_pos).im + ηfun τ * w_B.im - τ * d.im) -
                dj.im * ((x_far - g_pos).re + ηfun τ * w_B.re - τ * d.re) := by
            funext τ; simp only [cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [this]
          exact ((continuousAt_const.mul ((continuousAt_const.add
            (hη_cont.mul continuousAt_const)).sub (continuousAt_id.mul continuousAt_const))).sub
            (continuousAt_const.mul ((continuousAt_const.add
              (hη_cont.mul continuousAt_const)).sub (continuousAt_id.mul continuousAt_const))))
        refine hcont_y.eventually (lt_mem_nhds ?_)
        have hη0 : ηfun 0 = 0 := by simp [ηfun]
        simp only [hη0, zero_smul, add_zero, hxfar_eq, cross_smul_right]
        exact mul_pos (by linarith) hu_pos
      obtain ⟨τj, hτj, hball_j⟩ := Metric.eventually_nhds_iff.mp hev_y
      refine ⟨τj, hτj, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hτ_b' : τ ∈ Ioo (0 : ℝ) τ_b := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      set g_τ := g_pos + τ • d
      set y_τ := x_far + ηfun τ • w_B
      have hor_neg := horient_tri τ hτ_b'
      have hdet : orient g_τ x_far y_τ ≠ 0 := by
        have hcyc : orient g_τ x_far y_τ = -orient x_far g_τ y_τ := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        intro h0; rw [h0] at hcyc
        have h0' : orient x_far g_τ y_τ = 0 := by linarith
        rw [h0', mul_zero] at hor_neg; linarith
      obtain ⟨_, h2, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
      obtain ⟨_, _, _, hsum_e, hcomb_e⟩ :=
        barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
      set c1 := orient z x_far y_τ / orient g_τ x_far y_τ
      set c2 := orient g_τ z y_τ / orient g_τ x_far y_τ
      set c3 := orient g_τ x_far z / orient g_τ x_far y_τ
      have hz_sub : z - g_τ = c2 • (x_far - g_τ) + c3 • (y_τ - g_τ) := by
        rw [← hcomb_e]
        have : c1 • g_τ + c2 • x_far + c3 • y_τ - g_τ =
            c1 • g_τ + c2 • x_far + c3 • y_τ - (c1 + c2 + c3) • g_τ := by rw [hsum_e, one_smul]
        rw [this]; module
      have hcx_pos : 0 < cross dj (x_far - g_τ) := by
        have hsub : x_far - g_τ = (x_far - g_pos) - τ • d := by dsimp only [g_τ]; abel
        rw [hsub, cross_sub_right, cross_smul_right, hd_par, mul_zero, sub_zero, hxfar_eq,
          cross_smul_right]
        exact mul_pos (by linarith) hu_pos
      have hcy_pos : 0 < cross dj (y_τ - g_τ) := hball_j (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _))
      have hcz_pos : 0 < cross dj (z - g_τ) := by
        rw [hz_sub, cross_add_right, cross_smul_right, cross_smul_right]
        exact add_pos (mul_pos h2 hcx_pos) (mul_pos h3 hcy_pos)
      have hcz_zero : cross dj (z - g_τ) = 0 := by
        have hsub : z - g_τ = (z - g_pos) - τ • d := by dsimp only [g_τ]; abel
        rw [hsub, cross_sub_right, edgeSet_on_line j hgE z hzE, cross_smul_right, hd_par,
          mul_zero, sub_zero]
      linarith
  obtain ⟨τg, hτg, hz₀_fun⟩ := hex_τg
  choose τfun hτfun_pos hτfun_disj using hmiss_edge
  set τmin := (Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty τfun
  have hτmin_pos : 0 < τmin := by rw [Finset.lt_inf'_iff]; exact fun j _ => hτfun_pos j
  set τ := min τ_b (min τg τmin) / 2
  have hτ_pos : 0 < τ := half_pos (lt_min hτ_b (lt_min hτg hτmin_pos))
  have hτ_lt_b : τ < τ_b :=
    lt_of_lt_of_le (half_lt_self (lt_min hτ_b (lt_min hτg hτmin_pos))) (min_le_left _ _)
  have hτ_lt_1 : τ < τ₁ := lt_of_lt_of_le hτ_lt_b (min_le_left _ _)
  have hτ_lt_g : τ < τg :=
    lt_of_lt_of_le (half_lt_self (lt_min hτ_b (lt_min hτg hτmin_pos)))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨_, hηp, hηlt, _, _, _⟩ := hbase τ ⟨hτ_pos, hτ_lt_b⟩
  set g_τ := g_pos + τ • d
  set y_τ := x_far + ηfun τ • w_B
  refine ⟨τ, ⟨hτ_pos, hτ_lt_1⟩, ηfun τ, ⟨hηp, hηlt⟩, hray_col τ ⟨hτ_pos, hτ_lt_b⟩, ?_⟩
  have hor_neg := horient_tri τ ⟨hτ_pos, hτ_lt_b⟩
  have hdet : orient g_τ x_far y_τ ≠ 0 := by
    have hcyc : orient g_τ x_far y_τ = -orient x_far g_τ y_τ := by
      simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re, Complex.sub_im]; ring
    intro h0; rw [h0] at hcyc
    have h0' : orient x_far g_τ y_τ = 0 := by linarith
    rw [h0', mul_zero] at hor_neg; linarith
  have hT_disj : Disjoint (interior (convexHull ℝ ({g_τ, x_far,
    y_τ} : Set ℂ))) (poly.boundary ℝ) := by
    rw [Set.disjoint_left]; intro z hzT hzbd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
    have hτ_ltj : τ < min τ_b (τfun j) :=
      lt_min hτ_lt_b (lt_of_lt_of_le (lt_of_lt_of_le
        (half_lt_self (lt_min hτ_b (lt_min hτg hτmin_pos)))
        (le_trans (min_le_right _ _) (min_le_right _ _)))
        (Finset.inf'_le τfun (Finset.mem_univ j)))
    exact Set.disjoint_left.mp (hτfun_disj j τ ⟨hτ_pos, hτ_ltj⟩) hzT hj
  obtain ⟨z₀, hz₀_int, hz₀_in⟩ := hz₀_fun τ ⟨hτ_pos, lt_min hτ_lt_b hτ_lt_g⟩
  have hint_sub : interior (convexHull ℝ ({g_τ, x_far, y_τ} : Set ℂ)) ⊆ polyRegion poly := by
    rw [polyRegion_eq]
    exact (convex_convexHull ℝ _).interior.isPreconnected.subset_filledHull hT_disj
      ⟨z₀, hz₀_int, by rwa [← polyRegion_eq]⟩
  exact (convexHull_triple_subset_closure_interior hdet).trans
    ((isClosed_polyRegion hs).closure_subset_iff.mpr hint_sub)

theorem onEdgeOrExtLine_of_two_reflex_on_ray {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {g x : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i)
    (hsees : Sees poly g x) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hr₁ : IsReflexVertex poly r₁) (hr₂ : IsReflexVertex poly r₂)
    (h1 : poly r₁ ∈ segment ℝ g x) (h2 : poly r₂ ∈ segment ℝ g x) :
    OnEdgeOrExtLine poly g (x - g) := by
  have hgx : g ≠ x := by
    rintro rfl
    rw [segment_same] at h1; exact hg_nv r₁ h1.symm
  have hsees_r : ∀ r : Fin n, poly r ∈ segment ℝ g x → Sees poly g (poly r) := fun r hr =>
    sees_iff.mpr (((convex_segment g x).segment_subset (left_mem_segment ℝ g x) hr).trans
      hsees.segment_subset)
  have h1' := h1; rw [segment_eq_image'] at h1'
  have h2' := h2; rw [segment_eq_image'] at h2'
  obtain ⟨t₁, ht₁I, ht₁⟩ := h1'
  obtain ⟨t₂, ht₂I, ht₂⟩ := h2'
  dsimp only at ht₁ ht₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁I.1 fun h0 =>
    hg_nv r₁ (by rw [← ht₁, ← h0, zero_smul, add_zero])
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂I.1 fun h0 =>
    hg_nv r₂ (by rw [← ht₂, ← h0, zero_smul, add_zero])
  have ht_ne : t₁ ≠ t₂ := fun heq => hne (Fin.ext (by
    have hpt : poly r₁ = poly r₂ := by rw [← ht₁, ← ht₂, heq]
    have := hs.injOn_boundaryParam
      (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
      (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩)
      (by rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact hpt)
    exact_mod_cast this))
  have hmk : ∀ {ra rb : Fin n}, ra ≠ rb → IsReflexVertex poly ra → IsReflexVertex poly rb →
      Sees poly g (poly rb) → poly ra ∈ openSegment ℝ g (poly rb) →
      (∃ s : ℝ, s ≠ 0 ∧ poly rb - g = s • (x - g)) →
      OnEdgeOrExtLine poly g (x - g) := by
    intro ra rb hab hra hrb hsb hop ⟨s, hs_ne, hvec⟩
    obtain ⟨hvis, hg_vext⟩ := mem_vertexExtensionSeg_of_openSegment hs hab.symm hsb hop
    right
    refine ⟨vertexExtensionSeg poly rb ra,
      mem_allExtensions_iff.mpr (Or.inr ⟨rb, ra, hab.symm, hrb, hra, hvis, rfl⟩), hg_vext,
      fun z hz => ?_⟩
    rw [vertexExtensionSeg_eq, segment_eq_image'] at hg_vext hz
    obtain ⟨tg, _, htg⟩ := hg_vext; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
    set dv := poly ra - poly rb
    have hzg : z - g = ((tz - tg) *
        (1 + rayExtent poly (poly ra) dv + rayExtent poly (poly rb) (-dv))) • dv := by
      rw [← htz, ← htg]; dsimp only [dv]; module
    obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hop
    have hdv : dv = (-α * s) • (x - g) := by
      dsimp only [dv]; rw [← hcomb]
      have : α • g + β • poly rb - poly rb = α • g + β • poly rb - (α + β) • poly rb := by
        rw [hαβ, one_smul]
      rw [this, show α • g + β • poly rb - (α + β) • poly rb = (-α) • (poly rb - g) by module,
        hvec]; module
    rw [hzg, hdv, smul_smul, cross_smul_right, cross_self, mul_zero]
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · refine hmk hne hr₁ hr₂ (hsees_r r₂ h2) ?_ ⟨t₂, ht₂_pos.ne', by rw [← ht₂]; module⟩
    refine ⟨1 - t₁ / t₂, t₁ / t₂, sub_pos.mpr ((div_lt_one ht₂_pos).mpr hlt),
      div_pos ht₁_pos ht₂_pos, by ring, ?_⟩
    rw [← ht₁, ← ht₂]
    have : (1 - t₁ / t₂) • g + (t₁ / t₂) • (g + t₂ • (x - g)) =
        g + (t₁ / t₂ * t₂) • (x - g) := by module
    rw [this, div_mul_cancel₀ _ ht₂_pos.ne']
  · refine hmk hne.symm hr₂ hr₁ (hsees_r r₁ h1) ?_ ⟨t₁, ht₁_pos.ne', by rw [← ht₁]; module⟩
    refine ⟨1 - t₂ / t₁, t₂ / t₁, sub_pos.mpr ((div_lt_one ht₁_pos).mpr hgt),
      div_pos ht₂_pos ht₁_pos, by ring, ?_⟩
    rw [← ht₁, ← ht₂]
    have : (1 - t₂ / t₁) • g + (t₂ / t₁) • (g + t₁ • (x - g)) =
        g + (t₂ / t₁ * t₁) • (x - g) := by module
    rw [this, div_mul_cancel₀ _ ht₁_pos.ne']


/-- Two vectors in `ℂ` with `a ≠ 0` and `cross a b = 0` are real scalar multiples. -/
theorem exists_smul_of_cross_eq_zero {a b : ℂ} (ha : a ≠ 0) (h0 : cross a b = 0) :
    ∃ s : ℝ, b = s • a := by
  by_cases hre : a.re ≠ 0
  · refine ⟨b.re / a.re, Complex.ext ?_ ?_⟩
    · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
    · simp only [Complex.smul_im,
      smul_eq_mul]; simp only [cross_eq_re_im] at h0; field_simp [hre]; linarith
  · push Not at hre
    have him : a.im ≠ 0 := fun him => ha (Complex.ext hre him)
    refine ⟨b.im / a.im, Complex.ext ?_ ?_⟩
    · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
      simp only [cross_eq_re_im] at h0; rw [hre, zero_mul, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left him
    · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm

/-- If a vertex `poly v` visible from non-vertex `g` has an incident edge pointing positively along
`g - poly v` and `cross u (g - poly v) = 0`, then `OnEdgeOrExtLine poly g u`. -/
theorem onEdgeOrExtLine_of_collinear_chain_vertex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g u : ℂ} (hnv : ∀ i : Fin n, g ≠ poly i)
    (v : Fin n) (dir : Bool) (hsv : Sees poly g (poly v)) (hcrv : cross u (g - poly v) = 0)
    (hdir : ∃ s : ℝ, 0 < s ∧
      (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v = s • (g - poly v)) :
    OnEdgeOrExtLine poly g u := by
  have hgv_ne : g - poly v ≠ 0 := sub_ne_zero.mpr (hnv v)
  have hpar : ∀ z : ℂ, cross (g - poly v) z = 0 → cross u z = 0 := fun z hz => by
    by_cases hre : (g - poly v).re ≠ 0
    · apply mul_left_cancel₀ hre; simp only [cross_eq_re_im] at hz hcrv ⊢; rw [mul_zero]
      linear_combination u.re * hz + z.re * hcrv
    · push Not at hre
      have him : (g - poly v).im ≠ 0 := fun him => hgv_ne (Complex.ext hre him)
      apply mul_left_cancel₀ him; simp only [cross_eq_re_im] at hz hcrv ⊢; rw [mul_zero]
      linear_combination u.im * hz + z.im * hcrv
  rcases collinear_chain_to_edge_or_extension hs hccw hnv v dir hsv hdir with
    ⟨k, hgk, hcrk⟩ | ⟨r, dir', href, hgr, hcr⟩
  · exact Or.inl ⟨k, hgk, hpar _ hcrk⟩
  · right
    refine ⟨edgeExtensionSeg poly r dir',
      mem_allExtensions_iff.mpr (Or.inl ⟨r, dir', href, rfl⟩), hgr, fun z hz => ?_⟩
    rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr hz
    obtain ⟨tg, _, htg⟩ := hgr; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
    set d' := poly r - if dir' then poly (prevVertex r) else poly (nextVertex r)
    have hzg : z - g = ((tz - tg) * rayExtent poly (poly r) d') • d' := by
      rw [← htz, ← htg]; module
    rw [hzg, cross_smul_right, hpar _ hcr, mul_zero]

end Papers.arxiv_2412_15053
