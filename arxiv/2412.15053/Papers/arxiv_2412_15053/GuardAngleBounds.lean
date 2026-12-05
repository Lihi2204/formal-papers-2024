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

public import Papers.arxiv_2412_15053.GuardAngleTwoPiHelpers

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict Covering-Angle Bounds (`0 < guardAngle g < 2π`)

This module completes the proof that every guard `g = Γ*.guards i` of a `(guardAngle, span)`-maximal
optimal guarding of a non-star-shaped simple CCW polygon (under `hnoQ`) satisfies
`guardAngle g < 2 * Real.pi`, and hence `guardAngle g = g.coveringAngle` with
`0 < g.coveringAngle < 2 * Real.pi`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-- `ZMod.finEquiv n` intertwines `nextVertex` with `+ 1`. -/
theorem zmod_finEquiv_nextVertex {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n (nextVertex i) = ZMod.finEquiv n i + 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change ZMod.finEquiv (m + 1) (finRotate (m + 1) i) = _
    rw [finRotate_apply, map_add, map_one]

/-- For nonzero `u, v : ℂ`, `ccwAngle0 u v = 0` iff `v` is a positive multiple of `u`. -/
theorem ccwAngle0_eq_zero_iff_exists_pos_smul {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ccwAngle0 u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rw [ccwAngle0_eq_zero_iff hu hv]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨(v / u).re, hre, ?_⟩
    have h1 : v / u = ((v / u).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [Complex.real_smul, ← h1, div_mul_cancel₀ _ hu]
  · rintro ⟨c, hc, rfl⟩
    have h1 : (c • u) / u = (c : ℂ) := by
      rw [Complex.real_smul, mul_div_cancel_right₀ _ hu]
    rw [h1]; exact ⟨by simpa using hc, by simp⟩

/-- Every guard `g = Γ.guards i` of a `(guardAngle, span)`-maximal optimal guarding under `hnoQ`
satisfies `guardAngle g < 2 * Real.pi`. -/
theorem guardAngle_lt_two_pi_of_maxAngleSpan {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    guardAngle (Γ.guards i) < 2 * Real.pi := by
  set g := Γ.guards i
  obtain ⟨hnotQ, hnv, hf_ne, hl_ne, hlt, hspan⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  refine lt_of_le_of_ne (guardAngle_le_two_pi g) fun h2pi => ?_
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hl_ne
  have hccw0 : ccwAngle0 u v = 0 := by
    by_contra hne0
    have heq := guardAngle_eq_coveringAngle_of_ne_zero hf_ne hl_ne
      (by rwa [ContiguousGuard.coveringAngle_eq])
    rw [ContiguousGuard.coveringAngle_eq] at heq
    linarith [ccwAngle0_lt_two_pi u v]
  obtain ⟨c, hc_pos, hv_eq⟩ := (ccwAngle0_eq_zero_iff_exists_pos_smul hu_ne hv_ne).mp hccw0
  have hc_ne1 : c ≠ 1 := by
    intro h1; rw [h1, one_smul] at hv_eq
    have hfl : g.lastEndpoint = g.firstEndpoint := sub_left_inj.mp hv_eq
    rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.firstEndpoint_eq] at hfl
    obtain ⟨k, hk⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp hfl
    have hk0 : k = 0 := by
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith
      have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
      have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk; linarith
  have hnot_line_u : ¬ OnEdgeOrExtLine poly g.pos u := fun hline =>
    slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt hu_ne hline
      (Or.inl (by rw [cross_self]))
      (Or.inl (by change cross v u ≤ 0; rw [hv_eq, cross_smul_left, cross_self, mul_zero]))
  have hnot_line_v : ¬ OnEdgeOrExtLine poly g.pos v := fun hlin => by
    apply hnot_line_u
    rcases hlin with ⟨k, hgk, hcrk⟩ | ⟨S, hS, hgS, hlS⟩
    · exact Or.inl ⟨k, hgk,
        (mul_eq_zero.mp (by rw [hv_eq, cross_smul_left] at hcrk; exact hcrk)).resolve_left
          hc_pos.ne'⟩
    · exact Or.inr ⟨S, hS, hgS, fun z hz =>
        (mul_eq_zero.mp
          (by have := hlS z hz; rw [hv_eq, cross_smul_left] at this; exact this)).resolve_left
          hc_pos.ne'⟩
  have hex_opp := two_pi_exists_opp hs hccw g hspan hf_ne hl_ne h2pi
  rcases lt_or_gt_of_ne hc_ne1 with hc_lt1 | hc_gt1
  · -- Case `0 < c < 1`: `lastEndpoint ∈ openSegment g.pos firstEndpoint`, extend CW.
    have hinv_gt : 1 < 1 / c := (one_lt_div hc_pos).mpr hc_lt1
    have hxfar_eq : g.firstEndpoint - g.pos = (1 / c) • v := by
      change u = (1 / c) • v; rw [hv_eq, smul_smul, one_div_mul_cancel hc_pos.ne', one_smul]
    have hle_open : g.lastEndpoint ∈ openSegment ℝ g.pos g.firstEndpoint := by
      refine ⟨1 - c, c, by linarith, hc_pos, by ring, ?_⟩
      have h1 : g.lastEndpoint = g.pos + c • u := by dsimp only [u, v] at hv_eq; rw [← hv_eq]; abel
      rw [h1]; dsimp only [u]; module
    have hle_bd : g.lastEndpoint ∈ poly.boundary ℝ := by
      rw [ContiguousGuard.lastEndpoint_eq]; exact poly.boundaryParam_mem_boundary g.endParam
    obtain ⟨j_le, hj_le⟩ := mem_iUnion.mp hle_bd
    have hsees_fe : Sees poly g.pos g.firstEndpoint :=
      ContiguousGuard.firstEndpoint_eq g ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩
    obtain ⟨r₁, href₁, hr₁_eq⟩ := two_pi_open_must_be_reflex hs hccw hnv hnot_line_u
      hsees_fe ⟨1, one_pos, (one_smul _ _).symm⟩ j_le g.lastEndpoint hj_le hle_open
    have hopen_uniq : ∀ (j : Fin n) (w : ℂ), w ∈ poly.edgeSet ℝ j →
        w ∈ openSegment ℝ g.pos g.firstEndpoint → w = poly r₁ := by
      intro j w hwE hwO
      obtain ⟨r', hr', rfl⟩ := two_pi_open_must_be_reflex hs hccw hnv hnot_line_u
        hsees_fe ⟨1, one_pos, (one_smul _ _).symm⟩ j w hwE hwO
      by_contra hne
      have hrne : r' ≠ r₁ := fun h => hne (congrArg poly h)
      exact hnot_line_u (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_fe hrne hr' href₁
        (openSegment_subset_segment ℝ _ _ hwO) (hr₁_eq ▸ openSegment_subset_segment ℝ _ _ hle_open))
    have hno_ref_last : ∀ r : Fin n, IsReflexVertex poly r →
        poly r ∈ openSegment ℝ g.pos g.lastEndpoint → False := fun r hr hop => by
      have hop' : poly r ∈ openSegment ℝ g.pos g.firstEndpoint := by
        obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hop
        refine ⟨1 - β * c, β * c, by nlinarith, mul_pos hβ hc_pos, by ring, ?_⟩
        rw [← hcomb]; have h1 : g.lastEndpoint = g.pos + c • u := by
          dsimp only [u, v] at hv_eq; rw [← hv_eq]; abel
        rw [h1, show α = 1 - β by linarith]; dsimp only [u]; module
      have heq := (hopen_uniq r (poly r) (poly.apply_mem_edgeSet_self ℝ r) hop').trans hr₁_eq.symm
      obtain ⟨α, β, hα, _, hαβ, hcomb⟩ := hop
      have h0 : α • (g.pos - g.lastEndpoint) = 0 := by
        have h1 : α • g.pos + β • g.lastEndpoint = (α + β) • g.lastEndpoint := by
          rw [hαβ, one_smul]; exact hcomb.trans heq
        have h2 : α • (g.pos - g.lastEndpoint) =
            (α • g.pos + β • g.lastEndpoint) - (α + β) • g.lastEndpoint := by module
        rw [h2, h1, sub_self]
      rcases smul_eq_zero.mp h0 with h0' | h0'
      · linarith
      · exact hl_ne (sub_eq_zero.mp h0').symm
    have hrf_side : ∀ r : Fin n, IsReflexVertex poly r →
        poly r ∈ openSegment ℝ g.pos g.firstEndpoint →
        (-1 : ℝ) * cross u (poly (prevVertex r) - poly r) ≥ 0 ∧
        (-1 : ℝ) * cross u (poly (nextVertex r) - poly r) ≥ 0 := by
      intro r hr hop
      rw [ContiguousGuard.firstEndpoint_eq] at hop
      rcases endpoint_reflex_side_first hs hccw hnv hlt g.covers
          (by rw [← ContiguousGuard.firstEndpoint_eq]; exact hf_ne.symm) hr hop with
        hlin | ⟨h1, h2⟩
      · rw [← ContiguousGuard.firstEndpoint_eq] at hlin; exact absurd hlin hnot_line_u
      · rw [← ContiguousGuard.firstEndpoint_eq] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hr₁_strict : 0 < (-1 : ℝ) * cross v (poly (prevVertex r₁) - poly r₁) ∧
        0 < (-1 : ℝ) * cross v (poly (nextVertex r₁) - poly r₁) := by
      obtain ⟨h1, h2⟩ := hrf_side r₁ href₁ (hr₁_eq ▸ hle_open)
      have hsees_r1 : Sees poly g.pos (poly r₁) :=
        hr₁_eq ▸ (ContiguousGuard.lastEndpoint_eq g ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩)
      have hne_col := fun dir => two_pi_not_collinear_reflex_adj hs hccw hnv hnot_line_u href₁
        hsees_r1 ⟨c, hc_pos, by rw [← hr₁_eq]; exact hv_eq⟩ dir
      have h1' : 0 < (-1 : ℝ) * cross u (poly (prevVertex r₁) - poly r₁) :=
        lt_of_le_of_ne h1 (fun h => hne_col true (by simpa using (by linarith : cross u _ = 0)))
      have h2' : 0 < (-1 : ℝ) * cross u (poly (nextVertex r₁) - poly r₁) :=
        lt_of_le_of_ne h2 (fun h => hne_col false (by simpa using (by linarith : cross u _ = 0)))
      rw [hv_eq, cross_smul_left, cross_smul_left]; exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨d, hd_ne, hsd, ⟨τ₁, hτ₁, hcov_ray⟩, hg_edge_u⟩ :=
      two_pi_find_dir hs hccw g hnotQ hnv hf_ne hc_pos hv_eq hnot_line_u (-1) (Or.inr rfl)
        hrf_side (fun r hr hop => absurd hop (hno_ref_last r hr))
    obtain ⟨τ₂, hτ₂, hτ₂_le, hopp_τ⟩ :=
      two_pi_shrink_opp hs g hnv hex_opp v ⟨c, hc_pos, hv_eq⟩ hτ₁
        (fun j hgj => (hg_edge_u j hgj).1)
    set k_A : ℤ := ⌈g.startParam⌉ - 1
    set e_A : Fin n := (ZMod.finEquiv n).symm k_A
    set s_A : ℝ := g.startParam - (k_A : ℝ)
    have hkA_lt : (k_A : ℝ) < g.startParam := by
      dsimp only [k_A]; push_cast; linarith [Int.ceil_lt_add_one g.startParam]
    have ha_le_kA : g.startParam ≤ (k_A : ℝ) + 1 := by
      dsimp only [k_A]; push_cast; linarith [Int.le_ceil g.startParam]
    have hsA_pos : 0 < s_A := by linarith
    have hsA_le1 : s_A ≤ 1 := by linarith
    set ueA := poly (nextVertex e_A) - poly e_A
    set w_B := -ueA
    have hfe_edge : g.firstEndpoint = poly.edgePath ℝ e_A s_A := by
      rw [ContiguousGuard.firstEndpoint_eq]
      exact poly.boundaryParam_eq_edgePath k_A ⟨hkA_lt.le, ha_le_kA⟩
    have hfe_not_ref : ∀ r : Fin n, IsReflexVertex poly r → g.firstEndpoint ≠ poly r := by
      intro r hr heq
      exact hnot_line_u (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_fe
        (fun h => by
          have : g.firstEndpoint = g.lastEndpoint := by rw [heq, h, ← hr₁_eq]
          have : u = v := by dsimp only [u, v]; rw [this]
          rw [hv_eq] at this
          have h0 : (1 - c) • u = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
          rcases smul_eq_zero.mp h0 with h' | h'
          · linarith
          · exact hu_ne h')
        hr href₁ (by rw [← heq]; exact right_mem_segment ℝ _ _)
        (hr₁_eq ▸ openSegment_subset_segment ℝ _ _ hle_open))
    have hcr_ueA_pos : 0 < cross u ueA := by
      have hcr_nn : 0 ≤ cross u ueA := by
        rcases eq_or_lt_of_le hsA_le1 with hs1 | hs_lt1
        · set v_A := nextVertex e_A
          have hfe_v : g.firstEndpoint = poly v_A := by
            rw [hfe_edge, hs1]; simp [Polygon.edgePath, v_A, nextVertex_eq_finRotate]
          have hnr : ¬ IsReflexVertex poly v_A := fun hr => hfe_not_ref v_A hr hfe_v
          obtain ⟨ρv, hρv, hconev⟩ := exists_ball_nonReflex_vertex_cone hs hccw v_A hnr
          have hgn : 0 < ‖g.pos - poly v_A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hnv v_A))
          set τv := min (1 / 2 : ℝ) (ρv / (2 * ‖g.pos - poly v_A‖))
          have hτv : 0 < τv := lt_min (by norm_num) (div_pos hρv (mul_pos two_pos hgn))
          have hmem : poly v_A + τv • (g.pos - poly v_A) ∈ polyRegion poly :=
            hsees_fe.segment_subset (by
              rw [hfe_v, segment_symm, segment_eq_image']
              exact ⟨τv, ⟨hτv.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
          have hball : poly v_A + τv • (g.pos - poly v_A) ∈ Metric.ball (poly v_A) ρv := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hτv]
            have h1 : τv ≤ ρv / (2 * ‖g.pos - poly v_A‖) := min_le_right _ _
            have hmul : ρv / (2 * ‖g.pos - poly v_A‖) * ‖g.pos - poly v_A‖ = ρv / 2 := by
              field_simp [hgn.ne']
            have := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le; linarith
          have hnn1 : 0 ≤ cross (poly v_A - poly (prevVertex v_A)) (g.pos - poly v_A) := by
            by_contra hlt'; push Not at hlt'
            exact hconev _ hball (Or.inl (by
              rw [add_sub_cancel_left,
                cross_smul_right]; exact mul_neg_of_pos_of_neg hτv hlt')) hmem
          rw [show prevVertex v_A = e_A from prevVertex_nextVertex e_A] at hnn1
          have hsub : g.pos - poly v_A = -u := by dsimp only [u]; rw [hfe_v]; abel
          rw [hsub, cross_neg_right, cross_antisymm ueA u, neg_neg] at hnn1; exact hnn1
        · set η := min (g.endParam - g.startParam) (1 - s_A) / 2
          have hη : 0 < η := half_pos (lt_min (by linarith) (by linarith))
          have haη_le : g.startParam + η ≤ (k_A : ℝ) + 1 := by
            have h1 : η < 1 - s_A :=
              lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_right _ _)
            dsimp only [s_A] at h1; linarith
          have haη_b : g.startParam + η ≤ g.endParam := by
            have h1 : η < g.endParam - g.startParam :=
              lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_left _ _)
            linarith
          have hcr := cross_nonneg_of_sees_same_edge hs hccw hkA_lt.le
            (by linarith : g.startParam ≤ g.startParam + η) haη_le
            (fun t ht => g.covers t ⟨ht.1, le_trans ht.2 haη_b⟩)
          have hedge : ∀ s : ℝ, poly.edgePath ℝ e_A s = poly e_A + s • ueA := fun s => by
            have := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) s
            change poly.edgePath ℝ e_A s = _ at this; rw [this]; dsimp only [ueA]; module
          have hbp2 : poly.boundaryParam (g.startParam + η) = g.firstEndpoint + η • ueA := by
            rw [poly.boundaryParam_eq_edgePath k_A ⟨by linarith, haη_le⟩, hedge, hfe_edge, hedge]
            rw [show g.startParam + η - (k_A : ℝ) = s_A + η by dsimp only [s_A]; ring]; module
          rw [← ContiguousGuard.firstEndpoint_eq g, hbp2] at hcr
          have hsub : g.firstEndpoint + η • ueA - g.pos = u + η • ueA := by dsimp only [u]; abel
          rw [hsub, cross_add_right, cross_self, zero_add, cross_smul_right] at hcr
          exact nonneg_of_mul_nonneg_right hcr hη
      exact lt_of_le_of_ne hcr_nn fun h0 =>
        two_pi_not_collinear_edge_from_pt hs hccw hnv hnot_line_u hsees_fe
          ⟨1, one_pos, (one_smul _ _).symm⟩ e_A ⟨hsA_pos.le, hsA_le1⟩ hfe_edge h0.symm
    set η_max := min s_A ((n : ℝ) - (g.endParam - g.startParam)) / 2
    have hη_max : 0 < η_max := half_pos (lt_min hsA_pos (by linarith))
    have heB_seg : ∀ η ∈ Icc (0 : ℝ) η_max, g.firstEndpoint + η • w_B ∈ poly.edgeSet ℝ e_A := by
      intro η hη
      have hη_le : η ≤ s_A :=
        le_trans hη.2 (le_trans (half_le_self (le_min hsA_pos.le (by linarith))) (min_le_left _ _))
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨s_A - η, ⟨by linarith, by linarith [hη.1]⟩, ?_⟩
      have hl : ∀ s : ℝ, poly.edgePath ℝ e_A s = poly e_A + s • ueA := fun s => by
        have := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) s
        change poly.edgePath ℝ e_A s = _ at this; rw [this]; dsimp only [ueA]; module
      rw [hl, hfe_edge, hl]; dsimp only [w_B]; module
    have hxfar_other : ∀ j : Fin n, g.firstEndpoint ∈ poly.edgeSet ℝ j → j ≠ e_A →
        ∀ z ∈ poly.edgeSet ℝ j, z ≠ g.firstEndpoint →
          (-1 : ℝ) * cross v (z - g.firstEndpoint) < 0 := by
      intro j hfj hjne z hz hzne
      have hfe_in : g.firstEndpoint ∈ poly.edgeSet ℝ e_A := by
        rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s_A, ⟨hsA_pos.le, hsA_le1⟩, hfe_edge.symm⟩
      rcases hs.eq_vertex_of_mem_edgeSet hjne hfj hfe_in with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have h0 : s_A • ueA = 0 := by
          have hl := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) s_A
          change poly.edgePath ℝ e_A s_A = _ at hl; rw [hfe_edge, hl] at h2
          have hsub : (1 - s_A) • poly e_A + s_A • poly (nextVertex e_A) - poly e_A =
            s_A • ueA := by
            dsimp only [ueA]; module
          rw [← hsub, h2, sub_self]
        rcases smul_eq_zero.mp h0 with h' | h'
        · linarith
        · exact (hs.hasNondegenerateEdges e_A) (sub_eq_zero.mp h').symm
      · have hje : j = nextVertex e_A := h1
        have hcr_pos : 0 < cross u (poly (nextVertex j) - poly j) := by
          set δ := min (g.endParam - g.startParam) (1 / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
          have hcr_nn : 0 ≤ cross u (poly (nextVertex j) - poly j) := by
            have hs1 : s_A = 1 := by
              by_contra hlt1
              have hs_lt : s_A < 1 := lt_of_le_of_ne hsA_le1 hlt1
              have hne1 : g.firstEndpoint ≠ poly (nextVertex e_A) := by
                intro heq; rw [hfe_edge] at heq
                have hl := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) s_A
                change poly.edgePath ℝ e_A s_A = _ at hl; rw [hl] at heq
                have h0 : (1 - s_A) • ueA = 0 := by
                  have hsub : poly (nextVertex e_A) -
                      ((1 - s_A) • poly e_A + s_A • poly (nextVertex e_A)) = (1 - s_A) • ueA := by
                    dsimp only [ueA]; module
                  rw [← hsub, heq, sub_self]
                rcases smul_eq_zero.mp h0 with h' | h'
                · linarith
                · exact (hs.hasNondegenerateEdges e_A) (sub_eq_zero.mp h').symm
              exact hne1 (h2.trans (congrArg poly hje))
            have ha_eq : g.startParam = ((k_A + 1 : ℤ) : ℝ) := by
              dsimp only [s_A] at hs1; push_cast; linarith
            have he_next : (ZMod.finEquiv n).symm (↑(k_A + 1 : ℤ)) = j := by
              rw [hje]; apply (ZMod.finEquiv n).injective
              rw [RingEquiv.apply_symm_apply, zmod_finEquiv_nextVertex]; dsimp only [e_A]
              rw [RingEquiv.apply_symm_apply]; push_cast; rfl
            have hcr := cross_nonneg_of_sees_same_edge hs hccw (k := k_A + 1) (by rw [ha_eq])
              (by linarith [half_pos hδ] : g.startParam ≤ g.startParam + δ / 2)
              (by rw [ha_eq]; linarith [min_le_right (g.endParam - g.startParam) (1 / 2)])
              (fun t ht => g.covers t
                ⟨ht.1, le_trans ht.2
                  (by linarith [min_le_left (g.endParam - g.startParam) (1 / 2)])⟩)
            have hbp2 : poly.boundaryParam (g.startParam + δ / 2) =
                g.firstEndpoint + (δ / 2) • (poly (nextVertex j) - poly j) := by
              rw [poly.boundaryParam_eq_edgePath (k_A + 1) ⟨by rw [ha_eq]; linarith [half_pos hδ],
                by rw [ha_eq]; linarith [min_le_right (g.endParam - g.startParam) (1 / 2)]⟩,
                he_next, ha_eq]
              have hsub_arg : ((k_A + 1 : ℤ) : ℝ) + δ / 2 - ((k_A + 1 : ℤ) : ℝ) = δ / 2 := by ring
              rw [hsub_arg]
              have hl := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) (δ / 2)
              change poly.edgePath ℝ j _ = _ at hl; rw [hl, h2]; module
            rw [← ContiguousGuard.firstEndpoint_eq g, hbp2] at hcr
            have hsub : g.firstEndpoint + (δ / 2) • (poly (nextVertex j) - poly j) - g.pos =
                u + (δ / 2) • (poly (nextVertex j) - poly j) := by dsimp only [u]; abel
            rw [hsub, cross_add_right, cross_self, zero_add, cross_smul_right] at hcr
            exact nonneg_of_mul_nonneg_right hcr (half_pos hδ)
          refine lt_of_le_of_ne hcr_nn fun h0 => ?_
          have hcr_gj : cross (g.pos - poly j) (poly (nextVertex j) - poly j) = 0 := by
            have : g.pos - poly j = -u := by dsimp only [u]; rw [← h2]; abel
            rw [this, cross_neg_left, ← h0, neg_zero]
          obtain ⟨s, hs_eq⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hnv j)) hcr_gj
          have hs_ne : s ≠ 0 := fun h =>
            (hs.hasNondegenerateEdges j) (sub_eq_zero.mp (by
              change poly (nextVertex j) - poly j = 0; rw [hs_eq, h, zero_smul])).symm
          rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
          · have hnr : ¬ IsReflexVertex poly j := fun hr => hfe_not_ref j hr h2
            have hconv : 0 ≤
              cross (poly j - poly (prevVertex j)) (poly (nextVertex j) - poly j) := by
              simpa [isReflexVertex_iff] using hnr
            have hdj_eq : poly j - poly (prevVertex j) = ueA := by
              rw [hje, prevVertex_nextVertex]
            rw [hdj_eq, hs_eq, show g.pos - poly j = -u by dsimp only [u]; rw [← h2]; abel,
              cross_smul_right, cross_neg_right, cross_antisymm ueA u] at hconv
            nlinarith
          · exact hnot_line_u (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv j true
              (h2 ▸ hsees_fe)
              (by rw [show g.pos - poly j = -u by dsimp only [u]; rw [← h2]; abel,
                    cross_neg_right, cross_self, neg_zero])
              ⟨s, hs_pos, by simpa using hs_eq⟩)
        rw [Polygon.edgeSet_eq_image_edgePath] at hz
        obtain ⟨sz, hszI, rfl⟩ := hz
        have hsz_pos : 0 < sz := lt_of_le_of_ne hszI.1 fun h0 =>
          hzne (by rw [← h0, h2]; simp [Polygon.edgePath])
        have hsub : poly.edgePath ℝ j sz - g.firstEndpoint =
          sz • (poly (nextVertex j) - poly j) := by
          have hl := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) sz
          change poly.edgePath ℝ j sz = _ at hl; rw [hl, h2]; module
        rw [hsub, hv_eq, cross_smul_left, cross_smul_right]
        have hmul := mul_pos hc_pos (mul_pos hsz_pos hcr_pos)
        linarith
    obtain ⟨τ, hτ, η, hη, ⟨c_τ, hc_τ, hcol_τ⟩, htri_sub⟩ :=
      exists_triangle_extension_of_two_pi hs hccw (c := 1 / c) (sgn := -1) (τ₁ := τ₂)
        (η_max := η_max) hinv_gt (Or.inr rfl) hτ₂ hη_max hnv g.pos_mem
        (by rw [← hr₁_eq]; exact hxfar_eq) hopen_uniq
        (by dsimp only [v] at hr₁_strict; rwa [hr₁_eq] at hr₁_strict) hd_ne
        (by rw [← hr₁_eq]; change (-1 : ℝ) * cross v d < 0; rw [hv_eq, cross_smul_left]; nlinarith)
        (by rw [← hr₁_eq]; change 0 < (-1 : ℝ) * cross v w_B
            dsimp only [w_B]; rw [hv_eq, cross_smul_left, cross_neg_right]; nlinarith)
        heB_seg (fun j hfj hjne z hz hzne => by
          have h := hxfar_other j hfj hjne z hz hzne
          dsimp only [v] at h; rwa [hr₁_eq] at h)
        (fun j hgj => ⟨(hg_edge_u j hgj).1, by
          rw [← hr₁_eq]; change 0 < cross (poly (nextVertex j) - poly j) v
          rw [hv_eq, cross_smul_right]; exact mul_pos hc_pos (hg_edge_u j hgj).2⟩)
    have hcov_τ := hcov_ray τ ⟨hτ.1.le, le_trans hτ.2.le hτ₂_le⟩
    have hη_le_sA : η ≤ s_A :=
      le_trans hη.2.le (le_trans (half_le_self (le_min hsA_pos.le (by linarith))) (min_le_left _ _))
    have hη_le_sp : η ≤ (n : ℝ) - (g.endParam - g.startParam) :=
      le_trans hη.2.le
        (le_trans (half_le_self (le_min hsA_pos.le (by linarith))) (min_le_right _ _))
    have hbp_cw : ∀ s ∈ Icc (g.startParam - η) g.startParam,
        poly.boundaryParam s ∈ segment ℝ g.firstEndpoint (g.firstEndpoint + η • w_B) := by
      intro s hsI
      have hs_k : s ∈ Icc (k_A : ℝ) ((k_A : ℝ) + 1) :=
        ⟨by dsimp only [s_A] at hη_le_sA; linarith [hsI.1], le_trans hsI.2 ha_le_kA⟩
      have hl : ∀ r : ℝ, poly.edgePath ℝ e_A r = poly e_A + r • ueA := fun r => by
        have := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) r
        change poly.edgePath ℝ e_A r = _ at this; rw [this]; dsimp only [ueA]; module
      rw [poly.boundaryParam_eq_edgePath k_A hs_k, hl, segment_eq_image']
      refine ⟨(g.startParam - s) / η, ⟨div_nonneg (by linarith [hsI.2]) hη.1.le,
        (div_le_one hη.1).mpr (by linarith [hsI.1])⟩, ?_⟩
      dsimp only; rw [hfe_edge, hl]; dsimp only [w_B, s_A]
      have hcalc : poly e_A + (g.startParam - (k_A : ℝ)) • ueA +
          ((g.startParam - s) / η) • (poly e_A + (g.startParam - (k_A : ℝ)) • ueA +
            η • -ueA - (poly e_A + (g.startParam - (k_A : ℝ)) • ueA)) =
          poly e_A + (g.startParam - (k_A : ℝ) - (g.startParam - s) / η * η) • ueA := by module
      rw [hcalc, div_mul_cancel₀ _ hη.1.ne']; congr 1; congr 1; ring
    have hcov_ext : ∀ t ∈ Icc (g.startParam - η) g.endParam,
        Sees poly (g.pos + τ • d) (poly.boundaryParam t) := by
      intro t ht
      rcases le_or_gt g.startParam t with hge | hlt'
      · exact (mem_coveringRegion_iff.mp hcov_τ).2 _
          (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ⟨hge, ht.2⟩, rfl⟩)
      · have hmem_tri : poly.boundaryParam t ∈
            convexHull ℝ ({g.pos + τ • d, g.firstEndpoint, g.firstEndpoint + η • w_B} : Set ℂ) :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (hbp_cw t ⟨ht.1, hlt'.le⟩)
        exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) hmem_tri).trans htri_sub)
    let g_ext : ContiguousGuard poly :=
      { pos := g.pos + τ • d
        startParam := g.startParam - η
        endParam := g.endParam
        param_le := by linarith [g.param_le, hη.1]
        span_le := by linarith
        pos_mem := (mem_coveringRegion_iff.mp hcov_τ).1
        covers := hcov_ext }
    have harc_sub : g.arc ⊆ g_ext.arc := by
      rintro x hx; rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx; exact ⟨t, ⟨by linarith [ht.1, hη.1], ht.2⟩, rfl⟩
    have hfe_ext : g_ext.firstEndpoint = g.firstEndpoint + η • w_B := by
      rw [ContiguousGuard.firstEndpoint_eq]; change poly.boundaryParam (g.startParam - η) = _
      have hs_k : g.startParam - η ∈ Icc (k_A : ℝ) ((k_A : ℝ) + 1) :=
        ⟨by dsimp only [s_A] at hη_le_sA; linarith, by linarith [hη.1]⟩
      have hl : ∀ r : ℝ, poly.edgePath ℝ e_A r = poly e_A + r • ueA := fun r => by
        have := AffineMap.lineMap_apply_module (poly e_A) (poly (nextVertex e_A)) r
        change poly.edgePath ℝ e_A r = _ at this; rw [this]; dsimp only [ueA]; module
      rw [poly.boundaryParam_eq_edgePath k_A hs_k, hl, hfe_edge, hl]; dsimp only [w_B, s_A]; module
    have hle_ext : g_ext.lastEndpoint = poly r₁ := by
      rw [ContiguousGuard.lastEndpoint_eq]; change poly.boundaryParam g.endParam = _
      rw [← ContiguousGuard.lastEndpoint_eq g]; exact hr₁_eq
    have hpos_ext : g_ext.pos = g.pos + τ • d := rfl
    have hle_ne_ext : g_ext.lastEndpoint ≠ g_ext.pos := by
      intro h; rw [hle_ext, hpos_ext] at h
      exact hnoQ m { guards := Function.update Γ.guards i g_ext
                     covers_boundary := fun x hx => by
                       obtain ⟨j, hj⟩ := Γ.covers_boundary x hx
                       by_cases hji : j = i
                       · subst hji; exact ⟨j, by rw [Function.update_self]; exact harc_sub hj⟩
                       · exact ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩ }
        (ContiguousGuarding.isOptimal_iff.mpr (ContiguousGuarding.isOptimal_iff.mp hmax.isOptimal))
        i (by simp only [Function.update_self, hpos_ext, ← h]
              exact mem_candidateSetQ_iff.mpr (Or.inl ⟨r₁, rfl⟩))
    have hfe_ne_ext : g_ext.firstEndpoint ≠ g_ext.pos := by
      intro h; rw [hfe_ext, hpos_ext] at h
      have h0 : c_τ • (poly r₁ - (g.pos + τ • d)) = 0 := by rw [← hcol_τ, h, sub_self]
      rcases smul_eq_zero.mp h0 with h' | h'
      · linarith
      · exact hle_ne_ext (by rw [hle_ext, hpos_ext]; exact sub_eq_zero.mp h')
    have hccw0_ext : ccwAngle0 (g_ext.firstEndpoint - g_ext.pos)
        (g_ext.lastEndpoint - g_ext.pos) = 0 := by
      rw [ccwAngle0_eq_zero_iff_exists_pos_smul (sub_ne_zero.mpr hfe_ne_ext)
        (sub_ne_zero.mpr hle_ne_ext)]
      refine ⟨1 / c_τ, div_pos one_pos hc_τ, ?_⟩
      rw [hfe_ext, hle_ext, hpos_ext, hcol_τ, smul_smul, one_div_mul_cancel hc_τ.ne', one_smul]
    obtain ⟨z_opp, hz_arc, hz_dot⟩ := hopp_τ τ hτ
    have hz_dot_ext : (z_opp - g_ext.pos).re * (g_ext.firstEndpoint - g_ext.pos).re +
        (z_opp - g_ext.pos).im * (g_ext.firstEndpoint - g_ext.pos).im ≤ 0 := by
      rw [hfe_ext, hpos_ext, hcol_τ, ← hr₁_eq]
      have hsub : g.lastEndpoint - (g.pos + τ • d) = v - τ • d := by dsimp only [v]; abel
      rw [hsub]; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      calc (z_opp - (g.pos + τ • d)).re * (c_τ * (v - τ • d).re) +
            (z_opp - (g.pos + τ • d)).im * (c_τ * (v - τ • d).im)
          = c_τ * ((z_opp - (g.pos + τ • d)).re * (v - τ • d).re +
              (z_opp - (g.pos + τ • d)).im * (v - τ • d).im) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_τ.le hz_dot
    have hga_ext : guardAngle g_ext = 2 * Real.pi :=
      guardAngle_eq_two_pi_of_dot_nonpos hfe_ne_ext hle_ne_ext hccw0_ext
        ⟨z_opp, harc_sub hz_arc, hz_dot_ext⟩
    have hsp_le := (hmax.le_of_arc_subset i g_ext harc_sub).2 (hga_ext.trans h2pi.symm)
    change (g.endParam - (g.startParam - η)) ≤ g.endParam - g.startParam at hsp_le
    linarith [hη.1]
  · -- Case `1 < c`: `firstEndpoint ∈ openSegment g.pos lastEndpoint`, extend CCW past `endParam`.
    have hfe_open : g.firstEndpoint ∈ openSegment ℝ g.pos g.lastEndpoint := by
      refine ⟨1 - 1 / c, 1 / c, sub_pos.mpr ((div_lt_one hc_pos).mpr hc_gt1),
        div_pos one_pos hc_pos, by ring, ?_⟩
      have h1 : g.lastEndpoint = g.pos + c • u := by dsimp only [u, v] at hv_eq; rw [← hv_eq]; abel
      rw [h1]
      have hcalc : (1 - 1 / c) • g.pos + (1 / c) • (g.pos + c • u) =
          g.pos + (1 / c * c) • u := by module
      rw [hcalc, one_div_mul_cancel hc_pos.ne', one_smul]; dsimp only [u]; abel
    have hfe_bd : g.firstEndpoint ∈ poly.boundary ℝ := by
      rw [ContiguousGuard.firstEndpoint_eq]; exact poly.boundaryParam_mem_boundary g.startParam
    obtain ⟨j_fe, hj_fe⟩ := mem_iUnion.mp hfe_bd
    have hsees_le : Sees poly g.pos g.lastEndpoint :=
      ContiguousGuard.lastEndpoint_eq g ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩
    obtain ⟨r₁, href₁, hr₁_eq⟩ := two_pi_open_must_be_reflex hs hccw hnv hnot_line_u
      hsees_le ⟨c, hc_pos, hv_eq⟩ j_fe g.firstEndpoint hj_fe hfe_open
    have hopen_uniq : ∀ (j : Fin n) (w : ℂ), w ∈ poly.edgeSet ℝ j →
        w ∈ openSegment ℝ g.pos g.lastEndpoint → w = poly r₁ := by
      intro j w hwE hwO
      obtain ⟨r', hr', rfl⟩ := two_pi_open_must_be_reflex hs hccw hnv hnot_line_u
        hsees_le ⟨c, hc_pos, hv_eq⟩ j w hwE hwO
      by_contra hne
      have hrne : r' ≠ r₁ := fun h => hne (congrArg poly h)
      exact hnot_line_v (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_le hrne hr' href₁
        (openSegment_subset_segment ℝ _ _ hwO) (hr₁_eq ▸ openSegment_subset_segment ℝ _ _ hfe_open))
    have hno_ref_first : ∀ r : Fin n, IsReflexVertex poly r →
        poly r ∈ openSegment ℝ g.pos g.firstEndpoint → False := fun r hr hop => by
      have hop' : poly r ∈ openSegment ℝ g.pos g.lastEndpoint := by
        obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hop
        refine ⟨1 - β / c, β / c, sub_pos.mpr ((div_lt_one hc_pos).mpr (by linarith)),
          div_pos hβ hc_pos, by ring, ?_⟩
        rw [← hcomb]; have h1 : g.lastEndpoint = g.pos + c • u := by
          dsimp only [u, v] at hv_eq; rw [← hv_eq]; abel
        rw [h1, show α = 1 - β by linarith]
        have hcalc : (1 - β / c) • g.pos + (β / c) • (g.pos + c • u) =
            g.pos + (β / c * c) • u := by module
        rw [hcalc, div_mul_cancel₀ _ hc_pos.ne']; dsimp only [u]; module
      have heq := (hopen_uniq r (poly r) (poly.apply_mem_edgeSet_self ℝ r) hop').trans hr₁_eq.symm
      obtain ⟨α, β, hα, _, hαβ, hcomb⟩ := hop
      have h0 : α • (g.pos - g.firstEndpoint) = 0 := by
        have h1 : α • g.pos + β • g.firstEndpoint = (α + β) • g.firstEndpoint := by
          rw [hαβ, one_smul]; exact hcomb.trans heq
        have h2 : α • (g.pos - g.firstEndpoint) =
            (α • g.pos + β • g.firstEndpoint) - (α + β) • g.firstEndpoint := by module
        rw [h2, h1, sub_self]
      rcases smul_eq_zero.mp h0 with h0' | h0'
      · linarith
      · exact hf_ne (sub_eq_zero.mp h0').symm
    have hrl_side : ∀ r : Fin n, IsReflexVertex poly r →
        poly r ∈ openSegment ℝ g.pos g.lastEndpoint →
        (1 : ℝ) * cross u (poly (prevVertex r) - poly r) ≥ 0 ∧
        (1 : ℝ) * cross u (poly (nextVertex r) - poly r) ≥ 0 := by
      intro r hr hop
      rw [ContiguousGuard.lastEndpoint_eq] at hop
      rcases endpoint_reflex_side_last hs hccw hnv hlt g.covers
          (by rw [← ContiguousGuard.lastEndpoint_eq]; exact hl_ne.symm) hr hop with hlin | ⟨h1, h2⟩
      · rw [← ContiguousGuard.lastEndpoint_eq] at hlin; exact absurd hlin hnot_line_v
      · rw [← ContiguousGuard.lastEndpoint_eq] at h1 h2
        change 0 ≤ cross v (poly (prevVertex r) - poly r) at h1
        change 0 ≤ cross v (poly (nextVertex r) - poly r) at h2
        rw [hv_eq, cross_smul_left] at h1 h2; exact ⟨by nlinarith, by nlinarith⟩
    have hr₁_strict : 0 < (1 : ℝ) * cross u (poly (prevVertex r₁) - poly r₁) ∧
        0 < (1 : ℝ) * cross u (poly (nextVertex r₁) - poly r₁) := by
      obtain ⟨h1, h2⟩ := hrl_side r₁ href₁ (hr₁_eq ▸ hfe_open)
      have hsees_r1 : Sees poly g.pos (poly r₁) :=
        hr₁_eq ▸ (ContiguousGuard.firstEndpoint_eq g ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩)
      have hne_col := fun dir => two_pi_not_collinear_reflex_adj hs hccw hnv hnot_line_u href₁
        hsees_r1 ⟨1, one_pos, by rw [← hr₁_eq]; exact (one_smul _ _).symm⟩ dir
      exact ⟨lt_of_le_of_ne h1 (fun h => hne_col true (by simpa using (by linarith : cross u _ =
        0))),
        lt_of_le_of_ne h2 (fun h => hne_col false (by simpa using (by linarith : cross u _ = 0)))⟩
    obtain ⟨d, hd_ne, hsd, ⟨τ₁, hτ₁, hcov_ray⟩, hg_edge_u⟩ :=
      two_pi_find_dir hs hccw g hnotQ hnv hf_ne hc_pos hv_eq hnot_line_u 1 (Or.inl rfl)
        (fun r hr hop => absurd hop (hno_ref_first r hr)) hrl_side
    obtain ⟨τ₂, hτ₂, hτ₂_le, hopp_τ⟩ :=
      two_pi_shrink_opp hs g hnv hex_opp u ⟨1, one_pos, (one_smul _ _).symm⟩ hτ₁
        (fun j hgj => (hg_edge_u j hgj).1)
    set k_B : ℤ := ⌊g.endParam⌋
    set e_B : Fin n := (ZMod.finEquiv n).symm k_B
    set s_B : ℝ := g.endParam - (k_B : ℝ)
    have hsB_nn : 0 ≤ s_B := sub_nonneg.mpr (Int.floor_le g.endParam)
    have hsB_lt1 : s_B < 1 := by dsimp only [s_B]; linarith [Int.lt_floor_add_one g.endParam]
    set w_B := poly (nextVertex e_B) - poly e_B
    have hle_edge : g.lastEndpoint = poly.edgePath ℝ e_B s_B := by
      rw [ContiguousGuard.lastEndpoint_eq]
      exact poly.boundaryParam_eq_edgePath k_B
        ⟨Int.floor_le g.endParam, (Int.lt_floor_add_one g.endParam).le⟩
    have hle_not_ref : ∀ r : Fin n, IsReflexVertex poly r → g.lastEndpoint ≠ poly r := by
      intro r hr heq
      exact hnot_line_v (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_le
        (fun h => by
          have : g.lastEndpoint = g.firstEndpoint := by rw [heq, h, ← hr₁_eq]
          have : v = u := by dsimp only [u, v]; rw [this]
          rw [hv_eq] at this
          have h0 : (c - 1) • u = 0 := by rw [sub_smul, one_smul, this, sub_self]
          rcases smul_eq_zero.mp h0 with h' | h'
          · linarith
          · exact hu_ne h')
        hr href₁ (by rw [← heq]; exact right_mem_segment ℝ _ _)
        (hr₁_eq ▸ openSegment_subset_segment ℝ _ _ hfe_open))
    have hcr_wB_pos : 0 < cross u w_B := by
      have hcr_nn : 0 ≤ cross u w_B := by
        rcases eq_or_lt_of_le hsB_nn with hs0 | hs_pos
        · have hle_v : g.lastEndpoint = poly e_B := by rw [hle_edge, ← hs0]; simp [Polygon.edgePath]
          have hnr : ¬ IsReflexVertex poly e_B := fun hr => hle_not_ref e_B hr hle_v
          obtain ⟨ρv, hρv, hconev⟩ := exists_ball_nonReflex_vertex_cone hs hccw e_B hnr
          have hgn : 0 < ‖g.pos - poly e_B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hnv e_B))
          set τv := min (1 / 2 : ℝ) (ρv / (2 * ‖g.pos - poly e_B‖))
          have hτv : 0 < τv := lt_min (by norm_num) (div_pos hρv (mul_pos two_pos hgn))
          have hmem : poly e_B + τv • (g.pos - poly e_B) ∈ polyRegion poly :=
            hsees_le.segment_subset (by
              rw [hle_v, segment_symm, segment_eq_image']
              exact ⟨τv, ⟨hτv.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
          have hball : poly e_B + τv • (g.pos - poly e_B) ∈ Metric.ball (poly e_B) ρv := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hτv]
            have h1 : τv ≤ ρv / (2 * ‖g.pos - poly e_B‖) := min_le_right _ _
            have hmul : ρv / (2 * ‖g.pos - poly e_B‖) * ‖g.pos - poly e_B‖ = ρv / 2 := by
              field_simp [hgn.ne']
            have := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le; linarith
          have hnn2 : 0 ≤ cross w_B (g.pos - poly e_B) := by
            by_contra hlt'; push Not at hlt'
            exact hconev _ hball (Or.inr (by
              rw [add_sub_cancel_left,
                cross_smul_right]; exact mul_neg_of_pos_of_neg hτv hlt')) hmem
          have hsub : g.pos - poly e_B = -v := by dsimp only [v]; rw [hle_v]; abel
          rw [hsub, cross_neg_right, cross_antisymm w_B v, neg_neg, hv_eq, cross_smul_left] at hnn2
          exact nonneg_of_mul_nonneg_right hnn2 hc_pos
        · set η := min (g.endParam - g.startParam) s_B / 2
          have hη : 0 < η := half_pos (lt_min (by linarith) hs_pos)
          have hbη_k : (k_B : ℝ) ≤ g.endParam - η := by
            have h1 : η < s_B :=
              lt_of_lt_of_le (half_lt_self (lt_min (by linarith) hs_pos)) (min_le_right _ _)
            dsimp only [s_B] at h1; linarith
          have hbη_a : g.startParam ≤ g.endParam - η := by
            have h1 : η < g.endParam - g.startParam :=
              lt_of_lt_of_le (half_lt_self (lt_min (by linarith) hs_pos)) (min_le_left _ _)
            linarith
          have hcr := cross_nonneg_of_sees_same_edge hs hccw hbη_k
            (by linarith : g.endParam - η ≤ g.endParam) (Int.lt_floor_add_one g.endParam).le
            (fun t ht => g.covers t ⟨le_trans hbη_a ht.1, ht.2⟩)
          have hedge : ∀ s : ℝ, poly.edgePath ℝ e_B s = poly e_B + s • w_B := fun s => by
            have := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) s
            change poly.edgePath ℝ e_B s = _ at this; rw [this]; dsimp only [w_B]; module
          have hbp2 : poly.boundaryParam (g.endParam - η) = g.lastEndpoint - η • w_B := by
            rw [poly.boundaryParam_eq_edgePath k_B ⟨hbη_k,
              by linarith [Int.lt_floor_add_one g.endParam]⟩,
              hedge, hle_edge, hedge]
            rw [show g.endParam - η - (k_B : ℝ) = s_B - η by dsimp only [s_B]; ring]; module
          rw [← ContiguousGuard.lastEndpoint_eq g, hbp2] at hcr
          have hsub : g.lastEndpoint - η • w_B - g.pos = v - η • w_B := by dsimp only [v]; abel
          rw [hsub, cross_sub_left, cross_self, zero_sub, cross_smul_left, cross_antisymm w_B v,
            hv_eq, cross_smul_left] at hcr
          have : 0 ≤ (η * c) * cross u w_B := by linarith
          exact nonneg_of_mul_nonneg_right this (mul_pos hη hc_pos)
      exact lt_of_le_of_ne hcr_nn fun h0 =>
        two_pi_not_collinear_edge_from_pt hs hccw hnv hnot_line_u hsees_le
          ⟨c, hc_pos, hv_eq⟩ e_B ⟨hsB_nn, hsB_lt1.le⟩ hle_edge h0.symm
    set η_max := min (1 - s_B) ((n : ℝ) - (g.endParam - g.startParam)) / 2
    have hη_max : 0 < η_max := half_pos (lt_min (by linarith) (by linarith))
    have heB_seg : ∀ η ∈ Icc (0 : ℝ) η_max, g.lastEndpoint + η • w_B ∈ poly.edgeSet ℝ e_B := by
      intro η hη
      have hη_le : η ≤ 1 - s_B :=
        le_trans hη.2
          (le_trans (half_le_self (le_min (by linarith) (by linarith))) (min_le_left _ _))
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨s_B + η, ⟨by linarith [hη.1], by linarith⟩, ?_⟩
      have hl : ∀ s : ℝ, poly.edgePath ℝ e_B s = poly e_B + s • w_B := fun s => by
        have := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) s
        change poly.edgePath ℝ e_B s = _ at this; rw [this]; dsimp only [w_B]; module
      rw [hl, hle_edge, hl]; module
    have hxfar_other : ∀ j : Fin n, g.lastEndpoint ∈ poly.edgeSet ℝ j → j ≠ e_B →
        ∀ z ∈ poly.edgeSet ℝ j, z ≠ g.lastEndpoint →
          (1 : ℝ) * cross u (z - g.lastEndpoint) < 0 := by
      intro j hlj hjne z hz hzne
      have hle_in : g.lastEndpoint ∈ poly.edgeSet ℝ e_B := by
        rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s_B, ⟨hsB_nn, hsB_lt1.le⟩, hle_edge.symm⟩
      rcases hs.eq_vertex_of_mem_edgeSet hjne hlj hle_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hje : j = prevVertex e_B := by rw [h1]; exact (prevVertex_nextVertex j).symm
        have hs0 : s_B = 0 := by
          by_contra hpos
          have hs_p : 0 < s_B := lt_of_le_of_ne hsB_nn (Ne.symm hpos)
          have h0 : s_B • w_B = 0 := by
            have hl := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) s_B
            change poly.edgePath ℝ e_B s_B = _ at hl; rw [hle_edge, hl] at h2
            have hsub : (1 - s_B) • poly e_B + s_B • poly (nextVertex e_B) - poly e_B =
              s_B • w_B := by
              dsimp only [w_B]; module
            rw [← hsub, h2, sub_self]
          rcases smul_eq_zero.mp h0 with h' | h'
          · linarith
          · exact (hs.hasNondegenerateEdges e_B) (sub_eq_zero.mp h').symm
        have hcr_neg : cross u (poly j - poly e_B) < 0 := by
          set δ := min (g.endParam - g.startParam) (1 / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
          have hb_eq : g.endParam = (k_B : ℝ) := by dsimp only [s_B] at hs0; linarith
          have he_prev : (ZMod.finEquiv n).symm (↑(k_B - 1 : ℤ)) = j := by
            have hnj : nextVertex j = e_B := by rw [hje, nextVertex_prevVertex]
            apply (ZMod.finEquiv n).injective
            rw [RingEquiv.apply_symm_apply]
            have h1' := zmod_finEquiv_nextVertex j
            rw [hnj] at h1'; dsimp only [e_B] at h1'; rw [RingEquiv.apply_symm_apply] at h1'
            push_cast; linear_combination h1'
          have hcr_nn : 0 ≤ cross u (poly e_B - poly j) := by
            have hcr := cross_nonneg_of_sees_same_edge hs hccw (k := k_B - 1)
              (by rw [hb_eq]; push_cast; linarith [min_le_right (g.endParam -
                g.startParam) (1 / 2)])
              (by linarith [half_pos hδ] : g.endParam - δ / 2 ≤ g.endParam)
              (by rw [hb_eq]; push_cast; linarith)
              (fun t ht => g.covers t
                ⟨le_trans (by linarith [min_le_left (g.endParam -
                  g.startParam) (1 / 2)]) ht.1, ht.2⟩)
            have hbp2 : poly.boundaryParam (g.endParam - δ / 2) =
                g.lastEndpoint + (δ / 2) • (poly j - poly e_B) := by
              rw [poly.boundaryParam_eq_edgePath (k_B - 1)
                ⟨by rw [hb_eq]; push_cast; linarith [min_le_right (g.endParam -
                  g.startParam) (1 / 2)],
                 by rw [hb_eq]; push_cast; linarith [half_pos hδ]⟩, he_prev, hb_eq]
              have hl := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j))
                ((k_B : ℝ) - δ / 2 - ((k_B - 1 : ℤ) : ℝ))
              change poly.edgePath ℝ j _ = _ at hl; rw [hl]
              have hnj : nextVertex j = e_B := by rw [hje, nextVertex_prevVertex]
              rw [hnj, h2, show (k_B : ℝ) - δ / 2 - ((k_B - 1 : ℤ) : ℝ) =
                1 - δ / 2 by push_cast; ring]
              module
            rw [← ContiguousGuard.lastEndpoint_eq g, hbp2] at hcr
            have hsub : g.lastEndpoint + (δ / 2) • (poly j - poly e_B) - g.pos =
                v + (δ / 2) • (poly j - poly e_B) := by dsimp only [v]; abel
            change 0 ≤ cross (g.lastEndpoint + (δ / 2) • (poly j - poly e_B) - g.pos) v at hcr
            rw [hsub, cross_add_left, cross_self, zero_add, cross_smul_left, hv_eq,
              cross_smul_right, cross_antisymm (poly j - poly e_B) u] at hcr
            rw [show poly e_B - poly j = -(poly j - poly e_B) by abel, cross_neg_right]
            exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (δ / 2 * c) * (-cross u _))
              (mul_pos (half_pos hδ) hc_pos)
          have hne0 : cross u (poly e_B - poly j) ≠ 0 := by
            intro h0
            have hgeB : g.pos - poly e_B = (-c) • u := by
              rw [← h2]; have : g.pos - g.lastEndpoint = -v := by dsimp only [v]; abel
              rw [this, hv_eq]; module
            have hcr_gj : cross (g.pos - poly e_B) (poly j - poly e_B) = 0 := by
              rw [hgeB, show poly j - poly e_B = -(poly e_B - poly j) by abel, cross_smul_left,
                cross_neg_right, h0, neg_zero, mul_zero]
            obtain ⟨s, hs_eq⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hnv e_B)) hcr_gj
            have hs_ne : s ≠ 0 := by
              intro h; rw [h, zero_smul] at hs_eq
              have hnd := hs.hasNondegenerateEdges j
              change poly j ≠ poly (nextVertex j) at hnd
              rw [show nextVertex j = e_B by rw [hje, nextVertex_prevVertex]] at hnd
              exact hnd (sub_eq_zero.mp hs_eq)
            rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
            · have hnr : ¬ IsReflexVertex poly e_B := fun hr => hle_not_ref e_B hr h2
              have hconv : 0 ≤ cross (poly e_B - poly (prevVertex e_B)) w_B := by
                simpa [isReflexVertex_iff, w_B] using hnr
              rw [← hje, show poly e_B - poly j = -(poly j - poly e_B) by abel, hs_eq, hgeB,
                smul_smul, cross_neg_left, cross_smul_left] at hconv
              have hmul := mul_pos hc_pos hcr_wB_pos; nlinarith
            · exact hnot_line_u (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv e_B false
                (h2 ▸ hsees_le)
                (by rw [hgeB, cross_smul_right, cross_self, mul_zero])
                ⟨s, hs_pos, by rw [← hje]; simpa using hs_eq⟩)
          have hpos : 0 < cross u (poly e_B - poly j) := lt_of_le_of_ne hcr_nn hne0.symm
          rw [show poly j - poly e_B = -(poly e_B - poly j) by abel, cross_neg_right]; linarith
        rw [Polygon.edgeSet_eq_image_edgePath] at hz
        obtain ⟨sz, hszI, rfl⟩ := hz
        have hnj : nextVertex j = e_B := by rw [hje, nextVertex_prevVertex]
        have hsz_lt1 : sz < 1 := lt_of_le_of_ne hszI.2 fun h1' =>
          hzne (by rw [h1', h2]; simp [Polygon.edgePath, h1])
        have hsub : poly.edgePath ℝ j sz - g.lastEndpoint = (1 - sz) • (poly j - poly e_B) := by
          have hl := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) sz
          change poly.edgePath ℝ j sz = _ at hl; rw [hl, hnj, h2]; module
        rw [hsub, cross_smul_right, one_mul]; exact mul_neg_of_pos_of_neg (by linarith) hcr_neg
      · exfalso
        have h0 : (1 - s_B) • w_B = 0 := by
          have hl := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) s_B
          change poly.edgePath ℝ e_B s_B = _ at hl; rw [hle_edge, hl, h1] at h2
          have hsub : poly (nextVertex e_B) -
              ((1 - s_B) • poly e_B + s_B • poly (nextVertex e_B)) = (1 - s_B) • w_B := by
            dsimp only [w_B]; module
          change _ = poly (nextVertex e_B) at h2
          rw [← hsub, h2, sub_self]
        rcases smul_eq_zero.mp h0 with h' | h'
        · linarith
        · exact (hs.hasNondegenerateEdges e_B) (sub_eq_zero.mp h').symm
    obtain ⟨τ, hτ, η, hη, ⟨c_τ, hc_τ, hcol_τ⟩, htri_sub⟩ :=
      exists_triangle_extension_of_two_pi hs hccw (c := c) (sgn := 1) (τ₁ := τ₂)
        (η_max := η_max) hc_gt1 (Or.inl rfl) hτ₂ hη_max hnv g.pos_mem
        (by rw [← hr₁_eq]; exact hv_eq) hopen_uniq
        (by dsimp only [u] at hr₁_strict; rwa [hr₁_eq] at hr₁_strict) hd_ne
        (by rw [← hr₁_eq]; exact hsd)
        (by rw [← hr₁_eq]; simpa using hcr_wB_pos)
        heB_seg (fun j hlj hjne z hz hzne => by
          have h := hxfar_other j hlj hjne z hz hzne
          dsimp only [u] at h; rwa [hr₁_eq] at h)
        (fun j hgj => by rw [← hr₁_eq]; exact hg_edge_u j hgj)
    have hcov_τ := hcov_ray τ ⟨hτ.1.le, le_trans hτ.2.le hτ₂_le⟩
    have hη_le_sB : η ≤ 1 - s_B :=
      le_trans hη.2.le
        (le_trans (half_le_self (le_min (by linarith) (by linarith))) (min_le_left _ _))
    have hη_le_sp : η ≤ (n : ℝ) - (g.endParam - g.startParam) :=
      le_trans hη.2.le
        (le_trans (half_le_self (le_min (by linarith) (by linarith))) (min_le_right _ _))
    have hbp_ccw : ∀ s ∈ Icc g.endParam (g.endParam + η),
        poly.boundaryParam s ∈ segment ℝ g.lastEndpoint (g.lastEndpoint + η • w_B) := by
      intro s hsI
      have hs_k : s ∈ Icc (k_B : ℝ) ((k_B : ℝ) + 1) :=
        ⟨le_trans (Int.floor_le g.endParam) hsI.1,
          by dsimp only [s_B] at hη_le_sB; linarith [hsI.2]⟩
      have hl : ∀ r : ℝ, poly.edgePath ℝ e_B r = poly e_B + r • w_B := fun r => by
        have := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) r
        change poly.edgePath ℝ e_B r = _ at this; rw [this]; dsimp only [w_B]; module
      rw [poly.boundaryParam_eq_edgePath k_B hs_k, hl, segment_eq_image']
      refine ⟨(s - g.endParam) / η, ⟨div_nonneg (by linarith [hsI.1]) hη.1.le,
        (div_le_one hη.1).mpr (by linarith [hsI.2])⟩, ?_⟩
      dsimp only; rw [hle_edge, hl]; dsimp only [s_B]
      have hcalc : poly e_B + (g.endParam - (k_B : ℝ)) • w_B +
          ((s - g.endParam) / η) • (poly e_B + (g.endParam - (k_B : ℝ)) • w_B +
            η • w_B - (poly e_B + (g.endParam - (k_B : ℝ)) • w_B)) =
          poly e_B + (g.endParam - (k_B : ℝ) + (s - g.endParam) / η * η) • w_B := by module
      rw [hcalc, div_mul_cancel₀ _ hη.1.ne']; congr 1; congr 1; ring
    have hcov_ext : ∀ t ∈ Icc g.startParam (g.endParam + η),
        Sees poly (g.pos + τ • d) (poly.boundaryParam t) := by
      intro t ht
      rcases le_or_gt t g.endParam with hle' | hgt'
      · exact (mem_coveringRegion_iff.mp hcov_τ).2 _
          (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ⟨ht.1, hle'⟩, rfl⟩)
      · have hmem_tri : poly.boundaryParam t ∈
            convexHull ℝ ({g.pos + τ • d, g.lastEndpoint, g.lastEndpoint + η • w_B} : Set ℂ) :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (hbp_ccw t ⟨hgt'.le, ht.2⟩)
        exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) hmem_tri).trans htri_sub)
    let g_ext : ContiguousGuard poly :=
      { pos := g.pos + τ • d
        startParam := g.startParam
        endParam := g.endParam + η
        param_le := by linarith [g.param_le, hη.1]
        span_le := by linarith
        pos_mem := (mem_coveringRegion_iff.mp hcov_τ).1
        covers := hcov_ext }
    have harc_sub : g.arc ⊆ g_ext.arc := by
      rintro x hx; rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx; exact ⟨t, ⟨ht.1, by linarith [ht.2, hη.1]⟩, rfl⟩
    have hfe_ext : g_ext.firstEndpoint = poly r₁ := by
      rw [ContiguousGuard.firstEndpoint_eq]; change poly.boundaryParam g.startParam = _
      rw [← ContiguousGuard.firstEndpoint_eq g]; exact hr₁_eq
    have hle_ext : g_ext.lastEndpoint = g.lastEndpoint + η • w_B := by
      rw [ContiguousGuard.lastEndpoint_eq]; change poly.boundaryParam (g.endParam + η) = _
      have hs_k : g.endParam + η ∈ Icc (k_B : ℝ) ((k_B : ℝ) + 1) :=
        ⟨le_trans (Int.floor_le g.endParam) (by linarith [hη.1]),
          by dsimp only [s_B] at hη_le_sB; linarith⟩
      have hl : ∀ r : ℝ, poly.edgePath ℝ e_B r = poly e_B + r • w_B := fun r => by
        have := AffineMap.lineMap_apply_module (poly e_B) (poly (nextVertex e_B)) r
        change poly.edgePath ℝ e_B r = _ at this; rw [this]; dsimp only [w_B]; module
      rw [poly.boundaryParam_eq_edgePath k_B hs_k, hl, hle_edge, hl]; dsimp only [s_B]; module
    have hpos_ext : g_ext.pos = g.pos + τ • d := rfl
    have hfe_ne_ext : g_ext.firstEndpoint ≠ g_ext.pos := by
      intro h; rw [hfe_ext, hpos_ext] at h
      exact hnoQ m { guards := Function.update Γ.guards i g_ext
                     covers_boundary := fun x hx => by
                       obtain ⟨j, hj⟩ := Γ.covers_boundary x hx
                       by_cases hji : j = i
                       · subst hji; exact ⟨j, by rw [Function.update_self]; exact harc_sub hj⟩
                       · exact ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩ }
        (ContiguousGuarding.isOptimal_iff.mpr (ContiguousGuarding.isOptimal_iff.mp hmax.isOptimal))
        i (by simp only [Function.update_self, hpos_ext, ← h]
              exact mem_candidateSetQ_iff.mpr (Or.inl ⟨r₁, rfl⟩))
    have hle_ne_ext : g_ext.lastEndpoint ≠ g_ext.pos := by
      intro h; rw [hle_ext, hpos_ext] at h
      have h0 : c_τ • (poly r₁ - (g.pos + τ • d)) = 0 := by rw [← hcol_τ, h, sub_self]
      rcases smul_eq_zero.mp h0 with h' | h'
      · linarith
      · exact hfe_ne_ext (by rw [hfe_ext, hpos_ext]; exact sub_eq_zero.mp h')
    have hccw0_ext : ccwAngle0 (g_ext.firstEndpoint - g_ext.pos)
        (g_ext.lastEndpoint - g_ext.pos) = 0 := by
      rw [ccwAngle0_eq_zero_iff_exists_pos_smul (sub_ne_zero.mpr hfe_ne_ext)
        (sub_ne_zero.mpr hle_ne_ext)]
      refine ⟨c_τ, hc_τ, ?_⟩; rw [hfe_ext, hle_ext, hpos_ext, hcol_τ]
    obtain ⟨z_opp, hz_arc, hz_dot⟩ := hopp_τ τ hτ
    have hz_dot_ext : (z_opp - g_ext.pos).re * (g_ext.firstEndpoint - g_ext.pos).re +
        (z_opp - g_ext.pos).im * (g_ext.firstEndpoint - g_ext.pos).im ≤ 0 := by
      rw [hfe_ext, hpos_ext, ← hr₁_eq]
      have hsub : g.firstEndpoint - (g.pos + τ • d) = u - τ • d := by dsimp only [u]; abel
      rw [hsub]; exact hz_dot
    have hga_ext : guardAngle g_ext = 2 * Real.pi :=
      guardAngle_eq_two_pi_of_dot_nonpos hfe_ne_ext hle_ne_ext hccw0_ext
        ⟨z_opp, harc_sub hz_arc, hz_dot_ext⟩
    have hsp_le := (hmax.le_of_arc_subset i g_ext harc_sub).2 (hga_ext.trans h2pi.symm)
    change (g.endParam + η - g.startParam) ≤ g.endParam - g.startParam at hsp_le
    linarith [hη.1]

/-- Combined strict covering-angle theorem: every guard `g = Γ.guards i` of a
`(guardAngle, span)`-maximal optimal guarding under `hnoQ` satisfies `0 < g.coveringAngle < 2π`
and `guardAngle g = g.coveringAngle`. -/
theorem guardAngle_eq_coveringAngle_bounds {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    guardAngle (Γ.guards i) = (Γ.guards i).coveringAngle ∧
      0 < (Γ.guards i).coveringAngle ∧ (Γ.guards i).coveringAngle < 2 * Real.pi := by
  set g := Γ.guards i
  obtain ⟨_, _, hf_ne, hl_ne, _, _⟩ := maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  have hpos := guardAngle_pos_of_maxAngleSpan hs hccw hnotStar hmax hnoQ i
  have hlt := guardAngle_lt_two_pi_of_maxAngleSpan hs hccw hnotStar hmax hnoQ i
  have hcov_ne0 : g.coveringAngle ≠ 0 := by
    intro h0
    rw [ContiguousGuard.coveringAngle_eq] at h0
    by_cases hex : ∃ x ∈ g.arc,
        (x - g.pos).re * (g.firstEndpoint - g.pos).re +
          (x - g.pos).im * (g.firstEndpoint - g.pos).im ≤ 0
    · linarith [guardAngle_eq_two_pi_of_dot_nonpos hf_ne hl_ne h0 hex]
    · push Not at hex
      linarith [guardAngle_eq_zero_of_dot_pos hf_ne hl_ne h0 hex]
  have heq := guardAngle_eq_coveringAngle_of_ne_zero hf_ne hl_ne hcov_ne0
  exact ⟨heq, heq ▸ hpos, heq ▸ hlt⟩

end Papers.arxiv_2412_15053
