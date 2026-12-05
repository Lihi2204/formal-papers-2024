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

public import Papers.arxiv_2412_15053.ChordPockets

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden Pocket Lemmas for Guard Tripartitions

This module proves the four operational lemmas on a `GuardPocket poly g` used in the `OPT = 2` and
`OPT ≥ 3` contradictions of Section 6:

* `GuardPocket.exists_small_step_K`: boundary points immediately CCW of `g.lastEndpoint` lie in
  `P.K \ {poly P.r₂}` with `0 < cross v (_ - g.pos)`.
* `GuardPocket.exists_small_step_B`: boundary points immediately CW of `g.firstEndpoint` lie in
  `P.B \ {poly P.r₂}` with `0 < cross v (_ - g.pos)`.
* `GuardPocket.not_sees_of_mem_K_of_mem_B`: no point in `P.K \ {poly P.r₂}` sees any point in
  `P.B \ {poly P.r₂}` unless both lie on the chord line `cross v (_ - g.pos) = 0`.
* `GuardPocket.endParam_ge_of_mem_A`: any guard `g'` positioned in `P.A \ (P.K ∪ P.B)` starting at
  `g.endParam` with `Real.pi < g'.coveringAngle < 2 * Real.pi` that sees a point of `P.K` with
  `0 < cross v (_ - g.pos)` must cover at least up to `P.t_y + n`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-- Helper: `openSegment ℝ g.pos g.lastEndpoint ∩ poly.boundary ℝ ⊆ {poly P.r₂}`. -/
private theorem GuardPocket.openSegment_inter_boundary {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {g : ContiguousGuard poly} (P : GuardPocket poly g)
    {z : ℂ} (hz_open : z ∈ openSegment ℝ g.pos g.lastEndpoint) (hz_bd : z ∈ poly.boundary ℝ) :
    z = poly P.r₂ := by
  by_contra hne
  obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := P.hr₂_open
  obtain ⟨β₀, β, hβ₀, hβ, hβ_sum, hβ_comb⟩ := hz_open
  obtain ⟨c_y, hc_y, hy_col⟩ := P.hy_col
  have hv_ne : g.lastEndpoint - g.pos ≠ 0 := by
    intro h0; have : poly P.r₂ = g.pos := by
      rw [← hα_comb, sub_eq_zero.mp h0, ← add_smul, hα_sum, one_smul]
    have : z = g.pos := by rw [← hβ_comb, sub_eq_zero.mp h0, ← add_smul, hβ_sum, one_smul]
    exact hne (by rw [‹z = g.pos›, ‹poly P.r₂ = g.pos›])
  have hr₂_vec : poly P.r₂ - g.pos = α • (g.lastEndpoint - g.pos) := by
    rw [← hα_comb, show α₀ = 1 - α by linarith]; module
  have hz_vec : z - g.pos = β • (g.lastEndpoint - g.pos) := by
    rw [← hβ_comb, show β₀ = 1 - β by linarith]; module
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · -- `z ∈ openSegment ℝ (poly.boundaryParam P.t_y) (poly P.r₂) ⊆ polyInterior poly`.
    have hz_inB : z ∈ openSegment ℝ (poly.boundaryParam P.t_y) (poly P.r₂) := by
      set s := (β + c_y) / (α + c_y)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      have hy' : poly.boundaryParam P.t_y = g.pos + (-c_y) • (g.lastEndpoint - g.pos) := by
        rw [← hy_col]; abel
      have hr' : poly P.r₂ = g.pos + α • (g.lastEndpoint - g.pos) := by rw [← hr₂_vec]; abel
      have hz' : z = g.pos + β • (g.lastEndpoint - g.pos) := by rw [← hz_vec]; abel
      rw [hy', hr', hz']
      have hsc : (1 - s) * (-c_y) + s * α = β := by
        dsimp only [s]; field_simp [(show (0 : ℝ) < α + c_y by linarith).ne']; ring
      have h1 : (1 - s) • (g.pos + (-c_y) • (g.lastEndpoint - g.pos)) +
          s • (g.pos + α • (g.lastEndpoint - g.pos)) =
          g.pos + ((1 - s) * (-c_y) + s * α) • (g.lastEndpoint - g.pos) := by module
      rw [h1, hsc]
    have hint := P.hopen_B hz_inB
    rw [polyInterior_eq_sdiff hs] at hint; exact hint.2 hz_bd
  · exact hne (by rw [← sub_add_cancel z g.pos, hz_vec, ← hr₂_vec, sub_add_cancel])
  · -- `z ∈ openSegment ℝ (poly P.r₂) g.lastEndpoint ⊆ polyInterior poly`.
    have hz_inK : z ∈ openSegment ℝ (poly P.r₂) g.lastEndpoint := by
      set s := (β - α) / (1 - α)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      have hr' : poly P.r₂ = g.pos + α • (g.lastEndpoint - g.pos) := by rw [← hr₂_vec]; abel
      have hz' : z = g.pos + β • (g.lastEndpoint - g.pos) := by rw [← hz_vec]; abel
      rw [hz', hr']
      have hsc : (1 - s) * α + s * 1 = β := by
        dsimp only [s]; field_simp [(show (0 : ℝ) < 1 - α by linarith).ne']; ring
      have h1 : (1 - s) • (g.pos + α • (g.lastEndpoint - g.pos)) +
          s • g.lastEndpoint =
          g.pos + ((1 - s) * α + s * 1) • (g.lastEndpoint - g.pos) := by module
      rw [h1, hsc]
    have hint := P.hopen_K hz_inK
    rw [polyInterior_eq_sdiff hs] at hint; exact hint.2 hz_bd

/-- **Golden Lemma (G3a)**: boundary points immediately CCW of `g.lastEndpoint` lie in
`P.K \ {poly P.r₂}` and strictly on the `+cross v` side of the chord line. -/
theorem GuardPocket.exists_small_step_K {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g : ContiguousGuard poly}
    (hinv : GuardInvariants poly g) (P : GuardPocket poly g) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      poly.boundaryParam (g.endParam + δ) ∈ P.K ∧
      poly.boundaryParam (g.endParam + δ) ≠ poly P.r₂ ∧
      0 < cross (g.lastEndpoint - g.pos) (poly.boundaryParam (g.endParam + δ) - g.pos) := by
  set b := g.endParam
  set v := g.lastEndpoint - g.pos
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hinv.last_ne
  set kf : ℤ := ⌊b⌋
  set s₀ : ℝ := b - (kf : ℝ)
  have hs₀_nn : 0 ≤ s₀ := sub_nonneg.mpr (Int.floor_le b)
  have hs₀_lt1 : s₀ < 1 := by linarith [Int.lt_floor_add_one b]
  set e : Fin n := (ZMod.finEquiv n).symm (kf : ZMod n)
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hbp_edge : ∀ δ ∈ Icc (0 : ℝ) (1 - s₀),
      poly.boundaryParam (b + δ) = poly.edgePath ℝ e (s₀ + δ) ∧
      poly.boundaryParam (b + δ) = g.lastEndpoint + δ • de := by
    intro δ hδ
    have h1 : poly.boundaryParam (b + δ) = poly.edgePath ℝ e (s₀ + δ) := by
      rw [poly.boundaryParam_eq_edgePath kf ⟨by linarith [hδ.1], by linarith [hδ.2]⟩]
      congr 1; dsimp only [s₀]; ring
    have hb_eq : g.lastEndpoint = poly.edgePath ℝ e s₀ := by
      rw [ContiguousGuard.lastEndpoint_eq,
        poly.boundaryParam_eq_edgePath kf ⟨by linarith, by linarith⟩]
    refine ⟨h1, ?_⟩
    rw [h1, hb_eq]
    have hl1 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s₀ + δ)
    have hl0 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
    change poly.edgePath ℝ e (s₀ + δ) = _ at hl1
    change poly.edgePath ℝ e s₀ = _ at hl0
    rw [hl1, hl0]; dsimp only [de]; module
  -- Prove `0 < cross v de`.
  have hcr_pos : 0 < cross v de := by
    have hsees_b : Sees poly g.pos g.lastEndpoint :=
      ContiguousGuard.lastEndpoint_eq g ▸ g.covers b ⟨g.param_le, le_rfl⟩
    have hcr_ne : cross v de ≠ 0 := by
      intro h0
      obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hv_ne h0
      have hlam_ne : lam ≠ 0 := fun hl => hde_ne (by rw [hlam, hl, zero_smul])
      have hg_not_edge : g.pos ∉ poly.edgeSet ℝ e := fun hg_e =>
        hinv.not_onEdgeOrExtLine_last (Or.inl ⟨e, hg_e, h0⟩)
      have hb_eq : g.lastEndpoint = poly e + s₀ • de := by
        have h := (hbp_edge 0 ⟨le_rfl, by linarith⟩).1
        rw [add_zero, add_zero, ← ContiguousGuard.lastEndpoint_eq] at h
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
        change poly.edgePath ℝ e s₀ = _ at hl; rw [h, hl]; dsimp only [de]; module
      -- `poly e = g.pos + (1 - s₀ * lam) • v` and `poly (nextVertex e) = g.pos + (1 + (1 - s₀) *
      -- lam) • v`.
      have he_vec : poly e - g.pos = (1 - s₀ * lam) • v := by
        have h1 : poly e - g.pos = v - s₀ • de := by dsimp only [v]; rw [hb_eq]; abel
        rw [h1, hlam]; module
      have hne_vec : poly (nextVertex e) - g.pos = (1 + (1 - s₀) * lam) • v := by
        have h1 : poly (nextVertex e) - g.pos = (poly e - g.pos) + de := by dsimp only [de]; abel
        rw [h1, he_vec, hlam]; module
      -- Rule out `poly e` or `poly (nextVertex e)` lying on `openSegment g.pos g.lastEndpoint`.
      have he_not_open : poly e ∉ openSegment ℝ g.pos g.lastEndpoint := fun hopen => by
        have heq := P.openSegment_inter_boundary hs hopen
          (mem_iUnion.mpr ⟨e, poly.apply_mem_edgeSet_self ℝ e⟩)
        have hidx : e = P.r₂ := by
          by_contra hne_i
          have h1 : poly.boundaryParam (e.val : ℝ) = poly.boundaryParam (P.r₂.val : ℝ) := by
            rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
          have := hs.injOn_boundaryParam
            (show (e.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr e.isLt⟩)
            (show (P.r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _,
              Nat.cast_lt.mpr P.r₂.isLt⟩) h1
          exact hne_i (Fin.ext (by exact_mod_cast this))
        have hcr_next : cross v (poly (nextVertex P.r₂) - poly P.r₂) = 0 := by
          rw [← hidx]; exact h0
        linarith [P.hr₂_next]
      have hne_not_open : poly (nextVertex e) ∉ openSegment ℝ g.pos g.lastEndpoint :=
        fun hopen => by
        have heq := P.openSegment_inter_boundary hs hopen
          (mem_iUnion.mpr ⟨nextVertex e, poly.apply_mem_edgeSet_self ℝ (nextVertex e)⟩)
        have hidx : nextVertex e = P.r₂ := by
          by_contra hne_i
          have h1 : poly.boundaryParam ((nextVertex e).val : ℝ) =
            poly.boundaryParam (P.r₂.val : ℝ) := by
            rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
          have := hs.injOn_boundaryParam
            (show ((nextVertex e).val : ℝ) ∈ Ico 0 (n : ℝ) from
              ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (nextVertex e).isLt⟩)
            (show (P.r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _,
              Nat.cast_lt.mpr P.r₂.isLt⟩) h1
          exact hne_i (Fin.ext (by exact_mod_cast this))
        have hep : prevVertex P.r₂ = e := by rw [← hidx, prevVertex_nextVertex]
        have hcr_prev : cross v (poly (prevVertex P.r₂) - poly P.r₂) = 0 := by
          rw [hep, ← hidx, show poly e - poly (nextVertex e) = -de by dsimp only [de]; abel,
            cross_neg_right, h0, neg_zero]
        linarith [P.hr₂_prev]
      -- Since `g.pos ∉ poly.edgeSet ℝ e`, `0 ∉ Icc (1 - s₀ * lam) (1 + (1 - s₀) * lam)` (or
      -- reversed).
      have hcoeff_e_pos : 0 < 1 - s₀ * lam := by
        by_contra hle; push Not at hle
        apply hg_not_edge
        rw [Polygon.edgeSet_eq_image_edgePath]
        have hpos_lam : 0 < lam := by nlinarith
        refine ⟨s₀ - 1 / lam, ⟨by nlinarith [div_mul_cancel₀ (1 : ℝ) hlam_ne],
          by
            have : 0 < 1 / lam := div_pos one_pos hpos_lam
            linarith⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s₀ - 1 / lam)
        change poly.edgePath ℝ e (s₀ - 1 / lam) = _ at hl; rw [hl]
        have h1 : (1 - (s₀ - 1 / lam)) • poly e + (s₀ - 1 / lam) • poly (nextVertex e) =
            poly e + (s₀ - 1 / lam) • de := by dsimp only [de]; module
        rw [h1, hlam, ← sub_add_cancel (poly e) g.pos, he_vec]
        have hsc : 1 - s₀ * lam + (s₀ - 1 / lam) * lam = 0 := by
          field_simp [hlam_ne]; ring
        have h2 : (1 - s₀ * lam) • v + g.pos + (s₀ - 1 / lam) • (lam • v) =
            g.pos + (1 - s₀ * lam + (s₀ - 1 / lam) * lam) • v := by module
        rw [h2, hsc, zero_smul, add_zero]
      have hcoeff_ne_pos : 0 < 1 + (1 - s₀) * lam := by
        by_contra hle; push Not at hle
        apply hg_not_edge
        rw [Polygon.edgeSet_eq_image_edgePath]
        have hneg_lam : lam < 0 := by nlinarith
        refine ⟨s₀ - 1 / lam, ⟨by
            have : 1 / lam < 0 := div_neg_of_pos_of_neg one_pos hneg_lam
            linarith,
          by
            have h1 : 1 + (1 - s₀) * lam ≤ 0 := hle
            have : -(1 / lam) ≤ 1 - s₀ := by
              rw [← neg_div, div_le_iff_of_neg hneg_lam]; linarith
            linarith⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s₀ - 1 / lam)
        change poly.edgePath ℝ e (s₀ - 1 / lam) = _ at hl; rw [hl]
        have h1 : (1 - (s₀ - 1 / lam)) • poly e + (s₀ - 1 / lam) • poly (nextVertex e) =
            poly e + (s₀ - 1 / lam) • de := by dsimp only [de]; module
        rw [h1, hlam, ← sub_add_cancel (poly e) g.pos, he_vec]
        have hsc : 1 - s₀ * lam + (s₀ - 1 / lam) * lam = 0 := by
          field_simp [hlam_ne]; ring
        have h2 : (1 - s₀ * lam) • v + g.pos + (s₀ - 1 / lam) • (lam • v) =
            g.pos + (1 - s₀ * lam + (s₀ - 1 / lam) * lam) • v := by module
        rw [h2, hsc, zero_smul, add_zero]
      -- If `lam < 0`, then `1 + (1 - s₀) * lam ∈ (0, 1)`, so `poly (nextVertex e) ∈ openSegment`.
      rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
      · apply hne_not_open
        set c := 1 + (1 - s₀) * lam
        have hc0 : 0 < c := hcoeff_ne_pos
        have hc1 : c < 1 := by nlinarith
        refine ⟨1 - c, c, by linarith, hc0, by ring, ?_⟩
        have hx' : g.lastEndpoint = g.pos + v := by dsimp only [v]; abel
        have hne' : poly (nextVertex e) = g.pos + c • v := by rw [← hne_vec]; abel
        rw [hx', hne']; module
      · -- `lam > 0`: if `s₀ > 0`, `poly e ∈ openSegment`; else `s₀ = 0`, `g.lastEndpoint = poly e`!
        rcases eq_or_lt_of_le hs₀_nn with hs₀_zero | hs₀_pos
        · have hb_e : g.lastEndpoint = poly e := by rw [hb_eq, ← hs₀_zero, zero_smul, add_zero]
          set d₁ := poly e - poly (prevVertex e)
          have hnot_ref : ¬ IsReflexVertex poly e := fun href => by
            obtain ⟨hopen, _, _⟩ := hinv.reflex_last_outside e href
              (hb_e ▸ right_mem_segment ℝ _ _)
            obtain ⟨a', b', ha', _, hab', hcomb⟩ := hopen
            have h0 : a' • (g.pos - poly e) = 0 := by
              have : a' • g.pos + b' • g.lastEndpoint - (a' + b') • poly e =
                a' • (g.pos - poly e) := by
                rw [hb_e]; module
              rw [← this, hab', one_smul, hcomb, sub_self]
            rcases smul_eq_zero.mp h0 with ha0 | hpe
            · linarith
            · exact hinv.not_vertex e (sub_eq_zero.mp hpe)
          rw [isReflexVertex_iff] at hnot_ref; push Not at hnot_ref
          rcases eq_or_lt_of_le hnot_ref with hflat | hconv
          · -- Flat `180°` vertex: `d₁ = c • de` with `c > 0`, so `poly (prevVertex e)` hits
            -- `openSegment g.pos (poly e)` (or `g.pos ∈ edge (prevVertex e)`).
            obtain ⟨μ, hμ⟩ :=
              exists_smul_of_cross_eq_zero hde_ne (by rw [cross_antisymm de d₁, ← hflat, neg_zero])
            have hμ_pos : 0 < μ := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hμ_neg
              · have hnd := hs.hasNondegenerateEdges (prevVertex e)
                change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at hnd
                rw [nextVertex_prevVertex] at hnd
                exact hnd.symm (sub_eq_zero.mp (by simpa [d₁] using hμ))
              · -- `d₁` and `de` point oppositely → edges overlap, contradicting `IsSimple`!
                set t_ov := min (1 / 2 : ℝ) ((-μ) / 2)
                have ht_pos : 0 < t_ov := lt_min (by norm_num) (by linarith)
                have hpt_e : poly e + t_ov • de ∈ poly.edgeSet ℝ e := by
                  rw [Polygon.edgeSet_eq_image_edgePath]
                  refine ⟨t_ov, ⟨ht_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩, ?_⟩
                  have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) t_ov
                  change poly.edgePath ℝ e t_ov = _ at hl; rw [hl]; dsimp only [de]; module
                have hpt_p : poly e + t_ov • de ∈ poly.edgeSet ℝ (prevVertex e) := by
                  rw [Polygon.edgeSet_eq_image_edgePath]
                  set s_p := 1 + t_ov / μ
                  have hs_lt1 : s_p < 1 := by
                    dsimp only [s_p]; linarith [div_neg_of_pos_of_neg ht_pos hμ_neg]
                  have hs_nn : 0 ≤ s_p := by
                    dsimp only [s_p]
                    have hle2 : t_ov ≤ (-μ) / 2 := min_le_right _ _
                    have : -1 ≤ t_ov / μ := by
                      rw [le_div_iff_of_neg hμ_neg]; linarith
                    linarith
                  refine ⟨s_p, ⟨hs_nn, hs_lt1.le⟩, ?_⟩
                  have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
                    (poly (nextVertex (prevVertex e))) s_p
                  change poly.edgePath ℝ (prevVertex e) s_p = _ at hl
                  rw [nextVertex_prevVertex] at hl; rw [hl]
                  have h1 : (1 - s_p) • poly (prevVertex e) + s_p • poly e =
                      poly e + (s_p - 1) • d₁ := by dsimp only [d₁]; module
                  rw [h1, hμ]; dsimp only [s_p]
                  have hsc : (1 + t_ov / μ - 1) * μ = t_ov := by field_simp [hμ_neg.ne]; ring
                  rw [smul_smul, hsc]
                have hne_idx : prevVertex e ≠ e := fun heq => by
                  have hnd := hs.hasNondegenerateEdges e
                  have : e = nextVertex e := by
                    have := congrArg nextVertex heq; rwa [nextVertex_prevVertex] at this
                  exact hnd (congrArg poly this)
                rcases hs.eq_vertex_of_mem_edgeSet hne_idx hpt_p hpt_e with ⟨_, hxv⟩ | ⟨_, hxv⟩
                · have : t_ov • de = 0 := by
                    have : poly e + t_ov • de - poly e = t_ov • de := by abel
                    rw [← this, hxv, sub_self]
                  rcases smul_eq_zero.mp this with h1 | h2
                  · linarith
                  · exact hde_ne h2
                · have : (t_ov + μ) • de = 0 := by
                    have h1 : (poly e + t_ov • de) - poly (prevVertex e) = t_ov • de + d₁ := by
                      dsimp only [d₁]; abel
                    rw [hxv, sub_self, hμ] at h1
                    have h2 : t_ov • de + μ • de = (t_ov + μ) • de := by module
                    rw [← h2]; exact h1.symm
                  rcases smul_eq_zero.mp this with h1 | h2
                  · linarith [min_le_right (1 / 2 : ℝ) ((-μ) / 2)]
                  · exact hde_ne h2
            have hp_vec : poly (prevVertex e) - g.pos = (1 - μ * lam) • v := by
              have h1 : poly (prevVertex e) - g.pos = (poly e - g.pos) - d₁ := by
                dsimp only [d₁]; abel
              rw [h1, ← hb_e, hμ, hlam]; dsimp only [v]; module
            have hcoeff_p_pos : 0 < 1 - μ * lam := by
              by_contra hle; push Not at hle
              apply hinv.not_onEdgeOrExtLine_last
              left; refine ⟨prevVertex e, ?_, ?_⟩
              · rw [Polygon.edgeSet_eq_image_edgePath]
                set sp := 1 - 1 / (μ * lam)
                refine ⟨sp, ⟨by
                    dsimp only [sp]; rw [sub_nonneg, div_le_one (by positivity)]; linarith,
                  by
                    dsimp only [sp]; linarith [div_pos one_pos (mul_pos hμ_pos hlam_pos)]⟩, ?_⟩
                have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
                  (poly (nextVertex (prevVertex e))) sp
                change poly.edgePath ℝ (prevVertex e) sp = _ at hl
                rw [nextVertex_prevVertex] at hl; rw [hl]
                have h1 : (1 - sp) • poly (prevVertex e) + sp • poly e =
                    poly e - (1 - sp) • d₁ := by dsimp only [d₁]; module
                rw [h1, hμ, hlam, ← hb_e]; dsimp only [sp]
                have hsc : (1 - (1 - 1 / (μ * lam))) * (μ * lam) = 1 := by
                  field_simp [(mul_pos hμ_pos hlam_pos).ne']; ring
                have h2 : g.lastEndpoint - (1 - (1 - 1 / (μ * lam))) • (μ • (lam • v)) =
                    g.lastEndpoint - ((1 - (1 - 1 / (μ * lam))) * (μ * lam)) • v := by module
                rw [h2, hsc, one_smul]; dsimp only [v]; abel
              · rw [nextVertex_prevVertex]; change cross v d₁ = 0
                rw [hμ, cross_smul_right, h0, mul_zero]
            have hp_open : poly (prevVertex e) ∈ openSegment ℝ g.pos g.lastEndpoint := by
              set c := 1 - μ * lam
              refine ⟨1 - c, c, by dsimp only [c]; nlinarith, hcoeff_p_pos, by ring, ?_⟩
              have hx' : g.lastEndpoint = g.pos + v := by dsimp only [v]; abel
              have hp' : poly (prevVertex e) = g.pos + c • v := by rw [← hp_vec]; abel
              rw [hx', hp']; module
            have heq := P.openSegment_inter_boundary hs hp_open
              (mem_iUnion.mpr ⟨prevVertex e, poly.apply_mem_edgeSet_self ℝ (prevVertex e)⟩)
            have hidx : prevVertex e = P.r₂ := by
              by_contra hne_i
              have h1 : poly.boundaryParam ((prevVertex e).val : ℝ) =
                poly.boundaryParam (P.r₂.val : ℝ) := by
                rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
              have := hs.injOn_boundaryParam
                (show ((prevVertex e).val : ℝ) ∈ Ico 0 (n : ℝ) from
                  ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (prevVertex e).isLt⟩)
                (show (P.r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from
                  ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr P.r₂.isLt⟩) h1
              exact hne_i (Fin.ext (by exact_mod_cast this))
            have hnext_r : nextVertex P.r₂ = e := by rw [← hidx, nextVertex_prevVertex]
            have hcr_next : cross v (poly (nextVertex P.r₂) - poly P.r₂) = 0 := by
              rw [hnext_r, ← hidx]; change cross v d₁ = 0; rw [hμ, cross_smul_right, h0, mul_zero]
            linarith [P.hr₂_next]
          · -- Strictly convex vertex `e`: `openSegment (poly P.r₂) (poly e)` enters exterior cone!
            obtain ⟨ρ_c, hρ_c, hconv_out⟩ := exists_ball_convex_vertex_outside hs hccw e hconv
            obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := P.hr₂_open
            have hr₂_vec : poly P.r₂ - g.pos = α • v := by
              rw [← hα_comb, show α₀ = 1 - α by linarith]; dsimp only [v]; module
            set ε := min ((1 - α) / 2) (ρ_c / (2 * ‖v‖))
            have hε_pos : 0 < ε := lt_min (by linarith)
              (div_pos hρ_c (mul_pos two_pos (norm_pos_iff.mpr hv_ne)))
            set z_ε := poly e - ε • v
            have hz_open : z_ε ∈ openSegment ℝ (poly P.r₂) g.lastEndpoint := by
              set s := ε / (1 - α)
              have hs0 : 0 < s := div_pos hε_pos (by linarith)
              have hs1 : s < 1 := (div_lt_one (by linarith)).mpr
                (lt_of_le_of_lt (min_le_left _ _) (by linarith))
              refine ⟨s, 1 - s, hs0, by linarith, by ring, ?_⟩
              have hr' : poly P.r₂ = poly e - (1 - α) • v := by
                have : poly e - poly P.r₂ = v - (poly P.r₂ - g.pos) := by
                  rw [← hb_e]; dsimp only [v]; abel
                rw [hr₂_vec] at this; rw [← sub_sub_cancel (poly e) (poly P.r₂), this]; module
              rw [hr', hb_e]; dsimp only [z_ε, s]
              have hsc : (ε / (1 - α)) * (1 - α) = ε := div_mul_cancel₀ ε (by linarith)
              have h1 : (ε / (1 - α)) • (poly e - (1 - α) • v) + (1 - ε / (1 - α)) • poly e =
                  poly e - ((ε / (1 - α)) * (1 - α)) • v := by module
              rw [h1, hsc]
            have hz_ball : z_ε ∈ Metric.ball (poly e) ρ_c := by
              rw [Metric.mem_ball, dist_eq_norm, show z_ε - poly e =
                (-ε) • v by dsimp only [z_ε]; module,
                norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
              have hle : ε ≤ ρ_c / (2 * ‖v‖) := min_le_right _ _
              have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
              have hEq : ρ_c / (2 * ‖v‖) * ‖v‖ = ρ_c / 2 := by
                field_simp [(norm_pos_iff.mpr hv_ne).ne']
              linarith
            have hz_cr : cross d₁ (z_ε - poly e) < 0 := by
              rw [show z_ε - poly e = (-ε) • v by dsimp only [z_ε]; module, cross_smul_right]
              have hcd : cross d₁ de = lam * cross d₁ v := by rw [hlam, cross_smul_right]
              nlinarith
            exact hconv_out z_ε hz_ball (Or.inl hz_cr)
              (polyInterior_subset_polyRegion poly (P.hopen_K hz_open))
        · apply he_not_open
          set c := 1 - s₀ * lam
          have hc0 : 0 < c := hcoeff_e_pos
          have hc1 : c < 1 := by nlinarith
          refine ⟨1 - c, c, by linarith, hc0, by ring, ?_⟩
          have hx' : g.lastEndpoint = g.pos + v := by dsimp only [v]; abel
          have he' : poly e = g.pos + c • v := by rw [← he_vec]; abel
          rw [hx', he']; module
    -- Now rule out `cross v de < 0`.
    by_contra hle; push Not at hle
    have hcr_neg : cross v de < 0 := lt_of_le_of_ne hle hcr_ne
    rcases eq_or_lt_of_le hs₀_nn with hs₀_zero | hs₀_pos
    · -- `g.lastEndpoint = poly e`: convex vertex exterior cone contradicts `P.hopen_K`!
      have hb_e : g.lastEndpoint = poly e := by
        have h := (hbp_edge 0 ⟨le_rfl, by linarith⟩).1
        rw [add_zero, ← ContiguousGuard.lastEndpoint_eq, ← hs₀_zero] at h
        rw [h]; simp [Polygon.edgePath]
      set d₁ := poly e - poly (prevVertex e)
      have hnot_ref : ¬ IsReflexVertex poly e := fun href => by
        obtain ⟨hopen, _, _⟩ := hinv.reflex_last_outside e href (hb_e ▸ right_mem_segment ℝ _ _)
        obtain ⟨a', b', ha', _, hab', hcomb⟩ := hopen
        have h0 : a' • (g.pos - poly e) = 0 := by
          have : a' • g.pos + b' • g.lastEndpoint - (a' + b') • poly e = a' • (g.pos - poly e) := by
            rw [hb_e]; module
          rw [← this, hab', one_smul, hcomb, sub_self]
        rcases smul_eq_zero.mp h0 with ha0 | hpe
        · linarith
        · exact hinv.not_vertex e (sub_eq_zero.mp hpe)
      rw [isReflexVertex_iff] at hnot_ref; push Not at hnot_ref
      rcases eq_or_lt_of_le hnot_ref with hflat | hconv
      · -- Flat `180°` vertex: `d₁ = μ • de` (`μ > 0`), so `g.pos` is on the exterior side of
        -- `prevVertex e` too, contradicting `g.covers` on `[b - δ, b]`.
        obtain ⟨μ, hμ⟩ :=
          exists_smul_of_cross_eq_zero hde_ne (by rw [cross_antisymm de d₁, ← hflat, neg_zero])
        have hμ_pos : 0 < μ := by
          by_contra hleμ; push Not at hleμ
          rcases eq_or_lt_of_le hleμ with rfl | hμ_neg
          · have hnd := hs.hasNondegenerateEdges (prevVertex e)
            change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at hnd
            rw [nextVertex_prevVertex] at hnd
            exact hnd.symm (sub_eq_zero.mp (by simpa [d₁] using hμ))
          · -- Opposite-direction adjacent edges contradict `IsSimple`.
            set t_ov := min (1 / 2 : ℝ) ((-μ) / 2)
            have ht_pos : 0 < t_ov := lt_min (by norm_num) (by linarith)
            have hpt_e : poly e + t_ov • de ∈ poly.edgeSet ℝ e := by
              rw [Polygon.edgeSet_eq_image_edgePath]
              refine ⟨t_ov, ⟨ht_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩, ?_⟩
              have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) t_ov
              change poly.edgePath ℝ e t_ov = _ at hl; rw [hl]; dsimp only [de]; module
            have hpt_p : poly e + t_ov • de ∈ poly.edgeSet ℝ (prevVertex e) := by
              rw [Polygon.edgeSet_eq_image_edgePath]
              set s_p := 1 + t_ov / μ
              refine ⟨s_p, ⟨by
                  dsimp only [s_p]
                  have : -1 ≤ t_ov / μ := by
                    rw [le_div_iff_of_neg hμ_neg]; linarith [min_le_right (1 / 2 : ℝ) ((-μ) / 2)]
                  linarith,
                by dsimp only [s_p]; linarith [div_neg_of_pos_of_neg ht_pos hμ_neg]⟩, ?_⟩
              have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
                (poly (nextVertex (prevVertex e))) s_p
              change poly.edgePath ℝ (prevVertex e) s_p = _ at hl
              rw [nextVertex_prevVertex] at hl; rw [hl]
              have h1 : (1 - s_p) • poly (prevVertex e) + s_p • poly e =
                  poly e + (s_p - 1) • d₁ := by dsimp only [d₁]; module
              rw [h1, hμ]; dsimp only [s_p]
              have hsc : (1 + t_ov / μ - 1) * μ = t_ov := by field_simp [hμ_neg.ne]; ring
              rw [smul_smul, hsc]
            have hne_idx : prevVertex e ≠ e := fun heq => by
              have hnd := hs.hasNondegenerateEdges e
              have : e = nextVertex e := by
                have := congrArg nextVertex heq; rwa [nextVertex_prevVertex] at this
              exact hnd (congrArg poly this)
            rcases hs.eq_vertex_of_mem_edgeSet hne_idx hpt_p hpt_e with ⟨_, hxv⟩ | ⟨_, hxv⟩
            · have : t_ov • de = 0 := by
                have : poly e + t_ov • de - poly e = t_ov • de := by abel
                rw [← this, hxv, sub_self]
              rcases smul_eq_zero.mp this with h1 | h2
              · linarith
              · exact hde_ne h2
            · have : (t_ov + μ) • de = 0 := by
                have h1 : (poly e + t_ov • de) - poly (prevVertex e) = t_ov • de + d₁ := by
                  dsimp only [d₁]; abel
                rw [hxv, sub_self, hμ] at h1
                have h2 : t_ov • de + μ • de = (t_ov + μ) • de := by module
                rw [← h2]; exact h1.symm
              rcases smul_eq_zero.mp this with h1 | h2
              · linarith [min_le_right (1 / 2 : ℝ) ((-μ) / 2)]
              · exact hde_ne h2
        set δ' := min (1 / 2 : ℝ) ((b - g.startParam) / 2)
        have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by linarith [hinv.param_lt])
        have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hcov_δ' : Sees poly g.pos (poly.boundaryParam (b - δ')) :=
          g.covers (b - δ') ⟨by linarith [min_le_right (1 / 2 : ℝ) ((b -
            g.startParam) / 2)], by linarith⟩
        have hbp_δ' := (boundaryParam_sub_of_vertex hs
          (by rw [← ContiguousGuard.lastEndpoint_eq]; exact hb_e) hδ'_pos.le hδ'_lt1.le).1
        have hbp_ep : poly.boundaryParam (((prevVertex e).val : ℝ) + (1 - δ')) =
            poly.edgePath ℝ (prevVertex e) (1 - δ') := by
          rw [poly.boundaryParam_eq_edgePath ((prevVertex e).val : ℤ)
            ⟨by push_cast; linarith, by push_cast; linarith⟩]
          have hidx : (ZMod.finEquiv n).symm (((prevVertex e).val : ℤ) : ZMod n) =
            prevVertex e := by
            rw [Int.cast_natCast, ← zmod_finEquiv_eq_natCast]
            exact (ZMod.finEquiv n).symm_apply_apply (prevVertex e)
          rw [hidx]; simp
        have hnn := sees_edgeInterior_implies_cross_nonneg hs hccw (prevVertex e)
          (show ((prevVertex e).val : ℝ) + (1 - δ') ∈
            Ioo ((prevVertex e).val : ℝ) (((prevVertex e).val : ℝ) + 1) from
              ⟨by linarith, by linarith⟩)
          (by rw [hbp_ep, ← hbp_δ']; exact hcov_δ')
        rw [nextVertex_prevVertex] at hnn
        have h1 : g.pos - poly (prevVertex e) = (-v) + d₁ := by
          dsimp only [v, d₁]; rw [hb_e]; abel
        rw [h1, cross_add_right, cross_self, add_zero, cross_neg_right, cross_antisymm d₁ v] at hnn
        rw [hμ, cross_smul_right] at hnn; nlinarith
      · obtain ⟨ρ_c, hρ_c, hconv_out⟩ := exists_ball_convex_vertex_outside hs hccw e hconv
        obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := P.hr₂_open
        have hr₂_vec : poly P.r₂ - g.pos = α • v := by
          rw [← hα_comb, show α₀ = 1 - α by linarith]; dsimp only [v]; module
        set ε := min ((1 - α) / 2) (ρ_c / (2 * ‖v‖))
        have hε_pos : 0 < ε := lt_min (by linarith)
          (div_pos hρ_c (mul_pos two_pos (norm_pos_iff.mpr hv_ne)))
        set z_ε := poly e - ε • v
        have hz_open : z_ε ∈ openSegment ℝ (poly P.r₂) g.lastEndpoint := by
          set s := ε / (1 - α)
          have hs0 : 0 < s := div_pos hε_pos (by linarith)
          have hs1 : s < 1 := (div_lt_one (by linarith)).mpr
            (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          refine ⟨s, 1 - s, hs0, by linarith, by ring, ?_⟩
          have hr' : poly P.r₂ = poly e - (1 - α) • v := by
            have : poly e - poly P.r₂ = v - (poly P.r₂ - g.pos) := by
              rw [← hb_e]; dsimp only [v]; abel
            rw [hr₂_vec] at this; rw [← sub_sub_cancel (poly e) (poly P.r₂), this]; module
          rw [hr', hb_e]; dsimp only [z_ε, s]
          have hsc : (ε / (1 - α)) * (1 - α) = ε := div_mul_cancel₀ ε (by linarith)
          have h1 : (ε / (1 - α)) • (poly e - (1 - α) • v) + (1 - ε / (1 - α)) • poly e =
              poly e - ((ε / (1 - α)) * (1 - α)) • v := by module
          rw [h1, hsc]
        have hz_ball : z_ε ∈ Metric.ball (poly e) ρ_c := by
          rw [Metric.mem_ball, dist_eq_norm,
            show z_ε - poly e = (-ε) • v by dsimp only [z_ε]; module,
            norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
          have hle : ε ≤ ρ_c / (2 * ‖v‖) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
          have hEq : ρ_c / (2 * ‖v‖) * ‖v‖ = ρ_c / 2 := by
            field_simp [(norm_pos_iff.mpr hv_ne).ne']
          linarith
        have hz_cr : cross de (z_ε - poly e) < 0 := by
          rw [show z_ε - poly e = (-ε) • v by dsimp only [z_ε]; module, cross_smul_right,
            cross_antisymm de v]
          nlinarith
        exact hconv_out z_ε hz_ball (Or.inr hz_cr)
          (polyInterior_subset_polyRegion poly (P.hopen_K hz_open))
    · -- Interior of edge `e`: `sees_edgeInterior_implies_cross_nonneg` contradicts `cross v de < 0`
      have hb_eq : g.lastEndpoint = poly.edgePath ℝ e s₀ := by
        have h := (hbp_edge 0 ⟨le_rfl, by linarith⟩).1
        rwa [add_zero, add_zero, ← ContiguousGuard.lastEndpoint_eq] at h
      have hbp_e : poly.boundaryParam ((e.val : ℝ) + s₀) = poly.edgePath ℝ e s₀ := by
        rw [poly.boundaryParam_eq_edgePath (e.val : ℤ) ⟨by push_cast; linarith,
          by push_cast; linarith⟩]
        have hidx : (ZMod.finEquiv n).symm ((e.val : ℤ) : ZMod n) = e := by
          rw [Int.cast_natCast,
            ← zmod_finEquiv_eq_natCast]; exact (ZMod.finEquiv n).symm_apply_apply e
        rw [hidx]; simp
      have hnn := sees_edgeInterior_implies_cross_nonneg hs hccw e
        (show (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) from ⟨by linarith, by linarith⟩)
        (by rw [hbp_e, ← hb_eq]; exact hsees_b)
      have h1 : g.pos - poly e = (-v) + s₀ • de := by
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
        change poly.edgePath ℝ e s₀ = _ at hl
        dsimp only [v, de]; rw [hb_eq, hl]; module
      rw [h1, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero, cross_neg_right,
        cross_antisymm de v] at hnn
      linarith
  -- Now package `δ₀ := min (1 - s₀) (P.t_r - b)`.
  refine ⟨min (1 - s₀) (P.t_r -
    b), lt_min (by linarith) (by linarith [P.ht_r_Ioo.1]), fun δ hδ => ?_⟩
  have hδ_le1 : δ ≤ 1 - s₀ := le_trans hδ.2.le (min_le_left _ _)
  have hδ_lt_r : b + δ < P.t_r := by linarith [hδ.2, min_le_right (1 - s₀) (P.t_r - b)]
  refine ⟨?_, ?_, ?_⟩
  · have : poly.boundaryParam (b + δ) ∈ P.K ∩ poly.boundary ℝ := by
      rw [P.hK_bd, mem_boundaryArc_iff]; exact ⟨b + δ, ⟨by linarith [hδ.1], hδ_lt_r.le⟩, rfl⟩
    exact this.1
  · intro heq
    have h1 : b + δ ∈ Ico g.startParam (g.startParam + (n : ℝ)) :=
      ⟨by linarith [hinv.param_lt, hδ.1], by linarith [P.ht_r_Ioo.2]⟩
    have h2 : P.t_r ∈ Ico g.startParam (g.startParam + (n : ℝ)) :=
      ⟨by linarith [hinv.param_lt, P.ht_r_Ioo.1], P.ht_r_Ioo.2⟩
    have := boundaryParam_injOn_Ico hs g.startParam h1 h2 (heq.trans P.ht_r_eq.symm)
    linarith
  · rw [(hbp_edge δ ⟨hδ.1.le, hδ_le1⟩).2,
      show g.lastEndpoint + δ • de - g.pos = v + δ • de by dsimp only [v]; abel,
      cross_add_right, cross_self, zero_add, cross_smul_right]
    exact mul_pos hδ.1 hcr_pos

/-- **Golden Lemma (G3b)**: boundary points immediately CW of `g.firstEndpoint` (at `a + n - δ`)
lie in `P.B \ {poly P.r₂}` and strictly on the `+cross v` side of the chord line. -/
theorem GuardPocket.exists_small_step_B {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {g : ContiguousGuard poly}
    (hinv : GuardInvariants poly g) (P : GuardPocket poly g) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      poly.boundaryParam (g.startParam + (n : ℝ) - δ) ∈ P.B ∧
      poly.boundaryParam (g.startParam + (n : ℝ) - δ) ≠ poly P.r₂ ∧
      0 < cross (g.lastEndpoint - g.pos) (poly.boundaryParam (g.startParam +
        (n : ℝ) - δ) - g.pos) := by
  set a := g.startParam
  set v := g.lastEndpoint - g.pos
  have hcr_pos : 0 < cross v (poly.boundaryParam (a + (n : ℝ)) - g.pos) := by
    rw [boundaryParam_add_nat_period poly, ← ContiguousGuard.firstEndpoint_eq, cross_antisymm]
    have hpi := hinv.pi_lt_angle
    rw [ContiguousGuard.coveringAngle_eq, ccwAngle0_eq] at hpi
    have harg_neg : (v / (g.firstEndpoint - g.pos)).arg < 0 := by
      split_ifs at hpi with h
      · linarith [Complex.arg_le_pi (v / (g.firstEndpoint - g.pos))]
      · linarith
    have him : (v / (g.firstEndpoint - g.pos)).im < 0 := Complex.arg_neg_iff.mp harg_neg
    have hdiv : (v / (g.firstEndpoint - g.pos)).im =
        cross (g.firstEndpoint - g.pos) v / Complex.normSq (g.firstEndpoint - g.pos) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      simp only [cross_eq_re_im]; ring
    rw [hdiv] at him
    have hneg : cross (g.firstEndpoint - g.pos) v < 0 := (div_neg_iff.mp him).elim
      (fun h => absurd (Complex.normSq_pos.mpr (sub_ne_zero.mpr hinv.first_ne)) (not_lt.mpr h.2.le))
      (fun h => h.1)
    linarith
  have hcont : Continuous (fun t : ℝ => cross v (poly.boundaryParam t - g.pos)) := by
    have hc := poly.continuous_boundaryParam
    simp only [cross_eq_re_im]; fun_prop
  have hopen : IsOpen {t : ℝ | (0 : ℝ) < cross v (poly.boundaryParam t - g.pos)} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen (a + (n : ℝ)) hcr_pos
  refine ⟨min δ₁ (a + (n : ℝ) - P.t_r), lt_min hδ₁ (by linarith [P.ht_r_Ioo.2]), fun δ hδ => ?_⟩
  have hgt_r : P.t_r < a + (n : ℝ) - δ := by
    linarith [hδ.2, min_le_right δ₁ (a + (n : ℝ) - P.t_r)]
  have hlt_yn : a + (n : ℝ) - δ < P.t_y + (n : ℝ) := by linarith [hδ.1, P.ht_y_Ioo.1]
  refine ⟨?_, ?_, ?_⟩
  · have : poly.boundaryParam (a + (n : ℝ) - δ) ∈ P.B ∩ poly.boundary ℝ := by
      rw [P.hB_bd, mem_boundaryArc_iff]; exact ⟨a + (n : ℝ) - δ, ⟨hgt_r.le, hlt_yn.le⟩, rfl⟩
    exact this.1
  · intro heq
    have h1 : a + (n : ℝ) - δ ∈ Ico P.t_r (P.t_r + (n : ℝ)) :=
      ⟨hgt_r.le, by linarith [P.ht_r_Ioo.1, hinv.param_lt, hδ.1]⟩
    have h2 : P.t_r ∈ Ico P.t_r (P.t_r + (n : ℝ)) :=
      ⟨le_rfl, by linarith [(Nat.cast_pos (α := ℝ)).mpr (NeZero.pos n)]⟩
    have := boundaryParam_injOn_Ico hs P.t_r h1 h2 (heq.trans P.ht_r_eq.symm)
    linarith
  · exact hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a + (n : ℝ) - δ - (a + (n : ℝ)) = -δ by ring,
        abs_neg, abs_of_pos hδ.1]
      exact lt_of_lt_of_le hδ.2 (min_le_left _ _))

/-- **Golden Lemma (G4)**: no point `p ∈ P.K \ {poly P.r₂}` sees a point `q ∈ P.B \ {poly P.r₂}`
unless both lie on the chord line `cross v (_ - g.pos) = 0`. -/
theorem GuardPocket.not_sees_of_mem_K_of_mem_B {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (P : GuardPocket poly g)
    {p q : ℂ} (hpK : p ∈ P.K) (hqB : q ∈ P.B) (hp_ne : p ≠ poly P.r₂) (hq_ne : q ≠ poly P.r₂)
    (hoff : cross (g.lastEndpoint - g.pos) (p - g.pos) ≠ 0 ∨
      cross (g.lastEndpoint - g.pos) (q - g.pos) ≠ 0) :
    ¬ Sees poly p q := by
  intro hsees
  set v := g.lastEndpoint - g.pos
  obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := P.hr₂_open
  obtain ⟨c_y, hc_y, hy_col⟩ := P.hy_col
  have hr₂_vec : poly P.r₂ - g.pos = α • v := by
    rw [← hα_comb, show α₀ = 1 - α by linarith]; dsimp only [v]; module
  obtain ⟨hcK, hcB, hseg_inter⟩ := crosscut_line_props hα (by linarith) hc_y hr₂_vec hy_col
  -- `segment ℝ p q` must hit BOTH `segment (poly P.r₂) g.lastEndpoint` and `segment y (poly P.r₂)`.
  obtain ⟨w₁, hw₁_seg, hw₁_K⟩ := exists_mem_cut_of_sees P.hK_closed P.hMK_closed P.hK_union_MK
    P.hK_inter_MK hsees hpK (P.hB_sub_MK hqB)
  obtain ⟨w₂, hw₂_seg, hw₂_B⟩ := exists_mem_cut_of_sees P.hMB_closed P.hB_closed
    ((union_comm P.M_B P.B).trans P.hB_union_MB) ((inter_comm P.M_B P.B).trans P.hB_inter_MB)
    hsees (P.hK_sub_MB hpK) hqB
  have hcr_shift : ∀ z : ℂ, cross v (z - poly P.r₂) = cross v (z - g.pos) := fun z => by
    have : z - g.pos = (z - poly P.r₂) + α • v := by rw [← hr₂_vec]; abel
    rw [this, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
  -- Since `cross v (_ - g.pos)` is affine on `segment p q` and not identically zero, `w₁ = w₂`.
  have hw_eq : w₁ = w₂ := by
    rw [segment_eq_image'] at hw₁_seg hw₂_seg
    obtain ⟨s₁, hs₁, rfl⟩ := hw₁_seg
    obtain ⟨s₂, hs₂, rfl⟩ := hw₂_seg
    have h1 := hcK _ hw₁_K
    have h2 := hcB _ hw₂_B
    have hlin : ∀ s : ℝ, cross v (p + s • (q - p) - g.pos) =
        (1 - s) * cross v (p - g.pos) + s * cross v (q - g.pos) := fun s => by
      have : p + s • (q - p) - g.pos = (1 - s) • (p - g.pos) + s • (q - g.pos) := by module
      rw [this, cross_add_right, cross_smul_right, cross_smul_right]
    rw [hlin s₁] at h1; rw [hlin s₂] at h2
    have hsub : (s₁ - s₂) * (cross v (q - g.pos) - cross v (p - g.pos)) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hds | hdc
    · have : s₁ = s₂ := by linarith
      rw [this]
    · exfalso
      have heq : cross v (p - g.pos) = cross v (q - g.pos) := by linarith
      rw [← heq] at h1
      have : cross v (p - g.pos) = 0 := by linarith
      rcases hoff with hp0 | hq0
      · exact hp0 this
      · exact hq0 (heq ▸ this)
  have hw_r2 : w₁ = poly P.r₂ := by
    have : w₁ ∈ segment ℝ (poly P.r₂) g.lastEndpoint ∩
        segment ℝ (poly.boundaryParam P.t_y) (poly P.r₂) := ⟨hw₁_K, hw_eq ▸ hw₂_B⟩
    rwa [hseg_inter] at this
  have hr₂_open_pq : poly P.r₂ ∈ openSegment ℝ p q := by
    rw [← hw_r2] at hp_ne hq_ne ⊢
    obtain ⟨a', b', ha', hb', hab', hcomb⟩ := hw₁_seg
    refine ⟨a', b', lt_of_le_of_ne ha' fun h0 => ?_, lt_of_le_of_ne hb' fun h0 => ?_, hab', hcomb⟩
    · have hb1 : b' = 1 := by linarith
      rw [← h0, hb1, zero_smul, one_smul, zero_add] at hcomb; exact hq_ne hcomb
    · have ha1 : a' = 1 := by linarith
      rw [← h0, ha1, zero_smul, one_smul, add_zero] at hcomb; exact hp_ne hcomb
  obtain ⟨a', b', ha', hb', hab', hcomb⟩ := hr₂_open_pq
  have hlin_r2 : a' * cross v (p - poly P.r₂) + b' * cross v (q - poly P.r₂) = 0 := by
    have h0 : a' • (p - poly P.r₂) + b' • (q - poly P.r₂) = 0 := by
      have : a' • (p - poly P.r₂) + b' • (q - poly P.r₂) =
          (a' • p + b' • q) - (a' + b') • poly P.r₂ := by module
      rw [this, hcomb, hab', one_smul, sub_self]
    have := congrArg (cross v) h0
    rwa [cross_add_right, cross_smul_right, cross_smul_right, cross_zero_right] at this
  have hneg_or : cross v (p - poly P.r₂) < 0 ∨ cross v (q - poly P.r₂) < 0 := by
    rcases hoff with hp0 | hq0
    · rw [← hcr_shift] at hp0
      rcases lt_or_gt_of_ne hp0 with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (by nlinarith)
    · rw [← hcr_shift] at hq0
      rcases lt_or_gt_of_ne hq0 with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl (by nlinarith)
  rcases hneg_or with hp_neg | hq_neg
  · -- Take `z_ε` near `poly P.r₂` along `segment (poly P.r₂) p` inside `W ⊆ M_K \ K`.
    have hne_pr : p - poly P.r₂ ≠ 0 := sub_ne_zero.mpr hp_ne
    set ε := min (1 / 2 : ℝ) (P.ρ / (2 * ‖p - poly P.r₂‖))
    have hε_pos : 0 < ε := lt_min (by norm_num)
      (div_pos P.hρ_pos (mul_pos two_pos (norm_pos_iff.mpr hne_pr)))
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z_ε := poly P.r₂ + ε • (p - poly P.r₂)
    have hz_ball : z_ε ∈ Metric.ball (poly P.r₂) P.ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      have hle : ε ≤ P.ρ / (2 * ‖p - poly P.r₂‖) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (p - poly P.r₂))
      have hEq : P.ρ / (2 * ‖p - poly P.r₂‖) * ‖p - poly P.r₂‖ = P.ρ / 2 := by
        field_simp [(norm_pos_iff.mpr hne_pr).ne']
      linarith [P.hρ_pos]
    have hz_cr : cross v (z_ε - poly P.r₂) < 0 := by
      dsimp only [z_ε]; rw [add_sub_cancel_left,
        cross_smul_right]; exact mul_neg_of_pos_of_neg hε_pos hp_neg
    have hz_MK : z_ε ∈ P.M_K := (P.hW_sub z_ε hz_ball hz_cr).1.1
    have hsees_zp : Sees poly z_ε p := by
      have hz_seg : z_ε ∈ segment ℝ (poly P.r₂) p := by
        refine ⟨1 - ε, ε, by linarith, hε_pos.le, by ring, ?_⟩; dsimp only [z_ε]; module
      have hpr_seg : segment ℝ (poly P.r₂) p ⊆ segment ℝ p q := by
        rw [segment_symm ℝ (poly P.r₂) p]
        exact (convex_segment p q).segment_subset (left_mem_segment ℝ _ _) (hw_r2 ▸ hw₁_seg)
      exact sees_iff.mpr (((convex_segment (poly P.r₂) p).segment_subset hz_seg
        (right_mem_segment ℝ _ _)).trans (hpr_seg.trans (sees_iff.mp hsees)))
    obtain ⟨w₃, hw₃_seg, hw₃_K⟩ := exists_mem_cut_of_sees P.hMK_closed P.hK_closed
      ((union_comm P.M_K P.K).trans P.hK_union_MK) ((inter_comm P.M_K P.K).trans P.hK_inter_MK)
      hsees_zp hz_MK hpK
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb3⟩ := hw₃_seg
    have hw₃_neg : cross v (w₃ - poly P.r₂) < 0 := by
      have : w₃ - poly P.r₂ = s₁ • (z_ε - poly P.r₂) + s₂ • (p - poly P.r₂) := by
        have h1 : poly P.r₂ = (s₁ + s₂) • poly P.r₂ := by rw [hs12, one_smul]
        rw [← hcomb3]; (conv_lhs => rw [h1]); module
      rw [this, cross_add_right, cross_smul_right, cross_smul_right]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
      · have hs₂1 : s₂ = 1 := by linarith
        rw [hs₂1]; linarith
      · nlinarith
    linarith [hcK w₃ hw₃_K, hcr_shift w₃]
  · -- Symmetrically take `z_ε` near `poly P.r₂` along `segment (poly P.r₂) q` inside `W ⊆ M_B \ B`.
    have hne_qr : q - poly P.r₂ ≠ 0 := sub_ne_zero.mpr hq_ne
    set ε := min (1 / 2 : ℝ) (P.ρ / (2 * ‖q - poly P.r₂‖))
    have hε_pos : 0 < ε := lt_min (by norm_num)
      (div_pos P.hρ_pos (mul_pos two_pos (norm_pos_iff.mpr hne_qr)))
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z_ε := poly P.r₂ + ε • (q - poly P.r₂)
    have hz_ball : z_ε ∈ Metric.ball (poly P.r₂) P.ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      have hle : ε ≤ P.ρ / (2 * ‖q - poly P.r₂‖) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (q - poly P.r₂))
      have hEq : P.ρ / (2 * ‖q - poly P.r₂‖) * ‖q - poly P.r₂‖ = P.ρ / 2 := by
        field_simp [(norm_pos_iff.mpr hne_qr).ne']
      linarith [P.hρ_pos]
    have hz_cr : cross v (z_ε - poly P.r₂) < 0 := by
      dsimp only [z_ε]; rw [add_sub_cancel_left,
        cross_smul_right]; exact mul_neg_of_pos_of_neg hε_pos hq_neg
    have hz_MB : z_ε ∈ P.M_B := (P.hW_sub z_ε hz_ball hz_cr).2.1
    have hsees_zq : Sees poly z_ε q := by
      have hz_seg : z_ε ∈ segment ℝ (poly P.r₂) q := by
        refine ⟨1 - ε, ε, by linarith, hε_pos.le, by ring, ?_⟩; dsimp only [z_ε]; module
      have hqr_seg : segment ℝ (poly P.r₂) q ⊆ segment ℝ p q :=
        (convex_segment p q).segment_subset (hw_r2 ▸ hw₁_seg) (right_mem_segment ℝ _ _)
      exact sees_iff.mpr (((convex_segment (poly P.r₂) q).segment_subset hz_seg
        (right_mem_segment ℝ _ _)).trans (hqr_seg.trans (sees_iff.mp hsees)))
    obtain ⟨w₃, hw₃_seg, hw₃_B⟩ := exists_mem_cut_of_sees P.hMB_closed P.hB_closed
      ((union_comm P.M_B P.B).trans P.hB_union_MB) ((inter_comm P.M_B P.B).trans P.hB_inter_MB)
      hsees_zq hz_MB hqB
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb3⟩ := hw₃_seg
    have hw₃_neg : cross v (w₃ - poly P.r₂) < 0 := by
      have : w₃ - poly P.r₂ = s₁ • (z_ε - poly P.r₂) + s₂ • (q - poly P.r₂) := by
        have h1 : poly P.r₂ = (s₁ + s₂) • poly P.r₂ := by rw [hs12, one_smul]
        rw [← hcomb3]; (conv_lhs => rw [h1]); module
      rw [this, cross_add_right, cross_smul_right, cross_smul_right]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
      · have hs₂1 : s₂ = 1 := by linarith
        rw [hs₂1]; linarith
      · nlinarith
    linarith [hcB w₃ hw₃_B, hcr_shift w₃]

/-- **Golden Lemma (G5)**: if a guard `g'` sits in `P.A \ (P.K ∪ P.B)`, starts at `g.endParam`,
has `Real.pi < g'.coveringAngle < 2 * Real.pi`, satisfies `g'.pos ∈ ∂P → g'.pos ∈ g'.arc`, and
sees some `x' ∈ P.K` with `0 < cross v (x' - g.pos)`, then `P.t_y + n ≤ g'.endParam`. -/
theorem GuardPocket.endParam_ge_of_mem_A {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g : ContiguousGuard poly}
    (P : GuardPocket poly g) {g' : ContiguousGuard poly}
    (hg'_A : g'.pos ∈ P.A) (hg'_notK : g'.pos ∉ P.K) (hg'_notB : g'.pos ∉ P.B)
    (hg'_start : g'.startParam = g.endParam)
    (hg'_span : g'.endParam - g'.startParam < (n : ℝ))
    (hg'_pi : Real.pi < g'.coveringAngle)
    (hg'_lt2pi : g'.coveringAngle < 2 * Real.pi)
    (hg'_bd_arc : g'.pos ∈ poly.boundary ℝ → g'.pos ∈ g'.arc)
    {x' : ℂ} (hx'_K : x' ∈ P.K)
    (hx'_pos : 0 < cross (g.lastEndpoint - g.pos) (x' - g.pos))
    (hx'_sees : Sees poly g'.pos x') :
    P.t_y + (n : ℝ) ≤ g'.endParam := by
  set b := g.endParam
  set v := g.lastEndpoint - g.pos
  obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := P.hr₂_open
  obtain ⟨c_y, hc_y, hy_col⟩ := P.hy_col
  have hr₂_vec : poly P.r₂ - g.pos = α • v := by
    rw [← hα_comb, show α₀ = 1 - α by linarith]; dsimp only [v]; module
  obtain ⟨hcK, hcB, _⟩ := crosscut_line_props hα (by linarith) hc_y hr₂_vec hy_col
  have hg'_A_mem : g'.pos ∈ P.M_K ∧ g'.pos ∈ P.M_B := by rwa [GuardPocket.A_eq] at hg'_A
  -- Step 1: `cross v (g'.pos - g.pos) < 0`.
  obtain ⟨w₁, hw₁_seg, hw₁_K⟩ := exists_mem_cut_of_sees P.hMK_closed P.hK_closed
    ((union_comm P.M_K P.K).trans P.hK_union_MK) ((inter_comm P.M_K P.K).trans P.hK_inter_MK)
    hx'_sees hg'_A_mem.1 hx'_K
  have hw₁_cr0 : cross v (w₁ - g.pos) = 0 := hcK w₁ hw₁_K
  have hw₁_ne_g' : w₁ ≠ g'.pos := fun heq => hg'_notK (heq ▸ (P.hK_inter_MK.symm ▸ hw₁_K).1)
  have hw₁_ne_x' : w₁ ≠ x' := fun heq => by rw [heq] at hw₁_cr0; linarith
  obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hw₁_seg
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁ fun h0 => by
    have hs₂1 : s₂ = 1 := by linarith
    rw [← h0, hs₂1, zero_smul, one_smul, zero_add] at hcomb; exact hw₁_ne_x' hcomb.symm
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂ fun h0 => by
    have hs₁1 : s₁ = 1 := by linarith
    rw [← h0, hs₁1, zero_smul, one_smul, add_zero] at hcomb; exact hw₁_ne_g' hcomb.symm
  have hg'_neg : cross v (g'.pos - g.pos) < 0 := by
    have hsub : w₁ - g.pos = s₁ • (g'.pos - g.pos) + s₂ • (x' - g.pos) := by
      have h1 : g.pos = (s₁ + s₂) • g.pos := by rw [hs12, one_smul]
      rw [← hcomb]; (conv_lhs => rw [h1]); module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at hw₁_cr0
    nlinarith
  -- Step 2: Find `t_z ∈ Icc b g'.endParam` with `poly.boundaryParam t_z ∈ P.A` and
  -- `poly.boundaryParam t_z ≠ poly P.r₂` and `poly.boundaryParam t_z ≠ g.lastEndpoint`.
  have hex_tz : ∃ t_z ∈ Icc b g'.endParam,
      poly.boundaryParam t_z ∈ P.A ∧
      poly.boundaryParam t_z ≠ poly P.r₂ ∧
      poly.boundaryParam t_z ≠ g.lastEndpoint := by
    by_cases hbd : g'.pos ∈ poly.boundary ℝ
    · have hg'_arc := hg'_bd_arc hbd
      rw [ContiguousGuard.arc_eq, hg'_start, mem_boundaryArc_iff] at hg'_arc
      obtain ⟨t_z, htz_Icc, htz_eq⟩ := hg'_arc
      refine ⟨t_z, htz_Icc, htz_eq ▸ hg'_A, ?_, ?_⟩
      · rw [htz_eq]; exact fun h => hg'_notK (h ▸ (P.hK_inter_MK ▸ left_mem_segment ℝ _ _).1)
      · rw [htz_eq]; exact fun h => hg'_notK (h ▸ (P.hK_inter_MK ▸ right_mem_segment ℝ _ _).1)
    · -- `g'.pos ∈ polyInterior poly`: IVT on `arcWindAngle` yields `t_z ∈ Ioo b g'.endParam`
      -- on the backward ray `-(g.lastEndpoint - g'.pos)`, whose segment stays in `cross v (_ -
      -- g.pos) < 0`!
      have hp_not : ∀ t ∈ Icc g'.startParam g'.endParam, poly.boundaryParam t ≠ g'.pos :=
        fun t _ heq => hbd (heq ▸ poly.boundaryParam_mem_boundary t)
      have hwa_nn : 0 ≤ arcWindAngle poly g'.pos g'.startParam g'.endParam :=
        arcWindAngle_nonneg hs hccw g'.covers hp_not
      have hwa_coe : (arcWindAngle poly g'.pos g'.startParam g'.endParam : Real.Angle) =
          (g'.coveringAngle : Real.Angle) := by
        have hc := arcWindAngle_coe_angle hs hccw g'.param_le g'.covers hp_not
        rw [← ContiguousGuard.firstEndpoint_eq, ← ContiguousGuard.lastEndpoint_eq] at hc
        rw [hc, ContiguousGuard.coveringAngle_eq, ccwAngle0_eq]
        split_ifs with h
        · rfl
        · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
      have hwa_gt_pi : Real.pi < arcWindAngle poly g'.pos g'.startParam g'.endParam := by
        have hzero : ((arcWindAngle poly g'.pos g'.startParam g'.endParam - g'.coveringAngle : ℝ) :
            Real.Angle) = 0 := by rw [Real.Angle.coe_sub, hwa_coe, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
        rw [zsmul_eq_mul] at hk
        have hk_nn : 0 ≤ k := by
          by_contra hlt; push Not at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          nlinarith [hg'_lt2pi, Real.pi_pos]
        have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
        nlinarith [hg'_pi, Real.pi_pos]
      have hwa_aa : arcWindAngle poly g'.pos g'.startParam g'.startParam = 0 := by
        have := arcWindAngle_add hs hccw le_rfl g'.param_le g'.covers hp_not; linarith
      obtain ⟨t_z, htz_Icc, htz_pi⟩ := intermediate_value_Icc g'.param_le
        (continuousOn_arcWindAngle hs hccw g'.covers hp_not)
        (show Real.pi ∈ Icc (arcWindAngle poly g'.pos g'.startParam g'.startParam)
            (arcWindAngle poly g'.pos g'.startParam g'.endParam) from
          ⟨by rw [hwa_aa]; exact Real.pi_pos.le, hwa_gt_pi.le⟩)
      have hcoe_tz := arcWindAngle_coe_angle hs hccw htz_Icc.1
        (fun s hs' => g'.covers s ⟨hs'.1, le_trans hs'.2 htz_Icc.2⟩)
        (fun s hs' => hp_not s ⟨hs'.1, le_trans hs'.2 htz_Icc.2⟩)
      dsimp only at htz_pi
      rw [htz_pi, hg'_start, ← ContiguousGuard.lastEndpoint_eq] at hcoe_tz
      set z := poly.boundaryParam t_z
      have harg_pi : ((z - g'.pos) / (g.lastEndpoint - g'.pos)).arg = Real.pi := by
        have hzero : ((((z - g'.pos) / (g.lastEndpoint - g'.pos)).arg - Real.pi : ℝ) : Real.Angle) =
          0 := by
          rw [Real.Angle.coe_sub, ← hcoe_tz, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
        rw [zsmul_eq_mul] at hk
        have hk0 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith [Complex.neg_pi_lt_arg ((z - g'.pos) / (g.lastEndpoint -
              g'.pos)), Real.pi_pos]
          · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith [Complex.arg_le_pi ((z - g'.pos) / (g.lastEndpoint - g'.pos)), Real.pi_pos]
        subst hk0; simp at hk; linarith
      obtain ⟨hre_neg, him_zero⟩ := Complex.arg_eq_pi_iff.mp harg_pi
      have hquot : (z - g'.pos) / (g.lastEndpoint - g'.pos) =
          (((z - g'.pos) / (g.lastEndpoint - g'.pos)).re : ℂ) :=
        Complex.ext rfl (by simpa using him_zero)
      set c := -(((z - g'.pos) / (g.lastEndpoint - g'.pos)).re)
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      have hg'x_ne : g.lastEndpoint - g'.pos ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hg'_notK (heq ▸ (P.hK_inter_MK ▸ right_mem_segment ℝ _ _).1))
      have hz_vec : z - g'.pos = (-c) • (g.lastEndpoint - g'.pos) := by
        have h1 : z - g'.pos =
          ((z - g'.pos) / (g.lastEndpoint - g'.pos)).re • (g.lastEndpoint - g'.pos) := by
          rw [Complex.real_smul, ← hquot, div_mul_cancel₀ _ hg'x_ne]
        rw [h1]; dsimp only [c]; module
      have hz_neg : cross v (z - g.pos) < 0 := by
        have h1 : z - g.pos = (1 + c) • (g'.pos - g.pos) + (-c) • v := by
          have : z - g.pos = (z - g'.pos) + (g'.pos - g.pos) := by abel
          have : g.lastEndpoint - g'.pos = v - (g'.pos - g.pos) := by dsimp only [v]; abel
          rw [‹z - g.pos = _›, hz_vec, ‹g.lastEndpoint - g'.pos = _›]; module
        rw [h1, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero]
        nlinarith
      -- Entire `segment ℝ g'.pos z` has `cross v (_ - g.pos) < 0`, so avoids BOTH crosscuts!
      have hseg_neg : ∀ w ∈ segment ℝ g'.pos z, cross v (w - g.pos) < 0 := by
        intro w hw; obtain ⟨a', b', ha', hb', hab', hcomb'⟩ := hw
        have hsub : w - g.pos = a' • (g'.pos - g.pos) + b' • (z - g.pos) := by
          have h1 : g.pos = (a' + b') • g.pos := by rw [hab', one_smul]
          rw [← hcomb']; (conv_lhs => rw [h1]); module
        rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        rcases eq_or_lt_of_le ha' with rfl | ha'p
        · have hb'1 : b' = 1 := by linarith
          rw [hb'1]; linarith
        · nlinarith
      have hsees_z : Sees poly g'.pos z := g'.covers t_z htz_Icc
      have hz_MK : z ∈ P.M_K := by
        have hsub := subset_sdiff_of_isPreconnected (convex_segment g'.pos z).isPreconnected
          P.hMK_closed P.hK_closed
          (fun w hw => by rw [union_comm, P.hK_union_MK]; exact sees_iff.mp hsees_z hw)
          (by
            rw [inter_comm, P.hK_inter_MK, Set.disjoint_left]
            exact fun w hw hwK => by linarith [hseg_neg w hw, hcK w hwK])
          (left_mem_segment ℝ _ _) hg'_A_mem.1 hg'_notK
        exact (hsub (right_mem_segment ℝ _ _)).1
      have hz_MB : z ∈ P.M_B := by
        have hsub := subset_sdiff_of_isPreconnected (convex_segment g'.pos z).isPreconnected
          P.hMB_closed P.hB_closed
          (fun w hw => by rw [union_comm, P.hB_union_MB]; exact sees_iff.mp hsees_z hw)
          (by
            rw [inter_comm, P.hB_inter_MB, Set.disjoint_left]
            exact fun w hw hwB => by linarith [hseg_neg w hw, hcB w hwB])
          (left_mem_segment ℝ _ _) hg'_A_mem.2 hg'_notB
        exact (hsub (right_mem_segment ℝ _ _)).1
      refine ⟨t_z, hg'_start ▸ htz_Icc, by rw [GuardPocket.A_eq]; exact ⟨hz_MK, hz_MB⟩, ?_, ?_⟩
      · intro heq; linarith [hcK z (heq ▸ left_mem_segment ℝ _ _), hz_neg]
      · intro heq; linarith [hcK z (heq ▸ right_mem_segment ℝ _ _), hz_neg]
  -- Step 3: `poly.boundaryParam t_z ∈ P.A ∩ ∂P \ {poly P.r₂, x} ⊆ boundaryArc (P.t_y + n) (b + n)`,
  -- forcing `P.t_y + n ≤ t_z ≤ g'.endParam`.
  obtain ⟨t_z, htz_Icc, htz_A, htz_ne_r, htz_ne_x⟩ := hex_tz
  rw [GuardPocket.A_eq] at htz_A
  have htz_bd : poly.boundaryParam t_z ∈ P.M_B ∩ poly.boundary ℝ :=
    ⟨htz_A.2, poly.boundaryParam_mem_boundary t_z⟩
  rw [P.hMB_bd, mem_boundaryArc_iff] at htz_bd
  obtain ⟨s_mb, hs_mb, hmb_eq⟩ := htz_bd
  have htz_bdK : poly.boundaryParam t_z ∈ P.M_K ∩ poly.boundary ℝ :=
    ⟨htz_A.1, poly.boundaryParam_mem_boundary t_z⟩
  rw [P.hMK_bd, mem_boundaryArc_iff] at htz_bdK
  obtain ⟨s_mk, hs_mk, hmk_eq⟩ := htz_bdK
  -- Since `s_mb ∈ Icc P.t_y P.t_r` and `bp s_mb ≠ poly P.r₂`, we have `s_mb < P.t_r`.
  have hsmb_lt_r : s_mb < P.t_r :=
    lt_of_le_of_ne hs_mb.2 fun h => htz_ne_r (by rw [← hmb_eq, h, P.ht_r_eq])
  -- Also `s_mb < b`: if `b ≤ s_mb < P.t_r`, then `bp s_mb = bp s_mk` contradicts injectivity on
  -- `[b, b + n)`!
  have hsmb_lt_b : s_mb < b := by
    by_contra hge; push Not at hge
    have h1 : s_mb ∈ Ico b (b + (n : ℝ)) :=
      ⟨hge, by linarith [P.ht_r_Ioo.2, P.ht_y_Ioo.1, P.ht_y_Ioo.2]⟩
    rcases eq_or_lt_of_le hs_mk.2 with rfl | hmk_lt
    · exact htz_ne_x (by rw [← hmk_eq, boundaryParam_add_nat_period poly,
      ContiguousGuard.lastEndpoint_eq])
    · have h2 : s_mk ∈ Ico b (b + (n : ℝ)) := ⟨by linarith [P.ht_r_Ioo.1, hs_mk.1], hmk_lt⟩
      have heq := boundaryParam_injOn_Ico hs b h1 h2 (hmb_eq.trans hmk_eq.symm)
      linarith [hs_mk.1]
  -- Now compare `s_mb + n` and `t_z` inside `Ico b (b + n)`!
  have htz_in : t_z ∈ Ico b (b + (n : ℝ)) :=
    ⟨htz_Icc.1, by linarith [htz_Icc.2, hg'_span, hg'_start]⟩
  have hsmb_n_in : s_mb + (n : ℝ) ∈ Ico b (b + (n : ℝ)) :=
    ⟨by linarith [hs_mb.1, P.ht_r_Ioo.2, P.ht_y_Ioo.1, P.ht_r_Ioo.1], by linarith⟩
  have htz_eq_s : t_z = s_mb + (n : ℝ) :=
    boundaryParam_injOn_Ico hs b htz_in hsmb_n_in
      (hmb_eq.symm.trans (boundaryParam_add_nat_period poly s_mb).symm)
  linarith [htz_Icc.2, hs_mb.1]

end Papers.arxiv_2412_15053
