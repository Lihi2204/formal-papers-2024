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

public import Papers.arxiv_2412_15053.ChordTopology

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guard-Pocket Tripartition Construction

Constructs the `GuardPocket` tripartition `polyRegion poly = K ∪ B ∪ A` (with `A = M_K ∩ M_B`) for
any guard `g` satisfying `GuardInvariants poly g` (`exists_guardPocket`).
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Guard-Pocket Tripartition and the Five Pocket Lemmas -/

/-- The chord-pocket tripartition associated with a guard `g` satisfying `GuardInvariants`.
Here `r₂` is the unique reflex vertex on `openSegment g.pos g.lastEndpoint`, `t_r ∈ Ioo g.endParam
(g.startParam + n)` satisfies `poly.boundaryParam t_r = poly r₂`, and `t_y ∈ Ioo g.startParam
g.endParam` is the boundary hit of the backward ray `-(g.lastEndpoint - g.pos)` from `g.pos`
(or `g.pos` itself if `g.pos ∈ ∂P`). The two crosscuts `segment (poly r₂) g.lastEndpoint` and
`segment (poly.boundaryParam t_y) (poly r₂)` partition `polyRegion poly` into `K`, `B`, and
`A = M_K ∩ M_B`. -/
structure GuardPocket {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (g : ContiguousGuard poly) where
  /-- Unique reflex vertex on the last boundary ray of `g`. -/
  r₂ : Fin n
  /-- Boundary parameter `t_r ∈ (g.endParam, g.startParam + n)` at `poly r₂`. -/
  t_r : ℝ
  /-- Boundary parameter `t_y ∈ (g.startParam, g.endParam)` of the backward ray hit from `g.pos`. -/
  t_y : ℝ
  hr₂_ref : IsReflexVertex poly r₂
  hr₂_open : poly r₂ ∈ openSegment ℝ g.pos g.lastEndpoint
  hr₂_prev : 0 < cross (g.lastEndpoint - g.pos) (poly (prevVertex r₂) - poly r₂)
  hr₂_next : 0 < cross (g.lastEndpoint - g.pos) (poly (nextVertex r₂) - poly r₂)
  ht_r_Ioo : t_r ∈ Ioo g.endParam (g.startParam + (n : ℝ))
  ht_r_eq : poly.boundaryParam t_r = poly r₂
  ht_y_Ioo : t_y ∈ Ioo g.startParam g.endParam
  hy_col : ∃ c : ℝ, 0 ≤ c ∧ poly.boundaryParam t_y - g.pos = (-c) • (g.lastEndpoint - g.pos)
  hopen_K : openSegment ℝ (poly r₂) g.lastEndpoint ⊆ polyInterior poly
  hopen_B : openSegment ℝ (poly.boundaryParam t_y) (poly r₂) ⊆ polyInterior poly
  /-- Closed pocket bounded by the crosscut `segment (poly r₂) g.lastEndpoint` and `∂(end, t_r)`. -/
  K : Set ℂ
  /-- Complementary closed subpolygon of `polyRegion poly` across the `K` crosscut. -/
  M_K : Set ℂ
  /-- Closed back pocket bounded by `segment (boundaryParam t_y) (poly r₂)` and `∂(t_r, t_y+n)`. -/
  B : Set ℂ
  /-- Complementary closed subpolygon of `polyRegion poly` across the `B` crosscut. -/
  M_B : Set ℂ
  hK_closed : IsClosed K
  hMK_closed : IsClosed M_K
  hB_closed : IsClosed B
  hMB_closed : IsClosed M_B
  hK_union_MK : K ∪ M_K = polyRegion poly
  hK_inter_MK : K ∩ M_K = segment ℝ (poly r₂) g.lastEndpoint
  hB_union_MB : B ∪ M_B = polyRegion poly
  hB_inter_MB : B ∩ M_B = segment ℝ (poly.boundaryParam t_y) (poly r₂)
  hK_bd : K ∩ poly.boundary ℝ = boundaryArc poly g.endParam t_r
  hMK_bd : M_K ∩ poly.boundary ℝ = boundaryArc poly t_r (g.endParam + (n : ℝ))
  hB_bd : B ∩ poly.boundary ℝ = boundaryArc poly t_r (t_y + (n : ℝ))
  hMB_bd : M_B ∩ poly.boundary ℝ = boundaryArc poly t_y t_r
  hK_sub_MB : K ⊆ M_B
  hB_sub_MK : B ⊆ M_K
  hK_filled : TauCeti.filledHull K = K
  /-- Positive radius around `poly r₂` whose negative half-disk lies in `(M_K \ K) ∩ (M_B \ B)`. -/
  ρ : ℝ
  hρ_pos : 0 < ρ
  hW_sub : ∀ z ∈ Metric.ball (poly r₂) ρ,
    cross (g.lastEndpoint - g.pos) (z - poly r₂) < 0 → z ∈ M_K \ K ∧ z ∈ M_B \ B

/-- Convenience accessor for the middle region `A = M_K ∩ M_B` of a `GuardPocket`. -/
def GuardPocket.A {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {g : ContiguousGuard poly}
    (P : GuardPocket poly g) : Set ℂ :=
  P.M_K ∩ P.M_B

theorem GuardPocket.A_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {g : ContiguousGuard poly}
    (P : GuardPocket poly g) : P.A = P.M_K ∩ P.M_B := (rfl)

/-- Every point of `polyRegion poly` lies in `P.K ∪ P.B ∪ P.A`. -/
theorem GuardPocket.mem_union_tripartition {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (P : GuardPocket poly g) {z : ℂ} (hz : z ∈ polyRegion poly) :
    z ∈ P.K ∨ z ∈ P.B ∨ z ∈ P.A := by
  have h1 : z ∈ P.K ∨ z ∈ P.M_K := by rwa [← mem_union, P.hK_union_MK]
  have h2 : z ∈ P.B ∨ z ∈ P.M_B := by rwa [← mem_union, P.hB_union_MB]
  rcases h1 with hk | hmk
  · exact Or.inl hk
  · rcases h2 with hb | hmb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨hmk, hmb⟩)

/-- Helper: collinearity of `y`, `g.pos`, `poly r₂`, `x` implies `cross v (z - g.pos) = 0` on both
crosscut segments, and their intersection is `{poly r₂}`. -/
theorem crosscut_line_props {g x r₂ y : ℂ} {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c)
    (hr₂ : r₂ - g = α • (x - g)) (hy : y - g = (-c) • (x - g)) :
    (∀ z ∈ segment ℝ r₂ x, cross (x - g) (z - g) = 0) ∧
    (∀ z ∈ segment ℝ y r₂, cross (x - g) (z - g) = 0) ∧
    (segment ℝ r₂ x ∩ segment ℝ y r₂ = {r₂}) := by
  set v := x - g
  have h1 : ∀ z ∈ segment ℝ r₂ x, ∃ t ∈ Icc α 1, z = g + t • v := by
    intro z hz; rw [segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz
    refine ⟨α + s * (1 - α), ⟨by nlinarith [hsI.1], by nlinarith [hsI.2]⟩, ?_⟩
    have hr' : r₂ = g + α • v := by rw [← hr₂]; abel
    have hx' : x = g + v := by dsimp only [v]; abel
    rw [hr', hx']; module
  have h2 : ∀ z ∈ segment ℝ y r₂, ∃ t ∈ Icc (-c) α, z = g + t • v := by
    intro z hz; rw [segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz
    refine ⟨-c + s * (α + c), ⟨by nlinarith [hsI.1], by nlinarith [hsI.2]⟩, ?_⟩
    have hr' : r₂ = g + α • v := by rw [← hr₂]; abel
    have hy' : y = g + (-c) • v := by rw [← hy]; abel
    rw [hr', hy']; module
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨t, _, rfl⟩ := h1 z hz
    rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
  · obtain ⟨t, _, rfl⟩ := h2 z hz
    rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
  · ext z; constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨t₁, ht₁, hz_eq1⟩ := h1 z hz1
      obtain ⟨t₂, ht₂, hz_eq2⟩ := h2 z hz2
      have hsub : (t₁ - t₂) • v = 0 := by
        have := hz_eq1.symm.trans hz_eq2
        have h' : (g + t₁ • v) - (g + t₂ • v) = (t₁ - t₂) • v := by module
        rw [← h', this, sub_self]
      rcases smul_eq_zero.mp hsub with hdt | hv0
      · have : t₁ = α := by linarith [ht₁.1, ht₂.2]
        rw [hz_eq1, this, ← hr₂, add_sub_cancel]; rfl
      · rw [hv0, smul_zero] at hr₂ hz_eq1; rw [hz_eq1, add_zero]
        exact (sub_eq_zero.mp hr₂).symm
    · rintro rfl
      exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

private theorem isBounded_segment_union_boundaryArc {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (p q : ℂ) (s t : ℝ) :
    Bornology.IsBounded (segment ℝ p q ∪ boundaryArc poly s t) := by
  have hba : boundaryArc poly s t = poly.boundaryParam '' Icc s t := by
    ext z; simp [mem_boundaryArc_iff]
  rw [hba]
  exact ((Path.range_segment p q ▸ isCompact_range (Path.segment p q).continuous).union
    (isCompact_Icc.image poly.continuous_boundaryParam)).isBounded

private theorem exists_guardPocket_halfdisk {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g_pos x : ℂ} {r₂ : Fin n} {a b t_r t_y α c_y : ℝ}
    {K M_K B M_B : Set ℂ}
    (hr₂_ref : IsReflexVertex poly r₂)
    (hr₂_prev : 0 < cross (x - g_pos) (poly (prevVertex r₂) - poly r₂))
    (hr₂_next : 0 < cross (x - g_pos) (poly (nextVertex r₂) - poly r₂))
    (hα : 0 < α) (hα_lt1 : α < 1) (hcy_nn : 0 ≤ c_y)
    (hv_ne : x - g_pos ≠ 0)
    (hr₂_vec : poly r₂ - g_pos = α • (x - g_pos))
    (hy_col : poly.boundaryParam t_y - g_pos = (-c_y) • (x - g_pos))
    (ht_r_gt_b : b < t_r) (ht_r_lt_a : t_r < a + (n : ℝ))
    (ht_r_eq : poly.boundaryParam t_r = poly r₂)
    (hty_gt : a < t_y) (hty_lt : t_y < b)
    (hK_cl : IsClosed K) (hMK_cl : IsClosed M_K)
    (hB_cl : IsClosed B) (hMB_cl : IsClosed M_B)
    (hK_un : K ∪ M_K = polyRegion poly)
    (hK_in : K ∩ M_K = segment ℝ (poly r₂) x)
    (hB_un : M_B ∪ B = polyRegion poly)
    (hB_in : M_B ∩ B = segment ℝ (poly.boundaryParam t_y) (poly r₂))
    (hMK_bd : M_K ∩ poly.boundary ℝ = boundaryArc poly t_r (b + (n : ℝ)))
    (hMB_bd : M_B ∩ poly.boundary ℝ = boundaryArc poly t_y t_r)
    (hMK_cl_sdiff :
      closure (M_K \ (segment ℝ (poly r₂) x ∪ boundaryArc poly t_r (b + (n : ℝ)))) = M_K)
    (hMB_cl_sdiff :
      closure (M_B \ (segment ℝ (poly.boundaryParam t_y) (poly r₂) ∪
        boundaryArc poly t_y t_r)) = M_B) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball (poly r₂) ρ, cross (x - g_pos) (z - poly r₂) < 0 →
      z ∈ M_K \ K ∧ z ∈ M_B \ B := by
  set v := x - g_pos
  obtain ⟨ρ₀, hρ₀, hcone⟩ := exists_ball_reflex_vertex_cone hs hccw r₂ hr₂_ref
  set d₁ := poly r₂ - poly (prevVertex r₂)
  set d₂ := poly (nextVertex r₂) - poly r₂
  have hd₁_ne : d₁ ≠ 0 := by
    have hnd := hs.hasNondegenerateEdges (prevVertex r₂)
    change poly (prevVertex r₂) ≠ poly (nextVertex (prevVertex r₂)) at hnd
    rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
  have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges r₂).symm
  have hd₁₂ : cross d₁ d₂ < 0 := by simpa [isReflexVertex_iff, d₁, d₂] using hr₂_ref
  have hcr_d1_v : 0 < cross d₁ v := by
    have h1 : d₁ = -(poly (prevVertex r₂) - poly r₂) := by dsimp only [d₁]; abel
    rw [h1, cross_neg_left, cross_antisymm, neg_neg]; exact hr₂_prev
  have hcr_v_d2 : 0 < cross v d₂ := hr₂_next
  set ρ := min ρ₀ (min ((1 - α) * ‖v‖ / 2) ((α + c_y) * ‖v‖ / 2))
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min
    (div_pos (mul_pos (by linarith) (norm_pos_iff.mpr hv_ne)) two_pos)
    (div_pos (mul_pos (by linarith) (norm_pos_iff.mpr hv_ne)) two_pos))
  set W := {z : ℂ | z ∈ Metric.ball (poly r₂) ρ ∧ cross v (z - poly r₂) < 0}
  have hW_conv : Convex ℝ W := by
    intro z₁ hz₁ z₂ hz₂ s₁ s₂ hs₁ hs₂ hs12
    refine ⟨(convex_ball (poly r₂) ρ) hz₁.1 hz₂.1 hs₁ hs₂ hs12, ?_⟩
    have hsub : (s₁ • z₁ + s₂ • z₂) - poly r₂ = s₁ • (z₁ - poly r₂) + s₂ • (z₂ - poly r₂) := by
      have : poly r₂ = (s₁ + s₂) • poly r₂ := by rw [hs12, one_smul]
      (conv_lhs => rw [this]); module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
    · have hs₂1 : s₂ = 1 := by linarith
      rw [hs₂1]; linarith [hz₂.2]
    · nlinarith only [hs₁p, hs₂, hz₁.2, hz₂.2]
  have hW_int : W ⊆ polyInterior poly := fun z hz => by
    apply (hcone z (Metric.ball_subset_ball (min_le_left _ _) hz.1)).2
    have hplucker : cross d₁ v * cross d₂ (z - poly r₂) +
        cross v d₂ * cross d₁ (z - poly r₂) = cross d₁ d₂ * cross v (z - poly r₂) := by
      simp only [cross_eq_re_im]; ring
    have hpos : 0 < cross d₁ d₂ * cross v (z - poly r₂) := mul_pos_of_neg_of_neg hd₁₂ hz.2
    by_contra hnot; push Not at hnot
    nlinarith only [hplucker, hpos, hcr_d1_v, hcr_v_d2, hnot.1, hnot.2]
  have hW_disj_seg : ∀ z ∈ W, z ∉ segment ℝ (poly r₂) x ∧
      z ∉ segment ℝ (poly.boundaryParam t_y) (poly r₂) := by
    obtain ⟨hcK, hcB, _⟩ := crosscut_line_props hα hα_lt1 hcy_nn hr₂_vec hy_col
    intro z hz
    have hcr_g : cross v (z - g_pos) = cross v (z - poly r₂) := by
      have : z - g_pos = (z - poly r₂) + α • v := by rw [← hr₂_vec]; abel
      rw [this, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
    exact ⟨fun h => by linarith [hcK z h, hz.2], fun h => by linarith [hcB z h, hz.2]⟩
  have hW_MK : W ⊆ M_K \ K := by
    set C₁ := {z : ℂ | z ∈ Metric.ball (poly r₂) ρ ∧ 0 < cross v (z - poly r₂) ∧
      0 < cross d₁ (z - poly r₂)}
    have hC₁_conv : Convex ℝ C₁ := by
      intro z₁ hz₁ z₂ hz₂ s₁ s₂ hs₁ hs₂ hs12
      have hsub : (s₁ • z₁ + s₂ • z₂) - poly r₂ = s₁ • (z₁ - poly r₂) + s₂ • (z₂ - poly r₂) := by
        have : poly r₂ = (s₁ + s₂) • poly r₂ := by rw [hs12, one_smul]
        (conv_lhs => rw [this]); module
      refine ⟨(convex_ball (poly r₂) ρ) hz₁.1 hz₂.1 hs₁ hs₂ hs12, ?_, ?_⟩
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
        · have hs₂1 : s₂ = 1 := by linarith
          rw [hs₂1]; linarith [hz₂.2.1]
        · nlinarith only [hs₁p, hs₂, hz₁.2.1, hz₂.2.1]
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
        · have hs₂1 : s₂ = 1 := by linarith
          rw [hs₂1]; linarith [hz₂.2.2]
        · nlinarith only [hs₁p, hs₂, hz₁.2.2, hz₂.2.2]
    have hC₁_sub : C₁ ⊆ K ∪ M_K := fun z hz => by
      rw [hK_un]
      exact polyInterior_subset_polyRegion poly
        ((hcone z (Metric.ball_subset_ball (min_le_left _ _) hz.1)).2 (Or.inl hz.2.2))
    have hC₁_disj : Disjoint C₁ (K ∩ M_K) := by
      rw [hK_in, Set.disjoint_left]
      obtain ⟨hcK, _, _⟩ := crosscut_line_props hα hα_lt1 hcy_nn hr₂_vec hy_col
      intro z hz hzs
      have : cross v (z - g_pos) = cross v (z - poly r₂) := by
        have : z - g_pos = (z - poly r₂) + α • v := by rw [← hr₂_vec]; abel
        rw [this, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
      linarith [hcK z hzs, hz.2.1]
    set ε₁ := min (1 / 2 : ℝ) (min ((t_r - b) / 2) (ρ / (4 * ‖d₁‖)))
    have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (lt_min (by linarith)
      (div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hd₁_ne))))
    have hε₁_le1 : ε₁ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    set p₁ := poly.boundaryParam (t_r - ε₁)
    have hp₁_eq : p₁ = poly r₂ - ε₁ • d₁ :=
      (boundaryParam_sub_of_vertex hs ht_r_eq hε₁_pos.le hε₁_le1).2
    have hp₁_notMK : p₁ ∉ M_K := by
      intro hpMK
      have : p₁ ∈ M_K ∩ poly.boundary ℝ := ⟨hpMK, poly.boundaryParam_mem_boundary _⟩
      rw [hMK_bd, mem_boundaryArc_iff] at this
      obtain ⟨t, htI, hteq⟩ := this
      have hle_e1 : ε₁ ≤ (t_r - b) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h1 : t_r - ε₁ ∈ Ico b (b + (n : ℝ)) := ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le htI.2 with rfl | ht_lt
      · have heq := boundaryParam_injOn_Ico hs b h1 ⟨le_rfl, by linarith⟩
          (hteq.symm.trans (boundaryParam_add_nat_period poly b))
        linarith
      · have h2 : t ∈ Ico b (b + (n : ℝ)) := ⟨by linarith [htI.1], ht_lt⟩
        have heq := boundaryParam_injOn_Ico hs b h1 h2 hteq.symm
        linarith [htI.1]
    obtain ⟨δ₁, hδ₁, hball_p1⟩ := Metric.isOpen_iff.mp hMK_cl.isOpen_compl p₁ hp₁_notMK
    set η₁ := min (δ₁ / (2 * ‖v‖)) (ρ / (4 * ‖v‖))
    have hη₁_pos : 0 < η₁ := lt_min (div_pos hδ₁ (mul_pos two_pos (norm_pos_iff.mpr hv_ne)))
      (div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne)))
    set z₁ := p₁ + η₁ • v
    have hz₁_C1 : z₁ ∈ C₁ := by
      have hsub : z₁ - poly r₂ = (-ε₁) • d₁ + η₁ • v := by dsimp only [z₁]; rw [hp₁_eq]; module
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hsub]
        have hn1 : ‖(-ε₁) • d₁‖ ≤ ρ / 4 := by
          rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
          have hle : ε₁ ≤ ρ / (4 * ‖d₁‖) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d₁)
          have hEq : ρ / (4 * ‖d₁‖) * ‖d₁‖ = ρ / 4 := by
            field_simp [(norm_pos_iff.mpr hd₁_ne).ne']
          linarith
        have hn2 : ‖η₁ • v‖ ≤ ρ / 4 := by
          rw [norm_smul, Real.norm_of_nonneg hη₁_pos.le]
          have hle : η₁ ≤ ρ / (4 * ‖v‖) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
          have hEq : ρ / (4 * ‖v‖) * ‖v‖ = ρ / 4 := by
            field_simp [(norm_pos_iff.mpr hv_ne).ne']
          linarith
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
          add_zero, cross_antisymm v d₁, neg_mul, mul_neg, neg_neg]
        exact mul_pos hε₁_pos hcr_d1_v
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
          zero_add]
        exact mul_pos hη₁_pos hcr_d1_v
    have hz₁_notMK : z₁ ∉ M_K := hball_p1 (by
      rw [Metric.mem_ball, dist_eq_norm, show z₁ - p₁ = η₁ • v by dsimp only [z₁]; abel,
        norm_smul, Real.norm_of_nonneg hη₁_pos.le]
      have hle : η₁ ≤ δ₁ / (2 * ‖v‖) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
      have hEq : δ₁ / (2 * ‖v‖) * ‖v‖ = δ₁ / 2 := by
        field_simp [(norm_pos_iff.mpr hv_ne).ne']
      linarith)
    have hC₁_K : C₁ ⊆ K \ M_K := subset_sdiff_of_isPreconnected hC₁_conv.isPreconnected hK_cl hMK_cl
      hC₁_sub hC₁_disj hz₁_C1 ((hC₁_sub hz₁_C1).resolve_right hz₁_notMK) hz₁_notMK
    set q₁ := poly r₂ + (ρ / (2 * ‖v‖)) • v
    have hq₁_MK : q₁ ∈ M_K := by
      have hq₁_seg : q₁ ∈ segment ℝ (poly r₂) x := by
        set t := ρ / (2 * (1 - α) * ‖v‖)
        have ht0 : 0 ≤ t := div_nonneg hρ_pos.le (by positivity)
        have ht1 : t ≤ 1 := by
          dsimp only [t]; rw [div_le_one (by positivity)]
          have hle : ρ ≤ (1 - α) * ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        have hx' : x = poly r₂ + (1 - α) • v := by
          have : x - poly r₂ = v - (poly r₂ - g_pos) := by dsimp only [v]; abel
          rw [hr₂_vec] at this; rw [← sub_add_cancel x (poly r₂), this]; module
        rw [hx']; dsimp only [q₁, t]
        have hsc : (ρ / (2 * (1 - α) * ‖v‖)) * (1 - α) = ρ / (2 * ‖v‖) := by
          field_simp [(sub_pos.mpr hα_lt1).ne', (norm_pos_iff.mpr hv_ne).ne']
        have h1 : (1 - ρ / (2 * (1 - α) * ‖v‖)) • poly r₂ +
            (ρ / (2 * (1 - α) * ‖v‖)) • (poly r₂ + (1 - α) • v) =
            poly r₂ + ((ρ / (2 * (1 - α) * ‖v‖)) * (1 - α)) • v := by module
        rw [h1, hsc]
      exact (hK_in ▸ hq₁_seg).2
    have hq₁_d1 : 0 < cross d₁ (q₁ - poly r₂) := by
      dsimp only [q₁]; rw [add_sub_cancel_left, cross_smul_right]
      exact mul_pos (div_pos hρ_pos (mul_pos two_pos (norm_pos_iff.mpr hv_ne))) hcr_d1_v
    have hopen_q1 : IsOpen {z : ℂ | z ∈ Metric.ball (poly r₂) ρ ∧ 0 < cross d₁ (z - poly r₂)} :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const
        (show Continuous (fun z : ℂ => cross d₁ (z -
          poly r₂)) by simp only [cross_eq_re_im]; fun_prop))
    have hq₁_ball : q₁ ∈ Metric.ball (poly r₂) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show q₁ - poly r₂ =
        (ρ / (2 * ‖v‖)) • v by dsimp only [q₁]; abel,
        norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le (by positivity))]
      field_simp [(norm_pos_iff.mpr hv_ne).ne']; linarith
    obtain ⟨δ_q, hδ_q, hball_q1⟩ := Metric.isOpen_iff.mp hopen_q1 q₁ ⟨hq₁_ball, hq₁_d1⟩
    set δ_q' := min δ_q (ρ / 4)
    have hδ_q' : 0 < δ_q' := lt_min hδ_q (by positivity)
    rw [← hMK_cl_sdiff] at hq₁_MK
    obtain ⟨w₁, hw₁_MK, hw₁_ball⟩ := Metric.mem_closure_iff.mp hq₁_MK δ_q' hδ_q'
    have hw₁_ball' : w₁ ∈ Metric.ball q₁ δ_q := by
      rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hw₁_ball (min_le_left _ _)
    obtain ⟨hw₁_rho, hw₁_d1⟩ := hball_q1 hw₁_ball'
    have hw₁_neg : cross v (w₁ - poly r₂) < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero hv_ne h0.symm
        have hdist : |t - ρ / (2 * ‖v‖)| * ‖v‖ < ρ / 4 := by
          have hd : dist w₁ q₁ < ρ / 4 := by
            rw [dist_comm]; exact lt_of_lt_of_le hw₁_ball (min_le_right _ _)
          rw [dist_eq_norm] at hd
          have hsub : w₁ - q₁ = (t - ρ / (2 * ‖v‖)) • v := by
            have hw' : w₁ = poly r₂ + t • v := by rw [← ht]; abel
            rw [hw']; dsimp only [q₁]; module
          rwa [hsub, norm_smul, Real.norm_eq_abs] at hd
        have ht_pos : 0 < t := by
          have := (abs_lt.mp ((lt_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr hdist)).1
          have hdiv : ρ / 4 / ‖v‖ = ρ / (4 * ‖v‖) := by ring
          rw [hdiv] at this
          have h24 : ρ / (2 * ‖v‖) - ρ / (4 * ‖v‖) = ρ / (4 * ‖v‖) := by ring
          have : 0 < ρ / (4 * ‖v‖) :=
            div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne))
          linarith
        have ht_lt : t < 1 - α := by
          have := (abs_lt.mp ((lt_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr hdist)).2
          have hdiv : ρ / 4 / ‖v‖ = ρ / (4 * ‖v‖) := by ring
          rw [hdiv] at this
          have hsum : ρ / (2 * ‖v‖) + ρ / (4 * ‖v‖) = 3 * ρ / (4 * ‖v‖) := by ring
          have hle : ρ ≤ (1 - α) * ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          have h34 : 3 * ρ / (4 * ‖v‖) < 1 - α := by
            rw [div_lt_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne))]
            have hnp := norm_pos_iff.mpr hv_ne
            nlinarith only [hle, hnp, hρ_pos]
          linarith
        have hw₁_seg : w₁ ∈ segment ℝ (poly r₂) x := by
          set s := t / (1 - α)
          refine ⟨1 - s, s, by dsimp only [s]; rw [sub_nonneg,
            div_le_one (by linarith)]; exact ht_lt.le,
            div_nonneg ht_pos.le (by linarith), by ring, ?_⟩
          have hx' : x = poly r₂ + (1 - α) • v := by
            have : x - poly r₂ = v - (poly r₂ - g_pos) := by dsimp only [v]; abel
            rw [hr₂_vec] at this; rw [← sub_add_cancel x (poly r₂), this]; module
          have hw' : w₁ = poly r₂ + t • v := by rw [← ht]; abel
          rw [hx', hw']; dsimp only [s]
          have hsc : (t / (1 - α)) * (1 - α) = t := div_mul_cancel₀ t (sub_pos.mpr hα_lt1).ne'
          have h1 : (1 - t / (1 - α)) • poly r₂ + (t / (1 - α)) • (poly r₂ + (1 - α) • v) =
              poly r₂ + ((t / (1 - α)) * (1 - α)) • v := by module
          rw [h1, hsc]
        exact hw₁_MK.2 (Or.inl hw₁_seg)
      · exact (hC₁_K ⟨hw₁_rho, hpos, hw₁_d1⟩).2 hw₁_MK.1
    have hw₁_notK : w₁ ∉ K := fun hwK => hw₁_MK.2 (Or.inl (hK_in ▸ ⟨hwK, hw₁_MK.1⟩))
    exact subset_sdiff_of_isPreconnected hW_conv.isPreconnected hMK_cl hK_cl
      (fun z hz => by rw [union_comm, hK_un]; exact polyInterior_subset_polyRegion poly (hW_int hz))
      (by rw [inter_comm, hK_in, Set.disjoint_left]; exact fun z hz => (hW_disj_seg z hz).1)
      ⟨hw₁_rho, hw₁_neg⟩ hw₁_MK.1 hw₁_notK
  have hW_MB : W ⊆ M_B \ B := by
    set C₂ := {z : ℂ | z ∈ Metric.ball (poly r₂) ρ ∧ 0 < cross v (z - poly r₂) ∧
      0 < cross d₂ (z - poly r₂)}
    have hC₂_conv : Convex ℝ C₂ := by
      intro z₁ hz₁ z₂ hz₂ s₁ s₂ hs₁ hs₂ hs12
      have hsub : (s₁ • z₁ + s₂ • z₂) - poly r₂ = s₁ • (z₁ - poly r₂) + s₂ • (z₂ - poly r₂) := by
        have : poly r₂ = (s₁ + s₂) • poly r₂ := by rw [hs12, one_smul]
        (conv_lhs => rw [this]); module
      refine ⟨(convex_ball (poly r₂) ρ) hz₁.1 hz₂.1 hs₁ hs₂ hs12, ?_, ?_⟩
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
        · have hs₂1 : s₂ = 1 := by linarith
          rw [hs₂1]; linarith [hz₂.2.1]
        · nlinarith only [hs₁p, hs₂, hz₁.2.1, hz₂.2.1]
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
        · have hs₂1 : s₂ = 1 := by linarith
          rw [hs₂1]; linarith [hz₂.2.2]
        · nlinarith only [hs₁p, hs₂, hz₁.2.2, hz₂.2.2]
    have hC₂_sub : C₂ ⊆ M_B ∪ B := fun z hz => by
      rw [hB_un]
      exact polyInterior_subset_polyRegion poly
        ((hcone z (Metric.ball_subset_ball (min_le_left _ _) hz.1)).2 (Or.inr hz.2.2))
    have hC₂_disj : Disjoint C₂ (M_B ∩ B) := by
      rw [hB_in, Set.disjoint_left]
      obtain ⟨_, hcB, _⟩ := crosscut_line_props hα hα_lt1 hcy_nn hr₂_vec hy_col
      intro z hz hzs
      have : cross v (z - g_pos) = cross v (z - poly r₂) := by
        have : z - g_pos = (z - poly r₂) + α • v := by rw [← hr₂_vec]; abel
        rw [this, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
      linarith [hcB z hzs, hz.2.1]
    set ε₂ := min (1 / 2 : ℝ) (min ((t_y + (n : ℝ) - t_r) / 2) (ρ / (4 * ‖d₂‖)))
    have hε₂_pos : 0 < ε₂ := lt_min (by norm_num) (lt_min (by linarith)
      (div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne))))
    have hε₂_le1 : ε₂ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    set p₂ := poly.boundaryParam (t_r + ε₂)
    have hp₂_eq : p₂ = poly r₂ + ε₂ • d₂ :=
      (boundaryParam_add_of_vertex hs ht_r_eq hε₂_pos.le hε₂_le1).2
    have hp₂_notMB : p₂ ∉ M_B := by
      intro hpMB
      have : p₂ ∈ M_B ∩ poly.boundary ℝ := ⟨hpMB, poly.boundaryParam_mem_boundary _⟩
      rw [hMB_bd, mem_boundaryArc_iff] at this
      obtain ⟨t, htI, hteq⟩ := this
      have hle_e2 : ε₂ ≤ (t_y + (n : ℝ) - t_r) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h1 : t_r + ε₂ ∈ Ico t_y (t_y + (n : ℝ)) := ⟨by linarith, by linarith⟩
      have h2 : t ∈ Ico t_y (t_y + (n : ℝ)) := ⟨htI.1, by linarith [htI.2]⟩
      have heq := boundaryParam_injOn_Ico hs t_y h1 h2 hteq.symm
      linarith [htI.2]
    obtain ⟨δ₂, hδ₂, hball_p2⟩ := Metric.isOpen_iff.mp hMB_cl.isOpen_compl p₂ hp₂_notMB
    set η₂ := min (δ₂ / (2 * ‖v‖)) (ρ / (4 * ‖v‖))
    have hη₂_pos : 0 < η₂ := lt_min (div_pos hδ₂ (mul_pos two_pos (norm_pos_iff.mpr hv_ne)))
      (div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne)))
    set z₂ := p₂ + (-η₂) • v
    have hz₂_C2 : z₂ ∈ C₂ := by
      have hsub : z₂ - poly r₂ = ε₂ • d₂ + (-η₂) • v := by dsimp only [z₂]; rw [hp₂_eq]; module
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hsub]
        have hn1 : ‖ε₂ • d₂‖ ≤ ρ / 4 := by
          rw [norm_smul, Real.norm_of_nonneg hε₂_pos.le]
          have hle : ε₂ ≤ ρ / (4 * ‖d₂‖) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d₂)
          have hEq : ρ / (4 * ‖d₂‖) * ‖d₂‖ = ρ / 4 := by
            field_simp [(norm_pos_iff.mpr hd₂_ne).ne']
          linarith
        have hn2 : ‖(-η₂) • v‖ ≤ ρ / 4 := by
          rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
          have hle : η₂ ≤ ρ / (4 * ‖v‖) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
          have hEq : ρ / (4 * ‖v‖) * ‖v‖ = ρ / 4 := by
            field_simp [(norm_pos_iff.mpr hv_ne).ne']
          linarith
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
          add_zero]
        exact mul_pos hε₂_pos hcr_v_d2
      · rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
          zero_add, cross_antisymm d₂ v, neg_mul, mul_neg, neg_neg]
        exact mul_pos hη₂_pos hcr_v_d2
    have hz₂_notMB : z₂ ∉ M_B := hball_p2 (by
      rw [Metric.mem_ball, dist_eq_norm, show z₂ - p₂ = (-η₂) • v by dsimp only [z₂]; abel,
        norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
      have hle : η₂ ≤ δ₂ / (2 * ‖v‖) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
      have hEq : δ₂ / (2 * ‖v‖) * ‖v‖ = δ₂ / 2 := by
        field_simp [(norm_pos_iff.mpr hv_ne).ne']
      linarith)
    have hC₂_B : C₂ ⊆ B \ M_B := subset_sdiff_of_isPreconnected hC₂_conv.isPreconnected hB_cl hMB_cl
      (by rwa [union_comm]) (by rwa [inter_comm]) hz₂_C2 ((hC₂_sub hz₂_C2).resolve_left hz₂_notMB)
      hz₂_notMB
    set q₂ := poly r₂ + (-(ρ / (2 * ‖v‖))) • v
    have hq₂_MB : q₂ ∈ M_B := by
      have hq₂_seg : q₂ ∈ segment ℝ (poly.boundaryParam t_y) (poly r₂) := by
        set t := ρ / (2 * (α + c_y) * ‖v‖)
        have ht0 : 0 ≤ t := div_nonneg hρ_pos.le (by positivity)
        have ht1 : t ≤ 1 := by
          dsimp only [t]; rw [div_le_one (by positivity)]
          have hle : ρ ≤ (α + c_y) * ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
        refine ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
        have hy' : poly.boundaryParam t_y = poly r₂ + (-(α + c_y)) • v := by
          have : poly.boundaryParam t_y - poly r₂ =
              (poly.boundaryParam t_y - g_pos) - (poly r₂ - g_pos) := by abel
          rw [hy_col, hr₂_vec] at this; rw [← sub_add_cancel (poly.boundaryParam t_y) (poly r₂),
            this]; module
        rw [hy']; dsimp only [q₂, t]
        have hsc : (ρ / (2 * (α + c_y) * ‖v‖)) * (-(α + c_y)) = -(ρ / (2 * ‖v‖)) := by
          field_simp [(show (0 : ℝ) < α + c_y by linarith).ne', (norm_pos_iff.mpr hv_ne).ne']
        have h1 : (ρ / (2 * (α + c_y) * ‖v‖)) • (poly r₂ + (-(α + c_y)) • v) +
            (1 - ρ / (2 * (α + c_y) * ‖v‖)) • poly r₂ =
            poly r₂ + ((ρ / (2 * (α + c_y) * ‖v‖)) * (-(α + c_y))) • v := by module
        rw [h1, hsc]
      exact (hB_in ▸ hq₂_seg).1
    have hq₂_d2 : 0 < cross d₂ (q₂ - poly r₂) := by
      dsimp only [q₂]; rw [add_sub_cancel_left, cross_smul_right, cross_antisymm d₂ v,
        neg_mul, mul_neg, neg_neg]
      exact mul_pos (div_pos hρ_pos (mul_pos two_pos (norm_pos_iff.mpr hv_ne))) hcr_v_d2
    have hopen_q2 : IsOpen {z : ℂ | z ∈ Metric.ball (poly r₂) ρ ∧ 0 < cross d₂ (z - poly r₂)} :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const
        (show Continuous (fun z : ℂ => cross d₂ (z -
          poly r₂)) by simp only [cross_eq_re_im]; fun_prop))
    have hq₂_ball : q₂ ∈ Metric.ball (poly r₂) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show q₂ - poly r₂ =
        (-(ρ / (2 * ‖v‖))) • v by dsimp only [q₂]; abel,
        norm_smul, Real.norm_of_nonpos (by
          rw [neg_nonpos]; exact div_nonneg hρ_pos.le (by positivity)), neg_neg]
      field_simp [(norm_pos_iff.mpr hv_ne).ne']; linarith
    obtain ⟨δ_q, hδ_q, hball_q2⟩ := Metric.isOpen_iff.mp hopen_q2 q₂ ⟨hq₂_ball, hq₂_d2⟩
    set δ_q' := min δ_q (ρ / 4)
    have hδ_q' : 0 < δ_q' := lt_min hδ_q (by positivity)
    rw [← hMB_cl_sdiff] at hq₂_MB
    obtain ⟨w₂, hw₂_MB, hw₂_ball⟩ := Metric.mem_closure_iff.mp hq₂_MB δ_q' hδ_q'
    have hw₂_ball' : w₂ ∈ Metric.ball q₂ δ_q := by
      rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hw₂_ball (min_le_left _ _)
    obtain ⟨hw₂_rho, hw₂_d2⟩ := hball_q2 hw₂_ball'
    have hw₂_neg : cross v (w₂ - poly r₂) < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero hv_ne h0.symm
        have hdist : |t + ρ / (2 * ‖v‖)| * ‖v‖ < ρ / 4 := by
          have hd : dist w₂ q₂ < ρ / 4 := by
            rw [dist_comm]; exact lt_of_lt_of_le hw₂_ball (min_le_right _ _)
          rw [dist_eq_norm] at hd
          have hsub : w₂ - q₂ = (t + ρ / (2 * ‖v‖)) • v := by
            have hw' : w₂ = poly r₂ + t • v := by rw [← ht]; abel
            rw [hw']; dsimp only [q₂]; module
          rwa [hsub, norm_smul, Real.norm_eq_abs] at hd
        have ht_neg : t < 0 := by
          have := (abs_lt.mp ((lt_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr hdist)).2
          have hdiv : ρ / 4 / ‖v‖ = ρ / (4 * ‖v‖) := by ring
          rw [hdiv] at this
          have h24 : ρ / (2 * ‖v‖) - ρ / (4 * ‖v‖) = ρ / (4 * ‖v‖) := by ring
          have : 0 < ρ / (4 * ‖v‖) :=
            div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne))
          linarith
        have ht_gt : -(α + c_y) < t := by
          have := (abs_lt.mp ((lt_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr hdist)).1
          have hdiv : ρ / 4 / ‖v‖ = ρ / (4 * ‖v‖) := by ring
          rw [hdiv] at this
          have hsum : ρ / (2 * ‖v‖) + ρ / (4 * ‖v‖) = 3 * ρ / (4 * ‖v‖) := by ring
          have hle : ρ ≤ (α + c_y) * ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have h34 : 3 * ρ / (4 * ‖v‖) < α + c_y := by
            rw [div_lt_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hv_ne))]
            have hnp := norm_pos_iff.mpr hv_ne
            nlinarith only [hle, hnp, hρ_pos]
          linarith
        have hw₂_seg : w₂ ∈ segment ℝ (poly.boundaryParam t_y) (poly r₂) := by
          set s := (-t) / (α + c_y)
          refine ⟨s, 1 - s, div_nonneg (by linarith) (by linarith),
            by dsimp only [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith, by ring, ?_⟩
          have hy' : poly.boundaryParam t_y = poly r₂ + (-(α + c_y)) • v := by
            have : poly.boundaryParam t_y - poly r₂ =
                (poly.boundaryParam t_y - g_pos) - (poly r₂ - g_pos) := by abel
            rw [hy_col, hr₂_vec] at this
            rw [← sub_add_cancel (poly.boundaryParam t_y) (poly r₂), this]; module
          have hw' : w₂ = poly r₂ + t • v := by rw [← ht]; abel
          rw [hy', hw']; dsimp only [s]
          have hsc : ((-t) / (α + c_y)) * (-(α + c_y)) = t := by
            field_simp [(show (0 : ℝ) < α + c_y by linarith).ne']
          have h1 : ((-t) / (α + c_y)) • (poly r₂ + (-(α + c_y)) • v) +
              (1 - (-t) / (α + c_y)) • poly r₂ =
              poly r₂ + (((-t) / (α + c_y)) * (-(α + c_y))) • v := by module
          rw [h1, hsc]
        exact hw₂_MB.2 (Or.inl hw₂_seg)
      · exact (hC₂_B ⟨hw₂_rho, hpos, hw₂_d2⟩).2 hw₂_MB.1
    have hw₂_notB : w₂ ∉ B := fun hwB => hw₂_MB.2 (Or.inl (hB_in ▸ ⟨hw₂_MB.1, hwB⟩))
    exact subset_sdiff_of_isPreconnected hW_conv.isPreconnected hMB_cl hB_cl
      (fun z hz => by rw [hB_un]; exact polyInterior_subset_polyRegion poly (hW_int hz))
      (by rw [hB_in, Set.disjoint_left]; exact fun z hz => (hW_disj_seg z hz).2)
      ⟨hw₂_rho, hw₂_neg⟩ hw₂_MB.1 hw₂_notB
  exact ⟨ρ, hρ_pos, fun z hz hcr => ⟨hW_MK ⟨hz, hcr⟩, hW_MB ⟨hz, hcr⟩⟩⟩

/-- **Existence of the Guard-Pocket Tripartition**: every guard `g` satisfying `GuardInvariants`
admits a `GuardPocket poly g`. -/
theorem exists_guardPocket {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g : ContiguousGuard poly}
    (hinv : GuardInvariants poly g) :
    Nonempty (GuardPocket poly g) := by
  set a := g.startParam
  set b := g.endParam
  set x := g.lastEndpoint
  set v := x - g.pos
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hinv.last_ne
  have hnot_neg_v : ¬ OnEdgeOrExtLine poly g.pos (-v) := fun h =>
    hinv.not_onEdgeOrExtLine_last
      (h.elim (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left] at hcr; linarith⟩)
        (fun ⟨S, hS, hgS, hlS⟩ =>
          Or.inr ⟨S, hS, hgS, fun z hz => by
            have h1 := hlS z hz; rw [cross_neg_left] at h1; linarith⟩))
  obtain ⟨r₂, ⟨hr₂_ref, hr₂_seg⟩, hr₂_uniq⟩ := hinv.exists_unique_reflex_last
  obtain ⟨hr₂_open, hr₂_prev, hr₂_next⟩ := hinv.reflex_last_outside r₂ hr₂_ref hr₂_seg
  have hsees_x : Sees poly g.pos x := by
    dsimp only [x]; rw [ContiguousGuard.lastEndpoint_eq]; exact g.covers b ⟨g.param_le, le_rfl⟩
  -- Express `poly r₂ - g.pos = α • v` with `0 < α < 1`.
  obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := hr₂_open
  have hα_lt1 : α < 1 := by linarith
  have hr₂_vec : poly r₂ - g.pos = α • v := by
    rw [← hα_comb, show α₀ = 1 - α by linarith]; dsimp only [v]; module
  -- Step 1: `openSegment ℝ g.pos x ∩ poly.boundary ℝ = {poly r₂}`.
  have hopen_only : ∀ z ∈ openSegment ℝ g.pos x, z ∈ poly.boundary ℝ → z = poly r₂ := by
    intro z hz_open hz_bd
    rw [Polygon.boundary, mem_iUnion] at hz_bd
    obtain ⟨j, hzj⟩ := hz_bd
    obtain ⟨r', hr', rfl⟩ := two_pi_open_must_be_reflex hs hccw hinv.not_vertex
      hinv.not_onEdgeOrExtLine_last hsees_x ⟨1, one_pos, by simp [x]⟩ j z hzj hz_open
    exact congrArg poly (hr₂_uniq r' ⟨hr', openSegment_subset_segment ℝ _ _ hz_open⟩)
  have hopen_K : openSegment ℝ (poly r₂) x ⊆ polyInterior poly := by
    intro z hz
    rw [polyInterior_eq_sdiff hs]
    refine ⟨((convex_segment g.pos x).segment_subset hr₂_seg (right_mem_segment ℝ _ _))
      (openSegment_subset_segment ℝ _ _ hz) |> (sees_iff.mp hsees_x), fun hz_bd => ?_⟩
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hz
    have hz_open : z ∈ openSegment ℝ g.pos x := by
      refine ⟨s₁ * (1 - α), s₁ * α + s₂, mul_pos hs₁ (by linarith), by positivity, by nlinarith, ?_⟩
      rw [← hcomb, ← hα_comb, show α₀ = 1 - α by linarith]; module
    have hz_eq := hopen_only z hz_open hz_bd
    have hdiff : s₂ • (x - poly r₂) = 0 := by
      have : s₁ • poly r₂ + s₂ • x - (s₁ + s₂) • poly r₂ = s₂ • (x - poly r₂) := by module
      rw [← this, hs12, one_smul, hcomb, hz_eq, sub_self]
    rcases smul_eq_zero.mp hdiff with hs₂0 | hxr
    · linarith
    · have : (1 - α) • v = 0 := by
        have h1 : x - poly r₂ = (1 - α) • v := by
          have : x - poly r₂ = v - (poly r₂ - g.pos) := by dsimp only [v]; abel
          rw [this, hr₂_vec]; module
        rw [← h1, hxr]
      rcases smul_eq_zero.mp this with h1a | hv0
      · linarith
      · exact hv_ne hv0
  have hopen_gr : openSegment ℝ g.pos (poly r₂) ⊆ polyInterior poly := by
    intro z hz
    rw [polyInterior_eq_sdiff hs]
    refine ⟨((convex_segment g.pos x).segment_subset (left_mem_segment ℝ _ _) hr₂_seg)
      (openSegment_subset_segment ℝ _ _ hz) |> (sees_iff.mp hsees_x), fun hz_bd => ?_⟩
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hz
    have hz_open : z ∈ openSegment ℝ g.pos x := by
      refine ⟨s₁ + s₂ * (1 - α), s₂ * α, by positivity, mul_pos hs₂ hα, by nlinarith, ?_⟩
      rw [← hcomb, ← hα_comb, show α₀ = 1 - α by linarith]; module
    have hz_eq := hopen_only z hz_open hz_bd
    have hdiff : s₁ • (g.pos - poly r₂) = 0 := by
      have : s₁ • g.pos + s₂ • poly r₂ - (s₁ + s₂) • poly r₂ = s₁ • (g.pos - poly r₂) := by module
      rw [← this, hs12, one_smul, hcomb, hz_eq, sub_self]
    rcases smul_eq_zero.mp hdiff with hs₁0 | hgr
    · linarith
    · exact hinv.not_vertex r₂ (sub_eq_zero.mp hgr)
  -- Step 2: Locate `t_r ∈ Ioo b (a + n)` with `poly.boundaryParam t_r = poly r₂`.
  obtain ⟨t_r, ht_r_Ico, ht_r_bp⟩ := exists_mem_Ico_boundaryParam_eq poly a (r₂.val : ℝ)
  have ht_r_eq : poly.boundaryParam t_r = poly r₂ := by
    rw [ht_r_bp, poly.boundaryParam_natCast]
  have hcr_uv_neg : cross (g.firstEndpoint - g.pos) v < 0 := by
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
    exact (div_neg_iff.mp him).elim
      (fun h => absurd (Complex.normSq_pos.mpr (sub_ne_zero.mpr hinv.first_ne)) (not_lt.mpr h.2.le))
      (fun h => h.1)
  have ht_r_ne_a : t_r ≠ a := fun heq => by
    have : g.firstEndpoint = poly r₂ := by
      rw [ContiguousGuard.firstEndpoint_eq]; change poly.boundaryParam a = _; rw [← heq, ht_r_eq]
    rw [this, hr₂_vec, cross_smul_left, cross_self, mul_zero] at hcr_uv_neg
    linarith
  have ht_r_ne_b : t_r ≠ b := fun heq => by
    have hxr : x = poly r₂ := by
      dsimp only [x]; rw [ContiguousGuard.lastEndpoint_eq]
      change poly.boundaryParam b = _; rw [← heq, ht_r_eq]
    have : (1 - α) • v = 0 := by
      have : x - poly r₂ = (1 - α) • v := by
        have : x - poly r₂ = v - (poly r₂ - g.pos) := by dsimp only [v]; abel
        rw [this, hr₂_vec]; module
      rw [← this, hxr, sub_self]
    rcases smul_eq_zero.mp this with h1a | hv0
    · linarith
    · exact hv_ne hv0
  have ht_r_gt_b : b < t_r := by
    by_contra hle; push Not at hle
    have ht_r_Ioo_ab : t_r ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht_r_Ico.1 ht_r_ne_a.symm, lt_of_le_of_ne hle ht_r_ne_b⟩
    -- `g.pos` lies strictly on the exterior (right) side of edge `prevVertex r₂`, so cannot see
    -- `poly.boundaryParam (t_r - δ)` for tiny `δ > 0`, contradicting `g.covers`!
    set ep := prevVertex r₂
    set dp := poly r₂ - poly ep
    have hdp_eq : poly (nextVertex ep) - poly ep = dp := by rw [nextVertex_prevVertex]
    have hcr_dp_g : cross dp (g.pos - poly ep) < 0 := by
      have h1 : g.pos - poly ep = (g.pos - poly r₂) + dp := by dsimp only [dp]; abel
      rw [h1, cross_add_right, cross_self, add_zero]
      have h2 : g.pos - poly r₂ = (-α) • v := by rw [← neg_sub, hr₂_vec]; module
      have h3 : dp = -(poly ep - poly r₂) := by dsimp only [dp]; abel
      rw [h2, h3, cross_neg_left, cross_smul_right, cross_antisymm (poly ep - poly r₂) v]
      nlinarith
    set δ := min (1 / 2 : ℝ) ((t_r - a) / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith [ht_r_Ioo_ab.1])
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hcov_δ : Sees poly g.pos (poly.boundaryParam (t_r - δ)) :=
      g.covers (t_r - δ) ⟨by linarith [min_le_right (1 / 2 : ℝ) ((t_r - a) / 2)], by linarith⟩
    have hbp_δ := (boundaryParam_sub_of_vertex hs ht_r_eq hδ_pos.le hδ_lt1.le).1
    have hbp_ep : poly.boundaryParam ((ep.val : ℝ) + (1 - δ)) = poly.edgePath ℝ ep (1 - δ) := by
      rw [poly.boundaryParam_eq_edgePath (ep.val : ℤ) ⟨by push_cast; linarith,
        by push_cast; linarith⟩]
      have hidx : (ZMod.finEquiv n).symm ((ep.val : ℤ) : ZMod n) = ep := by
        rw [Int.cast_natCast,
          ← zmod_finEquiv_eq_natCast]; exact (ZMod.finEquiv n).symm_apply_apply ep
      rw [hidx]; simp
    have hcross_nn := sees_edgeInterior_implies_cross_nonneg hs hccw ep
      (show (ep.val : ℝ) + (1 - δ) ∈ Ioo (ep.val : ℝ) ((ep.val : ℝ) + 1) from
        ⟨by linarith, by linarith⟩)
      (by rw [hbp_ep, ← hbp_δ]; exact hcov_δ)
    rw [hdp_eq] at hcross_nn; linarith
  -- Step 3: Locate `t_y ∈ Ioo a b` and `c ≥ 0` with `y = bp t_y = g.pos + (-c) • v` and
  -- `openSegment ℝ y (poly r₂) ⊆ polyInterior poly`.
  have hex_ty : ∃ (t_y : ℝ) (c : ℝ), t_y ∈ Ioo a b ∧ 0 ≤ c ∧
      poly.boundaryParam t_y - g.pos = (-c) • v ∧
      openSegment ℝ (poly.boundaryParam t_y) (poly r₂) ⊆ polyInterior poly := by
    by_cases hbd : g.pos ∈ poly.boundary ℝ
    · have hg_arc := hinv.pos_mem_arc_of_boundary hbd
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hg_arc
      obtain ⟨t_y, hty_Icc, hty_eq⟩ := hg_arc
      have hty_Ioo : t_y ∈ Ioo a b := by
        refine ⟨lt_of_le_of_ne hty_Icc.1 fun h => hinv.first_ne ?_,
          lt_of_le_of_ne hty_Icc.2 fun h => hinv.last_ne ?_⟩
        · rw [ContiguousGuard.firstEndpoint_eq]; change poly.boundaryParam a = _; rw [h, hty_eq]
        · rw [ContiguousGuard.lastEndpoint_eq]; change poly.boundaryParam b = _; rw [← h, hty_eq]
      exact ⟨t_y, 0, hty_Ioo, le_rfl, by simp [hty_eq], by rw [hty_eq]; exact hopen_gr⟩
    · have hg_int : g.pos ∈ polyInterior poly := by
        rw [polyInterior_eq_sdiff hs]; exact ⟨g.pos_mem, hbd⟩
      have hp_not : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ g.pos :=
        fun t _ heq => hbd (heq ▸ poly.boundaryParam_mem_boundary t)
      -- Winding angle `arcWindAngle poly g.pos a b > Real.pi`.
      have hwa_nn : 0 ≤ arcWindAngle poly g.pos a b :=
        arcWindAngle_nonneg hs hccw g.covers hp_not
      have hwa_coe : (arcWindAngle poly g.pos a b : Real.Angle) =
        (g.coveringAngle : Real.Angle) := by
        have hc := arcWindAngle_coe_angle hs hccw g.param_le g.covers hp_not
        rw [← ContiguousGuard.firstEndpoint_eq, ← ContiguousGuard.lastEndpoint_eq] at hc
        rw [hc, ContiguousGuard.coveringAngle_eq, ccwAngle0_eq]
        split_ifs with h
        · rfl
        · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
      have hwa_gt_pi : Real.pi < arcWindAngle poly g.pos a b := by
        have hzero : ((arcWindAngle poly g.pos a b - g.coveringAngle : ℝ) : Real.Angle) = 0 := by
          rw [Real.Angle.coe_sub, hwa_coe, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
        rw [zsmul_eq_mul] at hk
        have hk_nn : 0 ≤ k := by
          by_contra hlt; push Not at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          nlinarith [hinv.angle_lt_two_pi, Real.pi_pos]
        have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
        nlinarith [hinv.pi_lt_angle, Real.pi_pos]
      -- By IVT on `t ↦ arcWindAngle poly g.pos t b`, find `t₀ ∈ Ioo a b` with angle `Real.pi`.
      have hcont_tb : ContinuousOn (fun t => arcWindAngle poly g.pos t b) (Icc a b) := by
        have h1 := continuousOn_arcWindAngle hs hccw g.covers hp_not
        have heq_fn : EqOn (fun t => arcWindAngle poly g.pos t b)
            (fun t => arcWindAngle poly g.pos a b - arcWindAngle poly g.pos a t) (Icc a b) := by
          intro t ht
          have := arcWindAngle_add hs hccw ht.1 ht.2 g.covers hp_not; linarith
        exact (continuousOn_const.sub h1).congr heq_fn
      have hwa_bb : arcWindAngle poly g.pos b b = 0 := by
        have := arcWindAngle_add hs hccw g.param_le le_rfl g.covers hp_not; linarith
      obtain ⟨t₀, ht₀_Icc, ht₀_pi⟩ := intermediate_value_Icc' g.param_le hcont_tb
        (show Real.pi ∈ Icc (arcWindAngle poly g.pos b b) (arcWindAngle poly g.pos a b) from
          ⟨by rw [hwa_bb]; exact Real.pi_pos.le, hwa_gt_pi.le⟩)
      dsimp only at ht₀_pi
      have ht₀_Ioo : t₀ ∈ Ioo a b :=
        ⟨lt_of_le_of_ne ht₀_Icc.1 fun h => by rw [← h] at ht₀_pi; linarith,
         lt_of_le_of_ne ht₀_Icc.2 fun h => by rw [h, hwa_bb] at ht₀_pi; linarith [Real.pi_pos]⟩
      -- Hence `poly.boundaryParam t₀ - g.pos = (-c₀) • v` for some `c₀ > 0`.
      have hcoe_t0 := arcWindAngle_coe_angle hs hccw ht₀_Icc.2
        (fun s hs' => g.covers s ⟨le_trans ht₀_Icc.1 hs'.1, hs'.2⟩)
        (fun s hs' => hp_not s ⟨le_trans ht₀_Icc.1 hs'.1, hs'.2⟩)
      change (arcWindAngle poly g.pos t₀ b : Real.Angle) = _ at hcoe_t0
      rw [ht₀_pi, ← ContiguousGuard.lastEndpoint_eq] at hcoe_t0
      have harg_pi : (v / (poly.boundaryParam t₀ - g.pos)).arg = Real.pi := by
        have hzero : (((v / (poly.boundaryParam t₀ - g.pos)).arg - Real.pi : ℝ) : Real.Angle) =
          0 := by
          rw [Real.Angle.coe_sub, ← hcoe_t0, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
        rw [zsmul_eq_mul] at hk
        have hk0 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith [Complex.neg_pi_lt_arg (v / (poly.boundaryParam t₀ - g.pos)), Real.pi_pos]
          · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith [Complex.arg_le_pi (v / (poly.boundaryParam t₀ - g.pos)), Real.pi_pos]
        subst hk0; simp at hk; linarith
      obtain ⟨hre_neg, him_zero⟩ := Complex.arg_eq_pi_iff.mp harg_pi
      have hquot : v / (poly.boundaryParam t₀ - g.pos) =
        ((v / (poly.boundaryParam t₀ - g.pos)).re : ℂ) :=
        Complex.ext rfl (by simpa using him_zero)
      set c₀ := -(1 / (v / (poly.boundaryParam t₀ - g.pos)).re)
      have hc₀_pos : 0 < c₀ := by
        dsimp only [c₀]; rw [neg_pos]; exact div_neg_of_pos_of_neg one_pos hre_neg
      have ht₀_vec : poly.boundaryParam t₀ - g.pos = (-c₀) • v := by
        have h1 : v = (v / (poly.boundaryParam t₀ - g.pos)).re • (poly.boundaryParam t₀ -
          g.pos) := by
          rw [Complex.real_smul, ← hquot, div_mul_cancel₀ _ (sub_ne_zero.mpr (hp_not t₀ ht₀_Icc))]
        rw [h1, smul_smul]; dsimp only [c₀]
        have : -(-(1 / (v / (poly.boundaryParam t₀ - g.pos)).re)) *
            (v / (poly.boundaryParam t₀ - g.pos)).re = 1 := by field_simp [hre_neg.ne]
        rw [this, one_smul]
      -- Show `openSegment ℝ (poly.boundaryParam t₀) g.pos ⊆ polyInterior poly`.
      have hsees_t0 : Sees poly g.pos (poly.boundaryParam t₀) := g.covers t₀ ht₀_Icc
      have hopen_t0g : openSegment ℝ (poly.boundaryParam t₀) g.pos ⊆ polyInterior poly := by
        intro z hz
        rw [openSegment_symm] at hz
        rw [polyInterior_eq_sdiff hs]
        refine ⟨(sees_iff.mp hsees_t0) (openSegment_subset_segment ℝ _ _ hz), fun hz_bd => ?_⟩
        have hnot_t0 : ¬ OnEdgeOrExtLine poly g.pos (poly.boundaryParam t₀ - g.pos) :=
          fun hlin => by
          apply hnot_neg_v
          rw [ht₀_vec] at hlin
          have hsc : (-c₀) • v = c₀ • (-v) := by module
          rw [hsc] at hlin
          exact hlin.elim
            (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by
              rw [cross_smul_left] at hcr; exact (mul_eq_zero.mp hcr).resolve_left hc₀_pos.ne'⟩)
            (fun ⟨S, hS, hgS, hlS⟩ => Or.inr ⟨S, hS, hgS, fun w hw => by
              have := hlS w hw; rw [cross_smul_left] at this
              exact (mul_eq_zero.mp this).resolve_left hc₀_pos.ne'⟩)
        rw [Polygon.boundary, mem_iUnion] at hz_bd
        obtain ⟨j, hzj⟩ := hz_bd
        obtain ⟨r', hr', rfl⟩ := two_pi_open_must_be_reflex hs hccw hinv.not_vertex hnot_t0
          hsees_t0 ⟨1, one_pos, by simp⟩ j z hzj hz
        set δ' := min (t₀ - a) (b - t₀)
        have hδ' : 0 < δ' := lt_min (by linarith [ht₀_Ioo.1]) (by linarith [ht₀_Ioo.2])
        have hcov_int : ∀ s ∈ Ioo (t₀ - δ') (t₀ + δ'), Sees poly g.pos (poly.boundaryParam s) :=
          fun s hs' => g.covers s
            ⟨by linarith [hs'.1, min_le_left (t₀ - a) (b - t₀)],
             by linarith [hs'.2, min_le_right (t₀ - a) (b - t₀)]⟩
        exact hnot_t0 (on_extension_or_edge_of_interior_arc_reflex hs hccw hinv.not_vertex hδ'
          hcov_int (hp_not t₀ ht₀_Icc).symm hr' hz)
      -- Combine `openSegment (bp t₀) g.pos ∪ {g.pos} ∪ openSegment g.pos (poly r₂)`!
      have hopen_t0r : openSegment ℝ (poly.boundaryParam t₀) (poly r₂) ⊆ polyInterior poly := by
        intro z hz
        obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hz
        have hzt : z = g.pos + (s₂ * α - s₁ * c₀) • v := by
          have hy' : poly.boundaryParam t₀ = g.pos + (-c₀) • v := by rw [← ht₀_vec]; abel
          have hr' : poly r₂ = g.pos + α • v := by rw [← hr₂_vec]; abel
          have h1 : g.pos = (s₁ + s₂) • g.pos := by rw [hs12, one_smul]
          rw [← hcomb, hy', hr']; (conv_rhs => rw [h1]); module
        rcases lt_trichotomy (s₂ * α - s₁ * c₀) 0 with hneg | hzero | hpos
        · apply hopen_t0g
          set lam := -(s₂ * α - s₁ * c₀) / c₀
          have hlam0 : 0 < lam := div_pos (by linarith) hc₀_pos
          have hlam1 : lam < 1 := (div_lt_one hc₀_pos).mpr (by nlinarith)
          refine ⟨lam, 1 - lam, hlam0, by linarith, by ring, ?_⟩
          have hy' : poly.boundaryParam t₀ = g.pos + (-c₀) • v := by rw [← ht₀_vec]; abel
          rw [hy', hzt]; dsimp only [lam]
          have : lam * (-c₀) = s₂ * α - s₁ * c₀ := by
            dsimp only [lam]; field_simp [hc₀_pos.ne']
          have h1 : lam • (g.pos + (-c₀) • v) + (1 - lam) • g.pos =
              g.pos + (lam * (-c₀)) • v := by module
          rw [h1, this]
        · rw [hzt, hzero, zero_smul, add_zero]; exact hg_int
        · apply hopen_gr
          set lam := (s₂ * α - s₁ * c₀) / α
          have hlam0 : 0 < lam := div_pos hpos hα
          have hlam1 : lam < 1 := (div_lt_one hα).mpr (by nlinarith)
          refine ⟨1 - lam, lam, by linarith, hlam0, by ring, ?_⟩
          have hr' : poly r₂ = g.pos + α • v := by rw [← hr₂_vec]; abel
          rw [hr', hzt]; dsimp only [lam]
          have : lam * α = s₂ * α - s₁ * c₀ := by
            dsimp only [lam]; field_simp [hα.ne']
          have h1 : (1 - lam) • g.pos + lam • (g.pos + α • v) =
              g.pos + (lam * α) • v := by module
          rw [h1, this]
      exact ⟨t₀, c₀, ht₀_Ioo, hc₀_pos.le, ht₀_vec, hopen_t0r⟩
  obtain ⟨t_y, c_y, hty_Ioo, hcy_nn, hy_col, hopen_B⟩ := hex_ty
  -- Step 4: Apply `crosscut_decomposition_polyRegion` to BOTH crosscuts!
  have h1_lt : b < t_r := ht_r_gt_b
  have h1_span : t_r < b + (n : ℝ) := by linarith [ht_r_Ico.2, hinv.param_lt]
  have hopen_K' : openSegment ℝ (poly.boundaryParam b)
    (poly.boundaryParam t_r) ⊆ polyInterior poly := by
    rw [openSegment_symm, ht_r_eq, ← ContiguousGuard.lastEndpoint_eq]; exact hopen_K
  obtain ⟨hK_un, hK_in, hK_cl, hMK_cl, hK_bd, hMK_bd, _, hMK_cl_sdiff, hK_disj⟩ :=
    crosscut_decomposition_polyRegion hs h1_lt h1_span hopen_K'
  rw [ht_r_eq, ← ContiguousGuard.lastEndpoint_eq, segment_symm] at hK_un hK_in hK_cl hMK_cl
  rw [ht_r_eq, ← ContiguousGuard.lastEndpoint_eq, segment_symm] at hK_bd hMK_bd hMK_cl_sdiff hK_disj
  have h2_lt : t_y < t_r := lt_trans hty_Ioo.2 h1_lt
  have h2_span : t_r < t_y + (n : ℝ) := by linarith [ht_r_Ico.2, hty_Ioo.1]
  have hopen_B' : openSegment ℝ (poly.boundaryParam t_y)
    (poly.boundaryParam t_r) ⊆ polyInterior poly := by
    rw [ht_r_eq]; exact hopen_B
  obtain ⟨hB_un, hB_in, hMB_cl, hB_cl, hMB_bd, hB_bd, hMB_cl_sdiff, _, hB_disj⟩ :=
    crosscut_decomposition_polyRegion hs h2_lt h2_span hopen_B'
  rw [ht_r_eq] at hB_un hB_in hMB_cl hB_cl hMB_bd hB_bd hMB_cl_sdiff hB_disj
  set K := TauCeti.filledHull (segment ℝ (poly r₂) g.lastEndpoint ∪ boundaryArc poly b t_r)
  set M_K := TauCeti.filledHull (segment ℝ (poly r₂) g.lastEndpoint ∪
    boundaryArc poly t_r (b + (n : ℝ)))
  set M_B := TauCeti.filledHull (segment ℝ (poly.boundaryParam t_y) (poly r₂) ∪
    boundaryArc poly t_y t_r)
  set B := TauCeti.filledHull (segment ℝ (poly.boundaryParam t_y) (poly r₂) ∪
    boundaryArc poly t_r (t_y + (n : ℝ)))
  obtain ⟨_, _, hseg_inter⟩ := crosscut_line_props hα hα_lt1 hcy_nn hr₂_vec hy_col
  -- Step 5: Prove `K ⊆ M_B` and `B ⊆ M_K`.
  have hK_sub_MB : K ⊆ M_B := by
    -- First show `segment (poly r₂) x ⊆ M_B`.
    have hx_MB : x ∈ M_B := by
      have : x ∈ M_B ∩ poly.boundary ℝ := by
        rw [hMB_bd, mem_boundaryArc_iff]
        exact ⟨b, ⟨hty_Ioo.2.le, h1_lt.le⟩, (ContiguousGuard.lastEndpoint_eq g).symm⟩
      exact this.1
    have hx_not_B : x ∉ B := by
      intro hxB
      have : x ∈ B ∩ poly.boundary ℝ := ⟨hxB, by
        dsimp only [x]; rw [ContiguousGuard.lastEndpoint_eq]
        exact poly.boundaryParam_mem_boundary b⟩
      rw [hB_bd, mem_boundaryArc_iff] at this
      obtain ⟨t, htI, htb⟩ := this
      have hb_in : b + (n : ℝ) ∈ Ico t_r (t_r + (n : ℝ)) :=
        ⟨h1_span.le, by linarith [h1_lt]⟩
      have ht_in : t ∈ Ico t_r (t_r + (n : ℝ)) :=
        ⟨htI.1, by linarith [htI.2, hty_Ioo.2]⟩
      have heq := boundaryParam_injOn_Ico hs t_r hb_in ht_in
        ((boundaryParam_add_nat_period poly b).trans
          ((ContiguousGuard.lastEndpoint_eq g).symm.trans htb.symm))
      linarith [htI.2, hty_Ioo.2]
    have hseg_MB : segment ℝ (poly r₂) x ⊆ M_B := by
      intro z hz
      by_cases hzr : z = poly r₂
      · rw [hzr]
        have : poly r₂ ∈ M_B ∩ poly.boundary ℝ := by
          rw [hMB_bd, mem_boundaryArc_iff]; exact ⟨t_r, ⟨h2_lt.le, le_rfl⟩, ht_r_eq⟩
        exact this.1
      · by_contra hnotMB
        have hzB : z ∈ B := by
          have hzP : z ∈ polyRegion poly :=
            (sees_iff.mp hsees_x)
              (((convex_segment g.pos x).segment_subset hr₂_seg (right_mem_segment ℝ _ _)) hz)
          rw [← hB_un] at hzP; exact hzP.resolve_left hnotMB
        have hconn : IsPreconnected (segment ℝ (poly r₂) x \ {poly r₂}) := by
          have : segment ℝ (poly r₂) x \ {poly r₂} =
              (fun t : ℝ => (1 - t) • poly r₂ + t • x) '' Ioc (0 : ℝ) 1 := by
            ext w; rw [Set.mem_sdiff, mem_singleton_iff, segment_eq_image, mem_image]
            constructor
            · rintro ⟨⟨t, htI, rfl⟩, hne⟩
              refine ⟨t, ⟨lt_of_le_of_ne htI.1 fun h0 => hne (by rw [← h0]; simp), htI.2⟩, rfl⟩
            · rintro ⟨t, htI, rfl⟩
              refine ⟨⟨t, ⟨htI.1.le, htI.2⟩, rfl⟩, fun heq => ?_⟩
              dsimp only at heq
              have h0 : t • (x - poly r₂) = 0 := by
                have : (1 - t) • poly r₂ + t • x - poly r₂ = t • (x - poly r₂) := by module
                rw [← this, heq, sub_self]
              rcases smul_eq_zero.mp h0 with ht0 | hxr
              · linarith [htI.1]
              · have : (1 - α) • v = 0 := by
                  have h1 : x - poly r₂ = (1 - α) • v := by
                    have : x - poly r₂ = v - (poly r₂ - g.pos) := by dsimp only [v]; abel
                    rw [this, hr₂_vec]; module
                  rw [← h1, hxr]
                rcases smul_eq_zero.mp this with h1a | hv0
                · linarith
                · exact hv_ne hv0
          rw [this]
          exact isPreconnected_Ioc.image _ (by fun_prop)
        have hsub_seg : segment ℝ (poly r₂) x \ {poly r₂} ⊆ M_B ∪ B := fun w hw => by
          rw [hB_un]; exact (sees_iff.mp hsees_x)
            (((convex_segment g.pos x).segment_subset hr₂_seg (right_mem_segment ℝ _ _)) hw.1)
        obtain ⟨w, hwS, hw_MB, hw_B⟩ := exists_mem_inter_of_isPreconnected_subset_union hconn
          hMB_cl hB_cl hsub_seg
          ⟨right_mem_segment ℝ _ _, fun heq => hx_not_B (by
            rw [heq]; exact (hB_in ▸ right_mem_segment ℝ _ _).2)⟩ hx_MB ⟨hz, hzr⟩ hzB
        have hw_in : w ∈ segment ℝ (poly r₂) x ∩ segment ℝ (poly.boundaryParam t_y) (poly r₂) :=
          ⟨hwS.1, hB_in ▸ ⟨hw_MB, hw_B⟩⟩
        rw [hseg_inter] at hw_in; exact hwS.2 hw_in
    have harc_MB : boundaryArc poly b t_r ⊆ M_B := by
      intro z hz; rw [mem_boundaryArc_iff] at hz; obtain ⟨t, htI, rfl⟩ := hz
      have : poly.boundaryParam t ∈ M_B ∩ poly.boundary ℝ := by
        rw [hMB_bd, mem_boundaryArc_iff]; exact ⟨t, ⟨by linarith [hty_Ioo.2, htI.1], htI.2⟩, rfl⟩
      exact this.1
    have hK_gen : segment ℝ (poly r₂) g.lastEndpoint ∪ boundaryArc poly b t_r ⊆ M_B :=
      union_subset hseg_MB harc_MB
    have hMB_bdd : Bornology.IsBounded (segment ℝ (poly.boundaryParam t_y) (poly r₂) ∪
        boundaryArc poly t_y t_r) :=
      isBounded_segment_union_boundaryArc poly _ _ _ _
    exact (TauCeti.filledHull_mono hK_gen).trans_eq (filledHull_filledHull_eq hMB_bdd)
  have hB_sub_MK : B ⊆ M_K := by
    have hy_MK : poly.boundaryParam t_y ∈ M_K := by
      have : poly.boundaryParam t_y ∈ M_K ∩ poly.boundary ℝ := by
        rw [hMK_bd, mem_boundaryArc_iff]
        exact ⟨t_y + (n : ℝ), ⟨by linarith [ht_r_Ico.2, hty_Ioo.1], by linarith [hty_Ioo.2]⟩,
          boundaryParam_add_nat_period poly t_y⟩
      exact this.1
    have hy_not_K : poly.boundaryParam t_y ∉ K := by
      intro hyK
      have : poly.boundaryParam t_y ∈ K ∩ poly.boundary ℝ :=
        ⟨hyK, poly.boundaryParam_mem_boundary t_y⟩
      rw [hK_bd, mem_boundaryArc_iff] at this
      obtain ⟨t, htI, hty⟩ := this
      have hy_in : t_y + (n : ℝ) ∈ Ico b (b + (n : ℝ)) :=
        ⟨by linarith [ht_r_Ico.2, hty_Ioo.1], by linarith [hty_Ioo.2]⟩
      have ht_in : t ∈ Ico b (b + (n : ℝ)) := ⟨htI.1, by linarith [htI.2]⟩
      have heq := boundaryParam_injOn_Ico hs b hy_in ht_in
        ((boundaryParam_add_nat_period poly t_y).trans hty.symm)
      linarith [htI.2, ht_r_Ico.2, hty_Ioo.1]
    have hy_ne_r2 : poly.boundaryParam t_y ≠ poly r₂ := fun heq => hy_not_K (by
      rw [heq]; exact (hK_in ▸ left_mem_segment ℝ _ _).1)
    have hseg_MK : segment ℝ (poly.boundaryParam t_y) (poly r₂) ⊆ M_K := by
      intro z hz
      by_cases hzr : z = poly r₂
      · rw [hzr]; exact (hK_in ▸ left_mem_segment ℝ _ _).2
      · by_contra hnotMK
        have hzK : z ∈ K := by
          have hzP : z ∈ polyRegion poly := by
            have hsub_P : segment ℝ (poly.boundaryParam t_y) (poly r₂) ⊆ polyRegion poly := by
              intro w hw
              by_cases hw1 : w = poly.boundaryParam t_y
              · rw [hw1]
                exact boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary t_y)
              · by_cases hw2 : w = poly r₂
                · rw [hw2]; exact vertex_mem_polyRegion poly r₂
                · have hwo : w ∈ openSegment ℝ (poly.boundaryParam t_y) (poly r₂) := by
                    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hw
                    refine ⟨s₁, s₂, lt_of_le_of_ne hs₁ fun h0 => hw2 ?_,
                      lt_of_le_of_ne hs₂ fun h0 => hw1 ?_, hs12, hcomb⟩
                    · have hs₂1 : s₂ = 1 := by linarith
                      rw [← h0, hs₂1, zero_smul, one_smul, zero_add] at hcomb; exact hcomb.symm
                    · have hs₁1 : s₁ = 1 := by linarith
                      rw [← h0, hs₁1, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm
                  exact polyInterior_subset_polyRegion poly (hopen_B hwo)
            exact hsub_P hz
          rw [← hK_un] at hzP; exact hzP.resolve_right hnotMK
        have hconn : IsPreconnected (segment ℝ (poly.boundaryParam t_y) (poly r₂) \ {poly r₂}) := by
          have : segment ℝ (poly.boundaryParam t_y) (poly r₂) \ {poly r₂} =
              (fun t : ℝ => (1 - t) • poly.boundaryParam t_y + t • poly r₂) '' Ico (0 : ℝ) 1 := by
            ext w; rw [Set.mem_sdiff, mem_singleton_iff, segment_eq_image, mem_image]
            constructor
            · rintro ⟨⟨t, htI, rfl⟩, hne⟩
              refine ⟨t, ⟨htI.1, lt_of_le_of_ne htI.2 fun h1 => hne (by rw [h1]; simp)⟩, rfl⟩
            · rintro ⟨t, htI, rfl⟩
              refine ⟨⟨t, ⟨htI.1, htI.2.le⟩, rfl⟩, fun heq => ?_⟩
              dsimp only at heq
              have h0 : (1 - t) • (poly.boundaryParam t_y - poly r₂) = 0 := by
                have : (1 - t) • poly.boundaryParam t_y + t • poly r₂ - poly r₂ =
                    (1 - t) • (poly.boundaryParam t_y - poly r₂) := by module
                rw [← this, heq, sub_self]
              rcases smul_eq_zero.mp h0 with ht1 | hyr
              · linarith [htI.2]
              · exact hy_ne_r2 (sub_eq_zero.mp hyr)
          rw [this]
          exact isPreconnected_Ico.image _ (by fun_prop)
        have hsub_seg : segment ℝ (poly.boundaryParam t_y) (poly r₂) \ {poly r₂} ⊆ K ∪ M_K :=
          fun w hw => by
            rw [hK_un]
            by_cases hw1 : w = poly.boundaryParam t_y
            · rw [hw1]; exact boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary t_y)
            · have hwo : w ∈ openSegment ℝ (poly.boundaryParam t_y) (poly r₂) := by
                obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hw.1
                refine ⟨s₁, s₂, lt_of_le_of_ne hs₁ fun h0 => hw.2 ?_,
                  lt_of_le_of_ne hs₂ fun h0 => hw1 ?_, hs12, hcomb⟩
                · have hs₂1 : s₂ = 1 := by linarith
                  rw [← h0, hs₂1, zero_smul, one_smul, zero_add] at hcomb; exact hcomb.symm
                · have hs₁1 : s₁ = 1 := by linarith
                  rw [← h0, hs₁1, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm
              exact polyInterior_subset_polyRegion poly (hopen_B hwo)
        obtain ⟨w, hwS, hw_K, hw_MK⟩ := exists_mem_inter_of_isPreconnected_subset_union hconn
          hK_cl hMK_cl hsub_seg ⟨hz, hzr⟩ hzK ⟨left_mem_segment ℝ _ _, hy_ne_r2⟩ hy_MK
        have hw_in : w ∈ segment ℝ (poly r₂) x ∩ segment ℝ (poly.boundaryParam t_y) (poly r₂) :=
          ⟨hK_in ▸ ⟨hw_K, hw_MK⟩, hwS.1⟩
        rw [hseg_inter] at hw_in; exact hwS.2 hw_in
    have harc_MK : boundaryArc poly t_r (t_y + (n : ℝ)) ⊆ M_K := by
      intro z hz; rw [mem_boundaryArc_iff] at hz; obtain ⟨t, htI, rfl⟩ := hz
      have : poly.boundaryParam t ∈ M_K ∩ poly.boundary ℝ := by
        rw [hMK_bd, mem_boundaryArc_iff]; exact ⟨t, ⟨htI.1, by linarith [htI.2, hty_Ioo.2]⟩, rfl⟩
      exact this.1
    have hB_gen : segment ℝ (poly.boundaryParam t_y) (poly r₂) ∪
        boundaryArc poly t_r (t_y + (n : ℝ)) ⊆ M_K :=
      union_subset hseg_MK harc_MK
    have hMK_bdd : Bornology.IsBounded (segment ℝ (poly r₂) g.lastEndpoint ∪
        boundaryArc poly t_r (b + (n : ℝ))) :=
      isBounded_segment_union_boundaryArc poly _ _ _ _
    exact (TauCeti.filledHull_mono hB_gen).trans_eq (filledHull_filledHull_eq hMK_bdd)
  -- Step 6: Local half-disk `W` at `poly r₂` lies in `(M_K \ K) ∩ (M_B \ B)`.
  obtain ⟨ρ, hρ_pos, hW_sub⟩ := exists_guardPocket_halfdisk hs hccw hr₂_ref hr₂_prev hr₂_next
    hα hα_lt1 hcy_nn hv_ne hr₂_vec hy_col ht_r_gt_b ht_r_Ico.2 ht_r_eq hty_Ioo.1 hty_Ioo.2
    hK_cl hMK_cl hB_cl hMB_cl hK_un hK_in hB_un hB_in hMK_bd hMB_bd hMK_cl_sdiff hMB_cl_sdiff
  refine ⟨{
    r₂ := r₂
    t_r := t_r
    t_y := t_y
    hr₂_ref := hr₂_ref
    hr₂_open := ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩
    hr₂_prev := hr₂_prev
    hr₂_next := hr₂_next
    ht_r_Ioo := ⟨ht_r_gt_b, ht_r_Ico.2⟩
    ht_r_eq := ht_r_eq
    ht_y_Ioo := hty_Ioo
    hy_col := ⟨c_y, hcy_nn, hy_col⟩
    hopen_K := hopen_K
    hopen_B := hopen_B
    K := K
    M_K := M_K
    B := B
    M_B := M_B
    hK_closed := hK_cl
    hMK_closed := hMK_cl
    hB_closed := hB_cl
    hMB_closed := hMB_cl
    hK_union_MK := hK_un
    hK_inter_MK := hK_in
    hB_union_MB := by rw [union_comm]; exact hB_un
    hB_inter_MB := by rw [inter_comm]; exact hB_in
    hK_bd := hK_bd
    hMK_bd := hMK_bd
    hB_bd := hB_bd
    hMB_bd := hMB_bd
    hK_sub_MB := hK_sub_MB
    hB_sub_MK := hB_sub_MK
    hK_filled := filledHull_filledHull_eq (isBounded_segment_union_boundaryArc poly _ _ _ _)
    ρ := ρ
    hρ_pos := hρ_pos
    hW_sub := hW_sub
  }⟩

end Papers.arxiv_2412_15053
