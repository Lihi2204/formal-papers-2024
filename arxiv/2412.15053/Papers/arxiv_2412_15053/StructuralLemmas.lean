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

public import Papers.arxiv_2412_15053.GuardAngleBounds

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Lemmas for Angle-Maximal Optimal Guardings (Lemmas 7–11)

This module proves Lemmas 7–11 of Section 6 of the paper for any `(guardAngle, span)`-maximal
optimal guarding `Γ*` of a non-star-shaped simple CCW polygon under the assumption `hnoQ` that no
optimal guarding places a guard in `candidateSetQ poly`:

* **Lemma 7** (`edge_lemma_unconditional` and `edge_lemma`): every interior guard lies on an
  edge-extension whose corresponding edge belongs to `g.arc` (unique line unconditionally; unique
  edge-extension under general position).
* **Lemma 8** (`no_vertex_extension_transverse` and `no_vertex_extension`): no guard lies on a
  vertex-extension transverse to its canonical line (and none at all for non-adjacent reflex pairs
  under general position).
* **Lemma 9** (`reflex_inside_lemma`): each boundary ray of `w(g)` is bounded by a unique reflex
  vertex, and that reflex vertex bounds the ray strictly from outside (unconditionally).
* **Lemma 10** (`angle_lemma_strict` and `angle_lemma`): `Real.pi < g.coveringAngle` (hence
  `Real.pi ≤ g.coveringAngle`) and every boundary guard lies in its own covered arc
  (unconditionally).
* **Lemma 11** (`edge_out_lemma`): `0 < cross d_e u * cross d_e v`, so the canonical edge `e(g)`
  lies inside `w(g)` and (away from `g.pos`) outside `α(g)` (unconditionally).
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Helper: non-collinearity of guard rays and algebraic wedge characterization -/

/-- Negating the direction preserves `OnEdgeOrExtLine`. -/
private theorem neg_onEdgeOrExtLine {n : ℕ} {poly : Polygon ℂ n} {p d : ℂ}
    (h : OnEdgeOrExtLine poly p d) : OnEdgeOrExtLine poly p (-d) :=
  h.elim (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
    (fun ⟨S, hS, hgS, hlS⟩ =>
      Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)

private theorem guard_sees_arcParamCheckpoints {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    ∀ x ∈ (arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam,
      Sees poly g.pos x := fun _ hx => by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact g.covers t (arcParamCheckpoints_subset_Icc g.param_le t ht)

/-- Under `hnoQ`, neither boundary ray of `w(g)` can be collinear with any edge or extension
passing through `g.pos`. -/
theorem ray_not_collinear_of_onEdgeOrExtLine {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) {d : ℂ} (hd : d ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos d) :
    cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) d ≠ 0 ∧
      cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) d ≠ 0 := by
  set g := Γ.guards i
  obtain ⟨_, _, _, _, hlt, _⟩ := maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  have hneg := neg_onEdgeOrExtLine hline
  constructor
  · intro h0
    rcases le_or_gt (cross (g.lastEndpoint - g.pos) d) 0 with hle | hgt
    · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt hd hline
        (Or.inl h0.ge) (Or.inl hle)
    · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
        (neg_ne_zero.mpr hd) hneg
        (Or.inl (by rw [cross_neg_right, h0, neg_zero]))
        (Or.inl (by rw [cross_neg_right]; linarith))
  · intro h0
    rcases le_or_gt 0 (cross (g.firstEndpoint - g.pos) d) with hge | hlt'
    · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt hd hline
        (Or.inl hge) (Or.inl h0.le)
    · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
        (neg_ne_zero.mpr hd) hneg
        (Or.inl (by rw [cross_neg_right]; linarith))
        (Or.inl (by rw [cross_neg_right, h0, neg_zero]))

/-- If `ccwAngle0 u v = Real.pi` and `u ≠ 0`, then `v = c • u` for some `c < 0`. -/
private theorem exists_neg_smul_of_ccwAngle0_eq_pi {u v : ℂ} (hu : u ≠ 0)
    (hpi : ccwAngle0 u v = Real.pi) : ∃ c : ℝ, c < 0 ∧ v = c • u := by
  rw [ccwAngle0_eq] at hpi
  have harg : (v / u).arg = Real.pi := by
    split_ifs at hpi with h
    · exact hpi
    · linarith [Complex.neg_pi_lt_arg (v / u)]
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp harg
  refine ⟨(v / u).re, hre, ?_⟩
  have h1 : v / u = ((v / u).re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [Complex.real_smul, ← h1, div_mul_cancel₀ _ hu]

/-- For any `z : ℂ`, `0 < z.im` iff `z.arg ∈ Ioo 0 Real.pi`. -/
private theorem im_pos_iff_arg_mem_Ioo {z : ℂ} :
    0 < z.im ↔ 0 < z.arg ∧ z.arg < Real.pi := by
  constructor
  · intro him
    have hpos : 0 < z.arg := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · linarith [(Complex.arg_eq_zero_iff.mp h0).2]
      · linarith [Complex.arg_neg_iff.mp hneg]
    exact ⟨hpos, lt_of_le_of_ne (Complex.arg_le_pi z) fun h => by
      linarith [(Complex.arg_eq_pi_iff.mp h).2]⟩
  · rintro ⟨hpos, hlt⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rcases lt_or_ge z.re 0 with hr | hr
      · linarith [Complex.arg_eq_pi_iff.mpr ⟨hr, h0⟩]
      · linarith [Complex.arg_eq_zero_iff.mpr ⟨hr, h0⟩]
    · linarith [Complex.arg_neg_iff.mpr hneg]

/-- When `Real.pi < ccwAngle0 u v`, every nonzero vector `w` with `0 < cross u w * cross v w`
lies in `wedgeOfRays g u v` and outside `wedgeOfRays g (-v) (-u)`. -/
theorem mem_wedge_and_not_oppositeWedge_of_cross_mul_pos {g u v w : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hpi : Real.pi < ccwAngle0 u v) (hmul : 0 < cross u w * cross v w) :
    g + w ∈ wedgeOfRays g u v ∧ g + w ∉ wedgeOfRays g (-v) (-u) := by
  have him_div : ∀ a b : ℂ, a ≠ 0 → (b / a).im = cross a b / Complex.normSq a := fun a b _ => by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [cross_eq_re_im]; ring
  have harg_v_neg : (v / u).arg < 0 := by
    rw [ccwAngle0_eq] at hpi
    split_ifs at hpi with h
    · linarith [Complex.arg_le_pi (v / u)]
    · linarith
  have hccw_uv : ccwAngle0 u v = (v / u).arg + 2 * Real.pi := by
    rw [ccwAngle0_eq]; split_ifs <;> linarith
  have hcr_uv_neg : cross u v < 0 := by
    have him : (v / u).im < 0 := Complex.arg_neg_iff.mp harg_v_neg
    rw [him_div u v hu] at him
    exact (div_neg_iff.mp him).elim
      (fun h => absurd (Complex.normSq_pos.mpr hu) (not_lt.mpr h.2.le)) (fun h => h.1)
  have huv_im_pos : 0 < (u / v).im := by
    rw [him_div v u hv, cross_antisymm v u]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hv)
  obtain ⟨harg_uv_pos, harg_uv_lt_pi⟩ := im_pos_iff_arg_mem_Ioo.mp huv_im_pos
  have hccw_opp : ccwAngle0 (-v) (-u) = (u / v).arg := by
    rw [ccwAngle0_eq, neg_div_neg_eq]; split_ifs with h <;> first | rfl | linarith
  have hne_g : g + w ≠ g := fun h => hw (add_left_cancel (h.trans (add_zero g).symm))
  rw [mem_wedgeOfRays_iff, mem_wedgeOfRays_iff, add_sub_cancel_left]
  rcases mul_pos_iff.mp hmul with ⟨huw, hvw⟩ | ⟨huw, hvw⟩
  · have hwu_im : 0 < (w / u).im := by
      rw [him_div u w hu]; exact div_pos huw (Complex.normSq_pos.mpr hu)
    obtain ⟨hwu_arg, hwu_lt⟩ := im_pos_iff_arg_mem_Ioo.mp hwu_im
    have hccw_uw : ccwAngle0 u w = (w / u).arg := by
      rw [ccwAngle0_eq]; split_ifs with h <;> first | rfl | linarith
    have hwv_im : (w / (-v)).im < 0 := by
      rw [him_div (-v) w (neg_ne_zero.mpr hv), cross_neg_left]
      exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr (neg_ne_zero.mpr hv))
    have hwv_arg : (w / (-v)).arg < 0 := Complex.arg_neg_iff.mpr hwv_im
    have hccw_wv : ccwAngle0 (-v) w = (w / (-v)).arg + 2 * Real.pi := by
      rw [ccwAngle0_eq]; split_ifs <;> linarith
    refine ⟨Or.inr (by rw [hccw_uw]; linarith), ?_⟩
    push Not
    exact ⟨hne_g, by rw [hccw_opp, hccw_wv]; linarith [Complex.neg_pi_lt_arg (w / (-v))]⟩
  · have hwu_im : (w / u).im < 0 := by
      rw [him_div u w hu]; exact div_neg_of_neg_of_pos huw (Complex.normSq_pos.mpr hu)
    have hwu_arg : (w / u).arg < 0 := Complex.arg_neg_iff.mpr hwu_im
    have hccw_uw : ccwAngle0 u w = (w / u).arg + 2 * Real.pi := by
      rw [ccwAngle0_eq]; split_ifs <;> linarith
    have hvw_im : 0 < (v / w).im := by
      rw [him_div w v hw, cross_antisymm w v]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hw)
    obtain ⟨hvw_arg, hvw_lt⟩ := im_pos_iff_arg_mem_Ioo.mp hvw_im
    have hvu_mul : v / u = (w / u) * (v / w) := by field_simp [hu, hw]
    have hvu_sum : (v / u).arg = (w / u).arg + (v / w).arg := by
      rw [hvu_mul, Complex.arg_mul (div_ne_zero hw hu) (div_ne_zero hv hw)]
      exact ⟨by linarith [Complex.neg_pi_lt_arg (w / u)], by linarith⟩
    have hwv_im : 0 < (w / (-v)).im := by
      rw [him_div (-v) w (neg_ne_zero.mpr hv), cross_neg_left]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr (neg_ne_zero.mpr hv))
    obtain ⟨hwv_arg, hwv_lt⟩ := im_pos_iff_arg_mem_Ioo.mp hwv_im
    have hccw_wv : ccwAngle0 (-v) w = (w / (-v)).arg := by
      rw [ccwAngle0_eq]; split_ifs with h <;> first | rfl | linarith
    have hwnu_im : 0 < (w / (-u)).im := by
      rw [him_div (-u) w (neg_ne_zero.mpr hu), cross_neg_left]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr (neg_ne_zero.mpr hu))
    obtain ⟨hwnu_arg, hwnu_lt⟩ := im_pos_iff_arg_mem_Ioo.mp hwnu_im
    have hwv_mul : w / (-v) = (u / v) * (w / (-u)) := by field_simp [hu, hv]
    have hwv_sum : (w / (-v)).arg = (u / v).arg + (w / (-u)).arg := by
      have hcoe := Complex.arg_mul_coe_angle (div_ne_zero hu hv)
        (div_ne_zero hw (neg_ne_zero.mpr hu))
      rw [← hwv_mul, ← Real.Angle.coe_add] at hcoe
      have hzero : (((w / (-v)).arg - ((u / v).arg + (w / (-u)).arg) : ℝ) : Real.Angle) = 0 := by
        rw [Real.Angle.coe_sub, hcoe, sub_self]
      obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
      rw [zsmul_eq_mul] at hk
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [Real.pi_pos]
      subst hk0; simp at hk; linarith
    refine ⟨Or.inr (by rw [hccw_uw, hccw_uv]; linarith), ?_⟩
    push Not
    exact ⟨hne_g, by rw [hccw_opp, hccw_wv]; linarith⟩

/-! ### Lemma 7 (`edge_lemma`) and Canonical Edge Selection -/

/-- Unconditional form of **Lemma 7** (`main.tex:459-462`): any interior guard `g ∈ Γ*` lies on
an edge-extension whose corresponding edge belongs to `g.arc`, and every edge-extension through
`g.pos` is parallel to that edge (no general-position assumption needed). -/
theorem edge_lemma_unconditional {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hint : (Γ.guards i).pos ∈ polyInterior poly) :
    ∃ (r : Fin n) (dir : Bool), IsReflexVertex poly r ∧
      (Γ.guards i).pos ∈ edgeExtensionSeg poly r dir ∧
      poly.edgeSet ℝ (if dir then prevVertex r else r) ⊆ (Γ.guards i).arc ∧
      ∀ (r' : Fin n) (dir' : Bool), IsReflexVertex poly r' →
        (Γ.guards i).pos ∈ edgeExtensionSeg poly r' dir' →
        cross (poly r - if dir then poly (prevVertex r) else poly (nextVertex r))
          (poly r' - if dir' then poly (prevVertex r') else poly (nextVertex r')) = 0 := by
  set g := Γ.guards i
  obtain ⟨hnotQ, hnv, hf_ne, hl_ne, hlt, _⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  obtain ⟨hga_eq, hcov_pos, hcov_lt⟩ :=
    guardAngle_eq_coveringAngle_bounds hs hccw hnotStar hmax hnoQ i
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hl_ne
  -- Pick an explicit angle-increasing direction `d` with `0 < cross u d ∧ cross v d < 0`.
  have hex_d : ∃ d : ℂ, d ≠ 0 ∧ 0 < cross u d ∧ cross v d < 0 := by
    rcases lt_trichotomy (cross u v) 0 with hneg | hzero | hpos
    · set d := -((‖v‖ : ℝ) • u + (‖u‖ : ℝ) • v)
      have hcu : 0 < cross u d := by
        dsimp only [d]; rw [cross_neg_right, cross_add_right, cross_smul_right, cross_smul_right,
          cross_self, mul_zero, zero_add]
        have := norm_pos_iff.mpr hu_ne; nlinarith
      have hcv : cross v d < 0 := by
        dsimp only [d]; rw [cross_neg_right, cross_add_right, cross_smul_right, cross_smul_right,
          cross_self, mul_zero, add_zero, cross_antisymm v u]
        have := norm_pos_iff.mpr hv_ne; nlinarith
      exact ⟨d, fun h => by rw [h, cross_zero_right] at hcu; linarith, hcu, hcv⟩
    · obtain ⟨α, hα_eq⟩ := exists_smul_of_cross_eq_zero hu_ne hzero
      have hα_neg : α < 0 := by
        have hne0 : α ≠ 0 := fun h => hv_ne (by rw [hα_eq, h, zero_smul])
        refine lt_of_le_of_ne (le_of_not_gt fun hpos' => ?_) hne0
        have h0 : ccwAngle0 u v = 0 :=
          (ccwAngle0_eq_zero_iff_exists_pos_smul hu_ne hv_ne).mpr ⟨α, hpos', hα_eq⟩
        rw [ContiguousGuard.coveringAngle_eq] at hcov_pos; linarith
      set d := Complex.I * u
      have hci : cross u d = Complex.normSq u := by
        dsimp only [d]; simp only [cross_eq_re_im]; rw [Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_sub, zero_add]; ring
      have hcu : 0 < cross u d := by rw [hci]; exact Complex.normSq_pos.mpr hu_ne
      have hcv : cross v d < 0 := by
        rw [hα_eq, cross_smul_left,
          hci]; exact mul_neg_of_neg_of_pos hα_neg (Complex.normSq_pos.mpr hu_ne)
      exact ⟨d, mul_ne_zero Complex.I_ne_zero hu_ne, hcu, hcv⟩
    · set d := (‖v‖ : ℝ) • u + (‖u‖ : ℝ) • v
      have hcu : 0 < cross u d := by
        dsimp only [d]; rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self,
          mul_zero, zero_add]
        exact mul_pos (norm_pos_iff.mpr hu_ne) hpos
      have hcv : cross v d < 0 := by
        dsimp only [d]; rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self,
          mul_zero, add_zero, cross_antisymm v u]
        have := norm_pos_iff.mpr hv_ne; nlinarith
      exact ⟨d, fun h => by rw [h, cross_zero_right] at hcu; linarith, hcu, hcv⟩
  obtain ⟨d, hd_ne, hcu_d, hcv_d⟩ := hex_d
  have hg_int' := hint; rw [polyInterior_eq] at hg_int'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g.pos hg_int'
  set τ₀ := ρ / (2 * ‖d‖)
  have hτ₀ : 0 < τ₀ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne))
  have hray_int : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d ∈ polyInterior poly := fun τ hτ => by
    rw [polyInterior_eq]
    refine hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hτ.1]
      have h1 := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg d)
      have h2 : τ₀ * ‖d‖ = ρ / 2 := by
        dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hd_ne).ne']
      linarith)
  have hray_reg : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d ∈ polyRegion poly := fun τ hτ => by
    have h := hray_int τ hτ; rw [polyInterior_eq_sdiff hs] at h; exact h.1
  -- Moving along `d` cannot keep `g.arc` covered, so some checkpoint `t_b` has a `+d`-blocking
  -- reflex.
  have hnot_unblk : ¬ (∀ x ∈ (arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam,
      g.pos ≠ x → cross (x - g.pos) d ≠ 0 →
      ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ g.pos x →
        cross (x - g.pos) d * cross (x - g.pos) (poly (prevVertex r) - poly r) ≤ 0 ∧
        cross (x - g.pos) d * cross (x - g.pos) (poly (nextVertex r) - poly r) ≤ 0) := by
    intro hunblk
    obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hτ₁_sees⟩ :=
      eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hnv hτ₀ hray_reg
        ((arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam)
        (guard_sees_arcParamCheckpoints g) hunblk
    have hderiv : 0 < cross u d / Complex.normSq u - cross v d / Complex.normSq v :=
      sub_pos.mpr (lt_trans (div_neg_of_neg_of_pos hcv_d (Complex.normSq_pos.mpr hv_ne))
        (div_pos hcu_d (Complex.normSq_pos.mpr hu_ne)))
    refine guardAngle_strict_increase_contradiction hmax i (hga_eq ▸ hcov_pos) (hga_eq ▸ hcov_lt)
      hf_ne hl_ne hderiv ⟨τ₁, hτ₁_pos, fun τ hτ => ⟨?_, ?_⟩⟩
    · exact (mem_coveringRegion_arc_iff_arcParamCheckpoints g).mpr
        ⟨hray_reg τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩, fun t ht =>
          hτ₁_sees τ ⟨hτ.1.le, hτ.2.le⟩ (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)⟩
    · intro hmem
      have hbd : g.pos + τ • d ∈ poly.boundary ℝ := by
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hmem
        obtain ⟨t, _, ht⟩ := hmem; exact ht ▸ poly.boundaryParam_mem_boundary t
      have hint_τ := hray_int τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩
      rw [polyInterior_eq_sdiff hs] at hint_τ; exact hint_τ.2 hbd
  push Not at hnot_unblk
  obtain ⟨x_b, hx_mem, hgx, hcr_b, r_b, href_b, hr_open, hblk_b⟩ := hnot_unblk
  obtain ⟨t_b, ht_b, rfl⟩ := Finset.mem_image.mp hx_mem
  have htI := arcParamCheckpoints_subset_Icc g.param_le t_b ht_b
  -- Rule out `t_b = g.startParam` and `t_b = g.endParam`.
  have hgt_a : g.startParam < t_b := lt_of_le_of_ne htI.1 fun heq => by
    subst heq; rw [← ContiguousGuard.firstEndpoint_eq g] at hr_open hblk_b
    rcases endpoint_reflex_side_first hs hccw hnv hlt g.covers
        (by rw [← ContiguousGuard.firstEndpoint_eq g]; exact hf_ne.symm) href_b
        (by rw [← ContiguousGuard.firstEndpoint_eq g]; exact hr_open) with hlin | ⟨h1, h2⟩
    · rw [← ContiguousGuard.firstEndpoint_eq g] at hlin
      exact (ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hu_ne hlin).1
        (cross_self u)
    · rw [← ContiguousGuard.firstEndpoint_eq g] at h1 h2
      have hp1 : cross u d * cross u (poly (prevVertex r_b) - poly r_b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcu_d.le h1
      have hp2 : cross u d * cross u (poly (nextVertex r_b) - poly r_b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcu_d.le h2
      linarith [hblk_b hp1]
  have hlt_b : t_b < g.endParam := lt_of_le_of_ne htI.2 fun heq => by
    subst heq; rw [← ContiguousGuard.lastEndpoint_eq g] at hr_open hblk_b
    rcases endpoint_reflex_side_last hs hccw hnv hlt g.covers
        (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hl_ne.symm) href_b
        (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hr_open) with hlin | ⟨h1, h2⟩
    · rw [← ContiguousGuard.lastEndpoint_eq g] at hlin
      exact (ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hv_ne hlin).2
        (cross_self v)
    · rw [← ContiguousGuard.lastEndpoint_eq g] at h1 h2
      have hp1 : cross v d * cross v (poly (prevVertex r_b) - poly r_b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcv_d.le h1
      have hp2 : cross v d * cross v (poly (nextVertex r_b) - poly r_b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcv_d.le h2
      linarith [hblk_b hp1]
  set δ := min (t_b - g.startParam) (g.endParam - t_b)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hcov_int : ∀ t ∈ Ioo (t_b - δ) (t_b + δ), Sees poly g.pos (poly.boundaryParam t) :=
    fun t ht => g.covers t
      ⟨by linarith [ht.1, min_le_left (t_b - g.startParam) (g.endParam - t_b)],
       by linarith [ht.2, min_le_right (t_b - g.startParam) (g.endParam - t_b)]⟩
  rcases on_edge_or_edgeExtension_of_interior_arc_reflex hs hccw hnv hδ hcov_int hgx href_b hr_open
    with ⟨j, hgj, _⟩ | ⟨r', dir', href', hgr', _, a, b, _, htb_ab, hcov_ab, hedge_ab⟩
  · rw [polyInterior_eq_sdiff hs] at hint
    exact absurd (mem_iUnion.mpr ⟨j, hgj⟩) hint.2
  · have harc_sub : poly.edgeSet ℝ (if dir' then prevVertex r' else r') ⊆ g.arc :=
      hedge_ab.trans
        (subset_arc_of_connected_sees hs hnotStar (hmax.isMaximal i) htI htb_ab hcov_ab).2
    refine ⟨r', dir', href', hgr', harc_sub, fun r'' dir'' href'' hgr'' => ?_⟩
    by_contra hnc
    have hmk : ∀ (r₁ : Fin n) (dir₁ : Bool), IsReflexVertex poly r₁ →
        g.pos ∈ edgeExtensionSeg poly r₁ dir₁ →
        OnEdgeOrExtLine poly g.pos
          (poly r₁ - if dir₁ then poly (prevVertex r₁) else poly (nextVertex r₁)) := by
      intro r₁ dir₁ hr₁ hg₁
      right
      refine ⟨edgeExtensionSeg poly r₁ dir₁,
        mem_allExtensions_iff.mpr (Or.inl ⟨r₁, dir₁, hr₁, rfl⟩), hg₁, fun z hz => ?_⟩
      rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hg₁ hz
      obtain ⟨tg, _, htg⟩ := hg₁; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
      set d₁ := poly r₁ - if dir₁ then poly (prevVertex r₁) else poly (nextVertex r₁)
      have hzg : z - g.pos = ((tz - tg) * rayExtent poly (poly r₁) d₁) • d₁ := by
        rw [← htz, ← htg]; module
      rw [hzg, cross_smul_right, cross_self, mul_zero]
    exact hnotQ (mem_candidateSetQ_of_transverse_lines hs
      (hmk r' dir' href' hgr') (hmk r'' dir'' href'' hgr'') hnc)

/-- **Lemma 7** (`edge-lemma`, `main.tex:459-462`) under standard general position (no three
collinear polygon vertices): every interior guard `g ∈ Γ*` lies on a unique edge-extension, and
the corresponding edge belongs to `g.arc`. -/
theorem edge_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    (hgp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → orient (poly i) (poly j) (poly k) ≠ 0)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hint : (Γ.guards i).pos ∈ polyInterior poly) :
    (∃! p : Fin n × Bool, IsReflexVertex poly p.1 ∧
        (Γ.guards i).pos ∈ edgeExtensionSeg poly p.1 p.2) ∧
      ∀ (r : Fin n) (dir : Bool), IsReflexVertex poly r →
        (Γ.guards i).pos ∈ edgeExtensionSeg poly r dir →
        poly.edgeSet ℝ (if dir then prevVertex r else r) ⊆ (Γ.guards i).arc := by
  set g := Γ.guards i
  obtain ⟨r, dir, href, hgr, harc, hpar⟩ :=
    edge_lemma_unconditional hs hccw hnotStar hmax hnoQ i hint
  have huniq : ∀ (r' : Fin n) (dir' : Bool), IsReflexVertex poly r' →
      g.pos ∈ edgeExtensionSeg poly r' dir' → (r', dir') = (r, dir) := by
    intro r' dir' href' hgr'
    have hcr0 := hpar r' dir' href' hgr'
    set u₁ := if dir then prevVertex r else nextVertex r
    set u₂ := if dir' then prevVertex r' else nextVertex r'
    have hne1 : r ≠ u₁ := by
      cases dir with
      | true =>
        simp only [↓reduceIte, u₁]
        intro h; have hnd := hs.hasNondegenerateEdges (prevVertex r)
        change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
        rw [nextVertex_prevVertex, ← h] at hnd; exact hnd rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, u₁]
        intro h; exact hs.hasNondegenerateEdges r (congrArg poly h)
    have hne2 : r' ≠ u₂ := by
      cases dir' with
      | true =>
        simp only [↓reduceIte, u₂]
        intro h; have hnd := hs.hasNondegenerateEdges (prevVertex r')
        change poly (prevVertex r') ≠ poly (nextVertex (prevVertex r')) at hnd
        rw [nextVertex_prevVertex, ← h] at hnd; exact hnd rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, u₂]
        intro h; exact hs.hasNondegenerateEdges r' (congrArg poly h)
    have hvert_ne : ∀ a b : Fin n, a ≠ b → poly a ≠ poly b := fun a b hab h => by
      have h1 : poly.boundaryParam (a.val : ℝ) = poly.boundaryParam (b.val : ℝ) := by
        rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact h
      have h2 := hs.injOn_boundaryParam
        (show (a.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr a.isLt⟩)
        (show (b.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr b.isLt⟩) h1
      exact hab (Fin.ext (by exact_mod_cast h2))
    have hcol_g : ∀ (a b : Fin n), a ≠ b →
        g.pos ∈ rayExtensionSeg poly (poly a) (poly a - poly b) →
        ∃ t : ℝ, 0 < t ∧ g.pos = poly a + t • (poly a - poly b) := by
      intro a b hab hg_seg
      rw [rayExtensionSeg_eq, segment_eq_image'] at hg_seg
      obtain ⟨s, hsI, hs_eq⟩ := hg_seg; dsimp only at hs_eq
      set t := s * rayExtent poly (poly a) (poly a - poly b)
      have hgt : g.pos = poly a + t • (poly a - poly b) := by
        rw [← hs_eq]; dsimp only [t]; module
      have ht_nn : 0 ≤ t := mul_nonneg hsI.1
        (le_rayExtent_of_sees hs (sub_ne_zero.mpr (hvert_ne a b hab)) le_rfl (by
          rw [zero_smul, add_zero, sees_iff, segment_same]
          exact singleton_subset_iff.mpr (vertex_mem_polyRegion poly a)))
      have ht_ne : t ≠ 0 := fun h0 => by
        rw [polyInterior_eq_sdiff hs] at hint
        exact hint.2 (by
          rw [hgt, h0, zero_smul, add_zero]
          exact mem_iUnion.mpr ⟨a, poly.apply_mem_edgeSet_self ℝ a⟩)
      exact ⟨t, lt_of_le_of_ne ht_nn ht_ne.symm, hgt⟩
    have hgr_eq : g.pos ∈ rayExtensionSeg poly (poly r) (poly r - poly u₁) := by
      rw [edgeExtensionSeg_eq] at hgr; cases dir <;> simpa [u₁] using hgr
    have hgr'_eq : g.pos ∈ rayExtensionSeg poly (poly r') (poly r' - poly u₂) := by
      rw [edgeExtensionSeg_eq] at hgr'; cases dir' <;> simpa [u₂] using hgr'
    obtain ⟨t₁, ht₁, hg₁⟩ := hcol_g r u₁ hne1 hgr_eq
    obtain ⟨t₂, ht₂, hg₂⟩ := hcol_g r' u₂ hne2 hgr'_eq
    have hcr0' : cross (poly r - poly u₁) (poly r' - poly u₂) = 0 := by
      cases dir <;> cases dir' <;> simpa [u₁, u₂] using hcr0
    -- All four vertices `r, u₁, r', u₂` lie on the same line through `g.pos`!
    have honline : ∀ z : ℂ, (∃ s : ℝ, z - g.pos = s • (poly r - poly u₁)) →
        orient (poly r) (poly u₁) z = 0 := fun z ⟨s, hz⟩ => by
      simp only [orient_eq_cross]
      have h1 : poly u₁ - poly r = -(poly r - poly u₁) := by abel
      have h2 : z - poly r = (s + t₁) • (poly r - poly u₁) := by
        have : z - poly r = (z - g.pos) + (g.pos - poly r) := by abel
        rw [this, hz, hg₁]; module
      rw [h1, h2, cross_neg_left, cross_smul_right, cross_self, mul_zero, neg_zero]
    obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hvert_ne r u₁ hne1)) hcr0'
    have hr'_line : orient (poly r) (poly u₁) (poly r') = 0 :=
      honline (poly r') ⟨-t₂ * lam, by
        have : poly r' - g.pos = (-t₂) • (poly r' - poly u₂) := by rw [hg₂]; module
        rw [this, hlam]; module⟩
    have hu₂_line : orient (poly r) (poly u₁) (poly u₂) = 0 :=
      honline (poly u₂) ⟨-(t₂ + 1) * lam, by
        have : poly u₂ - g.pos = (-(t₂ + 1)) • (poly r' - poly u₂) := by rw [hg₂]; module
        rw [this, hlam]; module⟩
    have hr'_mem : r' = r ∨ r' = u₁ := by
      by_contra hnot; push Not at hnot; exact hgp r u₁ r' hne1 hnot.2.symm hnot.1.symm hr'_line
    have hu₂_mem : u₂ = r ∨ u₂ = u₁ := by
      by_contra hnot; push Not at hnot; exact hgp r u₁ u₂ hne1 hnot.2.symm hnot.1.symm hu₂_line
    rcases hr'_mem with rfl | rfl
    · have hu2_eq : u₂ = u₁ := hu₂_mem.resolve_left hne2.symm
      have hprev_ne_next : prevVertex r' ≠ nextVertex r' := by
        intro heq
        have h3 : (3 : ℕ) ≤ n := by
          by_contra hlt3
          have hne0 := NeZero.ne n
          have hcases : n = 1 ∨ n = 2 := by omega
          rcases hcases with rfl | rfl
          · exact hs.hasNondegenerateEdges 0 rfl
          · have h1 : poly.boundaryParam (1 / 2 : ℝ) = poly.boundaryParam (3 / 2 : ℝ) := by
              rw [poly.boundaryParam_eq_edgePath 0 ⟨by norm_num, by norm_num⟩,
                poly.boundaryParam_eq_edgePath 1 ⟨by norm_num, by norm_num⟩]
              have hl0 := AffineMap.lineMap_apply_module (poly 0) (poly (nextVertex (0 : Fin 2)))
                (1 / 2 : ℝ)
              have hl1 := AffineMap.lineMap_apply_module (poly 1) (poly (nextVertex (1 : Fin 2)))
                (1 / 2 : ℝ)
              have h0 : ((ZMod.finEquiv 2).symm (0 : ZMod 2)) = (0 : Fin 2) := rfl
              have h1' : ((ZMod.finEquiv 2).symm (1 : ZMod 2)) = (1 : Fin 2) := rfl
              simp only [Int.cast_zero, sub_zero, Int.cast_one, h0, h1']; norm_num
              change poly.edgePath ℝ 0 (1 / 2) = poly.edgePath ℝ 1 (1 / 2)
              change poly.edgePath ℝ 0 (1 / 2) = _ at hl0
              change poly.edgePath ℝ 1 (1 / 2) = _ at hl1
              rw [hl0, hl1]
              have hn0 : nextVertex (0 : Fin 2) = 1 := rfl
              have hn1 : nextVertex (1 : Fin 2) = 0 := rfl
              rw [hn0, hn1]; module
            have heq' := hs.injOn_boundaryParam
              (show (1 / 2 : ℝ) ∈ Ico 0 ((2 : ℕ) : ℝ) by norm_num)
              (show (3 / 2 : ℝ) ∈ Ico 0 ((2 : ℕ) : ℝ) by norm_num) h1
            norm_num at heq'
        have h1 := zmod_finEquiv_nextVertex (prevVertex r')
        rw [nextVertex_prevVertex, heq, zmod_finEquiv_nextVertex] at h1
        have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h1
        have h2' : (2 : ℕ) % n = 0 := by
          have := congrArg ZMod.val h2; rw [ZMod.val_natCast, ZMod.val_zero] at this; exact this
        have : (2 : ℕ) % n = 2 := Nat.mod_eq_of_lt (by omega)
        omega
      have hdir_eq : dir' = dir := by
        dsimp only [u₁, u₂] at hu2_eq
        cases dir <;> cases dir'
        · rfl
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hu2_eq
          exact hprev_ne_next hu2_eq
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hu2_eq
          exact hprev_ne_next hu2_eq.symm
        · rfl
      subst hdir_eq; rfl
    · -- `r' = u₁`, `u₂ = r`: edge-extensions point in opposite directions from edge `(r, u₁)`.
      exfalso
      have hu2_eq : u₂ = r := hu₂_mem.resolve_right hne2.symm
      rw [hu2_eq] at hg₂
      have hdiff : (t₁ + t₂ + 1) • (poly r - poly u₁) = 0 := by
        have h1 : poly r + t₁ • (poly r - poly u₁) = poly u₁ + t₂ • (poly u₁ - poly r) :=
          hg₁.symm.trans hg₂
        have h2 : (poly r + t₁ • (poly r - poly u₁)) - (poly u₁ + t₂ • (poly u₁ - poly r)) =
            (t₁ + t₂ + 1) • (poly r - poly u₁) := by module
        rw [← h2, h1, sub_self]
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · linarith
      · have h1 : poly.boundaryParam (r.val : ℝ) = poly.boundaryParam (u₁.val : ℝ) := by
          rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact sub_eq_zero.mp h0
        have h2 := hs.injOn_boundaryParam
          (show (r.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r.isLt⟩)
          (show (u₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr u₁.isLt⟩) h1
        exact hne1 (Fin.ext (by exact_mod_cast h2))
  refine ⟨⟨(r, dir), ⟨href, hgr⟩, fun ⟨r', dir'⟩ ⟨hr', hg'⟩ => huniq r' dir' hr' hg'⟩, ?_⟩
  intro r' dir' hr' hg'
  have heq := huniq r' dir' hr' hg'
  have hr_eq : r' = r := congrArg Prod.fst heq
  have hd_eq : dir' = dir := congrArg Prod.snd heq
  subst hr_eq; subst hd_eq; exact harc

/-- Every guard `g = Γ.guards i` of `Γ*` has a canonical edge `e : Fin n` such that
`OnEdgeOrExtLine poly g.pos (poly (nextVertex e) - poly e)` and either `g.pos ∈ poly.edgeSet ℝ e`
or `g.pos ∈ polyInterior poly` lies on an edge-extension of `e` with `poly.edgeSet ℝ e ⊆ g.arc`. -/
theorem guard_canonical_edge {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    ∃ e : Fin n, OnEdgeOrExtLine poly (Γ.guards i).pos (poly (nextVertex e) - poly e) ∧
      ((Γ.guards i).pos ∈ poly.edgeSet ℝ e ∨
        ((Γ.guards i).pos ∈ polyInterior poly ∧
          ∃ (r : Fin n) (dir : Bool), IsReflexVertex poly r ∧
            (Γ.guards i).pos ∈ edgeExtensionSeg poly r dir ∧
            e = (if dir then prevVertex r else r) ∧
            poly.edgeSet ℝ e ⊆ (Γ.guards i).arc)) := by
  set g := Γ.guards i
  by_cases hbd : g.pos ∈ poly.boundary ℝ
  · obtain ⟨e, he⟩ := mem_iUnion.mp hbd
    exact ⟨e, Or.inl ⟨e, he, cross_self _⟩, Or.inl he⟩
  · have hint : g.pos ∈ polyInterior poly := by
      rw [polyInterior_eq_sdiff hs]; exact ⟨g.pos_mem, hbd⟩
    obtain ⟨r, dir, href, hgr, harc, _⟩ :=
      edge_lemma_unconditional hs hccw hnotStar hmax hnoQ i hint
    set e := if dir then prevVertex r else r
    have hde_par : cross (poly (nextVertex e) - poly e)
        (poly r - if dir then poly (prevVertex r) else poly (nextVertex r)) = 0 := by
      cases dir with
      | true =>
        simp only [↓reduceIte, e, nextVertex_prevVertex]; exact cross_self _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, e]
        have : poly r - poly (nextVertex r) = -(poly (nextVertex r) - poly r) := by abel
        rw [this, cross_neg_right, cross_self, neg_zero]
    have hline : OnEdgeOrExtLine poly g.pos (poly (nextVertex e) - poly e) := by
      right
      refine ⟨edgeExtensionSeg poly r dir,
        mem_allExtensions_iff.mpr (Or.inl ⟨r, dir, href, rfl⟩), hgr, fun z hz => ?_⟩
      rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr hz
      obtain ⟨tg, _, htg⟩ := hgr; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
      set d' := poly r - if dir then poly (prevVertex r) else poly (nextVertex r)
      have hzg : z - g.pos = ((tz - tg) * rayExtent poly (poly r) d') • d' := by
        rw [← htz, ← htg]; module
      rw [hzg, cross_smul_right, hde_par, mul_zero]
    exact ⟨e, hline, Or.inr ⟨hint, r, dir, href, hgr, rfl, harc⟩⟩

/-! ### Lemma 8 (`no_vertex_extension`) -/

/-- Unconditional form of **Lemma 8** (`main.tex:476-479`): no guard `g ∈ Γ*` lies on any
vertex-extension transverse to a supporting edge/extension line through `g.pos`. -/
theorem no_vertex_extension_transverse {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) {d : ℂ} (hline : OnEdgeOrExtLine poly (Γ.guards i).pos d)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (hr₁ : IsReflexVertex poly r₁) (hr₂ : IsReflexVertex poly r₂)
    (hvis : Sees poly (poly r₁) (poly r₂))
    (htrans : cross d (poly r₂ - poly r₁) ≠ 0) :
    (Γ.guards i).pos ∉ vertexExtensionSeg poly r₁ r₂ := by
  intro hmem
  have hline_v : OnEdgeOrExtLine poly (Γ.guards i).pos (poly r₂ - poly r₁) := by
    right
    refine ⟨vertexExtensionSeg poly r₁ r₂,
      mem_allExtensions_iff.mpr (Or.inr ⟨r₁, r₂, hne, hr₁, hr₂, hvis, rfl⟩), hmem, fun z hz => ?_⟩
    rw [vertexExtensionSeg_eq, segment_eq_image'] at hmem hz
    obtain ⟨tg, _, htg⟩ := hmem; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
    set dv := poly r₂ - poly r₁
    have hzg : z - (Γ.guards i).pos = ((tz - tg) *
        (1 + rayExtent poly (poly r₂) dv + rayExtent poly (poly r₁) (-dv))) • dv := by
      rw [← htz, ← htg]; dsimp only [dv]; module
    rw [hzg, cross_smul_right, cross_self, mul_zero]
  exact hnoQ m Γ hopt i (mem_candidateSetQ_of_transverse_lines hs hline hline_v htrans)

/-- **Lemma 8** (`no-vertex-extension`, `main.tex:476-479`) under general position (no three
collinear polygon vertices) for non-adjacent reflex pairs `r₁, r₂`: no guard `g ∈ Γ*` lies on
`vertexExtensionSeg poly r₁ r₂`. -/
theorem no_vertex_extension {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    (hgp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → orient (poly i) (poly j) (poly k) ≠ 0)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hna1 : r₂ ≠ nextVertex r₁) (hna2 : r₁ ≠ nextVertex r₂)
    (hr₁ : IsReflexVertex poly r₁) (hr₂ : IsReflexVertex poly r₂)
    (hvis : Sees poly (poly r₁) (poly r₂)) :
    (Γ.guards i).pos ∉ vertexExtensionSeg poly r₁ r₂ := by
  intro hmem
  obtain ⟨e, hline_e, hedge_e⟩ := guard_canonical_edge hs hccw hnotStar hmax hnoQ i
  refine no_vertex_extension_transverse hs hmax.isOptimal hnoQ i hline_e hne hr₁ hr₂ hvis ?_ hmem
  intro hcr0
  -- Both `e` (vertices `e, nextVertex e`) and `r₁, r₂` lie on the same line through `g.pos`!
  set g := Γ.guards i
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hde_ne hcr0
  have hg_on_e : cross de (g.pos - poly e) = 0 := by
    rcases hedge_e with hge | ⟨_, r, dir, _, hgr, he_eq, _⟩
    · exact edgeSet_on_line e (poly.apply_mem_edgeSet_self ℝ e) g.pos hge
    · rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr
      obtain ⟨s, _, hs_eq⟩ := hgr; dsimp only at hs_eq
      cases dir with
      | true =>
        simp only [↓reduceIte] at he_eq hs_eq
        have he_next : nextVertex e = r := by rw [he_eq, nextVertex_prevVertex]
        have hsub : g.pos - poly e = (1 + s * rayExtent poly (poly r) de) • de := by
          rw [← hs_eq, ← he_eq, ← he_next]; dsimp only [de]; module
        rw [hsub, cross_smul_right, cross_self, mul_zero]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hs_eq
        have hsub : g.pos - poly e = (-(s * rayExtent poly (poly e) (-de))) • de := by
          rw [← hs_eq, ← he_eq]
          have : poly e - poly (nextVertex e) = -de := by dsimp only [de]; abel
          rw [this]; module
        rw [hsub, cross_smul_right, cross_self, mul_zero]
  have hg_on_v : cross de (g.pos - poly r₁) = 0 := by
    rw [vertexExtensionSeg_eq, segment_eq_image'] at hmem
    obtain ⟨s, _, hs_eq⟩ := hmem; dsimp only at hs_eq
    set dv := poly r₂ - poly r₁
    have hsub : g.pos - poly r₁ =
        (s * (1 + rayExtent poly (poly r₂) dv + rayExtent poly (poly r₁) (-dv)) -
          rayExtent poly (poly r₁) (-dv)) • dv := by
      rw [← hs_eq]; dsimp only [dv]; module
    rw [hsub, hlam, smul_smul, cross_smul_right, cross_self, mul_zero]
  have hor1 : orient (poly e) (poly (nextVertex e)) (poly r₁) = 0 := by
    simp only [orient_eq_cross]
    have hsub : poly r₁ - poly e = (g.pos - poly e) - (g.pos - poly r₁) := by abel
    rw [hsub, cross_sub_right, hg_on_e, hg_on_v, sub_zero]
  have hor2 : orient (poly e) (poly (nextVertex e)) (poly r₂) = 0 := by
    simp only [orient_eq_cross]
    have hsub : poly r₂ - poly e = (poly r₁ - poly e) + (poly r₂ - poly r₁) := by abel
    rw [hsub, cross_add_right, hcr0, add_zero]; exact hor1
  have he_ne : e ≠ nextVertex e := fun h => hs.hasNondegenerateEdges e (congrArg poly h)
  have hr1_in : r₁ = e ∨ r₁ = nextVertex e := by
    by_contra hnot; push Not at hnot
    exact hgp e (nextVertex e) r₁ he_ne hnot.2.symm hnot.1.symm hor1
  have hr2_in : r₂ = e ∨ r₂ = nextVertex e := by
    by_contra hnot; push Not at hnot
    exact hgp e (nextVertex e) r₂ he_ne hnot.2.symm hnot.1.symm hor2
  rcases hr1_in with rfl | rfl <;> rcases hr2_in with h2 | h2
  · exact hne h2.symm
  · exact hna1 h2
  · exact hna2 (by rw [h2])
  · exact hne h2.symm

/-! ### Lemma 9 (`reflex_inside_lemma`) -/

/-- **Lemma 9** (`reflex-inside-lemma`, `main.tex:511-514`, unconditional): for every guard
`g = Γ.guards i` of `Γ*`, each boundary ray of `w(g)` contains a unique reflex vertex of `poly`,
lying strictly inside the open segment from `g.pos` to the arc endpoint, and both edges incident
to that reflex vertex lie strictly outside `w(g)`. -/
theorem reflex_inside_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    ((∃! r₁ : Fin n, IsReflexVertex poly r₁ ∧
        poly r₁ ∈ segment ℝ (Γ.guards i).pos (Γ.guards i).firstEndpoint) ∧
      ∀ r₁ : Fin n, IsReflexVertex poly r₁ →
        poly r₁ ∈ segment ℝ (Γ.guards i).pos (Γ.guards i).firstEndpoint →
        poly r₁ ∈ openSegment ℝ (Γ.guards i).pos (Γ.guards i).firstEndpoint ∧
          cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos)
            (poly (prevVertex r₁) - poly r₁) < 0 ∧
          cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos)
            (poly (nextVertex r₁) - poly r₁) < 0) ∧
    ((∃! r₂ : Fin n, IsReflexVertex poly r₂ ∧
        poly r₂ ∈ segment ℝ (Γ.guards i).pos (Γ.guards i).lastEndpoint) ∧
      ∀ r₂ : Fin n, IsReflexVertex poly r₂ →
        poly r₂ ∈ segment ℝ (Γ.guards i).pos (Γ.guards i).lastEndpoint →
        poly r₂ ∈ openSegment ℝ (Γ.guards i).pos (Γ.guards i).lastEndpoint ∧
          0 < cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos)
            (poly (prevVertex r₂) - poly r₂) ∧
          0 < cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos)
            (poly (nextVertex r₂) - poly r₂)) := by
  set g := Γ.guards i
  obtain ⟨_, hnv, hf_ne, hl_ne, hlt, _⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  obtain ⟨e, hline_e, _⟩ := guard_canonical_edge hs hccw hnotStar hmax hnoQ i
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hneg_e : OnEdgeOrExtLine poly g.pos (-de) := by
    rcases hline_e with ⟨k, hgk, hcr⟩ | ⟨S, hS, hgS, hlS⟩
    · exact Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩
    · exact Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hl_ne
  have hnot_u : ¬ OnEdgeOrExtLine poly g.pos u := fun hlin =>
    (ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hu_ne hlin).1 (cross_self u)
  have hnot_v : ¬ OnEdgeOrExtLine poly g.pos v := fun hlin =>
    (ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hv_ne hlin).2 (cross_self v)
  obtain ⟨⟨_, r₁₀, hr₁₀, _, hr₁₀_seg, _⟩, ⟨_, r₂₀, hr₂₀, _, hr₂₀_seg, _⟩⟩ :=
    on_ray_lemma hs hccw hnotStar g (hmax.isMaximal i)
  have hsees_fe : Sees poly g.pos g.firstEndpoint :=
    ContiguousGuard.firstEndpoint_eq g ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩
  have hsees_le : Sees poly g.pos g.lastEndpoint :=
    ContiguousGuard.lastEndpoint_eq g ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩
  constructor
  · -- First endpoint ray.
    refine ⟨⟨r₁₀, ⟨hr₁₀, hr₁₀_seg⟩, fun r' ⟨hr', hr'_seg⟩ => ?_⟩, fun r₁ hr₁ hr₁_seg => ?_⟩
    · by_contra hne
      exact hnot_u (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_fe hne hr' hr₁₀ hr'_seg
        hr₁₀_seg)
    · have hne_fe : g.firstEndpoint ≠ poly r₁ := fun heq => by
        rcases le_or_gt (cross v de) 0 with hle | hgt
        · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
            hde_ne hline_e (Or.inr ⟨r₁, hr₁, heq⟩) (Or.inl hle)
        · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
            (neg_ne_zero.mpr hde_ne) hneg_e (Or.inr ⟨r₁, hr₁, heq⟩)
            (Or.inl (by rw [cross_neg_right]; linarith))
      have hr₁_open : poly r₁ ∈ openSegment ℝ g.pos g.firstEndpoint := by
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hr₁_seg
        refine ⟨a, b, lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_, hab, hcomb⟩
        · have hb1 : b = 1 := by linarith
          rw [← h0, hb1, zero_smul, one_smul, zero_add] at hcomb
          exact hne_fe hcomb
        · have ha1 : a = 1 := by linarith
          rw [← h0, ha1, zero_smul, one_smul, add_zero] at hcomb
          exact hnv r₁ hcomb
      have hside := endpoint_reflex_side_first hs hccw hnv hlt g.covers
        (by rw [← ContiguousGuard.firstEndpoint_eq g]; exact hf_ne.symm) hr₁
        (by rw [← ContiguousGuard.firstEndpoint_eq g]; exact hr₁_open)
      rw [← ContiguousGuard.firstEndpoint_eq g] at hside
      obtain ⟨h1, h2⟩ := hside.resolve_left hnot_u
      have hsees_r1 : Sees poly g.pos (poly r₁) :=
        sees_iff.mpr (((convex_segment g.pos g.firstEndpoint).segment_subset
          (left_mem_segment ℝ _ _) hr₁_seg).trans hsees_fe.segment_subset)
      have hray_r1 : ∃ α : ℝ, 0 < α ∧ poly r₁ - g.pos = α • u := by
        obtain ⟨a, b, _, hb, hab, hcomb⟩ := hr₁_open
        exact ⟨b, hb, by
          rw [← hcomb, show a = 1 - b by linarith]; dsimp only [u]; module⟩
      have hne_prev := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_u hr₁ hsees_r1 hray_r1 true
      have hne_next := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_u hr₁ hsees_r1 hray_r1 false
      simp only [↓reduceIte, Bool.false_eq_true] at hne_prev hne_next
      exact ⟨hr₁_open, lt_of_le_of_ne h1 hne_prev, lt_of_le_of_ne h2 hne_next⟩
  · -- Last endpoint ray.
    refine ⟨⟨r₂₀, ⟨hr₂₀, hr₂₀_seg⟩, fun r' ⟨hr', hr'_seg⟩ => ?_⟩, fun r₂ hr₂ hr₂_seg => ?_⟩
    · by_contra hne
      exact hnot_v (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_le hne hr' hr₂₀ hr'_seg
        hr₂₀_seg)
    · have hne_le : g.lastEndpoint ≠ poly r₂ := fun heq => by
        rcases le_or_gt 0 (cross u de) with hge | hlt'
        · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
            hde_ne hline_e (Or.inl hge) (Or.inr ⟨r₂, hr₂, heq⟩)
        · exact slide_contradiction_of_unblocked_endpoints hs hccw hmax.isOptimal hnoQ i hlt
            (neg_ne_zero.mpr hde_ne) hneg_e (Or.inl (by rw [cross_neg_right]; linarith))
            (Or.inr ⟨r₂, hr₂, heq⟩)
      have hr₂_open : poly r₂ ∈ openSegment ℝ g.pos g.lastEndpoint := by
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hr₂_seg
        refine ⟨a, b, lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_, hab, hcomb⟩
        · have hb1 : b = 1 := by linarith
          rw [← h0, hb1, zero_smul, one_smul, zero_add] at hcomb
          exact hne_le hcomb
        · have ha1 : a = 1 := by linarith
          rw [← h0, ha1, zero_smul, one_smul, add_zero] at hcomb
          exact hnv r₂ hcomb
      have hside := endpoint_reflex_side_last hs hccw hnv hlt g.covers
        (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hl_ne.symm) hr₂
        (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hr₂_open)
      rw [← ContiguousGuard.lastEndpoint_eq g] at hside
      obtain ⟨h1, h2⟩ := hside.resolve_left hnot_v
      have hsees_r2 : Sees poly g.pos (poly r₂) :=
        sees_iff.mpr (((convex_segment g.pos g.lastEndpoint).segment_subset
          (left_mem_segment ℝ _ _) hr₂_seg).trans hsees_le.segment_subset)
      have hray_r2 : ∃ α : ℝ, 0 < α ∧ poly r₂ - g.pos = α • v := by
        obtain ⟨a, b, _, hb, hab, hcomb⟩ := hr₂_open
        exact ⟨b, hb, by
          rw [← hcomb, show a = 1 - b by linarith]; dsimp only [v]; module⟩
      have hne_prev := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_v hr₂ hsees_r2 hray_r2 true
      have hne_next := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_v hr₂ hsees_r2 hray_r2 false
      simp only [↓reduceIte, Bool.false_eq_true] at hne_prev hne_next
      exact ⟨hr₂_open, lt_of_le_of_ne h1 hne_prev.symm, lt_of_le_of_ne h2 hne_next.symm⟩

/-! ### Helper: strict-angle contradiction from an interior line direction `d` -/

private theorem interior_line_direction_contradiction {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hint : (Γ.guards i).pos ∈ polyInterior poly)
    {d : ℂ} (hd_ne : d ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos d)
    (hcu : 0 < cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) d)
    (hcv : cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) d < 0) :
    False := by
  set g := Γ.guards i
  obtain ⟨hnotQ, hnv, hf_ne, hl_ne, _, _⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  obtain ⟨hga_eq, hcov_pos, hcov_lt⟩ :=
    guardAngle_eq_coveringAngle_bounds hs hccw hnotStar hmax hnoQ i
  obtain ⟨⟨_, hrf⟩, ⟨_, hrl⟩⟩ := reflex_inside_lemma hs hccw hnotStar hmax hnoQ i
  have hg_int' := hint; rw [polyInterior_eq] at hg_int'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g.pos hg_int'
  set τ₀ := ρ / (2 * ‖d‖)
  have hτ₀ : 0 < τ₀ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne))
  have hray_int : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d ∈ polyInterior poly := fun τ hτ => by
    rw [polyInterior_eq]
    refine hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hτ.1]
      have h1 := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg d)
      have h2 : τ₀ * ‖d‖ = ρ / 2 := by
        dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hd_ne).ne']
      linarith)
  have hray_reg : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d ∈ polyRegion poly := fun τ hτ => by
    have h := hray_int τ hτ; rw [polyInterior_eq_sdiff hs] at h; exact h.1
  obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hτ₁_sees⟩ :=
    eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hnv hτ₀ hray_reg
      ((arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam)
      (guard_sees_arcParamCheckpoints g)
      (fun x hx hgx hcr r href hr => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have htI := arcParamCheckpoints_subset_Icc g.param_le t ht
        rcases eq_or_lt_of_le htI.1 with rfl | hgt_a
        · rw [← ContiguousGuard.firstEndpoint_eq g] at hr ⊢
          obtain ⟨_, h1, h2⟩ := hrf r href (openSegment_subset_segment ℝ _ _ hr)
          exact ⟨mul_nonpos_of_nonneg_of_nonpos hcu.le h1.le,
            mul_nonpos_of_nonneg_of_nonpos hcu.le h2.le⟩
        rcases eq_or_lt_of_le htI.2 with rfl | hlt_b
        · rw [← ContiguousGuard.lastEndpoint_eq g] at hr ⊢
          obtain ⟨_, h1, h2⟩ := hrl r href (openSegment_subset_segment ℝ _ _ hr)
          exact ⟨mul_nonpos_of_nonpos_of_nonneg hcv.le h1.le,
            mul_nonpos_of_nonpos_of_nonneg hcv.le h2.le⟩
        · exfalso
          set δ := min (t - g.startParam) (g.endParam - t)
          have hcov_int : ∀ s ∈ Ioo (t - δ) (t + δ), Sees poly g.pos (poly.boundaryParam s) :=
            fun s hs' => g.covers s
              ⟨by linarith [hs'.1, min_le_left (t - g.startParam) (g.endParam - t)],
               by linarith [hs'.2, min_le_right (t - g.startParam) (g.endParam - t)]⟩
          have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw hnv
            (lt_min (by linarith) (by linarith)) hcov_int hgx href hr
          exact hnotQ (mem_candidateSetQ_of_transverse_lines hs hline2 hline hcr))
  have hderiv : 0 < cross (g.firstEndpoint - g.pos) d / Complex.normSq (g.firstEndpoint - g.pos) -
      cross (g.lastEndpoint - g.pos) d / Complex.normSq (g.lastEndpoint - g.pos) :=
    sub_pos.mpr (lt_trans
      (div_neg_of_neg_of_pos hcv (Complex.normSq_pos.mpr (sub_ne_zero.mpr hl_ne)))
      (div_pos hcu (Complex.normSq_pos.mpr (sub_ne_zero.mpr hf_ne))))
  refine guardAngle_strict_increase_contradiction hmax i (hga_eq ▸ hcov_pos) (hga_eq ▸ hcov_lt)
    hf_ne hl_ne hderiv ⟨τ₁, hτ₁_pos, fun τ hτ => ⟨?_, ?_⟩⟩
  · exact (mem_coveringRegion_arc_iff_arcParamCheckpoints g).mpr
      ⟨hray_reg τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩, fun t ht =>
        hτ₁_sees τ ⟨hτ.1.le, hτ.2.le⟩ (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)⟩
  · intro hmem
    have hbd : g.pos + τ • d ∈ poly.boundary ℝ := by
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hmem
      obtain ⟨t, _, ht⟩ := hmem; exact ht ▸ poly.boundaryParam_mem_boundary t
    have hint_τ := hray_int τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩
    rw [polyInterior_eq_sdiff hs] at hint_τ; exact hint_τ.2 hbd

/-! ### Lemma 10 (`angle_lemma`) and Lemma 11 (`edge_out_lemma`) -/

/-- Strong form of **Lemma 10** (`angle-lemma`, `main.tex:534-537`, unconditional): every guard
`g ∈ Γ*` satisfies `Real.pi < g.coveringAngle`, and every boundary guard lies inside `g.arc`. -/
theorem angle_lemma_strict {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    Real.pi < (Γ.guards i).coveringAngle ∧
      ((Γ.guards i).pos ∈ poly.boundary ℝ → (Γ.guards i).pos ∈ (Γ.guards i).arc) := by
  set g := Γ.guards i
  obtain ⟨hnotQ, hnv, hf_ne, hl_ne, _, hspan⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  obtain ⟨hga_eq, hcov_pos, hcov_lt⟩ :=
    guardAngle_eq_coveringAngle_bounds hs hccw hnotStar hmax hnoQ i
  obtain ⟨⟨_, hrf⟩, ⟨_, hrl⟩⟩ := reflex_inside_lemma hs hccw hnotStar hmax hnoQ i
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hl_ne
  by_cases hbd : g.pos ∈ poly.boundary ℝ
  · obtain ⟨e, hge⟩ := mem_iUnion.mp hbd
    set de := poly (nextVertex e) - poly e
    have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    have hline_e : OnEdgeOrExtLine poly g.pos de := Or.inl ⟨e, hge, cross_self _⟩
    have hnc_e := ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hde_ne hline_e
    rw [Polygon.edgeSet_eq_image_edgePath] at hge
    obtain ⟨sg, hsgI, hsg⟩ := hge
    have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
      hnv e (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
    have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
      hnv (nextVertex e) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
    have hcu_pos : 0 < cross de u := by
      have hnn := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
        (hsg ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩)
      rw [hsg, ← ContiguousGuard.firstEndpoint_eq g] at hnn
      exact lt_of_le_of_ne hnn (fun h0 => hnc_e.1 (by rw [cross_antisymm, ← h0, neg_zero]))
    have hcv_pos : 0 < cross de v := by
      have hnn := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
        (hsg ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩)
      rw [hsg, ← ContiguousGuard.lastEndpoint_eq g] at hnn
      exact lt_of_le_of_ne hnn (fun h0 => hnc_e.2 (by rw [cross_antisymm, ← h0, neg_zero]))
    have hpos_in_arc : g.pos ∈ g.arc := by
      by_contra hnot_in
      have hp_not : ∀ t ∈ Icc g.startParam g.endParam, poly.boundaryParam t ≠ g.pos :=
        fun t ht heq => hnot_in (by
          rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht, heq⟩)
      -- Lift `arcWindAngle` via `w(t) = -I * ((bp t - g.pos) / de) ∈ Complex.slitPlane`!
      let wfun : ℝ → ℂ := fun t => -Complex.I * ((poly.boundaryParam t - g.pos) / de)
      have hw_re_nn : ∀ t ∈ Icc g.startParam g.endParam, 0 ≤ (wfun t).re := fun t ht => by
        dsimp only [wfun]
        have him : ((poly.boundaryParam t - g.pos) / de).im =
            cross de (poly.boundaryParam t - g.pos) / Complex.normSq de := by
          rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
          simp only [cross_eq_re_im]; ring
        have hre_eq : (-Complex.I * ((poly.boundaryParam t - g.pos) / de)).re =
            ((poly.boundaryParam t - g.pos) / de).im := by
          simp [Complex.mul_re]
        rw [hre_eq, him]
        have hnn := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
          (hsg ▸ g.covers t ht)
        rw [hsg] at hnn; exact div_nonneg hnn (Complex.normSq_nonneg de)
      have hw_slit : ∀ t ∈ Icc g.startParam g.endParam, wfun t ∈ Complex.slitPlane := fun t ht => by
        have hne : wfun t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (div_ne_zero (sub_ne_zero.mpr (hp_not t ht)) hde_ne)
        rcases eq_or_lt_of_le (hw_re_nn t ht) with h0 | hpos
        · exact Or.inr (fun him => hne (Complex.ext h0.symm him))
        · exact Or.inl hpos
      have hcont_w : ContinuousOn wfun (Icc g.startParam g.endParam) := by
        have hbp_c : Continuous poly.boundaryParam := poly.continuous_boundaryParam
        exact (continuous_const.mul ((hbp_c.sub continuous_const).div_const de)).continuousOn
      have hcont_arg0 : ContinuousOn (fun t => (wfun t).arg) (Icc g.startParam g.endParam) :=
        fun t ht => (Complex.continuousAt_arg (hw_slit t ht)).continuousWithinAt.comp
          (hcont_w t ht) (mapsTo_univ _ _)
      have hcont_arg : ContinuousOn (fun t => (wfun t).arg - (wfun g.startParam).arg)
          (Icc g.startParam g.endParam) := hcont_arg0.sub continuousOn_const
      have hcont_wind : ContinuousOn (fun t => arcWindAngle poly g.pos g.startParam t)
          (Icc g.startParam g.endParam) :=
        continuousOn_arcWindAngle hs hccw g.covers hp_not
      have hdiff_coe : ∀ t ∈ Icc g.startParam g.endParam,
          (((wfun t).arg - (wfun g.startParam).arg -
            arcWindAngle poly g.pos g.startParam t : ℝ) : Real.Angle) = 0 := by
        intro t ht
        have hcoe := arcWindAngle_coe_angle hs hccw ht.1
          (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
          (fun s hs' => hp_not s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
        have hdiv_eq : wfun t / wfun g.startParam =
            (poly.boundaryParam t - g.pos) / (poly.boundaryParam g.startParam - g.pos) := by
          dsimp only [wfun]
          have h1 : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
          field_simp [h1, hde_ne]
        have harg_div : (((wfun t).arg - (wfun g.startParam).arg : ℝ) : Real.Angle) =
            (((wfun t / wfun g.startParam).arg : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_sub, ← Complex.arg_div_coe_angle
            (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
              (div_ne_zero (sub_ne_zero.mpr (hp_not t ht)) hde_ne))
            (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
              (div_ne_zero (sub_ne_zero.mpr (hp_not g.startParam ⟨le_rfl, g.param_le⟩)) hde_ne))]
        rw [Real.Angle.coe_sub, harg_div, hdiv_eq, ← hcoe, sub_self]
      -- Continuous `diff` taking values in `2πℤ` and `0` at `g.startParam` must be identically `0`.
      let diff : ℝ → ℝ := fun t =>
        (wfun t).arg - (wfun g.startParam).arg - arcWindAngle poly g.pos g.startParam t
      have hdiff_cont : ContinuousOn diff (Icc g.startParam g.endParam) :=
        hcont_arg.sub hcont_wind
      have hdiff_zero : ∀ t ∈ Icc g.startParam g.endParam, diff t = 0 := by
        have hdiff_a : diff g.startParam = 0 := by
          dsimp only [diff]
          have hwa0 : arcWindAngle poly g.pos g.startParam g.startParam = 0 := by
            have := arcWindAngle_add hs hccw le_rfl g.param_le g.covers hp_not; linarith
          rw [sub_self, hwa0, sub_zero]
        have hsub : diff '' Icc g.startParam g.endParam ⊆ {y : ℝ | ∃ k : ℤ, y =
          k * (2 * Real.pi)} := by
          rintro _ ⟨t, ht, rfl⟩
          obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp (hdiff_coe t ht)
          rw [zsmul_eq_mul] at hk; exact ⟨k, hk.symm⟩
        intro t ht
        by_contra hne0
        have hlt_or : diff t < 0 ∨ 0 < diff t := lt_or_gt_of_ne hne0
        rcases hlt_or with hneg | hpos
        · have hmem : -Real.pi ∈ Icc (diff t) (diff g.startParam) := by
            obtain ⟨k, hk⟩ := hsub ⟨t, ht, rfl⟩
            have hk_neg : k ≤ -1 := by
              have : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
              have : k < 0 := by exact_mod_cast this
              omega
            have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
            rw [hdiff_a]; exact ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          obtain ⟨s, hsI, hs_eq⟩ := intermediate_value_Icc' ht.1
            (hdiff_cont.mono (Icc_subset_Icc_right ht.2)) hmem
          obtain ⟨k, hk⟩ := hsub ⟨s, ⟨hsI.1, le_trans hsI.2 ht.2⟩, rfl⟩
          have h1 : (k : ℝ) * (2 * Real.pi) = -Real.pi := by linarith
          have h2 : (2 * k : ℤ) = -1 := by
            have : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by
              push_cast; nlinarith [Real.pi_pos]
            exact_mod_cast this
          omega
        · have hmem : Real.pi ∈ Icc (diff g.startParam) (diff t) := by
            obtain ⟨k, hk⟩ := hsub ⟨t, ht, rfl⟩
            have hk_pos : 1 ≤ k := by
              have : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
              have : 0 < k := by exact_mod_cast this
              omega
            have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            rw [hdiff_a]; exact ⟨Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
          obtain ⟨s, hsI, hs_eq⟩ := intermediate_value_Icc ht.1
            (hdiff_cont.mono (Icc_subset_Icc_right ht.2)) hmem
          obtain ⟨k, hk⟩ := hsub ⟨s, ⟨hsI.1, le_trans hsI.2 ht.2⟩, rfl⟩
          have h1 : (k : ℝ) * (2 * Real.pi) = Real.pi := by linarith
          have h2 : (2 * k : ℤ) = 1 := by
            have : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by
              push_cast; nlinarith [Real.pi_pos]
            exact_mod_cast this
          omega
      have hre_w : ∀ t ∈ Icc g.startParam g.endParam,
          (wfun t).re = cross de (poly.boundaryParam t - g.pos) / Complex.normSq de := fun t _ => by
        dsimp only [wfun]
        have hre_eq : (-Complex.I * ((poly.boundaryParam t - g.pos) / de)).re =
            ((poly.boundaryParam t - g.pos) / de).im := by simp [Complex.mul_re]
        rw [hre_eq, div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [cross_eq_re_im]; ring
      have hwa_re : 0 < (wfun g.startParam).re := by
        rw [hre_w _ ⟨le_rfl, g.param_le⟩, ← ContiguousGuard.firstEndpoint_eq g]
        exact div_pos hcu_pos (Complex.normSq_pos.mpr hde_ne)
      have hwb_re : 0 < (wfun g.endParam).re := by
        rw [hre_w _ ⟨g.param_le, le_rfl⟩, ← ContiguousGuard.lastEndpoint_eq g]
        exact div_pos hcv_pos (Complex.normSq_pos.mpr hde_ne)
      have hwa_bd : |((wfun g.startParam).arg)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwa_re)
      have hwb_bd : |((wfun g.endParam).arg)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwb_re)
      have hall_strict : ∀ t ∈ Icc g.startParam g.endParam,
          0 < cross de (poly.boundaryParam t - g.pos) := by
        intro t ht
        have h1 : 0 ≤ arcWindAngle poly g.pos g.startParam t :=
          arcWindAngle_nonneg hs hccw
            (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
            (fun s hs' => hp_not s ⟨hs'.1, le_trans hs'.2 ht.2⟩)
        have h2 : 0 ≤ arcWindAngle poly g.pos t g.endParam :=
          arcWindAngle_nonneg hs hccw
            (fun s hs' => g.covers s ⟨le_trans ht.1 hs'.1, hs'.2⟩)
            (fun s hs' => hp_not s ⟨le_trans ht.1 hs'.1, hs'.2⟩)
        have hadd := arcWindAngle_add hs hccw ht.1 ht.2 g.covers hp_not
        have hdt := hdiff_zero t ht; have hdb := hdiff_zero g.endParam ⟨g.param_le, le_rfl⟩
        dsimp only [diff] at hdt hdb
        have hlo : (wfun g.startParam).arg ≤ (wfun t).arg := by linarith
        have hhi : (wfun t).arg ≤ (wfun g.endParam).arg := by linarith
        have hwt_abs : |(wfun t).arg| < Real.pi / 2 := by
          rw [abs_lt] at hwa_bd hwb_bd ⊢; exact ⟨by linarith, by linarith⟩
        have hwt_ne : wfun t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (div_ne_zero (sub_ne_zero.mpr (hp_not t ht)) hde_ne)
        have hwt_re : 0 < (wfun t).re :=
          (Complex.abs_arg_lt_pi_div_two_iff.mp hwt_abs).resolve_right hwt_ne
        rw [hre_w t ht] at hwt_re
        exact (div_pos_iff.mp hwt_re).elim (fun h => h.1)
          (fun h => absurd (Complex.normSq_pos.mpr hde_ne) (not_lt.mpr h.2.le))
      have hcov_lt_pi : g.coveringAngle < Real.pi := by
        have hdb := hdiff_zero g.endParam ⟨g.param_le, le_rfl⟩
        dsimp only [diff] at hdb
        have hwind_eq : arcWindAngle poly g.pos g.startParam g.endParam = g.coveringAngle := by
          rw [← hga_eq, guardAngle_eq_arcWindAngle hs hccw g hspan hp_not]
        rw [abs_lt] at hwa_bd hwb_bd; linarith
      have hcr_uv_pos : 0 < cross u v := by
        have him : (v / u).im = cross u v / Complex.normSq u := by
          rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
          simp only [cross_eq_re_im]; ring
        have harg_pos : 0 < (v / u).arg ∧ (v / u).arg < Real.pi := by
          rw [ContiguousGuard.coveringAngle_eq, ccwAngle0_eq] at hcov_pos hcov_lt_pi
          split_ifs at hcov_pos hcov_lt_pi with h
          · exact ⟨hcov_pos, hcov_lt_pi⟩
          · linarith [Complex.neg_pi_lt_arg (v / u)]
        have him_pos : 0 < (v / u).im := im_pos_iff_arg_mem_Ioo.mpr harg_pos
        rw [him] at him_pos
        exact (div_pos_iff.mp him_pos).elim (fun h => h.1)
          (fun h => absurd (Complex.normSq_pos.mpr hu_ne) (not_lt.mpr h.2.le))
      set d := (‖v‖ : ℝ) • u + (‖u‖ : ℝ) • v
      have hcu_d : 0 < cross u d := by
        dsimp only [d]; rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self,
          mul_zero, zero_add]
        exact mul_pos (norm_pos_iff.mpr hu_ne) hcr_uv_pos
      have hcv_d : cross v d < 0 := by
        dsimp only [d]; rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self,
          mul_zero, add_zero, cross_antisymm v u]
        have := norm_pos_iff.mpr hv_ne; nlinarith
      have hde_d : 0 < cross de d := by
        dsimp only [d]; rw [cross_add_right, cross_smul_right, cross_smul_right]
        exact add_pos (mul_pos (norm_pos_iff.mpr hv_ne) hcu_pos)
          (mul_pos (norm_pos_iff.mpr hu_ne) hcv_pos)
      have hd_ne : d ≠ 0 := fun h => by rw [h, cross_zero_right] at hcu_d; linarith
      obtain ⟨ρ, hρ, hhalf, _⟩ := exists_ball_edge_halfdisks hs hccw e (t := (e.val : ℝ) + sg)
        ⟨by linarith, by linarith⟩
      have hbp_g : poly.boundaryParam ((e.val : ℝ) + sg) = g.pos :=
        (poly.boundaryParam_natCast_add e hsgI).trans hsg
      set τ₀ := ρ / (2 * ‖d‖)
      have hτ₀ : 0 < τ₀ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne))
      have hray_int : ∀ τ ∈ Ioo (0 : ℝ) τ₀, g.pos + τ • d ∈ polyInterior poly := fun τ hτ => by
        refine hhalf ⟨?_, ?_⟩
        · rw [hbp_g, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hτ.1]
          have h1 := mul_le_mul_of_nonneg_right hτ.2.le (norm_nonneg d)
          have h2 : τ₀ * ‖d‖ = ρ / 2 := by
            dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hd_ne).ne']
          linarith
        · have hg_e : g.pos - poly e = sg • de := by
            rw [← hsg]; have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) sg
            change poly.edgePath ℝ e sg = _ at this; rw [this]; dsimp only [de]; module
          have hsub : g.pos + τ • d - poly e = sg • de + τ • d := by rw [← hg_e]; abel
          rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
            cross_smul_right]
          exact mul_pos hτ.1 hde_d
      have hray_reg : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d ∈ polyRegion poly := fun τ hτ => by
        have hint_sub : ∀ {z : ℂ}, z ∈ polyInterior poly → z ∈ polyRegion poly := fun h => by
          rw [polyInterior_eq_sdiff hs] at h; exact h.1
        rcases eq_or_lt_of_le hτ.1 with rfl | hpos
        · simpa using g.pos_mem
        · rcases eq_or_lt_of_le hτ.2 with rfl | hlt'
          · have hcl : τ₀ ∈ closure (Ioo (0 : ℝ) τ₀) := by
              rw [closure_Ioo hτ₀.ne]; exact ⟨hτ₀.le, le_rfl⟩
            have hmem := image_closure_subset_closure_image
              (show Continuous (fun s : ℝ => g.pos + s • d) by fun_prop) ⟨τ₀, hcl, rfl⟩
            exact (isClosed_polyRegion hs).closure_subset_iff.mpr
              (by rintro _ ⟨s, hsI, rfl⟩; exact hint_sub (hray_int s hsI)) hmem
          · exact hint_sub (hray_int τ ⟨hpos, hlt'⟩)
      obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hτ₁_sees⟩ :=
        eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hnv hτ₀ hray_reg
          ((arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam)
          (guard_sees_arcParamCheckpoints g)
          (fun x hx hgx _ r href hr => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
            have htI := arcParamCheckpoints_subset_Icc g.param_le t ht
            rcases eq_or_lt_of_le htI.1 with rfl | hgt_a
            · rw [← ContiguousGuard.firstEndpoint_eq g] at hr ⊢
              obtain ⟨_, h1, h2⟩ := hrf r href (openSegment_subset_segment ℝ _ _ hr)
              exact ⟨mul_nonpos_of_nonneg_of_nonpos hcu_d.le h1.le,
                mul_nonpos_of_nonneg_of_nonpos hcu_d.le h2.le⟩
            rcases eq_or_lt_of_le htI.2 with rfl | hlt_b
            · rw [← ContiguousGuard.lastEndpoint_eq g] at hr ⊢
              obtain ⟨_, h1, h2⟩ := hrl r href (openSegment_subset_segment ℝ _ _ hr)
              exact ⟨mul_nonpos_of_nonpos_of_nonneg hcv_d.le h1.le,
                mul_nonpos_of_nonpos_of_nonneg hcv_d.le h2.le⟩
            · exfalso
              set δ := min (t - g.startParam) (g.endParam - t)
              have hcov_int : ∀ s ∈ Ioo (t - δ) (t + δ), Sees poly g.pos (poly.boundaryParam s) :=
                fun s hs' => g.covers s
                  ⟨by linarith [hs'.1, min_le_left (t - g.startParam) (g.endParam - t)],
                   by linarith [hs'.2, min_le_right (t - g.startParam) (g.endParam - t)]⟩
              have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw hnv
                (lt_min (by linarith) (by linarith)) hcov_int hgx href hr
              have hnc_t : cross (poly.boundaryParam t - g.pos) de ≠ 0 := by
                rw [cross_antisymm]; exact neg_ne_zero.mpr (hall_strict t htI).ne'
              exact hnotQ (mem_candidateSetQ_of_transverse_lines hs hline2 hline_e hnc_t))
      have hderiv : 0 < cross u d / Complex.normSq u - cross v d / Complex.normSq v :=
        sub_pos.mpr (lt_trans (div_neg_of_neg_of_pos hcv_d (Complex.normSq_pos.mpr hv_ne))
          (div_pos hcu_d (Complex.normSq_pos.mpr hu_ne)))
      refine guardAngle_strict_increase_contradiction hmax i (hga_eq ▸ hcov_pos) (hga_eq ▸ hcov_lt)
        hf_ne hl_ne hderiv ⟨τ₁, hτ₁_pos, fun τ hτ => ⟨?_, ?_⟩⟩
      · exact (mem_coveringRegion_arc_iff_arcParamCheckpoints g).mpr
          ⟨hray_reg τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩, fun t ht =>
            hτ₁_sees τ ⟨hτ.1.le, hτ.2.le⟩ (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)⟩
      · intro hmem
        have hbd_τ : g.pos + τ • d ∈ poly.boundary ℝ := by
          rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hmem
          obtain ⟨t, _, ht⟩ := hmem; exact ht ▸ poly.boundaryParam_mem_boundary t
        have hint_τ := hray_int τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hτ₁_le⟩
        rw [polyInterior_eq_sdiff hs] at hint_τ; exact hint_τ.2 hbd_τ
    -- Since `g.pos ∈ g.arc`, `guardAngle_of_pos_mem_arc` gives `Real.pi ≤ g.coveringAngle`,
    -- and `0 < cross de u ∧ 0 < cross de v` rules out `g.coveringAngle = Real.pi`!
    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hpos_in_arc
    obtain ⟨t_g, htg_Icc, htg_eq⟩ := hpos_in_arc
    have htg_Ioo : t_g ∈ Ioo g.startParam g.endParam :=
      ⟨lt_of_le_of_ne htg_Icc.1 fun h =>
        hf_ne (by rw [ContiguousGuard.firstEndpoint_eq, h, htg_eq]),
       lt_of_le_of_ne htg_Icc.2 fun h =>
        hl_ne (by rw [ContiguousGuard.lastEndpoint_eq, ← h, htg_eq])⟩
    obtain ⟨hwb0, _, hwa_pi, hga_form⟩ :=
      guardAngle_of_pos_mem_arc hs hccw g hnv hspan htg_Ioo htg_eq
    have hpi_le : Real.pi ≤ g.coveringAngle := by linarith
    have hpi_ne : g.coveringAngle ≠ Real.pi := fun hpi => by
      obtain ⟨c, hc, hvu_eq⟩ := exists_neg_smul_of_ccwAngle0_eq_pi (v := v) hu_ne
        (by rwa [← ContiguousGuard.coveringAngle_eq])
      rw [hvu_eq, cross_smul_right] at hcv_pos; nlinarith
    exact ⟨lt_of_le_of_ne hpi_le hpi_ne.symm, fun _ => by
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t_g, htg_Icc, htg_eq⟩⟩
  · -- Interior guard: `g.pos ∈ polyInterior poly`.
    have hint : g.pos ∈ polyInterior poly := by
      rw [polyInterior_eq_sdiff hs]; exact ⟨g.pos_mem, hbd⟩
    obtain ⟨r, dir, href, hgr, harc, _⟩ :=
      edge_lemma_unconditional hs hccw hnotStar hmax hnoQ i hint
    set dr := poly r - g.pos
    have hdr_ne : dr ≠ 0 := sub_ne_zero.mpr (hnv r).symm
    have hline_dr : OnEdgeOrExtLine poly g.pos dr := by
      right
      refine ⟨edgeExtensionSeg poly r dir,
        mem_allExtensions_iff.mpr (Or.inl ⟨r, dir, href, rfl⟩), hgr, fun z hz => ?_⟩
      rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr hz
      obtain ⟨tg, _, htg⟩ := hgr; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
      set d' := poly r - if dir then poly (prevVertex r) else poly (nextVertex r)
      have hzg : z - g.pos = ((tz - tg) * rayExtent poly (poly r) d') • d' := by
        rw [← htz, ← htg]; module
      have hrg : dr = (-(tg * rayExtent poly (poly r) d')) • d' := by
        dsimp only [dr]; rw [← htg]; module
      rw [hzg, hrg, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
    have hnc_dr := ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hdr_ne hline_dr
    refine ⟨?_, fun h => absurd h hbd⟩
    by_contra hle_pi; push Not at hle_pi
    rcases eq_or_lt_of_le hle_pi with hpi | hlt_pi
    · obtain ⟨c, hc, hvu_eq⟩ := exists_neg_smul_of_ccwAngle0_eq_pi (v := v) hu_ne
        (by rwa [← ContiguousGuard.coveringAngle_eq])
      rcases lt_or_gt_of_ne hnc_dr.1 with hneg | hpos
      · exact interior_line_direction_contradiction hs hccw hnotStar hmax hnoQ i hint
          (neg_ne_zero.mpr hdr_ne) (neg_onEdgeOrExtLine hline_dr)
          (by rw [cross_neg_right]; linarith)
          (by change cross v (-dr) < 0; rw [hvu_eq, cross_smul_left, cross_neg_right]; nlinarith)
      · exact interior_line_direction_contradiction hs hccw hnotStar hmax hnoQ i hint
          hdr_ne hline_dr hpos
          (by change cross v dr < 0; rw [hvu_eq, cross_smul_left]; nlinarith)
    · have hr_mem : poly r ∈ g.arc := by
        apply harc
        cases dir with
        | true =>
          simp only [↓reduceIte]
          rw [Polygon.edgeSet_eq_image_edgePath]
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
            simp only [Polygon.edgePath, AffineMap.lineMap_apply_one]
            change poly (nextVertex (prevVertex r)) = poly r; rw [nextVertex_prevVertex]⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact poly.apply_mem_edgeSet_self ℝ r
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hr_mem
      obtain ⟨t_r, htr_Icc, htr_eq⟩ := hr_mem
      have hp_not : ∀ t ∈ Icc g.startParam g.endParam, poly.boundaryParam t ≠ g.pos :=
        fun t _ heq => hbd (heq ▸ poly.boundaryParam_mem_boundary t)
      have hadd := arcWindAngle_add hs hccw htr_Icc.1 htr_Icc.2 g.covers hp_not
      have hnn1 := arcWindAngle_nonneg hs hccw
        (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 htr_Icc.2⟩)
        (fun s hs' => hp_not s ⟨hs'.1, le_trans hs'.2 htr_Icc.2⟩)
      have hnn2 := arcWindAngle_nonneg hs hccw
        (fun s hs' => g.covers s ⟨le_trans htr_Icc.1 hs'.1, hs'.2⟩)
        (fun s hs' => hp_not s ⟨le_trans htr_Icc.1 hs'.1, hs'.2⟩)
      have htot : arcWindAngle poly g.pos g.startParam g.endParam = g.coveringAngle := by
        rw [← hga_eq, guardAngle_eq_arcWindAngle hs hccw g hspan hp_not]
      have hcoe1 := arcWindAngle_coe_angle hs hccw htr_Icc.1
        (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 htr_Icc.2⟩)
        (fun s hs' => hp_not s ⟨hs'.1, le_trans hs'.2 htr_Icc.2⟩)
      have hcoe2 := arcWindAngle_coe_angle hs hccw htr_Icc.2
        (fun s hs' => g.covers s ⟨le_trans htr_Icc.1 hs'.1, hs'.2⟩)
        (fun s hs' => hp_not s ⟨le_trans htr_Icc.1 hs'.1, hs'.2⟩)
      rw [htr_eq, ← ContiguousGuard.firstEndpoint_eq g] at hcoe1
      rw [htr_eq, ← ContiguousGuard.lastEndpoint_eq g] at hcoe2
      have harg1 : (dr / u).arg = arcWindAngle poly g.pos g.startParam t_r := by
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe1
        have hk0 : k = 0 := by
          have h1 := Complex.neg_pi_lt_arg (dr / u)
          have h2 := Complex.arg_le_pi (dr / u)
          have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
          have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
          have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rw [hk0, Int.cast_zero, mul_zero] at hk; linarith
      have harg2 : (v / dr).arg = arcWindAngle poly g.pos t_r g.endParam := by
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe2
        have hk0 : k = 0 := by
          have h1 := Complex.neg_pi_lt_arg (v / dr)
          have h2 := Complex.arg_le_pi (v / dr)
          have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
          have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
          have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rw [hk0, Int.cast_zero, mul_zero] at hk; linarith
      have him_div : ∀ a b : ℂ, a ≠ 0 → (b / a).im = cross a b / Complex.normSq a := fun a b _ => by
        rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [cross_eq_re_im]; ring
      have hcu_dr : 0 < cross u dr := by
        have hpos1 : 0 < (dr / u).arg := lt_of_le_of_ne (by linarith) fun h0 => by
          have him0 : (dr / u).im = 0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
          rw [him_div u dr hu_ne] at him0
          exact hnc_dr.1
            ((div_eq_zero_iff.mp him0).resolve_right (Complex.normSq_pos.mpr hu_ne).ne')
        have him_p : 0 < (dr / u).im := im_pos_iff_arg_mem_Ioo.mpr ⟨hpos1, by linarith⟩
        rw [him_div u dr hu_ne] at him_p
        exact (div_pos_iff.mp him_p).elim (fun h => h.1)
          (fun h => absurd (Complex.normSq_pos.mpr hu_ne) (not_lt.mpr h.2.le))
      have hcv_dr : cross v dr < 0 := by
        have hpos2 : 0 < (v / dr).arg := lt_of_le_of_ne (by linarith) fun h0 => by
          have him0 : (v / dr).im = 0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
          rw [him_div dr v hdr_ne, cross_antisymm dr v] at him0
          exact hnc_dr.2 (neg_eq_zero.mp ((div_eq_zero_iff.mp him0).resolve_right
            (Complex.normSq_pos.mpr hdr_ne).ne'))
        have him_p : 0 < (v / dr).im := im_pos_iff_arg_mem_Ioo.mpr ⟨hpos2, by linarith⟩
        rw [him_div dr v hdr_ne, cross_antisymm dr v] at him_p
        have hneg := (div_pos_iff.mp him_p).elim (fun h => h.1)
          (fun h => absurd (Complex.normSq_pos.mpr hdr_ne) (not_lt.mpr h.2.le))
        linarith
      exact interior_line_direction_contradiction hs hccw hnotStar hmax hnoQ i hint
        hdr_ne hline_dr hcu_dr hcv_dr

/-- **Lemma 10** (`angle-lemma`, `main.tex:534-537`, unconditional): every guard `g ∈ Γ*`
satisfies `Real.pi ≤ g.coveringAngle`. -/
theorem angle_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    Real.pi ≤ (Γ.guards i).coveringAngle :=
  (angle_lemma_strict hs hccw hnotStar hmax hnoQ i).1.le

/-- **Lemma 11** (`edge-out-lemma`, `main.tex:565-568`, unconditional): for every guard `g ∈ Γ*`
and its canonical edge `e` (either containing `g.pos` or extending through `g.pos`), both rays of
`w(g)` lie strictly on the same side of the line of `e`, and hence `poly.edgeSet ℝ e ⊆ g.wedge`
while every `z ∈ poly.edgeSet ℝ e` with `z ≠ g.pos` lies outside `g.oppositeWedge`. -/
theorem edge_out_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) {e : Fin n}
    (hline_e : OnEdgeOrExtLine poly (Γ.guards i).pos (poly (nextVertex e) - poly e))
    (hedge : (Γ.guards i).pos ∈ poly.edgeSet ℝ e ∨
      ((Γ.guards i).pos ∈ polyInterior poly ∧
        ∃ (r : Fin n) (dir : Bool), IsReflexVertex poly r ∧
          (Γ.guards i).pos ∈ edgeExtensionSeg poly r dir ∧
          e = (if dir then prevVertex r else r))) :
    0 < cross (poly (nextVertex e) - poly e) ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) *
        cross (poly (nextVertex e) - poly e) ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) ∧
      poly.edgeSet ℝ e ⊆ (Γ.guards i).wedge ∧
      ∀ z ∈ poly.edgeSet ℝ e, z ≠ (Γ.guards i).pos → z ∉ (Γ.guards i).oppositeWedge := by
  set g := Γ.guards i
  obtain ⟨_, hnv, hf_ne, hl_ne, _, _⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  have hpi := (angle_lemma_strict hs hccw hnotStar hmax hnoQ i).1
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  set de := poly (nextVertex e) - poly e
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hl_ne
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hnc_e := ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i hde_ne hline_e
  have hmul_pos : 0 < cross de u * cross de v := by
    rcases hedge with hge | ⟨hint, _, _, _, _, _⟩
    · rw [Polygon.edgeSet_eq_image_edgePath] at hge
      obtain ⟨sg, hsgI, hsg⟩ := hge
      have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
        hnv e (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
      have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
        hnv (nextVertex e) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
      have hcu : 0 < cross de u := by
        have hnn := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
          (hsg ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩)
        rw [hsg, ← ContiguousGuard.firstEndpoint_eq g] at hnn
        exact lt_of_le_of_ne hnn (fun h0 => hnc_e.1 (by rw [cross_antisymm, ← h0, neg_zero]))
      have hcv : 0 < cross de v := by
        have hnn := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
          (hsg ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩)
        rw [hsg, ← ContiguousGuard.lastEndpoint_eq g] at hnn
        exact lt_of_le_of_ne hnn (fun h0 => hnc_e.2 (by rw [cross_antisymm, ← h0, neg_zero]))
      exact mul_pos hcu hcv
    · by_contra hle; push Not at hle
      have hne0 : cross de u * cross de v ≠ 0 :=
        mul_ne_zero (fun h => hnc_e.1 (by rw [cross_antisymm, h, neg_zero]))
          (fun h => hnc_e.2 (by rw [cross_antisymm, h, neg_zero]))
      have hneg : cross de u * cross de v < 0 := lt_of_le_of_ne hle hne0
      have hneg' : cross u de * cross v de < 0 := by
        rw [cross_antisymm u de, cross_antisymm v de]; linarith
      rcases mul_neg_iff.mp hneg' with ⟨hcu, hcv⟩ | ⟨hcu, hcv⟩
      · exact interior_line_direction_contradiction hs hccw hnotStar hmax hnoQ i hint
          hde_ne hline_e hcu hcv
      · have hneg_e : OnEdgeOrExtLine poly g.pos (-de) := by
          rcases hline_e with ⟨k, hgk, hcr⟩ | ⟨S, hS, hgS, hlS⟩
          · exact Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩
          · exact Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩
        exact interior_line_direction_contradiction hs hccw hnotStar hmax hnoQ i hint
          (neg_ne_zero.mpr hde_ne) hneg_e
          (by rw [cross_neg_right]; linarith) (by rw [cross_neg_right]; linarith)
  have hz_col : ∀ z ∈ poly.edgeSet ℝ e, ∃ lam : ℝ, z - g.pos = lam • de := by
    intro z hz
    have hcr0 : cross de (z - g.pos) = 0 := by
      rcases hedge with hge | ⟨_, r, dir, _, hgr, he_eq⟩
      · exact edgeSet_on_line e hge z hz
      · rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hgr
        obtain ⟨s, _, hs_eq⟩ := hgr; dsimp only at hs_eq
        rw [Polygon.edgeSet_eq_image_edgePath] at hz
        obtain ⟨sz, _, rfl⟩ := hz
        have hl : poly.edgePath ℝ e sz = poly e + sz • de := by
          have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) sz
          change poly.edgePath ℝ e sz = _ at this; rw [this]; dsimp only [de]; module
        cases dir with
        | true =>
          simp only [↓reduceIte] at he_eq hs_eq
          have he_next : nextVertex e = r := by rw [he_eq, nextVertex_prevVertex]
          have hsub : poly.edgePath ℝ e sz - g.pos =
              (sz - 1 - s * rayExtent poly (poly r) de) • de := by
            rw [hl, ← hs_eq, ← he_eq, ← he_next]; dsimp only [de]; module
          rw [hsub, cross_smul_right, cross_self, mul_zero]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hs_eq
          have hsub : poly.edgePath ℝ e sz - g.pos =
              (sz + s * rayExtent poly (poly e) (-de)) • de := by
            rw [hl, ← hs_eq, ← he_eq]
            have : poly e - poly (nextVertex e) = -de := by dsimp only [de]; abel
            rw [this]; module
          rw [hsub, cross_smul_right, cross_self, mul_zero]
    exact exists_smul_of_cross_eq_zero hde_ne hcr0
  have hmul_of : ∀ z ∈ poly.edgeSet ℝ e, z ≠ g.pos →
      0 < cross u (z - g.pos) * cross v (z - g.pos) := fun z hz hzne => by
    obtain ⟨lam, hlam⟩ := hz_col z hz
    have hlam_ne : lam ≠ 0 := fun h0 => hzne (sub_eq_zero.mp (by rw [hlam, h0, zero_smul]))
    rw [hlam, cross_smul_right, cross_smul_right, cross_antisymm u de, cross_antisymm v de]
    have : (lam * -cross de u) * (lam * -cross de v) =
        (lam * lam) * (cross de u * cross de v) := by ring
    rw [this]; exact mul_pos (mul_self_pos.mpr hlam_ne) hmul_pos
  refine ⟨hmul_pos, fun z hz => ?_, fun z hz hzne => ?_⟩
  · rw [ContiguousGuard.wedge_eq]
    by_cases hzeq : z = g.pos
    · rw [mem_wedgeOfRays_iff]; exact Or.inl hzeq
    · have hmem := (mem_wedge_and_not_oppositeWedge_of_cross_mul_pos (g := g.pos) hu_ne hv_ne
        (sub_ne_zero.mpr hzeq) (by rwa [← ContiguousGuard.coveringAngle_eq])
        (hmul_of z hz hzeq)).1
      rwa [add_sub_cancel] at hmem
  · rw [ContiguousGuard.oppositeWedge_eq]
    have hnot := (mem_wedge_and_not_oppositeWedge_of_cross_mul_pos (g := g.pos) hu_ne hv_ne
      (sub_ne_zero.mpr hzne) (by rwa [← ContiguousGuard.coveringAngle_eq])
      (hmul_of z hz hzne)).2
    rwa [add_sub_cancel] at hnot

end Papers.arxiv_2412_15053
