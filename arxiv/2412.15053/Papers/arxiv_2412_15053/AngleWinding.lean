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

public import Papers.arxiv_2412_15053.ExtensionGeometry

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Covering Angles and Unwrapped Boundary Winding Angles

This module defines the upper-semicontinuous covering angle `guardAngle` in `[0, 2π]`
(distinguishing `0` from `2π` when both boundary rays coincide), establishes continuity of
`ccwAngle0` away from `0` and upper semicontinuity of `guardAngle`, and builds the unwrapped
boundary winding angle `arcWindAngle` for boundary arcs disjoint from the guard position.

## Main definitions

* `Papers.arxiv_2412_15053.guardAngle`: covering angle in `[0, 2π]`.
* `Papers.arxiv_2412_15053.edgeAngleInc`: single-edge angle increment.
* `Papers.arxiv_2412_15053.arcWindAngle`: unwrapped counter-clockwise winding angle along a
  covered boundary arc not passing through the guard position.

## Main results

* `Papers.arxiv_2412_15053.tendsto_ccwAngle0_of_ne_zero`: continuity of `ccwAngle0` away from `0`.
* `Papers.arxiv_2412_15053.eventually_guardAngle_le`: upper semicontinuity of `guardAngle`.
* `Papers.arxiv_2412_15053.no_two_visible_on_generic_ray`: generic ray visibility uniqueness.
* `Papers.arxiv_2412_15053.guardAngle_eq_arcWindAngle`: identity between `guardAngle` and
  `arcWindAngle` when `g.pos ∉ g.arc`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Complex division, `ccwAngle0`, and `guardAngle` basics -/

/-- The covering angle of a contiguous guard in `[0, 2π]`, resolving the `0` vs `2π` ambiguity
when `firstEndpoint - pos` and `lastEndpoint - pos` lie on the same open ray. -/
noncomputable def guardAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : ℝ := by
  classical
  exact
    let u := g.firstEndpoint - g.pos
    let v := g.lastEndpoint - g.pos
    if u = 0 ∨ v = 0 then 0
    else if ccwAngle0 u v ≠ 0 then ccwAngle0 u v
    else if ∃ x ∈ g.arc, (x - g.pos).re * u.re + (x - g.pos).im * u.im ≤ 0 then 2 * Real.pi
    else 0

theorem guardAngle_nonneg {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : 0 ≤ guardAngle g := by
  unfold guardAngle; dsimp only
  split_ifs
  · exact le_rfl
  · exact ccwAngle0_nonneg _ _
  · linarith [Real.pi_pos]
  · exact le_rfl

theorem guardAngle_le_two_pi {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : guardAngle g ≤ 2 * Real.pi := by
  unfold guardAngle; dsimp only
  split_ifs
  · linarith [Real.pi_pos]
  · exact (ccwAngle0_lt_two_pi _ _).le
  · exact le_rfl
  · linarith [Real.pi_pos]

theorem guardAngle_of_eq_pos {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (h : g.firstEndpoint = g.pos ∨ g.lastEndpoint = g.pos) :
    guardAngle g = 0 := by
  unfold guardAngle; dsimp only
  have hsub : g.firstEndpoint - g.pos = 0 ∨ g.lastEndpoint - g.pos = 0 :=
    h.imp sub_eq_zero.mpr sub_eq_zero.mpr
  split_ifs
  rfl

theorem guardAngle_eq_coveringAngle_of_ne_zero {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (hf : g.firstEndpoint ≠ g.pos) (hl : g.lastEndpoint ≠ g.pos)
    (hne : g.coveringAngle ≠ 0) :
    guardAngle g = g.coveringAngle := by
  rw [ContiguousGuard.coveringAngle_eq] at hne ⊢
  unfold guardAngle; dsimp only
  have hu : g.firstEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hf
  have hv : g.lastEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hl
  split_ifs with h1
  · rcases h1 with h1 | h1 <;> [exact (hu h1).elim; exact (hv h1).elim]
  · rfl

theorem guardAngle_eq_two_pi_of_dot_nonpos {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (hf : g.firstEndpoint ≠ g.pos) (hl : g.lastEndpoint ≠ g.pos)
    (h0 : ccwAngle0 (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos) = 0)
    (hex : ∃ x ∈ g.arc, (x - g.pos).re * (g.firstEndpoint - g.pos).re +
        (x - g.pos).im * (g.firstEndpoint - g.pos).im ≤ 0) :
    guardAngle g = 2 * Real.pi := by
  unfold guardAngle; dsimp only
  have hu : g.firstEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hf
  have hv : g.lastEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hl
  split_ifs with h1 h2
  · rcases h1 with h1 | h1 <;> [exact (hu h1).elim; exact (hv h1).elim]
  · exact (h2 h0).elim
  · rfl

theorem guardAngle_eq_zero_of_dot_pos {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (hf : g.firstEndpoint ≠ g.pos) (hl : g.lastEndpoint ≠ g.pos)
    (h0 : ccwAngle0 (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos) = 0)
    (hpos : ∀ x ∈ g.arc, 0 < (x - g.pos).re * (g.firstEndpoint - g.pos).re +
        (x - g.pos).im * (g.firstEndpoint - g.pos).im) :
    guardAngle g = 0 := by
  unfold guardAngle; dsimp only
  have hu : g.firstEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hf
  have hv : g.lastEndpoint - g.pos ≠ 0 := sub_ne_zero.mpr hl
  split_ifs with h1 h2 h3
  · rcases h1 with h1 | h1 <;> [exact (hu h1).elim; exact (hv h1).elim]
  · exact (h2 h0).elim
  · obtain ⟨x, hx, hle⟩ := h3; linarith [hpos x hx]
  · rfl

theorem guardAngle_congr {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g₁ g₂ : ContiguousGuard poly}
    (hp : g₁.pos = g₂.pos) (hf : g₁.firstEndpoint = g₂.firstEndpoint)
    (hl : g₁.lastEndpoint = g₂.lastEndpoint) (harc : g₁.arc = g₂.arc) :
    guardAngle g₁ = guardAngle g₂ := by
  unfold guardAngle; dsimp only; rw [hp, hf, hl, harc]

private theorem div_re_eq_dot_div_normSq (z w : ℂ) :
    (z / w).re = (z.re * w.re + z.im * w.im) / Complex.normSq w := by
  rw [Complex.div_re]; ring

theorem div_im_eq_cross_div_normSq (z w : ℂ) :
    (z / w).im = cross w z / Complex.normSq w := by
  rw [Complex.div_im]; simp only [cross_eq_re_im]; ring

theorem ccwAngle0_eq_zero_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ccwAngle0 u v = 0 ↔ 0 < (v / u).re ∧ (v / u).im = 0 := by
  rw [ccwAngle0_eq]
  have hne : v / u ≠ 0 := div_ne_zero hv hu
  split_ifs with h
  · rw [Complex.arg_eq_zero_iff]
    constructor
    · rintro ⟨hre, him⟩
      exact ⟨lt_of_le_of_ne hre fun h0 => hne (Complex.ext h0.symm him), him⟩
    · rintro ⟨hre, him⟩; exact ⟨hre.le, him⟩
  · constructor
    · intro h0; linarith [Complex.neg_pi_lt_arg (v / u), Real.pi_pos]
    · rintro ⟨_, him⟩
      exfalso; exact h (Complex.arg_nonneg_iff.mpr (le_of_eq him.symm))

theorem ccwAngle0_coe_angle (u v : ℂ) :
    ((ccwAngle0 u v : ℝ) : Real.Angle) = ((v / u).arg : Real.Angle) := by
  rw [ccwAngle0_eq]
  split_ifs
  · rfl
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

theorem ccwAngle0_eq_arg_neg_add_pi {u v : ℂ} (hre : (v / u).re < 0) :
    ccwAngle0 u v = (-(v / u)).arg + Real.pi := by
  rw [ccwAngle0_eq]
  set z := v / u
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · have harg_neg : ¬ 0 ≤ z.arg := by rw [Complex.arg_nonneg_iff]; linarith
    split_ifs
    have := Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg; linarith
  · have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him_zero⟩
    have hneg_arg : (-z).arg = 0 := Complex.arg_eq_zero_iff.mpr
      ⟨by simp [hre.le], by simp [him_zero]⟩
    have hnn : 0 ≤ z.arg := by rw [harg_pi]; exact Real.pi_pos.le
    split_ifs
    rw [harg_pi, hneg_arg, zero_add]
  · have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him_pos.le
    split_ifs
    have := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos; linarith

/-- Continuity of `ccwAngle0` along sequences whose limit has nonzero `ccwAngle0`. -/
theorem tendsto_ccwAngle0_of_ne_zero {u_k v_k : ℕ → ℂ} {u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (htu : Tendsto u_k atTop (𝓝 u)) (htv : Tendsto v_k atTop (𝓝 v))
    (hne : ccwAngle0 u v ≠ 0) :
    Tendsto (fun k => ccwAngle0 (u_k k) (v_k k)) atTop (𝓝 (ccwAngle0 u v)) := by
  set z := v / u
  have htz : Tendsto (fun k => v_k k / u_k k) atTop (𝓝 z) := htv.div htu hu
  have hz_ne : z ≠ 0 := div_ne_zero hv hu
  have hnot_pos_real : ¬ (0 < z.re ∧ z.im = 0) := by
    rwa [← ccwAngle0_eq_zero_iff hu hv]
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him_neg.ne)
    have harg_t : Tendsto (fun k => (v_k k / u_k k).arg) atTop (𝓝 z.arg) :=
      (Complex.continuousAt_arg hz_slit).tendsto.comp htz
    have hev : ∀ᶠ k in atTop, (v_k k / u_k k).im < 0 :=
      (Complex.continuous_im.tendsto z |>.comp htz).eventually (gt_mem_nhds him_neg)
    have heq : (fun k => ccwAngle0 (u_k k) (v_k k)) =ᶠ[atTop]
        (fun k => (v_k k / u_k k).arg + 2 * Real.pi) := by
      filter_upwards [hev] with k hk
      rw [ccwAngle0_eq]
      split_ifs with h
      · exfalso; linarith [Complex.arg_nonneg_iff.mp h]
      · rfl
    have hlim : ccwAngle0 u v = z.arg + 2 * Real.pi := by
      rw [ccwAngle0_eq]
      split_ifs with h
      · exfalso; linarith [Complex.arg_nonneg_iff.mp h]
      · rfl
    rw [hlim]
    exact (harg_t.add tendsto_const_nhds).congr' heq.symm
  · have hre_neg : z.re < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · exact hz_ne (Complex.ext h0.symm him_zero)
      · exact hnot_pos_real ⟨hpos, him_zero⟩
    have hneg_slit : -z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre_neg]))
    have harg_t : Tendsto (fun k => (-(v_k k / u_k k)).arg) atTop (𝓝 (-z).arg) :=
      (Complex.continuousAt_arg hneg_slit).tendsto.comp htz.neg
    have hev : ∀ᶠ k in atTop, (v_k k / u_k k).re < 0 :=
      (Complex.continuous_re.tendsto z |>.comp htz).eventually (gt_mem_nhds hre_neg)
    have heq : (fun k => ccwAngle0 (u_k k) (v_k k)) =ᶠ[atTop]
        (fun k => (-(v_k k / u_k k)).arg + Real.pi) := by
      filter_upwards [hev] with k hk
      exact ccwAngle0_eq_arg_neg_add_pi hk
    rw [ccwAngle0_eq_arg_neg_add_pi hre_neg]
    exact (harg_t.add tendsto_const_nhds).congr' heq.symm
  · have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him_pos.ne')
    have harg_t : Tendsto (fun k => (v_k k / u_k k).arg) atTop (𝓝 z.arg) :=
      (Complex.continuousAt_arg hz_slit).tendsto.comp htz
    have hev : ∀ᶠ k in atTop, 0 < (v_k k / u_k k).im :=
      (Complex.continuous_im.tendsto z |>.comp htz).eventually (lt_mem_nhds him_pos)
    have heq : (fun k => ccwAngle0 (u_k k) (v_k k)) =ᶠ[atTop]
        (fun k => (v_k k / u_k k).arg) := by
      filter_upwards [hev] with k hk
      rw [ccwAngle0_eq]
      split_ifs with h
      · rfl
      · exfalso; exact h (Complex.arg_nonneg_iff.mpr hk.le)
    have hlim : ccwAngle0 u v = z.arg := by
      rw [ccwAngle0_eq]
      split_ifs with h
      · rfl
      · exfalso; exact h (Complex.arg_nonneg_iff.mpr him_pos.le)
    rw [hlim]
    exact harg_t.congr' heq.symm

/-! ### Edge-piece orientation and upper semicontinuity of `guardAngle` -/

/-- For any single edge piece `[s₁, s₂] ⊆ [k, k + 1]` covered by `p`, the vector from `p` to
`poly.boundaryParam t` rotates counter-clockwise: `0 ≤ cross (bp s₁ - p) (bp s₂ - p)`. -/
theorem cross_nonneg_of_sees_same_edge {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {k : ℤ} {s₁ s₂ : ℝ}
    (hs₁ : (k : ℝ) ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ (k : ℝ) + 1)
    (hcov : ∀ t ∈ Icc s₁ s₂, Sees poly p (poly.boundaryParam t)) :
    0 ≤ cross (poly.boundaryParam s₁ - p) (poly.boundaryParam s₂ - p) := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · rw [cross_self]
  set e : Fin n := (ZMod.finEquiv n).symm k
  set u := poly (nextVertex e) - poly e
  have hmid_in : (s₁ + s₂) / 2 ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hmid_cov : Sees poly p (poly.boundaryParam ((s₁ + s₂) / 2)) :=
    hcov _ ⟨by linarith, by linarith⟩
  have hbp_mid : poly.boundaryParam ((s₁ + s₂) / 2) =
      poly.boundaryParam ((e.val : ℝ) + ((s₁ + s₂) / 2 - (k : ℝ))) := by
    rw [poly.boundaryParam_eq_edgePath k (Ioo_subset_Icc_self hmid_in)]
    rw [poly.boundaryParam_natCast_add e ⟨by linarith [hmid_in.1], by linarith [hmid_in.2]⟩]
  have htIoo : (e.val : ℝ) + ((s₁ + s₂) / 2 - (k : ℝ)) ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
    ⟨by linarith [hmid_in.1], by linarith [hmid_in.2]⟩
  have hge := sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo (hbp_mid ▸ hmid_cov)
  have hedge : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam t = poly e + (t - (k : ℝ)) • u := fun t ht => by
    rw [poly.boundaryParam_eq_edgePath k ht]
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (t - (k : ℝ))
    change poly.edgePath ℝ e _ = _ at hl; rw [hl]; dsimp only [u]; module
  rw [hedge s₁ ⟨hs₁, le_trans hs₁₂ hs₂⟩, hedge s₂ ⟨le_trans hs₁ hs₁₂, hs₂⟩]
  have h1 : poly e + (s₂ - (k : ℝ)) • u - p =
      (poly e + (s₁ - (k : ℝ)) • u - p) + (s₂ - s₁) • u := by module
  rw [h1, cross_add_right, cross_self, zero_add, cross_smul_right]
  have h2 : cross (poly e + (s₁ - (k : ℝ)) • u - p) u = cross u (p - poly e) := by
    have : poly e + (s₁ - (k : ℝ)) • u - p = -(p - poly e) + (s₁ - (k : ℝ)) • u := by module
    rw [this, cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero, cross_neg_left,
      cross_antisymm (p - poly e) u, neg_neg]
  rw [h2]
  exact mul_nonneg (sub_nonneg.mpr hs₁₂) hge

/-- If an entire guard arc lies strictly inside the open halfplane `⟪x - g.pos, u⟫ > 0` where
`u = g.firstEndpoint - g.pos ≠ 0`, then `((g.lastEndpoint - g.pos) / u).arg ≥ 0`. -/
theorem arg_nonneg_of_sees_in_halfplane {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (g : ContiguousGuard poly)
    (hu : g.firstEndpoint - g.pos ≠ 0)
    (hdot : ∀ t ∈ Icc g.startParam g.endParam,
      0 < (poly.boundaryParam t - g.pos).re * (g.firstEndpoint - g.pos).re +
          (poly.boundaryParam t - g.pos).im * (g.firstEndpoint - g.pos).im) :
    0 ≤ ((g.lastEndpoint - g.pos) / (g.firstEndpoint - g.pos)).arg := by
  set u := g.firstEndpoint - g.pos
  set w : ℝ → ℂ := fun t => (poly.boundaryParam t - g.pos) / u
  have hw_re_pos : ∀ t ∈ Icc g.startParam g.endParam, 0 < (w t).re := fun t ht => by
    dsimp only [w]; rw [div_re_eq_dot_div_normSq]
    exact div_pos (hdot t ht) (Complex.normSq_pos.mpr hu)
  have hmono_edge : ∀ (k : ℤ) (s₁ s₂ : ℝ),
      g.startParam ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ g.endParam →
      (k : ℝ) ≤ s₁ → s₂ ≤ (k : ℝ) + 1 →
      (w s₁).im / (w s₁).re ≤ (w s₂).im / (w s₂).re := by
    intro k s₁ s₂ ha hs₁₂ hb hk₁ hk₂
    have hr₁ : 0 < (w s₁).re := hw_re_pos s₁ ⟨ha, le_trans hs₁₂ hb⟩
    have hr₂ : 0 < (w s₂).re := hw_re_pos s₂ ⟨le_trans ha hs₁₂, hb⟩
    have hcr_raw := cross_nonneg_of_sees_same_edge hs hccw hk₁ hs₁₂ hk₂
      fun t ht => g.covers t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
    have hcr_w : 0 ≤ cross (w s₁) (w s₂) := by
      have hdiv : cross (w s₁) (w s₂) =
          cross (poly.boundaryParam s₁ - g.pos) (poly.boundaryParam s₂ - g.pos) /
            Complex.normSq u := by
        dsimp only [w]; simp only [cross_eq_re_im]
        rw [Complex.div_re, Complex.div_im, Complex.div_re, Complex.div_im]
        have hns : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
        have hns' : u.re * u.re + u.im * u.im ≠ 0 := by rwa [Complex.normSq_apply] at hns
        have hsq : u.re * u.re + u.im * u.im = Complex.normSq u := (Complex.normSq_apply u).symm
        field_simp [hns]
        rw [← hsq]
        ring
      rw [hdiv]
      exact div_nonneg hcr_raw (Complex.normSq_nonneg u)
    rw [div_le_div_iff₀ hr₁ hr₂]
    simp only [cross_eq_re_im] at hcr_w; linarith
  have hmono : ∀ (N : ℕ) (a b : ℝ),
      g.startParam ≤ a → a ≤ b → b ≤ g.endParam →
      ⌈b⌉ - ⌊a⌋ ≤ (N : ℤ) →
      (w a).im / (w a).re ≤ (w b).im / (w b).re := by
    intro N
    induction N with
    | zero =>
      intro a b _ hab _ hle
      have hfl : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
      have hce : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
      have hle' : (⌈b⌉ : ℝ) ≤ (⌊a⌋ : ℝ) := by exact_mod_cast (by omega : ⌈b⌉ ≤ ⌊a⌋)
      have heq : a = b := le_antisymm hab (by linarith)
      rw [heq]
    | succ N ih =>
      intro a b ha hab hb hle
      set k : ℤ := ⌊a⌋
      by_cases hsame : b ≤ (k : ℝ) + 1
      · exact hmono_edge k a b ha hab hb (Int.floor_le a) hsame
      · push Not at hsame
        have ha_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
        have h1 := hmono_edge k a ((k : ℝ) + 1) ha ha_lt.le (le_trans hsame.le hb)
          (Int.floor_le a) le_rfl
        have hfl_k1 : ⌊(k : ℝ) + 1⌋ = k + 1 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        have hstep : ⌈b⌉ - ⌊(k : ℝ) + 1⌋ ≤ (N : ℤ) := by rw [hfl_k1]; omega
        have h2 := ih ((k : ℝ) + 1) b (le_trans ha ha_lt.le) hsame.le hb hstep
        exact le_trans h1 h2
  have hN : ⌈g.endParam⌉ - ⌊g.startParam⌋ ≤ ((⌈g.endParam⌉ - ⌊g.startParam⌋).toNat : ℤ) :=
    Int.self_le_toNat _
  have hres := hmono _ g.startParam g.endParam le_rfl g.param_le le_rfl hN
  have hwa : w g.startParam = 1 := by
    dsimp only [w, u]; rw [ContiguousGuard.firstEndpoint_eq]; exact div_self (by
      rwa [← ContiguousGuard.firstEndpoint_eq])
  rw [hwa, Complex.one_im, Complex.one_re, zero_div] at hres
  have hwb_re : 0 < (w g.endParam).re := hw_re_pos g.endParam ⟨g.param_le, le_rfl⟩
  have hwb_im : 0 ≤ (w g.endParam).im := by
    have := mul_nonneg hres hwb_re.le
    rwa [div_mul_cancel₀ _ hwb_re.ne'] at this
  rw [ContiguousGuard.lastEndpoint_eq]
  exact Complex.arg_nonneg_iff.mpr hwb_im

/-- **Upper semicontinuity of `guardAngle`**: along any sequence of guards `g_k` converging to a
limit guard `g` with `g.firstEndpoint ≠ g.pos` and `g.lastEndpoint ≠ g.pos`, for every `ε > 0`
eventually `guardAngle (g_k k) ≤ guardAngle g + ε`. -/
theorem eventually_guardAngle_le {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    (g_k : ℕ → ContiguousGuard poly) (g : ContiguousGuard poly)
    (hp : Tendsto (fun k => (g_k k).pos) atTop (𝓝 g.pos))
    (ha : Tendsto (fun k => (g_k k).startParam) atTop (𝓝 g.startParam))
    (hb : Tendsto (fun k => (g_k k).endParam) atTop (𝓝 g.endParam))
    (hf : g.firstEndpoint ≠ g.pos) (hl : g.lastEndpoint ≠ g.pos) :
    ∀ ε > 0, ∀ᶠ k in atTop, guardAngle (g_k k) ≤ guardAngle g + ε := by
  intro ε hε
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu : u ≠ 0 := sub_ne_zero.mpr hf
  have hv : v ≠ 0 := sub_ne_zero.mpr hl
  have htu : Tendsto (fun k => (g_k k).firstEndpoint - (g_k k).pos) atTop (𝓝 u) := by
    simp_rw [ContiguousGuard.firstEndpoint_eq, u, ContiguousGuard.firstEndpoint_eq]
    exact ((poly.continuous_boundaryParam.tendsto g.startParam).comp ha).sub hp
  have htv : Tendsto (fun k => (g_k k).lastEndpoint - (g_k k).pos) atTop (𝓝 v) := by
    simp_rw [ContiguousGuard.lastEndpoint_eq, v, ContiguousGuard.lastEndpoint_eq]
    exact ((poly.continuous_boundaryParam.tendsto g.endParam).comp hb).sub hp
  have hev_u : ∀ᶠ k in atTop, (g_k k).firstEndpoint - (g_k k).pos ≠ 0 := htu.eventually_ne hu
  have hev_v : ∀ᶠ k in atTop, (g_k k).lastEndpoint - (g_k k).pos ≠ 0 := htv.eventually_ne hv
  by_cases hccw_ne : ccwAngle0 u v ≠ 0
  · have hga : guardAngle g = ccwAngle0 u v := by
      rw [guardAngle_eq_coveringAngle_of_ne_zero hf hl
        (by rwa [ContiguousGuard.coveringAngle_eq]), ContiguousGuard.coveringAngle_eq]
    have ht_ang := tendsto_ccwAngle0_of_ne_zero hu hv htu htv hccw_ne
    have hev_ne : ∀ᶠ k in atTop,
        ccwAngle0 ((g_k k).firstEndpoint - (g_k k).pos) ((g_k k).lastEndpoint - (g_k k).pos) ≠ 0 :=
      ht_ang.eventually_ne hccw_ne
    have hev_lt : ∀ᶠ k in atTop,
        ccwAngle0 ((g_k k).firstEndpoint - (g_k k).pos) ((g_k k).lastEndpoint - (g_k k).pos) <
          ccwAngle0 u v + ε :=
      ht_ang.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev_u, hev_v, hev_ne, hev_lt] with k hku hkv hkne hklt
    rw [hga, guardAngle_eq_coveringAngle_of_ne_zero (sub_ne_zero.mp hku) (sub_ne_zero.mp hkv)
      (by rwa [ContiguousGuard.coveringAngle_eq]), ContiguousGuard.coveringAngle_eq]
    exact hklt.le
  · push Not at hccw_ne
    by_cases hex_neg : ∃ x ∈ g.arc, (x - g.pos).re * u.re + (x - g.pos).im * u.im ≤ 0
    · have hga : guardAngle g = 2 * Real.pi :=
        guardAngle_eq_two_pi_of_dot_nonpos hf hl hccw_ne hex_neg
      exact Filter.Eventually.of_forall fun k => by
        rw [hga]; linarith [guardAngle_le_two_pi (g_k k)]
    · push Not at hex_neg
      have hga : guardAngle g = 0 :=
        guardAngle_eq_zero_of_dot_pos hf hl hccw_ne hex_neg
      have hev_dot : ∀ᶠ k in atTop, ∀ t ∈ Icc (g_k k).startParam (g_k k).endParam,
          0 < (poly.boundaryParam t - (g_k k).pos).re * ((g_k k).firstEndpoint - (g_k k).pos).re +
              (poly.boundaryParam t - (g_k k).pos).im * ((g_k k).firstEndpoint -
                (g_k k).pos).im := by
        by_contra hnot
        rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
        have hfreq : ∀ N : ℕ, ∃ k ≥ N, ∃ t ∈ Icc (g_k k).startParam (g_k k).endParam,
            (poly.boundaryParam t - (g_k k).pos).re * ((g_k k).firstEndpoint - (g_k k).pos).re +
            (poly.boundaryParam t - (g_k k).pos).im * ((g_k k).firstEndpoint - (g_k k).pos).im ≤
              0 := fun N => by
          obtain ⟨k, hkN, hk⟩ := hnot N; push Not at hk; exact ⟨k, hkN, hk⟩
        choose nextK hnextK_ge nextT hnextT_in hnextT_le using hfreq
        let φ : ℕ → ℕ := Nat.rec (nextK 0) (fun _ prev => nextK (prev + 1))
        have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m =>
          Nat.lt_of_succ_le (hnextK_ge (φ m + 1))
        let t : ℕ → ℝ := fun m => Nat.casesOn m (nextT 0) (fun m' => nextT (φ m' + 1))
        have ht_prop : ∀ m, t m ∈ Icc (g_k (φ m)).startParam (g_k (φ m)).endParam ∧
            (poly.boundaryParam (t m) - (g_k (φ m)).pos).re *
              ((g_k (φ m)).firstEndpoint - (g_k (φ m)).pos).re +
            (poly.boundaryParam (t m) - (g_k (φ m)).pos).im *
              ((g_k (φ m)).firstEndpoint - (g_k (φ m)).pos).im ≤ 0 := fun m => by
          cases m with
          | zero => exact ⟨hnextT_in 0, hnextT_le 0⟩
          | succ m' => exact ⟨hnextT_in (φ m' + 1), hnextT_le (φ m' + 1)⟩
        have hbdd_a : ∃ A : ℝ, ∀ m, A ≤ (g_k (φ m)).startParam := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha.comp hφ_strict.tendsto_atTop) 1 one_pos
          refine ⟨min (g.startParam - 1)
            (-(∑ j ∈ Finset.range N, |(g_k (φ j)).startParam|)), fun m => ?_⟩
          by_cases hm : m < N
          · have hle := Finset.single_le_sum (f := fun j => |(g_k (φ j)).startParam|)
              (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hm)
            exact le_trans (min_le_right _ _) (by linarith [neg_abs_le ((g_k (φ m)).startParam)])
          · push Not at hm
            have hd := hN m hm
            dsimp only [Function.comp_apply] at hd
            rw [Real.dist_eq, abs_lt] at hd
            exact le_trans (min_le_left _ _) (by linarith)
        have hbdd_b : ∃ B : ℝ, ∀ m, (g_k (φ m)).endParam ≤ B := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hb.comp hφ_strict.tendsto_atTop) 1 one_pos
          refine ⟨max (g.endParam + 1)
            (∑ j ∈ Finset.range N, |(g_k (φ j)).endParam|), fun m => ?_⟩
          by_cases hm : m < N
          · have hle := Finset.single_le_sum (f := fun j => |(g_k (φ j)).endParam|)
              (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hm)
            exact le_trans (le_trans (le_abs_self _) hle) (le_max_right _ _)
          · push Not at hm
            have hd := hN m hm
            dsimp only [Function.comp_apply] at hd
            rw [Real.dist_eq, abs_lt] at hd
            exact le_trans (by linarith) (le_max_left _ _)
        obtain ⟨A, hA⟩ := hbdd_a
        obtain ⟨B, hB⟩ := hbdd_b
        have ht_inAB : ∀ m, t m ∈ Icc A B := fun m =>
          ⟨le_trans (hA m) (ht_prop m).1.1, le_trans (ht_prop m).1.2 (hB m)⟩
        obtain ⟨t₀, _, ψ, hψ_strict, ht₀⟩ := isCompact_Icc.isSeqCompact ht_inAB
        have hcomp := hφ_strict.comp hψ_strict
        have ht₀_lo : g.startParam ≤ t₀ :=
          le_of_tendsto_of_tendsto (ha.comp hcomp.tendsto_atTop) ht₀
            (Filter.Eventually.of_forall fun m => (ht_prop (ψ m)).1.1)
        have ht₀_hi : t₀ ≤ g.endParam :=
          le_of_tendsto_of_tendsto ht₀ (hb.comp hcomp.tendsto_atTop)
            (Filter.Eventually.of_forall fun m => (ht_prop (ψ m)).1.2)
        have hdot_lim : Tendsto (fun m =>
            (poly.boundaryParam (t (ψ m)) - (g_k (φ (ψ m))).pos).re *
              ((g_k (φ (ψ m))).firstEndpoint - (g_k (φ (ψ m))).pos).re +
            (poly.boundaryParam (t (ψ m)) - (g_k (φ (ψ m))).pos).im *
              ((g_k (φ (ψ m))).firstEndpoint - (g_k (φ (ψ m))).pos).im)
            atTop (𝓝 ((poly.boundaryParam t₀ - g.pos).re * u.re +
              (poly.boundaryParam t₀ - g.pos).im * u.im)) := by
          have h1 := ((poly.continuous_boundaryParam.tendsto t₀).comp ht₀).sub
            (hp.comp hcomp.tendsto_atTop)
          have h2 := htu.comp hcomp.tendsto_atTop
          exact ((Complex.continuous_re.tendsto _ |>.comp h1).mul
            (Complex.continuous_re.tendsto _ |>.comp h2)).add
            ((Complex.continuous_im.tendsto _ |>.comp h1).mul
            (Complex.continuous_im.tendsto _ |>.comp h2))
        have hle0 : (poly.boundaryParam t₀ - g.pos).re * u.re +
            (poly.boundaryParam t₀ - g.pos).im * u.im ≤ 0 :=
          le_of_tendsto hdot_lim (Filter.Eventually.of_forall fun m => (ht_prop (ψ m)).2)
        have hgt0 := hex_neg (poly.boundaryParam t₀)
          (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t₀, ⟨ht₀_lo, ht₀_hi⟩, rfl⟩)
        linarith
      have hz_pos := (ccwAngle0_eq_zero_iff hu hv).mp hccw_ne
      have hz_slit : v / u ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hz_pos.1)
      have harg0 : (v / u).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hz_pos.1.le, hz_pos.2⟩
      have harg_t : Tendsto (fun k =>
          (((g_k k).lastEndpoint - (g_k k).pos) / ((g_k k).firstEndpoint - (g_k k).pos)).arg)
          atTop (𝓝 0) :=
        harg0 ▸ (Complex.continuousAt_arg hz_slit).tendsto.comp (htv.div htu hu)
      have hev_eps : ∀ᶠ k in atTop,
          (((g_k k).lastEndpoint - (g_k k).pos) / ((g_k k).firstEndpoint - (g_k k).pos)).arg < ε :=
        harg_t.eventually (gt_mem_nhds hε)
      filter_upwards [hev_u, hev_v, hev_dot, hev_eps] with k hku hkv hkdot hkeps
      have harg_nn := arg_nonneg_of_sees_in_halfplane hs hccw (g_k k) hku hkdot
      have hccw_eq : ccwAngle0 ((g_k k).firstEndpoint - (g_k k).pos)
          ((g_k k).lastEndpoint - (g_k k).pos) =
          (((g_k k).lastEndpoint - (g_k k).pos) / ((g_k k).firstEndpoint - (g_k k).pos)).arg := by
        rw [ccwAngle0_eq]; split_ifs; rfl
      rw [hga, zero_add]
      by_cases h0 : ccwAngle0 ((g_k k).firstEndpoint - (g_k k).pos)
          ((g_k k).lastEndpoint - (g_k k).pos) ≠ 0
      · rw [guardAngle_eq_coveringAngle_of_ne_zero (sub_ne_zero.mp hku) (sub_ne_zero.mp hkv)
          (by rwa [ContiguousGuard.coveringAngle_eq]), ContiguousGuard.coveringAngle_eq, hccw_eq]
        exact hkeps.le
      · push Not at h0
        have hall_pos : ∀ x ∈ (g_k k).arc,
            0 < (x - (g_k k).pos).re * ((g_k k).firstEndpoint - (g_k k).pos).re +
              (x - (g_k k).pos).im * ((g_k k).firstEndpoint - (g_k k).pos).im := by
          intro x hx
          rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          exact hkdot t ht
        rw [guardAngle_eq_zero_of_dot_pos (sub_ne_zero.mp hku) (sub_ne_zero.mp hkv) h0 hall_pos]
        exact hε.le

/-! ### Unwrapped boundary winding angle `arcWindAngle` -/

/-- Angle increment along a single edge subinterval `[a, b]`. -/
noncomputable def edgeAngleInc {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ)
    (a b : ℝ) : ℝ :=
  if a < b then ((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg else 0

/-- Unwrapped counter-clockwise angle swept by `poly.boundaryParam t - p` over `[a, b]` when
`p ∉ boundaryArc poly a b`. -/
noncomputable def arcWindAngle {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ)
    (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico ⌊a⌋ ⌈b⌉, edgeAngleInc poly p (max a (k : ℝ)) (min b ((k : ℝ) + 1))

theorem edgeAngleInc_bounds {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {k : ℤ} {a b : ℝ}
    (ha : (k : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    0 ≤ edgeAngleInc poly p a b ∧ edgeAngleInc poly p a b < Real.pi ∧
      ((edgeAngleInc poly p a b : ℝ) : Real.Angle) =
        (((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg : Real.Angle) := by
  unfold edgeAngleInc
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [lt_irrefl, ↓reduceIte, le_refl, Real.pi_pos, true_and]
    rw [div_self (sub_ne_zero.mpr (hp_out a ⟨le_rfl, le_rfl⟩)), Complex.arg_one]
  · simp only [hlt, ↓reduceIte]
    have hcr := cross_nonneg_of_sees_same_edge hs hccw ha hab hb hcov
    have hua : poly.boundaryParam a - p ≠ 0 := sub_ne_zero.mpr (hp_out a ⟨le_rfl, hab⟩)
    have him : 0 ≤ ((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).im := by
      rw [div_im_eq_cross_div_normSq]; exact div_nonneg hcr (Complex.normSq_nonneg _)
    have hnn : 0 ≤ ((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg :=
      Complex.arg_nonneg_iff.mpr him
    have hlt_pi : ((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => ?_
      obtain ⟨hre, him0⟩ := Complex.arg_eq_pi_iff.mp heq
      set c := ((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).re
      have hdiv_eq : (poly.boundaryParam b - p) / (poly.boundaryParam a - p) = (c : ℂ) :=
        Complex.ext rfl (by simpa using him0)
      have hvb : poly.boundaryParam b - p = c • (poly.boundaryParam a - p) := by
        have := (div_eq_iff hua).mp hdiv_eq
        simpa [Complex.real_smul] using this
      have h2 : poly.boundaryParam b = p + c • (poly.boundaryParam a - p) := by
        rw [← hvb]; abel
      have hden : 0 < 1 - c := by linarith
      set t' := ((-c) * a + b) / (1 - c)
      have ht'_in : t' ∈ Icc a b :=
        ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩
      set e : Fin n := (ZMod.finEquiv n).symm k
      have hedge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          poly.boundaryParam s = poly e + (s - (k : ℝ)) • (poly (nextVertex e) - poly e) := by
        intro s hsI
        rw [poly.boundaryParam_eq_edgePath k hsI]
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
        change poly.edgePath ℝ e _ = _ at hl; rw [hl]; module
      have hlin' : poly.boundaryParam t' =
          ((-c) / (1 - c)) • poly.boundaryParam a + (1 / (1 - c)) • poly.boundaryParam b := by
        rw [hedge t' ⟨le_trans ha ht'_in.1, le_trans ht'_in.2 hb⟩,
            hedge a ⟨ha, le_trans hab hb⟩, hedge b ⟨le_trans ha hab, hb⟩]
        have hcoef : (-c) / (1 - c) + 1 / (1 - c) = 1 := by field_simp [hden.ne']; ring
        have hcoef2 : (-c) / (1 - c) * (a - (k : ℝ)) + 1 / (1 - c) * (b - (k : ℝ)) =
            t' - (k : ℝ) := by dsimp only [t']; field_simp [hden.ne']; ring
        calc poly e + (t' - (k : ℝ)) • (poly (nextVertex e) - poly e)
            = ((-c) / (1 - c) + 1 / (1 - c)) • poly e +
                ((-c) / (1 - c) * (a - (k : ℝ)) + 1 / (1 - c) * (b - (k : ℝ))) •
                (poly (nextVertex e) - poly e) := by rw [hcoef, one_smul, hcoef2]
          _ = ((-c) / (1 - c)) • (poly e + (a - (k : ℝ)) • (poly (nextVertex e) - poly e)) +
              (1 / (1 - c)) • (poly e + (b - (k : ℝ)) • (poly (nextVertex e) - poly e)) := by
              module
      have hbp_p' : poly.boundaryParam t' = p := by
        rw [hlin', h2]
        have hcoef : (-c) / (1 - c) + 1 / (1 - c) = 1 := by field_simp [hden.ne']; ring
        have hzero : (-c) / (1 - c) + 1 / (1 - c) * c = 0 := by field_simp [hden.ne']; ring
        calc ((-c) / (1 - c)) • poly.boundaryParam a +
              (1 / (1 - c)) • (p + c • (poly.boundaryParam a - p))
            = ((-c) / (1 - c) + 1 / (1 - c)) • p +
              ((-c) / (1 - c) + 1 / (1 - c) * c) • (poly.boundaryParam a - p) := by module
          _ = p := by rw [hcoef, hzero, one_smul, zero_smul, add_zero]
      exact hp_out t' ht'_in hbp_p'
    exact ⟨hnn, hlt_pi, trivial⟩

theorem edgeAngleInc_add {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {k : ℤ} {a c b : ℝ}
    (ha : (k : ℝ) ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ (k : ℝ) + 1)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    edgeAngleInc poly p a c + edgeAngleInc poly p c b = edgeAngleInc poly p a b := by
  have hb1 := edgeAngleInc_bounds hs hccw ha hac (le_trans hcb hb)
    (fun t ht => hcov t ⟨ht.1, le_trans ht.2 hcb⟩)
    (fun t ht => hp_out t ⟨ht.1, le_trans ht.2 hcb⟩)
  have hb2 := edgeAngleInc_bounds hs hccw (le_trans ha hac) hcb hb
    (fun t ht => hcov t ⟨le_trans hac ht.1, ht.2⟩)
    (fun t ht => hp_out t ⟨le_trans hac ht.1, ht.2⟩)
  have hb3 := edgeAngleInc_bounds hs hccw ha (le_trans hac hcb) hb hcov hp_out
  have hua : poly.boundaryParam a - p ≠ 0 := sub_ne_zero.mpr (hp_out a ⟨le_rfl, le_trans hac hcb⟩)
  have huc : poly.boundaryParam c - p ≠ 0 := sub_ne_zero.mpr (hp_out c ⟨hac, hcb⟩)
  have hub : poly.boundaryParam b - p ≠ 0 := sub_ne_zero.mpr (hp_out b ⟨le_trans hac hcb, le_rfl⟩)
  have hcoe : ((edgeAngleInc poly p a c + edgeAngleInc poly p c b : ℝ) : Real.Angle) =
      ((edgeAngleInc poly p a b : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, hb1.2.2, hb2.2.2, hb3.2.2,
      Complex.arg_div_coe_angle huc hua, Complex.arg_div_coe_angle hub huc,
      Complex.arg_div_coe_angle hub hua]
    abel
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  have hm0 : m = 0 := by
    have hlo : -(Real.pi) < 2 * Real.pi * (m : ℝ) := by linarith [hb1.1, hb2.1, hb3.2.1]
    have hhi : 2 * Real.pi * (m : ℝ) < 2 * Real.pi := by linarith [hb1.2.1, hb2.2.1, hb3.1]
    have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero, mul_zero] at hm
  linarith

theorem arcWindAngle_eq_sum_of_bounds {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ)
    {a b : ℝ} {L R : ℤ} (hL : (L : ℝ) ≤ a) (hR : b ≤ (R : ℝ)) :
    arcWindAngle poly p a b =
      ∑ k ∈ Finset.Ico L R, edgeAngleInc poly p (max a (k : ℝ)) (min b ((k : ℝ) + 1)) := by
  unfold arcWindAngle
  have hsub : Finset.Ico ⌊a⌋ ⌈b⌉ ⊆ Finset.Ico L R := fun k hk => by
    simp only [Finset.mem_Ico] at hk ⊢
    exact ⟨le_trans (Int.le_floor.mpr hL) hk.1, lt_of_lt_of_le hk.2 (Int.ceil_le.mpr hR)⟩
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  simp only [Finset.mem_Ico] at hk hnot
  unfold edgeAngleInc
  split_ifs with hlt
  · exfalso
    have h1 : (k : ℝ) < b :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 : a < (k : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
    have hfloor : ⌊a⌋ ≤ k := by
      have : a < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌊a⌋ < k + 1 := Int.floor_lt.mpr this
      omega
    have hceil : k < ⌈b⌉ := Int.lt_ceil.mpr h1
    exact hnot ⟨hfloor, hceil⟩
  · rfl

theorem arcWindAngle_nonneg {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {a b : ℝ}
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    0 ≤ arcWindAngle poly p a b := by
  unfold arcWindAngle
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hlt : max a (k : ℝ) < min b ((k : ℝ) + 1)
  · exact (edgeAngleInc_bounds hs hccw (le_max_right _ _) hlt.le (min_le_right _ _)
      (fun t ht => hcov t ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩)
      (fun t ht => hp_out t ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩)).1
  · unfold edgeAngleInc; simp [hlt]

theorem arcWindAngle_add {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    arcWindAngle poly p a c + arcWindAngle poly p c b = arcWindAngle poly p a b := by
  set L : ℤ := ⌊a⌋
  set R : ℤ := ⌈b⌉
  have hLa : (L : ℝ) ≤ a := Int.floor_le a
  have hLc : (L : ℝ) ≤ c := le_trans hLa hac
  have hRb : b ≤ (R : ℝ) := Int.le_ceil b
  have hRc : c ≤ (R : ℝ) := le_trans hcb hRb
  rw [arcWindAngle_eq_sum_of_bounds poly p hLa hRc,
      arcWindAngle_eq_sum_of_bounds poly p hLc hRb,
      arcWindAngle_eq_sum_of_bounds poly p hLa hRb,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hlo : c ≤ (k : ℝ)
  · have h1 : edgeAngleInc poly p (max a (k : ℝ)) (min c ((k : ℝ) + 1)) = 0 := by
      unfold edgeAngleInc; split_ifs with hlt
      · exfalso; linarith [le_max_right a (k : ℝ), min_le_left c ((k : ℝ) + 1)]
      · rfl
    rw [h1, zero_add, max_eq_right hlo, max_eq_right (le_trans hac hlo)]
  · push Not at hlo
    by_cases hhi : (k : ℝ) + 1 ≤ c
    · have h1 : edgeAngleInc poly p (max c (k : ℝ)) (min b ((k : ℝ) + 1)) = 0 := by
        unfold edgeAngleInc; split_ifs with hlt
        · exfalso; linarith [le_max_left c (k : ℝ), min_le_right b ((k : ℝ) + 1)]
        · rfl
      rw [h1, add_zero, min_eq_right hhi, min_eq_right (le_trans hhi hcb)]
    · push Not at hhi
      rw [min_eq_left hhi.le, max_eq_left hlo.le]
      exact edgeAngleInc_add hs hccw (le_max_right _ _)
        (max_le hac hlo.le) (le_min hcb hhi.le) (min_le_right _ _)
        (fun t ht => hcov t ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩)
        (fun t ht => hp_out t ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩)

theorem arcWindAngle_coe_angle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    ((arcWindAngle poly p a b : ℝ) : Real.Angle) =
      (((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg : Real.Angle) := by
  suffices h : ∀ (N : ℕ) (a b : ℝ), a ≤ b → ⌈b⌉ - ⌊a⌋ ≤ (N : ℤ) →
      (∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t)) →
      (∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) →
      ((arcWindAngle poly p a b : ℝ) : Real.Angle) =
        (((poly.boundaryParam b - p) / (poly.boundaryParam a - p)).arg : Real.Angle) by
    exact h (⌈b⌉ - ⌊a⌋).toNat a b hab (Int.self_le_toNat _) hcov hp_out
  intro N
  induction N with
  | zero =>
    intro a b hab hle _ hp_out
    have hfl : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    have hce : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
    have hle' : (⌈b⌉ : ℝ) ≤ (⌊a⌋ : ℝ) := by exact_mod_cast (by omega : ⌈b⌉ ≤ ⌊a⌋)
    have heq : a = b := le_antisymm hab (by linarith)
    subst heq
    have h0 : arcWindAngle poly p a a = 0 := by
      unfold arcWindAngle
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold edgeAngleInc; split_ifs with hlt
      · exfalso; linarith [le_max_left a (k : ℝ), min_le_left a ((k : ℝ) + 1)]
      · rfl
    rw [h0, div_self (sub_ne_zero.mpr (hp_out a ⟨le_rfl, le_rfl⟩)), Complex.arg_one]
  | succ N ih =>
    intro a b hab hle hcov hp_out
    set k : ℤ := ⌊a⌋
    by_cases hsame : b ≤ (k : ℝ) + 1
    · have hsingle : arcWindAngle poly p a b = edgeAngleInc poly p a b := by
        rw [arcWindAngle_eq_sum_of_bounds poly p (L := k) (R := k + 1)
          (Int.floor_le a) (by push_cast; exact hsame)]
        have hIco : Finset.Ico k (k + 1) = {k} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.sum_singleton, max_eq_left (Int.floor_le a), min_eq_left hsame]
      rw [hsingle]
      exact (edgeAngleInc_bounds hs hccw (Int.floor_le a) hab hsame hcov hp_out).2.2
    · push Not at hsame
      have ha_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
      have hadd := arcWindAngle_add hs hccw ha_lt.le hsame.le hcov hp_out
      rw [← hadd, Real.Angle.coe_add]
      have hpart1 : arcWindAngle poly p a ((k : ℝ) + 1) = edgeAngleInc poly p a ((k : ℝ) + 1) := by
        rw [arcWindAngle_eq_sum_of_bounds poly p (L := k) (R := k + 1)
          (Int.floor_le a) (by push_cast; exact le_rfl)]
        have hIco : Finset.Ico k (k + 1) = {k} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.sum_singleton, max_eq_left (Int.floor_le a), min_eq_left le_rfl]
      rw [hpart1,
        (edgeAngleInc_bounds hs hccw (Int.floor_le a) ha_lt.le le_rfl
          (fun t ht => hcov t ⟨ht.1, le_trans ht.2 hsame.le⟩)
          (fun t ht => hp_out t ⟨ht.1, le_trans ht.2 hsame.le⟩)).2.2]
      have hfl_k1 : ⌊(k : ℝ) + 1⌋ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      have hpart2 := ih ((k : ℝ) + 1) b hsame.le (by rw [hfl_k1]; omega)
        (fun t ht => hcov t ⟨le_trans ha_lt.le ht.1, ht.2⟩)
        (fun t ht => hp_out t ⟨le_trans ha_lt.le ht.1, ht.2⟩)
      rw [hpart2]
      have hua : poly.boundaryParam a - p ≠ 0 := sub_ne_zero.mpr (hp_out a ⟨le_rfl, hab⟩)
      have huk : poly.boundaryParam ((k : ℝ) + 1) - p ≠ 0 :=
        sub_ne_zero.mpr (hp_out _ ⟨ha_lt.le, hsame.le⟩)
      have hub : poly.boundaryParam b - p ≠ 0 := sub_ne_zero.mpr (hp_out b ⟨hab, le_rfl⟩)
      rw [Complex.arg_div_coe_angle huk hua, Complex.arg_div_coe_angle hub huk,
        Complex.arg_div_coe_angle hub hua]
      abel

theorem continuousOn_arcWindAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {a b : ℝ}
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    ContinuousOn (fun t => arcWindAngle poly p a t) (Icc a b) := by
  intro t₀ ht₀
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht₀, Metric.continuousAt_iff]
  intro ε hε
  set u₀ := poly.boundaryParam t₀ - p
  have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr (hp_out t₀ ht₀)
  have hdiv_t0 : u₀ / u₀ = 1 := div_self hu₀
  have hcont_div : ContinuousAt (fun t => (poly.boundaryParam t - p) / u₀) t₀ :=
    (poly.continuous_boundaryParam.continuousAt.sub continuousAt_const).div_const _
  have hcont_arg : ContinuousAt (fun t => ((poly.boundaryParam t - p) / u₀).arg) t₀ :=
    (Complex.continuousAt_arg (hdiv_t0 ▸ Complex.one_mem_slitPlane)).comp (f := fun t =>
      (poly.boundaryParam t - p) / u₀) hcont_div
  have hcont_arg_inv : ContinuousAt (fun t => (u₀ / (poly.boundaryParam t - p)).arg) t₀ := by
    have hdiv2 : ContinuousAt (fun t => u₀ / (poly.boundaryParam t - p)) t₀ :=
      continuousAt_const.div (poly.continuous_boundaryParam.continuousAt.sub continuousAt_const) hu₀
    exact (Complex.continuousAt_arg (hdiv_t0 ▸ Complex.one_mem_slitPlane)).comp
      (f := fun t => u₀ / (poly.boundaryParam t - p)) hdiv2
  set η := min ε (Real.pi / 4)
  have hη : 0 < η := lt_min hε (by linarith [Real.pi_pos])
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hcont_arg η hη
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hcont_arg_inv η hη
  refine ⟨min (min δ₁ δ₂) (1 / 2), lt_min (lt_min hδ₁ hδ₂) (by norm_num), fun x hx => ?_⟩
  have hdx : dist x.val t₀ < min (min δ₁ δ₂) (1 / 2) := hx
  have hdx1 : dist x.val t₀ < δ₁ :=
    lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdx2 : dist x.val t₀ < δ₂ :=
    lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdx_half : |x.val - t₀| < 1 / 2 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hdx (min_le_right _ _)
  -- Any subinterval `[s₁, s₂] ⊆ (t₀ - δ₁, t₀ + δ₁)` of length `< 1/2` has `arcWindAngle < π`!
  have hsmall_pi : ∀ {s₁ s₂ : ℝ}, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (∀ s ∈ Icc s₁ s₂, dist s t₀ < δ₁) → s₂ - s₁ < 1 / 2 →
      arcWindAngle poly p s₁ s₂ < Real.pi := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂ hdist hdiff
    set k := ⌊s₁⌋
    have hceil : s₂ ≤ (k : ℝ) + 2 := by linarith [Int.lt_floor_add_one s₁]
    rw [arcWindAngle_eq_sum_of_bounds poly p (L := k) (R := k + 2) (Int.floor_le s₁)
      (by push_cast; exact hceil)]
    have hIco : Finset.Ico k (k + 2) = {k, k + 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_pair (by omega)]
    have hpiece : ∀ j : ℤ,
        edgeAngleInc poly p (max s₁ (j : ℝ)) (min s₂ ((j : ℝ) + 1)) < Real.pi / 2 := by
      intro j
      by_cases hlt : max s₁ (j : ℝ) < min s₂ ((j : ℝ) + 1)
      · set v₁ := max s₁ (j : ℝ)
        set v₂ := min s₂ ((j : ℝ) + 1)
        have hv₁_in : v₁ ∈ Icc s₁ s₂ := ⟨le_max_left _ _, le_trans hlt.le (min_le_left _ _)⟩
        have hv₂_in : v₂ ∈ Icc s₁ s₂ := ⟨le_trans (le_max_left _ _) hlt.le, min_le_left _ _⟩
        have hb' := edgeAngleInc_bounds hs hccw (le_max_right _ _) hlt.le (min_le_right _ _)
          (fun t ht => hcov t ⟨le_trans hs₁ (le_trans hv₁_in.1 ht.1),
            le_trans ht.2 (le_trans hv₂_in.2 hs₂)⟩)
          (fun t ht => hp_out t ⟨le_trans hs₁ (le_trans hv₁_in.1 ht.1),
            le_trans ht.2 (le_trans hv₂_in.2 hs₂)⟩)
        have harg1 : |((poly.boundaryParam v₁ - p) / u₀).arg| < Real.pi / 4 := by
          have := h1 (hdist v₁ hv₁_in)
          rw [hdiv_t0, Complex.arg_one, Real.dist_eq, sub_zero] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have harg2 : |((poly.boundaryParam v₂ - p) / u₀).arg| < Real.pi / 4 := by
          have := h1 (hdist v₂ hv₂_in)
          rw [hdiv_t0, Complex.arg_one, Real.dist_eq, sub_zero] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have hcoe : ((edgeAngleInc poly p v₁ v₂ : ℝ) : Real.Angle) =
            ((((poly.boundaryParam v₂ - p) / u₀).arg -
              ((poly.boundaryParam v₁ - p) / u₀).arg : ℝ) : Real.Angle) := by
          rw [hb'.2.2, Real.Angle.coe_sub]
          have hdiv_eq : (poly.boundaryParam v₂ - p) / (poly.boundaryParam v₁ - p) =
              ((poly.boundaryParam v₂ - p) / u₀) / ((poly.boundaryParam v₁ - p) / u₀) := by
            rw [div_div_div_cancel_right₀ hu₀]
          rw [hdiv_eq]
          exact Complex.arg_div_coe_angle
            (div_ne_zero (sub_ne_zero.mpr (hp_out v₂ ⟨le_trans hs₁ hv₂_in.1,
              le_trans hv₂_in.2 hs₂⟩)) hu₀)
            (div_ne_zero (sub_ne_zero.mpr (hp_out v₁ ⟨le_trans hs₁ hv₁_in.1,
              le_trans hv₁_in.2 hs₂⟩)) hu₀)
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
        have hm0 : m = 0 := by
          have h1a := (abs_lt.mp harg1).1; have h1b := (abs_lt.mp harg1).2
          have h2a := (abs_lt.mp harg2).1; have h2b := (abs_lt.mp harg2).2
          have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, hb'.1]
          have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos, hb'.2.1]
          have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
          have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rw [hm0, Int.cast_zero, mul_zero] at hm
        have h1a := (abs_lt.mp harg1).1; have h2b := (abs_lt.mp harg2).2
        linarith
      · unfold edgeAngleInc; simp only [hlt, ↓reduceIte]; linarith [Real.pi_pos]
    linarith [hpiece k, hpiece (k + 1)]
  rcases le_total t₀ x.val with hle | hle
  · have hadd := arcWindAngle_add hs hccw ht₀.1 hle
      (fun t ht => hcov t ⟨ht.1, le_trans ht.2 x.property.2⟩)
      (fun t ht => hp_out t ⟨ht.1, le_trans ht.2 x.property.2⟩)
    have hnn := arcWindAngle_nonneg hs hccw
      (fun t ht => hcov t ⟨le_trans ht₀.1 ht.1, le_trans ht.2 x.property.2⟩)
      (fun t ht => hp_out t ⟨le_trans ht₀.1 ht.1, le_trans ht.2 x.property.2⟩)
    have hdist_in : ∀ s ∈ Icc t₀ x.val, dist s t₀ < δ₁ := fun s hsI => by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hsI.1])]
      have : |x.val - t₀| < δ₁ := by simpa [Real.dist_eq] using hdx1
      rw [abs_of_nonneg (by linarith)] at this; linarith [hsI.2]
    have hlt_pi := hsmall_pi ht₀.1 hle x.property.2 hdist_in
      (by rw [abs_of_nonneg (by linarith)] at hdx_half; linarith)
    have hcoe := arcWindAngle_coe_angle hs hccw hle
      (fun t ht => hcov t ⟨le_trans ht₀.1 ht.1, le_trans ht.2 x.property.2⟩)
      (fun t ht => hp_out t ⟨le_trans ht₀.1 ht.1, le_trans ht.2 x.property.2⟩)
    have harg_small : |((poly.boundaryParam x.val - p) / u₀).arg| < η := by
      have := h1 hdx1
      rwa [hdiv_t0, Complex.arg_one, Real.dist_eq, sub_zero] at this
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
    have hm0 : m = 0 := by
      have harg_lt : |((poly.boundaryParam x.val - p) / u₀).arg| < Real.pi / 4 :=
        lt_of_lt_of_le harg_small (min_le_right _ _)
      have h1a := (abs_lt.mp harg_lt).1; have h1b := (abs_lt.mp harg_lt).2
      have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hm0, Int.cast_zero, mul_zero] at hm
    have heq_w : arcWindAngle poly p t₀ x.val = ((poly.boundaryParam x.val - p) / u₀).arg := by
      linarith
    change dist (arcWindAngle poly p a x.val) (arcWindAngle poly p a t₀) < ε
    rw [Real.dist_eq, ← hadd, add_sub_cancel_left, abs_of_nonneg hnn, heq_w]
    exact lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le harg_small (min_le_left _ _))
  · have hadd := arcWindAngle_add hs hccw x.property.1 hle
      (fun t ht => hcov t ⟨ht.1, le_trans ht.2 ht₀.2⟩)
      (fun t ht => hp_out t ⟨ht.1, le_trans ht.2 ht₀.2⟩)
    have hnn := arcWindAngle_nonneg hs hccw
      (fun t ht => hcov t ⟨le_trans x.property.1 ht.1, le_trans ht.2 ht₀.2⟩)
      (fun t ht => hp_out t ⟨le_trans x.property.1 ht.1, le_trans ht.2 ht₀.2⟩)
    have hdist_in : ∀ s ∈ Icc x.val t₀, dist s t₀ < δ₁ := fun s hsI => by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hsI.2])]
      have : |x.val - t₀| < δ₁ := by simpa [Real.dist_eq] using hdx1
      rw [abs_of_nonpos (by linarith)] at this; linarith [hsI.1]
    have hlt_pi := hsmall_pi x.property.1 hle ht₀.2 hdist_in (by
      have := (abs_lt.mp hdx_half).1; linarith)
    have hcoe := arcWindAngle_coe_angle hs hccw hle
      (fun t ht => hcov t ⟨le_trans x.property.1 ht.1, le_trans ht.2 ht₀.2⟩)
      (fun t ht => hp_out t ⟨le_trans x.property.1 ht.1, le_trans ht.2 ht₀.2⟩)
    have harg_small : |(u₀ / (poly.boundaryParam x.val - p)).arg| < η := by
      have := h2 hdx2
      rwa [hdiv_t0, Complex.arg_one, Real.dist_eq, sub_zero] at this
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
    have hm0 : m = 0 := by
      have harg_lt : |(u₀ / (poly.boundaryParam x.val - p)).arg| < Real.pi / 4 :=
        lt_of_lt_of_le harg_small (min_le_right _ _)
      have h1a := (abs_lt.mp harg_lt).1; have h1b := (abs_lt.mp harg_lt).2
      have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hm0, Int.cast_zero, mul_zero] at hm
    have heq_w : arcWindAngle poly p x.val t₀ = (u₀ / (poly.boundaryParam x.val - p)).arg := by
      linarith
    change dist (arcWindAngle poly p a x.val) (arcWindAngle poly p a t₀) < ε
    rw [Real.dist_eq, ← hadd, show arcWindAngle poly p a x.val -
      (arcWindAngle poly p a x.val + arcWindAngle poly p x.val t₀) =
        -arcWindAngle poly p x.val t₀ by ring, abs_neg, abs_of_nonneg hnn, heq_w]
    exact lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le harg_small (min_le_left _ _))

/-! ### Generic-ray visibility uniqueness and `guardAngle_eq_arcWindAngle` -/

/-- Two distinct visible boundary points cannot lie on the same open ray from `p` unless the closer
point is a vertex or lies on a polygon edge parallel to the ray. -/
theorem no_two_visible_on_generic_ray {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p d : ℂ} (hd : d ≠ 0)
    (hno_v : ∀ i : Fin n, poly i ≠ p → cross d (poly i - p) ≠ 0)
    (hno_e : ∀ i : Fin n, cross d (poly (nextVertex i) - poly i) ≠ 0)
    {t₁ t₂ : ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (hx₁ : poly.boundaryParam t₁ = p + r₁ • d)
    (hx₂ : poly.boundaryParam t₂ = p + r₂ • d)
    (hs₁ : Sees poly p (poly.boundaryParam t₁))
    (hs₂ : Sees poly p (poly.boundaryParam t₂)) : False := by
  suffices h : ∀ (ta tb ra rb : ℝ), 0 < ra → ra < rb →
      poly.boundaryParam ta = p + ra • d → poly.boundaryParam tb = p + rb • d →
      Sees poly p (poly.boundaryParam tb) → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h t₁ t₂ r₁ r₂ hr₁ hlt hx₁ hx₂ hs₂
    · exact h t₂ t₁ r₂ r₁ hr₂ hgt hx₂ hx₁ hs₁
  intro ta tb ra rb hra hlt hxa hxb hsb
  set k : ℤ := ⌊ta⌋
  set e : Fin n := (ZMod.finEquiv n).symm k
  set s₀ : ℝ := ta - (k : ℝ)
  have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le ta), by linarith [Int.lt_floor_add_one ta]⟩
  have hbp_a : poly.boundaryParam ta = poly.edgePath ℝ e s₀ :=
    poly.boundaryParam_eq_edgePath k ⟨Int.floor_le ta, (Int.lt_floor_add_one ta).le⟩
  have hx_ne_p : poly.boundaryParam ta ≠ p := by
    rw [hxa]; intro h
    have h0 : ra • d = 0 := by rw [← add_sub_cancel_left p (ra • d), h, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact hd h2
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h0 => by
    have hve : poly.boundaryParam ta = poly e := by rw [hbp_a, ← h0]; simp [Polygon.edgePath]
    have hcr := hno_v e (hve ▸ hx_ne_p)
    rw [← hve, hxa, add_sub_cancel_left, cross_smul_right, cross_self, mul_zero] at hcr
    exact hcr rfl
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h1 => by
    have hve : poly.boundaryParam ta = poly (nextVertex e) := by
      rw [hbp_a, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate]
    have hcr := hno_v (nextVertex e) (hve ▸ hx_ne_p)
    rw [← hve, hxa, add_sub_cancel_left, cross_smul_right, cross_self, mul_zero] at hcr
    exact hcr rfl
  have htIoo : (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨ρ, hρ, _, hright⟩ := exists_ball_edge_halfdisks hs hccw e htIoo
  have hbp_e : poly.boundaryParam ((e.val : ℝ) + s₀) = poly.boundaryParam ta := by
    rw [poly.boundaryParam_natCast_add e hs₀_Icc, hbp_a]
  rw [hbp_e] at hright
  set ue := poly (nextVertex e) - poly e
  have hcr_ne : cross ue d ≠ 0 := fun h0 => hno_e e (by rw [cross_antisymm, h0, neg_zero])
  set sgn : ℝ := if cross ue d < 0 then 1 else -1
  have hprod_neg : sgn * cross ue d < 0 := by
    dsimp only [sgn]; split_ifs with hneg
    · linarith
    · push Not at hneg
      have hpos : 0 < cross ue d := lt_of_le_of_ne hneg (Ne.symm hcr_ne)
      linarith
  set τ := min (min ra (rb - ra) / 2) (ρ / (2 * ‖d‖))
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hρ (mul_pos two_pos hdn))
  set z := poly.boundaryParam ta + (sgn * τ) • d
  have hz_seg : z ∈ segment ℝ p (poly.boundaryParam tb) := by
    rw [segment_eq_image']
    have htau_le : τ ≤ min ra (rb - ra) / 2 := min_le_left _ _
    have htau_ra : τ ≤ ra / 2 :=
      le_trans htau_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have htau_rb : τ ≤ (rb - ra) / 2 :=
      le_trans htau_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hnum_nn : 0 ≤ ra + sgn * τ := by dsimp only [sgn]; split_ifs <;> linarith
    have hnum_le : ra + sgn * τ ≤ rb := by dsimp only [sgn]; split_ifs <;> linarith
    refine ⟨(ra + sgn * τ) / rb,
      ⟨div_nonneg hnum_nn (by linarith), (div_le_one (by linarith)).mpr hnum_le⟩, ?_⟩
    dsimp only [z]; rw [hxa, hxb, add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ (by linarith : rb ≠ 0)]; module
  have hz_ball : z ∈ Metric.ball (poly.boundaryParam ta) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - poly.boundaryParam ta = (sgn * τ) • d := by dsimp only [z]; abel
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul, abs_of_pos hτ]
    have h1 : τ ≤ ρ / (2 * ‖d‖) := min_le_right _ _
    have h2 : ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp [hdn.ne']
    have h3 := (mul_le_mul_of_nonneg_right h1 hdn.le).trans h2.le
    linarith
  have hz_right : cross ue (z - poly e) < 0 := by
    have hedge_a : poly.boundaryParam ta = poly e + s₀ • ue := by
      rw [hbp_a]
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
      change poly.edgePath ℝ e s₀ = _ at hl; rw [hl]; dsimp only [ue]; module
    have hsub : z - poly e = s₀ • ue + (sgn * τ) • d := by
      dsimp only [z]; rw [hedge_a]; module
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
      cross_smul_right]
    have : sgn * τ * cross ue d = τ * (sgn * cross ue d) := by ring
    rw [this]; exact mul_neg_of_pos_of_neg hτ hprod_neg
  exact hright ⟨hz_ball, hz_right⟩ (hsb.segment_subset hz_seg)

/-- Every open interval `(c₁, c₂)` of angles contains an angle avoiding finitely many forbidden
angles modulo `π`. -/
theorem exists_angle_avoiding_finset {c₁ c₂ : ℝ} (h : c₁ < c₂) (bad : Finset ℝ) :
    ∃ φ ∈ Ioo c₁ c₂, ∀ b ∈ bad, ∀ k : ℤ, φ ≠ b + (k : ℝ) * Real.pi := by
  let badAll : Finset ℝ :=
    bad.biUnion fun b =>
      (Finset.Icc (⌊(c₁ - b) / Real.pi⌋ - 1) (⌈(c₂ - b) / Real.pi⌉ + 1)).image
        fun k : ℤ => b + (k : ℝ) * Real.pi
  have hinf : (Ioo c₁ c₂).Infinite := Set.Ioo_infinite h
  obtain ⟨φ, hφ_in, hφ_not⟩ := hinf.exists_notMem_finset badAll
  refine ⟨φ, hφ_in, fun b hb k heq => hφ_not ?_⟩
  simp only [badAll, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  refine ⟨b, hb, k, ⟨?_, ?_⟩, heq.symm⟩
  · have h1 : (c₁ - b) / Real.pi < (k : ℝ) := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [hφ_in.1]
    have h2 : ⌊(c₁ - b) / Real.pi⌋ ≤ k :=
      Int.floor_le_iff.mpr (by exact_mod_cast (by linarith : (c₁ - b) / Real.pi < (k : ℝ) + 1))
    omega
  · have h1 : (k : ℝ) < (c₂ - b) / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [hφ_in.2]
    have h2 : k ≤ ⌈(c₂ - b) / Real.pi⌉ := by
      have : (k : ℝ) ≤ (⌈(c₂ - b) / Real.pi⌉ : ℝ) := le_trans h1.le (Int.le_ceil _)
      exact_mod_cast this
    omega

/-- When `b - a < n` and `p ∉ boundaryArc poly a b`, the unwrapped angle is at most `2π`. -/
theorem arcWindAngle_le_two_pi {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hspan : b - a < (n : ℝ))
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc a b, poly.boundaryParam t ≠ p) :
    arcWindAngle poly p a b ≤ 2 * Real.pi := by
  by_contra hgt; push Not at hgt
  set u₀ := poly.boundaryParam a - p
  have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr (hp_out a ⟨le_rfl, hab⟩)
  let bad : Finset ℝ :=
    (Finset.univ.image fun i : Fin n => (poly i - p).arg - u₀.arg) ∪
    (Finset.univ.image fun i : Fin n => (poly (nextVertex i) - poly i).arg - u₀.arg)
  obtain ⟨φ, hφ_in, hφ_ok⟩ := exists_angle_avoiding_finset (sub_pos.mpr hgt) bad
  have hcont := continuousOn_arcWindAngle hs hccw hcov hp_out
  have hf_a : arcWindAngle poly p a a = 0 := by
    unfold arcWindAngle
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold edgeAngleInc; split_ifs with hlt
    · exfalso; linarith [le_max_left a (k : ℝ), min_le_left a ((k : ℝ) + 1)]
    · rfl
  have hφ_mem : φ ∈ Icc (arcWindAngle poly p a a) (arcWindAngle poly p a b) :=
    ⟨by rw [hf_a]; exact hφ_in.1.le, by linarith [hφ_in.2, Real.pi_pos]⟩
  have hφ2_mem : φ + 2 * Real.pi ∈ Icc (arcWindAngle poly p a a) (arcWindAngle poly p a b) :=
    ⟨by rw [hf_a]; linarith [hφ_in.1, Real.pi_pos], by linarith [hφ_in.2]⟩
  obtain ⟨t₁, ht₁_in, ht₁_eq⟩ := intermediate_value_Icc hab hcont hφ_mem
  obtain ⟨t₂, ht₂_in, ht₂_eq⟩ := intermediate_value_Icc hab hcont hφ2_mem
  dsimp only at ht₁_eq ht₂_eq
  have ht₁₂_ne : t₁ ≠ t₂ := fun h => by rw [h] at ht₁_eq; linarith [Real.pi_pos]
  set d : ℂ := Complex.exp (Complex.I * ((u₀.arg + φ : ℝ) : ℂ))
  have hd_ne : d ≠ 0 := Complex.exp_ne_zero _
  have hray_pt : ∀ {t : ℝ} (ht : t ∈ Icc a b),
      ((arcWindAngle poly p a t : ℝ) : Real.Angle) = (φ : Real.Angle) →
      ∃ r : ℝ, 0 < r ∧ poly.boundaryParam t = p + r • d := by
    intro t ht hang
    have hcoe := arcWindAngle_coe_angle hs hccw ht.1
      (fun s hsI => hcov s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
      (fun s hsI => hp_out s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
    have hut : poly.boundaryParam t - p ≠ 0 := sub_ne_zero.mpr (hp_out t ht)
    rw [hang, Complex.arg_div_coe_angle hut hu₀] at hcoe
    have harg_eq : ((poly.boundaryParam t - p).arg : Real.Angle) =
        ((u₀.arg + φ : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add]; exact eq_add_of_sub_eq' hcoe.symm
    have hexp_eq : Complex.exp (Complex.I * ((poly.boundaryParam t - p).arg : ℂ)) = d := by
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp harg_eq
      dsimp only [d]
      have hsub : (poly.boundaryParam t - p).arg = u₀.arg + φ + 2 * Real.pi * (m : ℝ) := by linarith
      rw [hsub, Complex.ofReal_add, mul_add, Complex.exp_add]
      have h1 : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [h1, mul_one]
    refine ⟨‖poly.boundaryParam t - p‖, norm_pos_iff.mpr hut, ?_⟩
    have hpolar := Complex.norm_mul_exp_arg_mul_I (poly.boundaryParam t - p)
    rw [mul_comm (Complex.arg _ : ℂ) Complex.I, hexp_eq] at hpolar
    rw [Complex.real_smul, hpolar]; abel
  obtain ⟨r₁, hr₁, hx₁⟩ := hray_pt ht₁_in (by rw [ht₁_eq])
  obtain ⟨r₂, hr₂, hx₂⟩ := hray_pt ht₂_in
    (by rw [ht₂_eq, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero])
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have hbp_eq : poly.boundaryParam t₁ = poly.boundaryParam t₂ := by rw [hx₁, hx₂, heq]
    obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp hbp_eq
    have hc0 : c = 0 := by
      have h1 : -(n : ℝ) < (c : ℝ) * (n : ℝ) := by linarith [ht₁_in.1, ht₁_in.2, ht₂_in.1, ht₂_in.2]
      have h2 : (c : ℝ) * (n : ℝ) < (n : ℝ) := by linarith [ht₁_in.1, ht₁_in.2, ht₂_in.1, ht₂_in.2]
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hlo : (-1 : ℝ) < (c : ℝ) := by nlinarith
      have hhi : (c : ℝ) < (1 : ℝ) := by nlinarith
      have hlo' : (-1 : ℤ) < c := by exact_mod_cast hlo
      have hhi' : c < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hc0, Int.cast_zero, zero_mul, add_zero] at hc
    exact ht₁₂_ne hc.symm
  have hnot_col_d : ∀ {z : ℂ}, z ≠ 0 → (z.arg - u₀.arg ∈ bad) → cross d z ≠ 0 := by
    intro z hz hmem hcr0
    have him0 : (z / d).im = 0 := by rw [div_im_eq_cross_div_normSq, hcr0, zero_div]
    have harg_div : (z / d).arg = 0 ∨ (z / d).arg = Real.pi := by
      rcases lt_or_gt_of_ne (show (z / d).re ≠ 0 from fun h0 =>
          div_ne_zero hz hd_ne (Complex.ext h0 him0)) with hneg | hpos
      · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hneg, him0⟩)
      · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hpos.le, him0⟩)
    have hd_arg : (d.arg : Real.Angle) = ((u₀.arg + φ : ℝ) : Real.Angle) := by
      dsimp only [d]; rw [mul_comm Complex.I _, Complex.arg_exp_mul_I]
      exact Real.Angle.coe_toIocMod _ _
    have hdiv_coe : (((z / d).arg : ℝ) : Real.Angle) =
        (z.arg : Real.Angle) - (d.arg : Real.Angle) :=
      Complex.arg_div_coe_angle hz hd_ne
    rw [hd_arg] at hdiv_coe
    rcases harg_div with h0 | hpi
    · rw [h0] at hdiv_coe
      have heqA : ((φ : ℝ) : Real.Angle) = ((z.arg - u₀.arg : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_add] at hdiv_coe
        rw [Real.Angle.coe_sub]
        have : (z.arg : Real.Angle) = (u₀.arg : Real.Angle) + (φ : Real.Angle) :=
          eq_of_sub_eq_zero hdiv_coe.symm
        rw [this]; abel
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp heqA
      exact hφ_ok _ hmem (2 * k) (by push_cast; linarith)
    · rw [hpi] at hdiv_coe
      have heqA : ((φ : ℝ) : Real.Angle) = ((z.arg - u₀.arg - Real.pi : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_add] at hdiv_coe
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub]
        have : (z.arg : Real.Angle) - ((u₀.arg : Real.Angle) + (φ : Real.Angle)) =
            (Real.pi : Real.Angle) := hdiv_coe.symm
        rw [← this]; abel
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp heqA
      exact hφ_ok _ hmem (2 * k - 1) (by push_cast; linarith)
  refine no_two_visible_on_generic_ray hs hccw hd_ne (fun i hi => ?_) (fun i => ?_) hr₁ hr₂ hr_ne
    hx₁ hx₂ (hcov t₁ ht₁_in) (hcov t₂ ht₂_in)
  · exact hnot_col_d (sub_ne_zero.mpr hi)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · exact hnot_col_d (sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- When `g.pos ∉ g.arc` and `g.endParam - g.startParam < n`, `guardAngle g` equals the unwrapped
winding angle `arcWindAngle poly g.pos g.startParam g.endParam`. -/
theorem guardAngle_eq_arcWindAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (g : ContiguousGuard poly)
    (hspan : g.endParam - g.startParam < (n : ℝ))
    (hp_out : ∀ t ∈ Icc g.startParam g.endParam, poly.boundaryParam t ≠ g.pos) :
    guardAngle g = arcWindAngle poly g.pos g.startParam g.endParam := by
  set a := g.startParam
  set b := g.endParam
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu : u ≠ 0 := by
    dsimp only [u]; rw [ContiguousGuard.firstEndpoint_eq]
    exact sub_ne_zero.mpr (hp_out a ⟨le_rfl, g.param_le⟩)
  have hv : v ≠ 0 := by
    dsimp only [v]; rw [ContiguousGuard.lastEndpoint_eq]
    exact sub_ne_zero.mpr (hp_out b ⟨g.param_le, le_rfl⟩)
  have hθ_nn := arcWindAngle_nonneg hs hccw g.covers hp_out
  have hθ_le := arcWindAngle_le_two_pi hs hccw g.param_le hspan g.covers hp_out
  have hcoe := arcWindAngle_coe_angle hs hccw g.param_le g.covers hp_out
  rw [← ContiguousGuard.firstEndpoint_eq, ← ContiguousGuard.lastEndpoint_eq,
      ← ccwAngle0_coe_angle u v] at hcoe
  rcases eq_or_lt_of_le hθ_nn with h0 | hpos
  · have hθ0 : arcWindAngle poly g.pos a b = 0 := h0.symm
    have hccw0 : ccwAngle0 u v = 0 := by
      rw [hθ0] at hcoe
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe.symm
      have hm0 : m = 0 := by
        have h1 := ccwAngle0_nonneg u v; have h2 := ccwAngle0_lt_two_pi u v
        have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, mul_zero] at hm; linarith
    have hall_dot : ∀ x ∈ g.arc, 0 < (x - g.pos).re * u.re + (x - g.pos).im * u.im := by
      rintro _ hx
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have hadd := arcWindAngle_add hs hccw ht.1 ht.2 g.covers hp_out
      have hnn1 := arcWindAngle_nonneg hs hccw
        (fun s hsI => g.covers s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
        (fun s hsI => hp_out s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
      have hnn2 := arcWindAngle_nonneg hs hccw
        (fun s hsI => g.covers s ⟨le_trans ht.1 hsI.1, hsI.2⟩)
        (fun s hsI => hp_out s ⟨le_trans ht.1 hsI.1, hsI.2⟩)
      have hwt0 : arcWindAngle poly g.pos a t = 0 := by linarith
      have hcoet := arcWindAngle_coe_angle hs hccw ht.1
        (fun s hsI => g.covers s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
        (fun s hsI => hp_out s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
      rw [hwt0, ← ContiguousGuard.firstEndpoint_eq] at hcoet
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoet.symm
      have hm0 : m = 0 := by
        have h1 := Complex.neg_pi_lt_arg ((poly.boundaryParam t - g.pos) / u)
        have h2 := Complex.arg_le_pi ((poly.boundaryParam t - g.pos) / u)
        have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, mul_zero] at hm
      have harg0 : ((poly.boundaryParam t - g.pos) / u).arg = 0 := by linarith
      obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp harg0
      have hne : (poly.boundaryParam t - g.pos) / u ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (hp_out t ht)) hu
      have hre_pos : 0 < ((poly.boundaryParam t - g.pos) / u).re :=
        lt_of_le_of_ne hre fun h => hne (Complex.ext h.symm him)
      rw [div_re_eq_dot_div_normSq] at hre_pos
      exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hu)).mp hre_pos
    rw [hθ0]
    exact guardAngle_eq_zero_of_dot_pos (sub_ne_zero.mp hu) (sub_ne_zero.mp hv) hccw0 hall_dot
  · rcases eq_or_lt_of_le hθ_le with h2pi | hlt2pi
    · have hccw0 : ccwAngle0 u v = 0 := by
        rw [h2pi, Real.Angle.coe_two_pi] at hcoe
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe.symm
        have hm0 : m = 0 := by
          have h1 := ccwAngle0_nonneg u v; have h2 := ccwAngle0_lt_two_pi u v
          have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
          have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
          have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
          have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rw [hm0, Int.cast_zero, mul_zero] at hm; linarith
      have hcont := continuousOn_arcWindAngle hs hccw g.covers hp_out
      have hf_a : arcWindAngle poly g.pos a a = 0 := by
        unfold arcWindAngle
        refine Finset.sum_eq_zero fun k _ => ?_
        unfold edgeAngleInc; split_ifs with hlt
        · exfalso; linarith [le_max_left a (k : ℝ), min_le_left a ((k : ℝ) + 1)]
        · rfl
      have hpi_mem : Real.pi ∈ Icc (arcWindAngle poly g.pos a a) (arcWindAngle poly g.pos a b) :=
        ⟨by rw [hf_a]; exact Real.pi_pos.le, by rw [h2pi]; linarith [Real.pi_pos]⟩
      obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc g.param_le hcont hpi_mem
      dsimp only at hwt
      have hcoet := arcWindAngle_coe_angle hs hccw ht.1
        (fun s hsI => g.covers s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
        (fun s hsI => hp_out s ⟨hsI.1, le_trans hsI.2 ht.2⟩)
      rw [hwt, ← ContiguousGuard.firstEndpoint_eq] at hcoet
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoet.symm
      have hm0 : m = 0 := by
        have h1 := Complex.neg_pi_lt_arg ((poly.boundaryParam t - g.pos) / u)
        have h2 := Complex.arg_le_pi ((poly.boundaryParam t - g.pos) / u)
        have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, mul_zero] at hm
      have harg_pi : ((poly.boundaryParam t - g.pos) / u).arg = Real.pi := by linarith
      obtain ⟨hre_neg, _⟩ := Complex.arg_eq_pi_iff.mp harg_pi
      rw [div_re_eq_dot_div_normSq] at hre_neg
      have hdot_neg : (poly.boundaryParam t - g.pos).re * u.re +
          (poly.boundaryParam t - g.pos).im * u.im < 0 := by
        have hmul := mul_neg_of_neg_of_pos hre_neg (Complex.normSq_pos.mpr hu)
        rwa [div_mul_cancel₀ _ (Complex.normSq_pos.mpr hu).ne'] at hmul
      have hex : ∃ x ∈ g.arc, (x - g.pos).re * u.re + (x - g.pos).im * u.im ≤ 0 :=
        ⟨poly.boundaryParam t, by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht,
          rfl⟩,
          hdot_neg.le⟩
      rw [h2pi]
      exact guardAngle_eq_two_pi_of_dot_nonpos (sub_ne_zero.mp hu) (sub_ne_zero.mp hv) hccw0 hex
    · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
      have hm0 : m = 0 := by
        have h1 := ccwAngle0_nonneg u v; have h2 := ccwAngle0_lt_two_pi u v
        have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, mul_zero] at hm
      have heq : arcWindAngle poly g.pos a b = ccwAngle0 u v := by linarith
      have hne0 : ccwAngle0 u v ≠ 0 := by linarith
      rw [heq, guardAngle_eq_coveringAngle_of_ne_zero (sub_ne_zero.mp hu) (sub_ne_zero.mp hv)
        (by rwa [ContiguousGuard.coveringAngle_eq]), ContiguousGuard.coveringAngle_eq]

end Papers.arxiv_2412_15053
