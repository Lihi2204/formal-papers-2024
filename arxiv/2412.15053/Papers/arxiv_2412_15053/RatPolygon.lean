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

public import Papers.arxiv_2412_15053.Defs
public import Papers.arxiv_2412_15053.PlanarGeometry
import Mathlib.Tactic

/-!
# Exact Rational Planar Geometry, Simple CCW Decision, and Point-in-Polygon

This module defines exact computable rational geometric predicates on rational polygons
`verts : List (ℚ × ℚ)` and proves 1:1 semantic equivalence with the continuous `ℂ`-valued
`TauCeti.Polygon` definitions:

* `ratOnSeg`, `ratSegIntersects`, `ratAdjEdgesSimple`: segment membership and intersection tests.
* `ratIsSimpleCCW`: decides `3 ≤ verts.length ∧ (ratPolyToPolygon verts).IsSimple ℝ ∧ IsCCW ...`.
* `ratPointInPoly`: decides `ratToComplex z ∈ polyRegion (ratPolyToPolygon verts)` via pigeonhole
  non-vertex ray shooting (`n + 1` integer slopes `(1, m)`) and the closest transverse edge hit
  paired with `exists_ball_edge_halfdisks`.

## Main definitions

* `RatPt`, `ratToComplex`, `ratPolyToPolygon`: rational point/polygon embeddings into `ℂ`.
* `ratOnSeg`, `ratSegIntersects`, `ratIsSimpleCCW`, `ratOnBoundary`, `ratPointInPoly`.

## Main results

* `ratOnSeg_eq_true_iff`, `ratSegIntersects_eq_true_iff`, `ratAdjEdgesSimple_eq_true_iff`.
* `ratIsSimpleCCW_eq_true_iff`: exact decision equivalence for simple CCW rational polygons.
* `ratPointInPoly_eq_true_iff`: exact decision equivalence for `polyRegion`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Metric TauCeti

/-! ### Rational Points, Vectors, and Embeddings into `ℂ` -/

/-- A point in the rational plane `ℚ²`. -/
abbrev RatPt := ℚ × ℚ

/-- Embed a rational point `(x, y) : ℚ × ℚ` into `ℂ`. -/
@[expose] def ratToComplex (p : RatPt) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

/-- Convert a list of rational vertices into a `TauCeti.Polygon ℂ verts.length`. -/
@[expose] def ratPolyToPolygon (verts : List RatPt) : Polygon ℂ verts.length :=
  ⟨fun i => ratToComplex verts[i.val]⟩

/-- Rational vector difference `p - q`. -/
@[expose] def ratSub (p q : RatPt) : RatPt := (p.1 - q.1, p.2 - q.2)

/-- Rational vector sum `p + q`. -/
@[expose] def ratAdd (p q : RatPt) : RatPt := (p.1 + q.1, p.2 + q.2)

/-- Rational scalar multiplication `t • p`. -/
@[expose] def ratSmul (t : ℚ) (p : RatPt) : RatPt := (t * p.1, t * p.2)

/-- Rational linear interpolation `a + t • (b - a)`. -/
@[expose] def ratLerp (a b : RatPt) (t : ℚ) : RatPt := ratAdd a (ratSmul t (ratSub b a))

/-- Rational 2D cross product `p.1 * q.2 - p.2 * q.1`. -/
@[expose] def ratCross (p q : RatPt) : ℚ := p.1 * q.2 - p.2 * q.1

/-- Rational 2D dot product `p.1 * q.1 + p.2 * q.2`. -/
@[expose] def ratDot (p q : RatPt) : ℚ := p.1 * q.1 + p.2 * q.2

theorem ratToComplex_inj : Function.Injective ratToComplex := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Complex.re h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Complex.im h
  exact Prod.ext (Rat.cast_injective h1) (Rat.cast_injective h2)

theorem ratToComplex_eq_iff {p q : RatPt} : ratToComplex p = ratToComplex q ↔ p = q :=
  ratToComplex_inj.eq_iff

theorem ratToComplex_zero : ratToComplex (0, 0) = 0 := by
  apply Complex.ext <;> simp [ratToComplex]

theorem ratToComplex_sub (p q : RatPt) :
    ratToComplex (ratSub p q) = ratToComplex p - ratToComplex q := by
  apply Complex.ext <;> simp [ratToComplex, ratSub]

theorem ratToComplex_add (p q : RatPt) :
    ratToComplex (ratAdd p q) = ratToComplex p + ratToComplex q := by
  apply Complex.ext <;> simp [ratToComplex, ratAdd]

theorem ratToComplex_smul (t : ℚ) (p : RatPt) :
    ratToComplex (ratSmul t p) = (t : ℝ) • ratToComplex p := by
  apply Complex.ext <;> simp [ratToComplex, ratSmul, Complex.real_smul]

theorem ratToComplex_lerp (a b : RatPt) (t : ℚ) :
    ratToComplex (ratLerp a b t) =
      ratToComplex a + (t : ℝ) • (ratToComplex b - ratToComplex a) := by
  rw [ratLerp, ratToComplex_add, ratToComplex_smul, ratToComplex_sub]

theorem cross_ratToComplex (p q : RatPt) :
    cross (ratToComplex p) (ratToComplex q) = (ratCross p q : ℝ) := by
  simp only [cross_eq_re_im]
  simp [ratToComplex, ratCross]

theorem dot_eq_ratDot (p q : RatPt) :
    (ratToComplex p).re * (ratToComplex q).re + (ratToComplex p).im * (ratToComplex q).im =
      (ratDot p q : ℝ) := by
  simp [ratToComplex, ratDot]

theorem ratDot_self_pos {p : RatPt} (hp : p ≠ (0, 0)) : 0 < ratDot p p := by
  rcases p with ⟨x, y⟩
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
  dsimp only [ratDot]
  rcases hne with hx | hy
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg y)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg x) (mul_self_pos.mpr hy)

theorem ratSub_eq_zero_iff (a b : RatPt) : ratSub a b = (0, 0) ↔ a = b := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  simp [ratSub, sub_eq_zero]

/-- If `cross u v = 0` and `u ≠ 0`, then `v` is a real scalar multiple of `u`. -/
theorem exists_smul_of_cross_eq_zero' {u v : ℂ} (hu : u ≠ 0) (hcr : cross u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hns : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr hu; rw [Complex.normSq_apply] at this; linarith
  refine ⟨(v.re * u.re + v.im * u.im) / (u.re ^ 2 + u.im ^ 2), ?_⟩
  simp only [cross_eq_re_im] at hcr
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hns]; linear_combination -u.im * hcr
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    field_simp [hns]; linear_combination u.re * hcr

/-! ### Exact Rational Segment Membership and Intersection -/

/-- Decides whether rational point `z` lies on the closed segment `[a, b]`. -/
@[expose] def ratOnSeg (a b z : RatPt) : Bool :=
  if decide (a = b) then decide (z = a)
  else
    let u := ratSub b a
    let w := ratSub z a
    let d := ratDot w u
    decide (ratCross u w = 0) && decide (0 ≤ d) && decide (d ≤ ratDot u u)

theorem ratOnSeg_eq_true_iff (a b z : RatPt) :
    ratOnSeg a b z = true ↔ ratToComplex z ∈ segment ℝ (ratToComplex a) (ratToComplex b) := by
  unfold ratOnSeg; dsimp only
  by_cases hab : a = b
  · subst hab
    simp only [decide_true, ↓reduceIte, decide_eq_true_eq, segment_same, mem_singleton_iff,
      ratToComplex_eq_iff]
  · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    have hu_ne : ratSub b a ≠ (0, 0) := fun h => hab ((ratSub_eq_zero_iff b a).mp h).symm
    have hdu_pos : 0 < ratDot (ratSub b a) (ratSub b a) := ratDot_self_pos hu_ne
    have hdu_posR : (0 : ℝ) < (ratDot (ratSub b a) (ratSub b a) : ℝ) := by exact_mod_cast hdu_pos
    have hba_ne : ratToComplex b - ratToComplex a ≠ 0 := by
      rw [← ratToComplex_sub]; intro h0
      exact hu_ne (ratToComplex_inj (h0.trans ratToComplex_zero.symm))
    constructor
    · rintro ⟨⟨hcr, hd0⟩, hd1⟩
      have hcrR :
          cross (ratToComplex b - ratToComplex a) (ratToComplex z - ratToComplex a) = 0 := by
        rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex, hcr, Rat.cast_zero]
      obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero' hba_ne hcrR
      have hdot_eq : (ratDot (ratSub z a) (ratSub b a) : ℝ) =
          t * (ratDot (ratSub b a) (ratSub b a) : ℝ) := by
        rw [← dot_eq_ratDot, ← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub, ht]
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      have hd0R : (0 : ℝ) ≤ (ratDot (ratSub z a) (ratSub b a) : ℝ) := by exact_mod_cast hd0
      have hd1R : (ratDot (ratSub z a) (ratSub b a) : ℝ) ≤
          (ratDot (ratSub b a) (ratSub b a) : ℝ) := by exact_mod_cast hd1
      have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by linarith) hdu_posR
      have ht1 : t ≤ 1 := by nlinarith
      rw [segment_eq_image']
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      dsimp only; rw [← ht]; abel
    · intro hz
      rw [segment_eq_image'] at hz
      obtain ⟨t, htI, hteq⟩ := hz; dsimp only at hteq
      have hdiff : ratToComplex z - ratToComplex a = t • (ratToComplex b - ratToComplex a) := by
        rw [← hteq]; abel
      have hcrR : (ratCross (ratSub b a) (ratSub z a) : ℝ) = 0 := by
        rw [← cross_ratToComplex, ratToComplex_sub, ratToComplex_sub, hdiff,
          cross_smul_right, cross_self, mul_zero]
      have hdot_eq : (ratDot (ratSub z a) (ratSub b a) : ℝ) =
          t * (ratDot (ratSub b a) (ratSub b a) : ℝ) := by
        rw [← dot_eq_ratDot, ← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub, hdiff]
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      refine ⟨⟨Rat.cast_injective (α := ℝ) (by simpa using hcrR), ?_⟩, ?_⟩
      · exact Rat.cast_le (K := ℝ).mp
          (by rw [Rat.cast_zero, hdot_eq]; exact mul_nonneg htI.1 hdu_posR.le)
      · exact Rat.cast_le (K := ℝ).mp (by rw [hdot_eq]; nlinarith [htI.2, hdu_posR])

/-- Decides whether closed segments `[a, b]` and `[c, d]` intersect. -/
@[expose] def ratSegIntersects (a b c d : RatPt) : Bool :=
  let u := ratSub b a
  let v := ratSub d c
  let denom := ratCross u v
  if decide (denom = 0) then
    ratOnSeg a b c || ratOnSeg a b d || ratOnSeg c d a || ratOnSeg c d b
  else
    let w := ratSub c a
    let s := ratCross w v / denom
    let t := ratCross w u / denom
    decide (0 ≤ s) && decide (s ≤ 1) && decide (0 ≤ t) && decide (t ≤ 1)

theorem ratSegIntersects_eq_true_iff (a b c d : RatPt) :
    ratSegIntersects a b c d = true ↔
      (segment ℝ (ratToComplex a) (ratToComplex b) ∩
        segment ℝ (ratToComplex c) (ratToComplex d)).Nonempty := by
  unfold ratSegIntersects; dsimp only
  set u := ratSub b a
  set v := ratSub d c
  set denom := ratCross u v
  have hcr_uv : cross (ratToComplex b - ratToComplex a) (ratToComplex d - ratToComplex c) =
      (denom : ℝ) := by
    rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex]
  by_cases hden : denom = 0
  · simp only [hden, decide_true, ↓reduceIte, Bool.or_eq_true, ratOnSeg_eq_true_iff]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨ratToComplex c, h, left_mem_segment ℝ _ _⟩
      · exact ⟨ratToComplex d, h, right_mem_segment ℝ _ _⟩
      · exact ⟨ratToComplex a, left_mem_segment ℝ _ _, h⟩
      · exact ⟨ratToComplex b, right_mem_segment ℝ _ _, h⟩
    · rintro ⟨z, hz1, hz2⟩
      by_cases hab : a = b
      · subst hab; rw [segment_same, mem_singleton_iff] at hz1; subst hz1
        exact Or.inl (Or.inr hz2)
      by_cases hcd : c = d
      · subst hcd; rw [segment_same, mem_singleton_iff] at hz2; subst hz2
        exact Or.inl (Or.inl (Or.inl hz1))
      have hba_ne : ratToComplex b - ratToComplex a ≠ 0 :=
        sub_ne_zero.mpr fun h => hab (ratToComplex_inj h).symm
      rw [segment_eq_image'] at hz1 hz2
      obtain ⟨s, hsI, hs_eq⟩ := hz1; dsimp only at hs_eq
      obtain ⟨t, htI, ht_eq⟩ := hz2; dsimp only at ht_eq
      have hpar :
          cross (ratToComplex b - ratToComplex a) (ratToComplex d - ratToComplex c) = 0 := by
        rw [hcr_uv, hden, Rat.cast_zero]
      obtain ⟨k, hk⟩ := exists_smul_of_cross_eq_zero' hba_ne hpar
      have hc_diff : ratToComplex c - ratToComplex a =
          (s - t * k) • (ratToComplex b - ratToComplex a) := by
        have h1 : ratToComplex c - ratToComplex a =
            (z - ratToComplex a) - (z - ratToComplex c) := by abel
        have h2 : z - ratToComplex a = s • (ratToComplex b - ratToComplex a) := by
          rw [← hs_eq]; abel
        have h3 : z - ratToComplex c = t • (ratToComplex d - ratToComplex c) := by
          rw [← ht_eq]; abel
        rw [h1, h2, h3, hk]; module
      have hd_diff : ratToComplex d - ratToComplex a =
          (s + (1 - t) * k) • (ratToComplex b - ratToComplex a) := by
        have h1 : ratToComplex d - ratToComplex a =
            (ratToComplex c - ratToComplex a) + (ratToComplex d - ratToComplex c) := by abel
        rw [h1, hc_diff, hk]; module
      set rc := s - t * k
      set rd := s + (1 - t) * k
      have hmem_ab : ∀ r ∈ Icc (0 : ℝ) 1,
          ratToComplex a + r • (ratToComplex b - ratToComplex a) ∈
            segment ℝ (ratToComplex a) (ratToComplex b) := fun r hr => by
        rw [segment_eq_image']; exact ⟨r, hr, rfl⟩
      by_cases hrc : rc ∈ Icc (0 : ℝ) 1
      · exact Or.inl (Or.inl (Or.inl (by
          have : ratToComplex c = ratToComplex a + rc • (ratToComplex b - ratToComplex a) := by
            rw [← hc_diff]; abel
          rw [this]; exact hmem_ab rc hrc)))
      by_cases hrd : rd ∈ Icc (0 : ℝ) 1
      · exact Or.inl (Or.inl (Or.inr (by
          have : ratToComplex d = ratToComplex a + rd • (ratToComplex b - ratToComplex a) := by
            rw [← hd_diff]; abel
          rw [this]; exact hmem_ab rd hrd)))
      have hk_ne : k ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hk
        exact hcd (ratToComplex_inj (sub_eq_zero.mp hk).symm)
      have hbetween : (rc < 0 ∧ 1 < rd) ∨ (rd < 0 ∧ 1 < rc) := by
        have hcomb : (1 - t) * rc + t * rd = s := by dsimp only [rc, rd]; ring
        have hrc_out : rc < 0 ∨ 1 < rc := by
          by_contra h; push Not at h; exact hrc ⟨h.1, h.2⟩
        have hrd_out : rd < 0 ∨ 1 < rd := by
          by_contra h; push Not at h; exact hrd ⟨h.1, h.2⟩
        rcases hrc_out with h1 | h1 <;> rcases hrd_out with h2 | h2
        · exfalso; rcases eq_or_lt_of_le htI.1 with rfl | ht0
          · linarith [hcomb, hsI.1, h1]
          · nlinarith only [hcomb, ht0, htI.2, hsI.1, h1, h2]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exfalso; rcases eq_or_lt_of_le htI.1 with rfl | ht0
          · linarith [hcomb, hsI.2, h1]
          · nlinarith only [hcomb, ht0, htI.2, hsI.2, h1, h2]
      left; right
      have hlamI : -rc / k ∈ Icc (0 : ℝ) 1 := by
        have hdiff_k : rd - rc = k := by dsimp only [rc, rd]; ring
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hk_pos : 0 < k := by linarith
          exact ⟨div_nonneg (by linarith) hk_pos.le, (div_le_one hk_pos).mpr (by linarith)⟩
        · have hk_neg : k < 0 := by linarith
          exact ⟨div_nonneg_of_nonpos (by linarith) hk_neg.le,
            (div_le_one_of_neg hk_neg).mpr (by linarith)⟩
      rw [segment_eq_image']
      refine ⟨-rc / k, hlamI, ?_⟩
      dsimp only
      have ha_eq : ratToComplex a = ratToComplex c - rc • (ratToComplex b - ratToComplex a) := by
        rw [← hc_diff]; abel
      rw [ha_eq, hk, smul_smul, div_mul_cancel₀ _ hk_ne]
      module
  · simp only [hden, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
    set w := ratSub c a
    set sQ := ratCross w v / denom
    set tQ := ratCross w u / denom
    have hcr_eq : ∀ s t : ℝ,
        ratToComplex a + s • (ratToComplex b - ratToComplex a) =
          ratToComplex c + t • (ratToComplex d - ratToComplex c) ↔
        s = (sQ : ℝ) ∧ t = (tQ : ℝ) := by
      intro s t
      constructor
      · intro heq
        have hvec : s • (ratToComplex b - ratToComplex a) -
            t • (ratToComplex d - ratToComplex c) = ratToComplex c - ratToComplex a := by
          rw [← sub_eq_zero] at heq ⊢
          have : s • (ratToComplex b - ratToComplex a) - t • (ratToComplex d - ratToComplex c) -
              (ratToComplex c - ratToComplex a) =
              (ratToComplex a + s • (ratToComplex b - ratToComplex a)) -
              (ratToComplex c + t • (ratToComplex d - ratToComplex c)) := by abel
          rw [this, heq]
        have hs1 : s * (denom : ℝ) = (ratCross w v : ℝ) := by
          have := congrArg (fun z => cross z (ratToComplex d - ratToComplex c)) hvec
          rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, sub_zero,
            hcr_uv, ← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex] at this
          exact this
        have ht1 : t * (denom : ℝ) = (ratCross w u : ℝ) := by
          have := congrArg (fun z => cross z (ratToComplex b - ratToComplex a)) hvec
          rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, zero_sub,
            cross_antisymm (ratToComplex d - ratToComplex c), hcr_uv, mul_neg, neg_neg,
            ← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex] at this
          exact this
        refine ⟨?_, ?_⟩
        · dsimp only [sQ]; push_cast; exact (eq_div_iff hdenR).mpr hs1
        · dsimp only [tQ]; push_cast; exact (eq_div_iff hdenR).mpr ht1
      · rintro ⟨rfl, rfl⟩
        have hden' : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 := by
          simpa [denom, u, v, ratCross, ratSub] using hden
        have hrat : ratLerp a b sQ = ratLerp c d tQ := by
          apply Prod.ext
          · apply mul_right_cancel₀ hden'
            dsimp only [ratLerp, ratAdd, ratSmul, ratSub, sQ, tQ, denom, u, v, w, ratCross]
            rw [add_mul, add_mul, mul_right_comm _ (b.1 - a.1), div_mul_cancel₀ _ hden',
              mul_right_comm _ (d.1 - c.1), div_mul_cancel₀ _ hden']
            ring
          · apply mul_right_cancel₀ hden'
            dsimp only [ratLerp, ratAdd, ratSmul, ratSub, sQ, tQ, denom, u, v, w, ratCross]
            rw [add_mul, add_mul, mul_right_comm _ (b.2 - a.2), div_mul_cancel₀ _ hden',
              mul_right_comm _ (d.2 - c.2), div_mul_cancel₀ _ hden']
            ring
        have hC := congrArg ratToComplex hrat
        rwa [ratToComplex_lerp, ratToComplex_lerp] at hC
    constructor
    · rintro ⟨⟨⟨hs0, hs1⟩, ht0⟩, ht1⟩
      refine ⟨ratToComplex a + (sQ : ℝ) • (ratToComplex b - ratToComplex a), ?_, ?_⟩
      · rw [segment_eq_image']
        exact ⟨(sQ : ℝ), ⟨by exact_mod_cast hs0, by exact_mod_cast hs1⟩, rfl⟩
      · rw [(hcr_eq (sQ : ℝ) (tQ : ℝ)).mpr ⟨rfl, rfl⟩, segment_eq_image']
        exact ⟨(tQ : ℝ), ⟨by exact_mod_cast ht0, by exact_mod_cast ht1⟩, rfl⟩
    · rintro ⟨z, hz1, hz2⟩
      rw [segment_eq_image'] at hz1 hz2
      obtain ⟨s, hsI, hs_eq⟩ := hz1; dsimp only at hs_eq
      obtain ⟨t, htI, ht_eq⟩ := hz2; dsimp only at ht_eq
      obtain ⟨rfl, rfl⟩ := (hcr_eq s t).mp (hs_eq.trans ht_eq.symm)
      exact ⟨⟨⟨Rat.cast_le (K := ℝ).mp (by simpa using hsI.1),
        Rat.cast_le (K := ℝ).mp (by simpa using hsI.2)⟩,
        Rat.cast_le (K := ℝ).mp (by simpa using htI.1)⟩,
        Rat.cast_le (K := ℝ).mp (by simpa using htI.2)⟩

/-- Decides whether two nondegenerate adjacent edges `[a, b]` and `[b, c]` intersect only at `b`.
-/
@[expose] def ratAdjEdgesSimple (a b c : RatPt) : Bool :=
  let u := ratSub a b
  let v := ratSub c b
  !(decide (ratCross u v = 0) && decide (0 < ratDot u v))

theorem ratAdjEdgesSimple_eq_true_iff {a b c : RatPt} (hab : a ≠ b) :
    ratAdjEdgesSimple a b c = true ↔
      segment ℝ (ratToComplex a) (ratToComplex b) ∩
        segment ℝ (ratToComplex b) (ratToComplex c) = {ratToComplex b} := by
  unfold ratAdjEdgesSimple; dsimp only
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  have hu_ne : ratToComplex a - ratToComplex b ≠ 0 :=
    sub_ne_zero.mpr fun h => hab (ratToComplex_inj h)
  have hdu_pos : (0 : ℝ) < (ratDot (ratSub a b) (ratSub a b) : ℝ) := by
    exact_mod_cast ratDot_self_pos (fun h => hab ((ratSub_eq_zero_iff a b).mp h))
  constructor
  · intro h
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    rintro z ⟨hz1, hz2⟩
    rw [mem_singleton_iff]
    by_contra hzb
    rw [segment_symm, segment_eq_image'] at hz1
    rw [segment_eq_image'] at hz2
    obtain ⟨s, hsI, hs_eq⟩ := hz1; dsimp only at hs_eq
    obtain ⟨t, htI, ht_eq⟩ := hz2; dsimp only at ht_eq
    have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 fun h0 =>
      hzb (by rw [← hs_eq, ← h0, zero_smul, add_zero])
    have ht_pos : 0 < t := lt_of_le_of_ne htI.1 fun h0 =>
      hzb (by rw [← ht_eq, ← h0, zero_smul, add_zero])
    have heq : s • (ratToComplex a - ratToComplex b) =
        t • (ratToComplex c - ratToComplex b) := by
      have h1 : z - ratToComplex b = s • (ratToComplex a - ratToComplex b) := by rw [← hs_eq]; abel
      have h2 : z - ratToComplex b = t • (ratToComplex c - ratToComplex b) := by rw [← ht_eq]; abel
      exact h1.symm.trans h2
    have hv_smul : ratToComplex c - ratToComplex b =
        (s / t) • (ratToComplex a - ratToComplex b) := by
      rw [div_eq_inv_mul, mul_smul, heq, inv_smul_smul₀ ht_pos.ne']
    rcases h with hcr | hdot
    · apply hcr; apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_zero, ← cross_ratToComplex, ratToComplex_sub, ratToComplex_sub, hv_smul,
        cross_smul_right, cross_self, mul_zero]
    · have hdotR : (ratDot (ratSub a b) (ratSub c b) : ℝ) ≤ 0 := by exact_mod_cast hdot
      rw [← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub, hv_smul] at hdotR
      have hval : (ratToComplex a - ratToComplex b).re *
            ((s / t) • (ratToComplex a - ratToComplex b)).re +
          (ratToComplex a - ratToComplex b).im *
            ((s / t) • (ratToComplex a - ratToComplex b)).im =
          (s / t) * (ratDot (ratSub a b) (ratSub a b) : ℝ) := by
        rw [← dot_eq_ratDot, ratToComplex_sub]
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hval] at hdotR
      have hpos : 0 < (s / t) * (ratDot (ratSub a b) (ratSub a b) : ℝ) :=
        mul_pos (div_pos hs_pos ht_pos) hdu_pos
      linarith
  · intro hinter
    by_contra hnot; push Not at hnot
    obtain ⟨hcr, hdot⟩ := hnot
    have hcrR : cross (ratToComplex a - ratToComplex b) (ratToComplex c - ratToComplex b) = 0 := by
      rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex, hcr, Rat.cast_zero]
    obtain ⟨k, hk⟩ := exists_smul_of_cross_eq_zero' hu_ne hcrR
    have hdotR : (0 : ℝ) < (ratDot (ratSub a b) (ratSub c b) : ℝ) := by exact_mod_cast hdot
    rw [← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub, hk] at hdotR
    have hval : (ratToComplex a - ratToComplex b).re *
          (k • (ratToComplex a - ratToComplex b)).re +
        (ratToComplex a - ratToComplex b).im *
          (k • (ratToComplex a - ratToComplex b)).im =
        k * (ratDot (ratSub a b) (ratSub a b) : ℝ) := by
      rw [← dot_eq_ratDot, ratToComplex_sub]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hval] at hdotR
    have hk_pos : 0 < k := pos_of_mul_pos_left hdotR hdu_pos.le
    set s := min (1 : ℝ) k
    have hs_pos : 0 < s := lt_min zero_lt_one hk_pos
    set z := ratToComplex b + s • (ratToComplex a - ratToComplex b)
    have hz1 : z ∈ segment ℝ (ratToComplex a) (ratToComplex b) := by
      rw [segment_symm, segment_eq_image']
      exact ⟨s, ⟨hs_pos.le, min_le_left _ _⟩, rfl⟩
    have hz2 : z ∈ segment ℝ (ratToComplex b) (ratToComplex c) := by
      rw [segment_eq_image']
      refine ⟨s / k, ⟨div_nonneg hs_pos.le hk_pos.le, (div_le_one hk_pos).mpr (min_le_right _ _)⟩,
        ?_⟩
      dsimp only [z]; rw [hk, smul_smul, div_mul_cancel₀ _ hk_pos.ne']
    have hzb : z = ratToComplex b := mem_singleton_iff.mp (hinter ▸ ⟨hz1, hz2⟩)
    have h0 : s • (ratToComplex a - ratToComplex b) = 0 := by
      have := congrArg (fun w => w - ratToComplex b) hzb
      simpa [z] using this
    exact hu_ne ((smul_eq_zero.mp h0).resolve_left hs_pos.ne')

/-! ### Exact Simple CCW Polygon Decision (`ratIsSimpleCCW`) -/

/-- List of directed polygon edges `(v_i, v_{i+1 mod n})` for `verts`. -/
@[expose] def ratEdgeList (verts : List RatPt) : List (RatPt × RatPt) :=
  let n := verts.length
  (List.range n).map fun i =>
    let j := if decide (i + 1 < n) then i + 1 else 0
    (verts.getD i (0, 0), verts.getD j (0, 0))

/-- Twice the shoelace signed area of `verts` in `ℚ`. -/
@[expose] def ratSignedArea2 (verts : List RatPt) : ℚ :=
  ((ratEdgeList verts).map fun e => ratCross e.1 e.2).foldl (· + ·) 0

/-- Exact computable decision procedure for `3 ≤ n ∧ IsSimple ∧ IsCCW`. -/
@[expose] def ratIsSimpleCCW (verts : List RatPt) : Bool :=
  let n := verts.length
  let idxs := List.range n
  let next (i : ℕ) : ℕ := if decide (i + 1 < n) then i + 1 else 0
  let pt (i : ℕ) : RatPt := verts.getD i (0, 0)
  decide (3 ≤ n) &&
    (idxs.all fun i => decide (pt i ≠ pt (next i))) &&
    (idxs.all fun i => ratAdjEdgesSimple (pt i) (pt (next i)) (pt (next (next i)))) &&
    (idxs.all fun i => idxs.all fun j =>
      if decide (i = j) || decide (j = next i) || decide (i = next j) then true
      else !ratSegIntersects (pt i) (pt (next i)) (pt j) (pt (next j))) &&
    decide (0 < ratSignedArea2 verts)

theorem edgeSet_eq_segment {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    poly.edgeSet ℝ i = segment ℝ (poly i) (poly (nextVertex i)) := by
  ext z
  rw [Polygon.edgeSet_eq_image_edgePath, segment_eq_image']
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    have hl := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) s
    change poly.edgePath ℝ i s = _ at hl
    rw [hl]; module
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    have hl := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) s
    change poly.edgePath ℝ i s = _ at hl
    rw [hl]; module

theorem nextVertex_val_eq {n : ℕ} [NeZero n] (i : Fin n) :
    (nextVertex i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    simp only [nextVertex_eq_finRotate, finRotate_apply]
    by_cases hlt : i.val + 1 < m + 1
    · have hlt1 : 1 < m + 1 := by omega
      simp [hlt, Fin.val_add, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt1]
    · have heq : i = Fin.last m := Fin.ext (by simp; omega)
      simp [heq]

theorem getD_eq_getElem_fin {verts : List RatPt} (i : Fin verts.length) :
    verts.getD i.val (0, 0) = verts[i.val] := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem list_foldl_add_eq_sum (l : List ℚ) (acc : ℚ) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

private theorem ratSignedArea2_eq_two_mul_signedArea {verts : List RatPt}
    [NeZero verts.length] :
    (ratSignedArea2 verts : ℝ) = 2 * signedArea (ratPolyToPolygon verts) := by
  rw [signedArea_eq]
  have h2 : 2 * (1 / 2 * ∑ i : Fin verts.length,
      cross ((ratPolyToPolygon verts) i) ((ratPolyToPolygon verts) (nextVertex i))) =
      ∑ i : Fin verts.length,
        cross ((ratPolyToPolygon verts) i) ((ratPolyToPolygon verts) (nextVertex i)) := by ring
  rw [h2]
  unfold ratSignedArea2 ratEdgeList; dsimp only
  rw [list_foldl_add_eq_sum, zero_add, List.map_map, Rat.cast_list_sum, List.map_map]
  have hsum_eq :
      (∑ i : Fin verts.length,
        cross ((ratPolyToPolygon verts) i) ((ratPolyToPolygon verts) (nextVertex i))) =
      ∑ i : Fin verts.length,
        if h : i.val < verts.length then
          cross (ratPolyToPolygon verts ⟨i.val, h⟩)
            (ratPolyToPolygon verts (nextVertex ⟨i.val, h⟩))
        else 0 := Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hsum_eq, Fin.sum_univ_eq_sum_range (n := verts.length) (fun k =>
    if h : k < verts.length then
      cross (ratPolyToPolygon verts ⟨k, h⟩) (ratPolyToPolygon verts (nextVertex ⟨k, h⟩))
    else 0)]
  have hrange_sum : ∀ (m : ℕ) (f : ℕ → ℝ),
      ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
    intro m f; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]
  rw [hrange_sum]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [Function.comp_apply, hk, ↓reduceDIte]
  let i : Fin verts.length := ⟨k, hk⟩
  have hget1 : verts.getD k (0, 0) = verts[i.val] := getD_eq_getElem_fin i
  have hget2 : verts.getD (if decide (k + 1 < verts.length) then k + 1 else 0) (0, 0) =
      verts[(nextVertex i).val] := by
    have : (if decide (k + 1 < verts.length) then k + 1 else 0) = (nextVertex i).val := by
      simp [i, nextVertex_val_eq i]
    rw [this]; exact getD_eq_getElem_fin (nextVertex i)
  rw [hget1, hget2, ← cross_ratToComplex]
  rfl

theorem ratIsSimpleCCW_eq_true_iff (verts : List RatPt) :
    ratIsSimpleCCW verts = true ↔
      ∃ (h3 : 3 ≤ verts.length),
        have : NeZero verts.length := ⟨by omega⟩
        (ratPolyToPolygon verts).IsSimple ℝ ∧ IsCCW (ratPolyToPolygon verts) := by
  unfold ratIsSimpleCCW; dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨h3, hnd⟩, hadj⟩, hnonadj⟩, harea⟩
    have : NeZero verts.length := ⟨by omega⟩
    have hs : (ratPolyToPolygon verts).IsSimple ℝ := by
      refine ⟨fun i => ?_, fun i j x hij hxi hxj => ?_⟩
      · have hne := hnd i.val i.isLt
        rw [← nextVertex_val_eq i, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)] at hne
        exact fun heq => hne (ratToComplex_inj heq)
      · rw [edgeSet_eq_segment] at hxi hxj
        by_cases hji_next : j = nextVertex i
        · left; subst hji_next
          have hadj_i := hadj i.val i.isLt
          rw [← nextVertex_val_eq i, ← nextVertex_val_eq (nextVertex i),
            getD_eq_getElem_fin, getD_eq_getElem_fin, getD_eq_getElem_fin] at hadj_i
          have hnd1 : verts[i.val] ≠ verts[(nextVertex i).val] := by
            have := hnd i.val i.isLt
            rwa [← nextVertex_val_eq i, getD_eq_getElem_fin, getD_eq_getElem_fin] at this
          exact ⟨rfl, mem_singleton_iff.mp
            (((ratAdjEdgesSimple_eq_true_iff hnd1).mp hadj_i) ▸ ⟨hxi, hxj⟩)⟩
        by_cases hij_next : i = nextVertex j
        · right; subst hij_next
          have hadj_j := hadj j.val j.isLt
          rw [← nextVertex_val_eq j, ← nextVertex_val_eq (nextVertex j),
            getD_eq_getElem_fin, getD_eq_getElem_fin, getD_eq_getElem_fin] at hadj_j
          have hnd1 : verts[j.val] ≠ verts[(nextVertex j).val] := by
            have := hnd j.val j.isLt
            rwa [← nextVertex_val_eq j, getD_eq_getElem_fin, getD_eq_getElem_fin] at this
          exact ⟨rfl, mem_singleton_iff.mp
            (((ratAdjEdgesSimple_eq_true_iff hnd1).mp hadj_j) ▸ ⟨hxj, hxi⟩)⟩
        · exfalso
          have hna := hnonadj i.val i.isLt j.val j.isLt
          have hcond : (decide (i.val = j.val) || decide (j.val = (nextVertex i).val) ||
              decide (i.val = (nextVertex j).val)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨⟨fun h => hij (Fin.ext h), fun h => hji_next (Fin.ext h)⟩,
              fun h => hij_next (Fin.ext h)⟩
          rw [← nextVertex_val_eq i, ← nextVertex_val_eq j, hcond] at hna
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
            getD_eq_getElem_fin] at hna
          have htrue : ratSegIntersects verts[i.val] verts[(nextVertex i).val]
              verts[j.val] verts[(nextVertex j).val] = true :=
            (ratSegIntersects_eq_true_iff _ _ _ _).mpr ⟨x, hxi, hxj⟩
          rw [htrue] at hna; exact Bool.noConfusion hna
    refine ⟨h3, hs, ?_⟩
    rw [isCCW_iff_signedArea_pos hs]
    have hpos : (0 : ℝ) < (ratSignedArea2 verts : ℝ) := by exact_mod_cast harea
    rw [ratSignedArea2_eq_two_mul_signedArea] at hpos
    linarith
  · rintro ⟨h3, hs, hccw⟩
    have : NeZero verts.length := ⟨by omega⟩
    refine ⟨⟨⟨⟨h3, fun k hk => ?_⟩, fun k hk => ?_⟩, fun k₁ hk₁ k₂ hk₂ => ?_⟩, ?_⟩
    · let i : Fin verts.length := ⟨k, hk⟩
      change verts.getD i.val (0, 0) ≠
        verts.getD (if i.val + 1 < verts.length then i.val + 1 else 0) (0, 0)
      rw [← nextVertex_val_eq i, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]
      exact fun heq => hs.hasNondegenerateEdges i (congrArg ratToComplex heq)
    · let i : Fin verts.length := ⟨k, hk⟩
      change ratAdjEdgesSimple (verts.getD i.val (0, 0))
        (verts.getD (if i.val + 1 < verts.length then i.val + 1 else 0) (0, 0))
        (verts.getD (if (if i.val + 1 < verts.length then i.val + 1 else 0) + 1 < verts.length
          then (if i.val + 1 < verts.length then i.val + 1 else 0) + 1 else 0) (0, 0)) = true
      rw [← nextVertex_val_eq i, ← nextVertex_val_eq (nextVertex i), getD_eq_getElem_fin i,
        getD_eq_getElem_fin (nextVertex i), getD_eq_getElem_fin (nextVertex (nextVertex i))]
      have hnd1 : verts[i.val] ≠ verts[(nextVertex i).val] :=
        fun h => hs.hasNondegenerateEdges i (congrArg ratToComplex h)
      rw [ratAdjEdgesSimple_eq_true_iff hnd1]
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
      rintro x ⟨hx1, hx2⟩
      rw [mem_singleton_iff]
      have hne_i : i ≠ nextVertex i := fun h =>
        hs.hasNondegenerateEdges i (congrArg (ratPolyToPolygon verts) h)
      have hx1' : x ∈ (ratPolyToPolygon verts).edgeSet ℝ i := by
        rw [edgeSet_eq_segment]; exact hx1
      have hx2' : x ∈ (ratPolyToPolygon verts).edgeSet ℝ (nextVertex i) := by
        rw [edgeSet_eq_segment]; exact hx2
      rcases hs.eq_vertex_of_mem_edgeSet hne_i hx1' hx2' with ⟨_, hx_eq⟩ | ⟨hcyc, _⟩
      · exact hx_eq
      · exfalso
        have hval := congrArg Fin.val hcyc
        have h1 := nextVertex_val_eq i
        have h2 := nextVertex_val_eq (nextVertex i)
        change i.val = (nextVertex (nextVertex i)).val at hval
        rw [h2, h1] at hval
        split_ifs at hval <;> omega
    · let i : Fin verts.length := ⟨k₁, hk₁⟩
      let j : Fin verts.length := ⟨k₂, hk₂⟩
      change (if (decide (i.val = j.val) ||
          decide (j.val = if i.val + 1 < verts.length then i.val + 1 else 0) ||
          decide (i.val = if j.val + 1 < verts.length then j.val + 1 else 0)) = true then true
        else !ratSegIntersects (verts.getD i.val (0, 0))
          (verts.getD (if i.val + 1 < verts.length then i.val + 1 else 0) (0, 0))
          (verts.getD j.val (0, 0))
          (verts.getD (if j.val + 1 < verts.length then j.val + 1 else 0) (0, 0))) = true
      rw [← nextVertex_val_eq i, ← nextVertex_val_eq j]
      split_ifs with hcond
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
        rw [Bool.not_eq_true', getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i),
          getD_eq_getElem_fin j, getD_eq_getElem_fin (nextVertex j)]
        by_contra hne_f
        have htrue : ratSegIntersects verts[i.val] verts[(nextVertex i).val]
            verts[j.val] verts[(nextVertex j).val] = true := by
          cases hval : ratSegIntersects verts[i.val] verts[(nextVertex i).val]
              verts[j.val] verts[(nextVertex j).val]
          · exact False.elim (hne_f hval)
          · rfl
        obtain ⟨x, hxi, hxj⟩ := (ratSegIntersects_eq_true_iff _ _ _ _).mp htrue
        have hxi' : x ∈ (ratPolyToPolygon verts).edgeSet ℝ i := by
          rw [edgeSet_eq_segment]; exact hxi
        have hxj' : x ∈ (ratPolyToPolygon verts).edgeSet ℝ j := by
          rw [edgeSet_eq_segment]; exact hxj
        have hij : i ≠ j := fun h => hcond.1.1 (congrArg Fin.val h)
        rcases hs.eq_vertex_of_mem_edgeSet hij hxi' hxj' with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hcond.1.2 (congrArg Fin.val h1)
        · exact hcond.2 (congrArg Fin.val h2)
    · have hpos := (isCCW_iff_signedArea_pos hs).mp hccw
      have hposR : (0 : ℝ) < (ratSignedArea2 verts : ℝ) := by
        rw [ratSignedArea2_eq_two_mul_signedArea]; linarith
      exact Rat.cast_pos.mp hposR

/-! ### Exact Point-in-Polygon (`ratPointInPoly`) via Non-Vertex Ray Shooting -/

/-- Decides whether `z` lies on the boundary of `verts`. -/
@[expose] def ratOnBoundary (verts : List RatPt) (z : RatPt) : Bool :=
  (ratEdgeList verts).any fun e => ratOnSeg e.1 e.2 z

theorem ratOnBoundary_eq_true_iff {verts : List RatPt} [NeZero verts.length] (z : RatPt) :
    ratOnBoundary verts z = true ↔ ratToComplex z ∈ (ratPolyToPolygon verts).boundary ℝ := by
  unfold ratOnBoundary ratEdgeList; dsimp only
  simp only [List.any_eq_true, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    ratOnSeg_eq_true_iff, Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨k, hk, hmem⟩
    let i : Fin verts.length := ⟨k, hk⟩
    have hni : (if decide (k + 1 < verts.length) then k + 1 else 0) = (nextVertex i).val := by
      simp [i, nextVertex_val_eq i]
    rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)] at hmem
    exact ⟨i, by rw [edgeSet_eq_segment]; exact hmem⟩
  · rintro ⟨i, hi⟩
    rw [edgeSet_eq_segment] at hi
    refine ⟨i.val, i.isLt, ?_⟩
    have hni : (if decide (i.val + 1 < verts.length) then i.val + 1 else 0) =
        (nextVertex i).val := by simp [nextVertex_val_eq i]
    rwa [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]

/-- Finds an integer slope `m ∈ {0, ..., n}` such that the open ray `{z + t • (1, m) | t > 0}`
avoids every vertex in `verts`. -/
@[expose] def ratRaySlope (verts : List RatPt) (z : RatPt) : ℕ :=
  ((List.range (verts.length + 1)).find? fun m : ℕ =>
    verts.all fun v =>
      !(decide (ratCross ((1 : ℚ), (m : ℚ)) (ratSub v z) = 0) && decide (z.1 < v.1))).getD 0

private theorem ratRaySlope_avoids_vertices (verts : List RatPt) (z : RatPt) :
    ∀ v ∈ verts,
      ¬ (ratCross ((1 : ℚ), ((ratRaySlope verts z : ℕ) : ℚ)) (ratSub v z) = 0 ∧ z.1 < v.1) := by
  let test : ℕ → Bool := fun m =>
    verts.all fun v =>
      !(decide (ratCross ((1 : ℚ), (m : ℚ)) (ratSub v z) = 0) && decide (z.1 < v.1))
  have hex : ∃ m ∈ List.range (verts.length + 1), test m = true := by
    by_contra hnot; push Not at hnot
    have hhit : ∀ m : Fin (verts.length + 1),
        ∃ i : Fin verts.length,
          ratCross ((1 : ℚ), ((m.val : ℕ) : ℚ)) (ratSub verts[i.val] z) = 0 ∧
            z.1 < verts[i.val].1 := by
      intro m
      have hfalse : test m.val = false := by
        cases hv : test m.val
        · rfl
        · exact False.elim (hnot m.val (List.mem_range.mpr m.isLt) hv)
      dsimp only [test] at hfalse
      rw [List.all_eq_false] at hfalse
      obtain ⟨v, hv_mem, hv_f⟩ := hfalse
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_mem
      have htrue : (decide (ratCross ((1 : ℚ), (m.val : ℚ)) (ratSub verts[k] z) = 0) &&
          decide (z.1 < verts[k].1)) = true := by
        cases h : decide (ratCross ((1 : ℚ), (m.val : ℚ)) (ratSub verts[k] z) = 0) &&
            decide (z.1 < verts[k].1)
        · rw [h] at hv_f; simp at hv_f
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
      exact ⟨⟨k, hk⟩, htrue⟩
    choose f hf using hhit
    have hlt : Fintype.card (Fin verts.length) < Fintype.card (Fin (verts.length + 1)) := by simp
    obtain ⟨m₁, m₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have h1 := hf m₁
    have h2 := hf m₂
    rw [hfeq] at h1
    dsimp only [ratCross, ratSub] at h1 h2
    have hmul : (((m₁.val : ℕ) : ℚ) - ((m₂.val : ℕ) : ℚ)) * (verts[(f m₂).val].1 - z.1) = 0 := by
      linarith [h1.1, h2.1]
    rcases mul_eq_zero.mp hmul with hm | hx
    · have : (m₁.val : ℚ) = (m₂.val : ℚ) := sub_eq_zero.mp hm
      exact hne (Fin.ext (by exact_mod_cast this))
    · linarith [h2.2]
  obtain ⟨m₀, hm₀_mem, hm₀_test⟩ := hex
  have hfind : ∃ m, (List.range (verts.length + 1)).find? test = some m := by
    cases h : (List.range (verts.length + 1)).find? test with
    | none =>
      exact False.elim (by
        have := (List.find?_eq_none.mp h) m₀ hm₀_mem
        rw [hm₀_test] at this; exact this rfl)
    | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hfind
  have hslope_eq : ratRaySlope verts z = m := by
    unfold ratRaySlope
    change ((List.range (verts.length + 1)).find? test).getD 0 = m
    rw [hm]; rfl
  rw [hslope_eq]
  have htm := List.find?_some hm
  dsimp only [test] at htm
  intro v hv ⟨hcr, hlt⟩
  have := List.all_eq_true.mp htm v hv
  simp only [hcr, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true] at this

/-- Computes the positive hit time `t > 0` and left-side sign `denom < 0` when open ray
`{z + t • d | t > 0}` transversely hits closed edge `[a, b]`. -/
@[expose] def ratRayHitEdge (z d a b : RatPt) : Option (ℚ × Bool) :=
  let u := ratSub b a
  let denom := ratCross u d
  if decide (denom = 0) then none
  else
    let w := ratSub a z
    let t := ratCross u w / denom
    let s := ratCross d w / denom
    if decide (0 < t) && decide (0 ≤ s) && decide (s ≤ 1) then some (t, decide (denom < 0))
    else none

/-- Exact computable point-in-polygon decision for simple CCW polygons. -/
@[expose] def ratPointInPoly (verts : List RatPt) (z : RatPt) : Bool :=
  if ratOnBoundary verts z then true
  else
    let m := ratRaySlope verts z
    let d : RatPt := (1, (m : ℚ))
    let hits := (ratEdgeList verts).flatMap fun e =>
      Option.elim (ratRayHitEdge z d e.1 e.2) [] (fun h => [h])
    if hits.isEmpty then false
    else
      (hits.tail.foldl (fun acc h => if decide (h.1 < acc.1) then h else acc)
        (hits.headD (0, false))).2

private theorem foldl_min_hit (l : List (ℚ × Bool)) (init : ℚ × Bool) :
    let res := l.foldl (fun acc h => if decide (h.1 < acc.1) then h else acc) init
    (res = init ∨ res ∈ l) ∧ res.1 ≤ init.1 ∧ ∀ h ∈ l, res.1 ≤ h.1 := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hle_a, hle_r⟩ := ih a
      refine ⟨?_, le_trans hle_a (decide_eq_true_eq.mp hlt).le, fun h hh => ?_⟩
      · rcases hmem with heq | hr
        · rw [heq]; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hh with rfl | hr
        · exact hle_a
        · exact hle_r h hr
    · obtain ⟨hmem, hle_i, hle_r⟩ := ih init
      have hge : init.1 ≤ a.1 := not_lt.mp (by simpa using hlt)
      refine ⟨?_, hle_i, fun h hh => ?_⟩
      · rcases hmem with heq | hr
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hh with rfl | hr
        · exact le_trans hle_i hge
        · exact hle_r h hr

private theorem ratRayHitEdge_spec {z d a b : RatPt}
    (hd_ne : d ≠ (0, 0))
    (ha_off : ∀ t : ℝ, 0 < t → ratToComplex z + t • ratToComplex d ≠ ratToComplex a)
    (hb_off : ∀ t : ℝ, 0 < t → ratToComplex z + t • ratToComplex d ≠ ratToComplex b) :
    (∀ t bside, ratRayHitEdge z d a b = some (t, bside) →
      0 < (t : ℝ) ∧
      (∃ s ∈ Ioo (0 : ℝ) 1,
        ratToComplex z + (t : ℝ) • ratToComplex d =
          ratToComplex a + s • (ratToComplex b - ratToComplex a)) ∧
      (bside = true ↔ 0 < cross (ratToComplex b - ratToComplex a)
        (ratToComplex z - ratToComplex a))) ∧
    (∀ t : ℝ, 0 < t →
      ratToComplex z + t • ratToComplex d ∈ segment ℝ (ratToComplex a) (ratToComplex b) →
      ∃ (tQ : ℚ) (bside : Bool),
        ratRayHitEdge z d a b = some (tQ, bside) ∧ (tQ : ℝ) = t) := by
  set u := ratSub b a
  set denom := ratCross u d
  have hcr_ud : cross (ratToComplex b - ratToComplex a) (ratToComplex d) = (denom : ℝ) := by
    rw [← ratToComplex_sub, cross_ratToComplex]
  have hd_neC : ratToComplex d ≠ 0 := fun h0 =>
    hd_ne (ratToComplex_inj (h0.trans ratToComplex_zero.symm))
  have hno_par_hit : denom = 0 → ∀ t : ℝ, 0 < t →
      ratToComplex z + t • ratToComplex d ∉ segment ℝ (ratToComplex a) (ratToComplex b) := by
    intro hden t ht hmem
    rw [segment_eq_image'] at hmem
    obtain ⟨s, hsI, hs_eq⟩ := hmem; dsimp only at hs_eq
    have hpar : cross (ratToComplex d) (ratToComplex b - ratToComplex a) = 0 := by
      rw [cross_antisymm, hcr_ud, hden, Rat.cast_zero, neg_zero]
    obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero' hd_neC hpar
    have ha_ray : ratToComplex a = ratToComplex z + (t - s * c) • ratToComplex d := by
      have h1 : ratToComplex a - ratToComplex z =
          t • ratToComplex d - s • (ratToComplex b - ratToComplex a) := by
        rw [← sub_eq_zero] at hs_eq ⊢
        have : ratToComplex a - ratToComplex z -
            (t • ratToComplex d - s • (ratToComplex b - ratToComplex a)) =
            (ratToComplex a + s • (ratToComplex b - ratToComplex a)) -
            (ratToComplex z + t • ratToComplex d) := by abel
        rw [this, hs_eq]
      rw [hc] at h1; rw [show ratToComplex a = ratToComplex z + (ratToComplex a - ratToComplex z)
        by abel, h1]; module
    have hb_ray : ratToComplex b = ratToComplex z + (t + (1 - s) * c) • ratToComplex d := by
      have h1 : ratToComplex b = ratToComplex a + (ratToComplex b - ratToComplex a) := by abel
      rw [h1, hc, ha_ray]; module
    have hcomb : (1 - s) * (t - s * c) + s * (t + (1 - s) * c) = t := by ring
    by_cases h1 : 0 < t - s * c
    · exact ha_off (t - s * c) h1 ha_ray.symm
    · have h2 : 0 < t + (1 - s) * c := by nlinarith [hsI.1, hsI.2, ht]
      exact hb_off (t + (1 - s) * c) h2 hb_ray.symm
  have hsolve : denom ≠ 0 →
      let w := ratSub a z
      let tQ := ratCross u w / denom
      let sQ := ratCross d w / denom
      ∀ t s : ℝ,
        ratToComplex z + t • ratToComplex d =
          ratToComplex a + s • (ratToComplex b - ratToComplex a) ↔
        t = (tQ : ℝ) ∧ s = (sQ : ℝ) := by
    intro hden w tQ sQ t s
    have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
    constructor
    · intro heq
      have hvec : t • ratToComplex d - s • (ratToComplex b - ratToComplex a) =
          ratToComplex a - ratToComplex z := by
        rw [← sub_eq_zero] at heq ⊢
        have : t • ratToComplex d - s • (ratToComplex b - ratToComplex a) -
            (ratToComplex a - ratToComplex z) =
            (ratToComplex z + t • ratToComplex d) -
            (ratToComplex a + s • (ratToComplex b - ratToComplex a)) := by abel
        rw [this, heq]
      have ht1 : t * (denom : ℝ) = (ratCross u w : ℝ) := by
        have := congrArg (fun p => cross (ratToComplex b - ratToComplex a) p) hvec
        rw [cross_sub_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, sub_zero,
          hcr_ud, ← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex] at this
        exact this
      have hs1 : s * (denom : ℝ) = (ratCross d w : ℝ) := by
        have := congrArg (fun p => cross (ratToComplex d) p) hvec
        rw [cross_sub_right, cross_smul_right, cross_self, mul_zero, zero_sub, cross_smul_right,
          cross_antisymm (ratToComplex d), hcr_ud, mul_neg, neg_neg,
          ← ratToComplex_sub, cross_ratToComplex] at this
        exact this
      exact ⟨by dsimp only [tQ]; push_cast; exact (eq_div_iff hdenR).mpr ht1,
             by dsimp only [sQ]; push_cast; exact (eq_div_iff hdenR).mpr hs1⟩
    · rintro ⟨rfl, rfl⟩
      have hden' : (b.1 - a.1) * d.2 - (b.2 - a.2) * d.1 ≠ 0 := by
        simpa [denom, u, ratCross, ratSub] using hden
      have hrat : ratAdd z (ratSmul tQ d) = ratLerp a b sQ := by
        apply Prod.ext
        · apply mul_right_cancel₀ hden'
          dsimp only [ratLerp, ratAdd, ratSmul, ratSub, tQ, sQ, denom, u, w, ratCross]
          rw [add_mul, add_mul, mul_right_comm _ d.1, div_mul_cancel₀ _ hden',
            mul_right_comm _ (b.1 - a.1), div_mul_cancel₀ _ hden']
          ring
        · apply mul_right_cancel₀ hden'
          dsimp only [ratLerp, ratAdd, ratSmul, ratSub, tQ, sQ, denom, u, w, ratCross]
          rw [add_mul, add_mul, mul_right_comm _ d.2, div_mul_cancel₀ _ hden',
            mul_right_comm _ (b.2 - a.2), div_mul_cancel₀ _ hden']
          ring
      have hC := congrArg ratToComplex hrat
      rwa [ratToComplex_add, ratToComplex_smul, ratToComplex_lerp] at hC
  constructor
  · intro tQ bside hsome
    unfold ratRayHitEdge at hsome; dsimp only at hsome
    by_cases hden : denom = 0
    · simp [u, denom, hden] at hsome
    · simp only [u, denom, hden, decide_false, Bool.false_eq_true, ↓reduceIte] at hsome
      split_ifs at hsome with hcond
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨ht0, hs0⟩, hs1⟩ := hcond
        have ht0R : (0 : ℝ) < (ratCross u (ratSub a z) / denom : ℚ) := by exact_mod_cast ht0
        have heq := (hsolve hden _ _).mpr ⟨rfl, rfl⟩
        have hs_pos : (0 : ℝ) < (ratCross d (ratSub a z) / denom : ℚ) :=
          lt_of_le_of_ne (by exact_mod_cast hs0) fun h0 =>
            ha_off _ ht0R (by rw [heq, ← h0, zero_smul, add_zero])
        have hs_lt1 : ((ratCross d (ratSub a z) / denom : ℚ) : ℝ) < 1 :=
          lt_of_le_of_ne (by exact_mod_cast hs1) fun h1 =>
            hb_off _ ht0R (by rw [heq, h1, one_smul]; abel)
        refine ⟨ht0R, ⟨_, ⟨hs_pos, hs_lt1⟩, heq⟩, ?_⟩
        rw [decide_eq_true_eq]
        have hcr_za : cross (ratToComplex b - ratToComplex a) (ratToComplex z - ratToComplex a) =
            -((ratCross u (ratSub a z) / denom : ℚ) : ℝ) * (denom : ℝ) := by
          have h1 : ratToComplex z - ratToComplex a = -(ratToComplex a - ratToComplex z) := by abel
          rw [h1, cross_neg_right, ← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex]
          have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
          push_cast; field_simp [hdenR]; rfl
        rw [hcr_za]
        constructor
        · intro hdn
          have hdnR : (denom : ℝ) < 0 := by exact_mod_cast hdn
          nlinarith
        · intro hpos
          have hdnR : (denom : ℝ) < 0 := by nlinarith
          exact Rat.cast_lt (K := ℝ).mp (by simpa using hdnR)
  · intro t ht hmem
    by_cases hden : denom = 0
    · exact False.elim (hno_par_hit hden t ht hmem)
    · rw [segment_eq_image'] at hmem
      obtain ⟨s, hsI, hs_eq⟩ := hmem; dsimp only at hs_eq
      obtain ⟨ht_eq, hs_eq'⟩ := (hsolve hden t s).mp hs_eq.symm
      set w := ratSub a z
      set tQ := ratCross u w / denom
      set sQ := ratCross d w / denom
      refine ⟨tQ, decide (denom < 0), ?_, ht_eq.symm⟩
      unfold ratRayHitEdge; dsimp only
      have ht0 : 0 < tQ := Rat.cast_pos (K := ℝ).mp (by rwa [← ht_eq])
      have hs0 : 0 ≤ sQ := Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_zero, ← hs_eq']; exact hsI.1)
      have hs1 : sQ ≤ 1 := Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_one, ← hs_eq']; exact hsI.2)
      simp [u, denom, w, tQ, sQ, hden, ht0, hs0, hs1]

theorem ratPointInPoly_eq_true_iff {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts))
    (z : RatPt) :
    ratPointInPoly verts z = true ↔ ratToComplex z ∈ polyRegion (ratPolyToPolygon verts) := by
  set poly := ratPolyToPolygon verts
  unfold ratPointInPoly; dsimp only
  by_cases hbd : ratOnBoundary verts z = true
  · simp only [hbd, ↓reduceIte, true_iff]
    exact boundary_subset_polyRegion poly ((ratOnBoundary_eq_true_iff z).mp hbd)
  · have hbd_f : ratOnBoundary verts z = false := Bool.eq_false_iff.mpr hbd
    simp only [hbd_f, Bool.false_eq_true, ↓reduceIte]
    have hz_not_bd : ratToComplex z ∉ poly.boundary ℝ := fun h =>
      hbd ((ratOnBoundary_eq_true_iff z).mpr h)
    set m := ratRaySlope verts z
    set d : RatPt := (1, (m : ℚ))
    have hd_ne : d ≠ (0, 0) := fun h => by
      have := congrArg Prod.fst h; simp [d] at this
    have hd_neC : ratToComplex d ≠ 0 := fun h =>
      hd_ne (ratToComplex_inj (h.trans ratToComplex_zero.symm))
    have hv_off : ∀ i : Fin verts.length, ∀ t : ℝ, 0 < t →
        ratToComplex z + t • ratToComplex d ≠ poly i := by
      intro i t ht heq
      have hre : (z.1 : ℝ) + t * 1 = (verts[i.val].1 : ℝ) := by
        have := congrArg Complex.re heq
        simpa [poly, ratPolyToPolygon, ratToComplex, d, Complex.real_smul] using this
      have him : (z.2 : ℝ) + t * (m : ℝ) = (verts[i.val].2 : ℝ) := by
        have := congrArg Complex.im heq
        simpa [poly, ratPolyToPolygon, ratToComplex, d, Complex.real_smul] using this
      have hlt_x : z.1 < verts[i.val].1 := Rat.cast_lt (K := ℝ).mp (by linarith)
      have hcr : ratCross ((1 : ℚ), (m : ℚ)) (ratSub verts[i.val] z) = 0 := by
        apply Rat.cast_injective (α := ℝ)
        simp only [ratCross, ratSub, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast,
          Rat.cast_zero]
        nlinarith
      exact ratRaySlope_avoids_vertices verts z verts[i.val] (List.getElem_mem i.isLt) ⟨hcr, hlt_x⟩
    set hits := (ratEdgeList verts).flatMap fun e =>
      Option.elim (ratRayHitEdge z d e.1 e.2) [] (fun h => [h])
    have hhit_mem : ∀ h ∈ hits, ∃ i : Fin verts.length,
        ratRayHitEdge z d verts[i.val] verts[(nextVertex i).val] = some h := by
      intro h hh
      dsimp only [hits, ratEdgeList] at hh
      rw [List.mem_flatMap] at hh
      obtain ⟨e, he_mem, hh_e⟩ := hh
      rw [List.mem_map] at he_mem
      obtain ⟨k, hk, rfl⟩ := he_mem
      rw [List.mem_range] at hk
      let i : Fin verts.length := ⟨k, hk⟩
      have hni : (if decide (k + 1 < verts.length) then k + 1 else 0) = (nextVertex i).val := by
        simp [i, nextVertex_val_eq i]
      rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)] at hh_e
      cases hopt : ratRayHitEdge z d verts[i.val] verts[(nextVertex i).val] with
      | none => rw [hopt] at hh_e; simp at hh_e
      | some h' =>
        rw [hopt] at hh_e; simp only [Option.elim_some, List.mem_singleton] at hh_e
        subst hh_e; exact ⟨i, hopt⟩
    have hmem_hit_of_edge : ∀ (i : Fin verts.length) (t : ℝ), 0 < t →
        ratToComplex z + t • ratToComplex d ∈ poly.edgeSet ℝ i →
        ∃ (tQ : ℚ) (bside : Bool), (tQ, bside) ∈ hits ∧ (tQ : ℝ) = t := by
      intro i t ht hmem
      rw [edgeSet_eq_segment] at hmem
      obtain ⟨tQ, bside, hsome, ht_eq⟩ := (ratRayHitEdge_spec hd_ne
        (hv_off i) (hv_off (nextVertex i))).2 t ht hmem
      refine ⟨tQ, bside, ?_, ht_eq⟩
      dsimp only [hits, ratEdgeList]
      rw [List.mem_flatMap]
      refine ⟨(verts[i.val], verts[(nextVertex i).val]), ?_, by simp [hsome]⟩
      rw [List.mem_map]
      refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
      have hni : (if decide (i.val + 1 < verts.length) then i.val + 1 else 0) =
          (nextVertex i).val := by simp [nextVertex_val_eq i]
      rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]
    cases hhits_eq : hits with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, false_iff]
      have hdisj : Disjoint ((fun t : ℝ => ratToComplex z + t • ratToComplex d) '' Ici (0 : ℝ))
          (poly.boundary ℝ) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ hmem_bd
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp only [zero_smul, add_zero] at hmem_bd; exact hz_not_bd hmem_bd
        · rw [Polygon.boundary, mem_iUnion] at hmem_bd
          obtain ⟨i, hi⟩ := hmem_bd
          obtain ⟨tQ, bside, hmem, _⟩ := hmem_hit_of_edge i t ht_pos hi
          rw [hhits_eq] at hmem; simp at hmem
      intro hzP
      rw [polyRegion_eq] at hzP
      have hconn : IsPreconnected
          ((fun t : ℝ => ratToComplex z + t • ratToComplex d) '' Ici (0 : ℝ)) :=
        isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ =>
          ratToComplex z + t • ratToComplex d).continuousOn
      have hsub := hconn.subset_filledHull hdisj
        ⟨ratToComplex z, ⟨0, le_rfl, by simp⟩, hzP⟩
      have hbdd : Bornology.IsBounded (TauCeti.filledHull (poly.boundary ℝ)) :=
        TauCeti.isBounded_filledHull.mpr hs.isJordanCurve_boundary.isCompact.isBounded
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (ratToComplex z)
      have hR0 : 0 ≤ max R 0 := le_max_right _ _
      set tBig := (max R 0 + 1) / ‖ratToComplex d‖
      have htBig : 0 ≤ tBig := div_nonneg (by linarith) (norm_nonneg _)
      have hle := mem_closedBall.mp (hR (hsub ⟨tBig, htBig, rfl⟩))
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htBig] at hle
      have hEq : tBig * ‖ratToComplex d‖ = max R 0 + 1 :=
        div_mul_cancel₀ _ (norm_pos_iff.mpr hd_neC).ne'
      linarith [le_max_left R 0]
    | cons h0 rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
      set hmin := rest.foldl (fun acc h => if decide (h.1 < acc.1) then h else acc) h0
      obtain ⟨hmin_mem', hmin_le0, hmin_ler⟩ := foldl_min_hit rest h0
      have hmin_mem : hmin ∈ hits := by
        rw [hhits_eq]
        change hmin = h0 ∨ hmin ∈ rest at hmin_mem'
        rcases hmin_mem' with heq | hr
        · rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hr
      have hmin_le : ∀ h ∈ hits, hmin.1 ≤ h.1 := by
        intro h hh; rw [hhits_eq] at hh
        rcases List.mem_cons.mp hh with rfl | hr
        · exact hmin_le0
        · exact hmin_ler h hr
      obtain ⟨i, hi_some⟩ := hhit_mem hmin hmin_mem
      obtain ⟨ht_pos, ⟨s, hsI, hhit_eq⟩, hside_iff⟩ :=
        (ratRayHitEdge_spec hd_ne (hv_off i) (hv_off (nextVertex i))).1 hmin.1 hmin.2 hi_some
      set S := (fun t : ℝ => ratToComplex z + t • ratToComplex d) '' Ico (0 : ℝ) (hmin.1 : ℝ)
      have hS_disj : Disjoint S (poly.boundary ℝ) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, htI, rfl⟩ hmem_bd
        rcases eq_or_lt_of_le htI.1 with rfl | ht_p
        · simp only [zero_smul, add_zero] at hmem_bd; exact hz_not_bd hmem_bd
        · rw [Polygon.boundary, mem_iUnion] at hmem_bd
          obtain ⟨j, hj⟩ := hmem_bd
          obtain ⟨tQ, bside, hmem, ht_eq⟩ := hmem_hit_of_edge j t ht_p hj
          have hle : (hmin.1 : ℝ) ≤ (tQ : ℝ) := by exact_mod_cast hmin_le (tQ, bside) hmem
          linarith [htI.2]
      have hS_conn : IsPreconnected S :=
        isPreconnected_Ico.image _ (by fun_prop : Continuous fun t : ℝ =>
          ratToComplex z + t • ratToComplex d).continuousOn
      have hbp_eq : poly.boundaryParam ((i.val : ℝ) + s) =
          ratToComplex z + (hmin.1 : ℝ) • ratToComplex d := by
        rw [boundaryParam_eq_of_mem_Icc poly i ⟨by linarith [hsI.1], by linarith [hsI.2]⟩,
          add_sub_cancel_left]
        exact hhit_eq.symm
      obtain ⟨r, hr_pos, hleft_sub, hright_sub⟩ :=
        exists_ball_edge_halfdisks hs hccw i (t := (i.val : ℝ) + s)
          ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      set δ := min ((hmin.1 : ℝ) / 2) (r / (2 * ‖ratToComplex d‖))
      have hδ_pos : 0 < δ :=
        lt_min (half_pos ht_pos) (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hd_neC)))
      set t_near := (hmin.1 : ℝ) - δ
      have ht_near_Ico : t_near ∈ Ico (0 : ℝ) (hmin.1 : ℝ) :=
        ⟨by linarith [min_le_left ((hmin.1 : ℝ) / 2) (r / (2 * ‖ratToComplex d‖))], by linarith⟩
      set w := ratToComplex z + t_near • ratToComplex d
      have hw_S : w ∈ S := ⟨t_near, ht_near_Ico, rfl⟩
      have hw_ball : w ∈ Metric.ball (poly.boundaryParam ((i.val : ℝ) + s)) r := by
        rw [Metric.mem_ball, dist_eq_norm, hbp_eq]
        have hsub : w - (ratToComplex z + (hmin.1 : ℝ) • ratToComplex d) =
            (-δ) • ratToComplex d := by dsimp only [w, t_near]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        have hle := mul_le_mul_of_nonneg_right
          (min_le_right ((hmin.1 : ℝ) / 2) (r / (2 * ‖ratToComplex d‖)))
          (norm_nonneg (ratToComplex d))
        have hEq : r / (2 * ‖ratToComplex d‖) * ‖ratToComplex d‖ = r / 2 := by
          field_simp [(norm_pos_iff.mpr hd_neC).ne']
        linarith
      have hcross_w : cross (poly (nextVertex i) - poly i) (w - poly i) =
          (δ / (hmin.1 : ℝ)) * cross (poly (nextVertex i) - poly i)
            (ratToComplex z - poly i) := by
        have hvec : w - poly i = (δ / (hmin.1 : ℝ)) • (ratToComplex z - poly i) +
            ((1 - δ / (hmin.1 : ℝ)) * s) • (poly (nextVertex i) - poly i) := by
          have h1 : ratToComplex d = ((1 : ℝ) / (hmin.1 : ℝ)) •
              (poly i + s • (poly (nextVertex i) - poly i) - ratToComplex z) := by
            have : (hmin.1 : ℝ) • ratToComplex d =
                poly i + s • (poly (nextVertex i) - poly i) - ratToComplex z := by
              change (hmin.1 : ℝ) • ratToComplex d =
                ratToComplex verts[i.val] +
                  s • (ratToComplex verts[(nextVertex i).val] - ratToComplex verts[i.val]) -
                  ratToComplex z
              rw [← hhit_eq]; abel
            rw [← this, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul]
          dsimp only [w, t_near]
          rw [h1]
          have hsc : ((hmin.1 : ℝ) - δ) * ((1 : ℝ) / (hmin.1 : ℝ)) = 1 - δ / (hmin.1 : ℝ) := by
            field_simp [ht_pos.ne']
          rw [smul_smul, hsc]
          module
        rw [hvec, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
          add_zero]
      have hscale_pos : 0 < δ / (hmin.1 : ℝ) := div_pos hδ_pos ht_pos
      have hz_S : ratToComplex z ∈ S := ⟨0, ⟨le_rfl, ht_pos⟩, by simp⟩
      constructor
      · intro htrue
        have hcr_pos : 0 < cross (poly (nextVertex i) - poly i) (ratToComplex z - poly i) :=
          hside_iff.mp htrue
        have hw_int : w ∈ polyInterior poly :=
          hleft_sub ⟨hw_ball, by rw [hcross_w]; exact mul_pos hscale_pos hcr_pos⟩
        have hw_in : w ∈ polyRegion poly := by
          rw [polyInterior_eq] at hw_int; exact interior_subset hw_int
        rw [polyRegion_eq] at hw_in ⊢
        exact hS_conn.subset_filledHull hS_disj ⟨w, hw_S, hw_in⟩ hz_S
      · intro hzP
        by_contra hnot_true
        have hcr_np : cross (poly (nextVertex i) - poly i) (ratToComplex z - poly i) ≤ 0 :=
          not_lt.mp fun hpos => hnot_true (hside_iff.mpr hpos)
        have hcr_ne : cross (poly (nextVertex i) - poly i) (ratToComplex z - poly i) ≠ 0 := by
          intro h0
          have hcr_d0 : cross (poly (nextVertex i) - poly i) (ratToComplex d) = 0 := by
            have h1 : (hmin.1 : ℝ) • ratToComplex d =
                (poly i - ratToComplex z) + s • (poly (nextVertex i) - poly i) := by
              change (hmin.1 : ℝ) • ratToComplex d =
                (ratToComplex verts[i.val] - ratToComplex z) +
                  s • (ratToComplex verts[(nextVertex i).val] - ratToComplex verts[i.val])
              rw [add_comm (ratToComplex verts[i.val] - ratToComplex z), ← add_sub_assoc,
                add_comm (s • _), ← hhit_eq]; abel
            have h2 := congrArg (fun p => cross (poly (nextVertex i) - poly i) p) h1
            rw [cross_smul_right, cross_add_right, cross_smul_right, cross_self, mul_zero,
              add_zero, show poly i - ratToComplex z = -(ratToComplex z - poly i) by abel,
              cross_neg_right, h0, neg_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_left ht_pos.ne'
          unfold ratRayHitEdge at hi_some; dsimp only at hi_some
          have hden0 : ratCross (ratSub verts[(nextVertex i).val] verts[i.val]) d = 0 := by
            apply Rat.cast_injective (α := ℝ)
            rw [Rat.cast_zero, ← cross_ratToComplex, ratToComplex_sub]; exact hcr_d0
          simp [hden0] at hi_some
        have hcr_neg : cross (poly (nextVertex i) - poly i) (ratToComplex z - poly i) < 0 :=
          lt_of_le_of_ne hcr_np hcr_ne
        have hw_out : w ∉ polyRegion poly := hright_sub ⟨hw_ball, by
          rw [hcross_w]; exact mul_neg_of_pos_of_neg hscale_pos hcr_neg⟩
        rw [polyRegion_eq] at hzP hw_out
        exact hw_out (hS_conn.subset_filledHull hS_disj ⟨ratToComplex z, hz_S, hzP⟩ hw_S)

/-! ### Equational characterization lemmas -/

theorem ratToComplex_apply (p : RatPt) : ratToComplex p = ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ := (rfl)

theorem ratPolyToPolygon_apply (verts : List RatPt) (i : Fin verts.length) :
    ratPolyToPolygon verts i = ratToComplex verts[i.val] := (rfl)

theorem ratSub_apply (p q : RatPt) : ratSub p q = (p.1 - q.1, p.2 - q.2) := (rfl)

theorem ratAdd_apply (p q : RatPt) : ratAdd p q = (p.1 + q.1, p.2 + q.2) := (rfl)

theorem ratSmul_apply (t : ℚ) (p : RatPt) : ratSmul t p = (t * p.1, t * p.2) := (rfl)

theorem ratLerp_apply (a b : RatPt) (t : ℚ) :
    ratLerp a b t = ratAdd a (ratSmul t (ratSub b a)) := (rfl)

theorem ratCross_apply (p q : RatPt) : ratCross p q = p.1 * q.2 - p.2 * q.1 := (rfl)

theorem ratDot_apply (p q : RatPt) : ratDot p q = p.1 * q.1 + p.2 * q.2 := (rfl)

theorem ratOnSeg_apply (a b z : RatPt) :
    ratOnSeg a b z =
      (if decide (a = b) then decide (z = a)
      else
        let u := ratSub b a
        let w := ratSub z a
        let d := ratDot w u
        decide (ratCross u w = 0) && decide (0 ≤ d) && decide (d ≤ ratDot u u)) := (rfl)

theorem ratSegIntersects_apply (a b c d : RatPt) :
    ratSegIntersects a b c d =
      (let u := ratSub b a
      let v := ratSub d c
      let denom := ratCross u v
      if decide (denom = 0) then
        ratOnSeg a b c || ratOnSeg a b d || ratOnSeg c d a || ratOnSeg c d b
      else
        let w := ratSub c a
        let s := ratCross w v / denom
        let t := ratCross w u / denom
        decide (0 ≤ s) && decide (s ≤ 1) && decide (0 ≤ t) && decide (t ≤ 1)) := (rfl)

theorem ratAdjEdgesSimple_apply (a b c : RatPt) :
    ratAdjEdgesSimple a b c =
      (let u := ratSub a b
      let v := ratSub c b
      !(decide (ratCross u v = 0) && decide (0 < ratDot u v))) := (rfl)

theorem ratEdgeList_apply (verts : List RatPt) :
    ratEdgeList verts =
      (let n := verts.length
      (List.range n).map fun i =>
        let j := if decide (i + 1 < n) then i + 1 else 0
        (verts.getD i (0, 0), verts.getD j (0, 0))) := (rfl)

theorem ratSignedArea2_apply (verts : List RatPt) :
    ratSignedArea2 verts =
      ((ratEdgeList verts).map fun e => ratCross e.1 e.2).foldl (· + ·) 0 := (rfl)

theorem ratIsSimpleCCW_apply (verts : List RatPt) :
    ratIsSimpleCCW verts =
      (let n := verts.length
      let idxs := List.range n
      let next (i : ℕ) : ℕ := if decide (i + 1 < n) then i + 1 else 0
      let pt (i : ℕ) : RatPt := verts.getD i (0, 0)
      decide (3 ≤ n) &&
        (idxs.all fun i => decide (pt i ≠ pt (next i))) &&
        (idxs.all fun i => ratAdjEdgesSimple (pt i) (pt (next i)) (pt (next (next i)))) &&
        (idxs.all fun i => idxs.all fun j =>
          if decide (i = j) || decide (j = next i) || decide (i = next j) then true
          else !ratSegIntersects (pt i) (pt (next i)) (pt j) (pt (next j))) &&
        decide (0 < ratSignedArea2 verts)) := (rfl)

theorem ratOnBoundary_apply (verts : List RatPt) (z : RatPt) :
    ratOnBoundary verts z = (ratEdgeList verts).any (fun e => ratOnSeg e.1 e.2 z) := (rfl)

theorem ratRaySlope_apply (verts : List RatPt) (z : RatPt) :
    ratRaySlope verts z =
      ((List.range (verts.length + 1)).find? fun m : ℕ =>
        verts.all fun v =>
          !(decide (ratCross ((1 : ℚ), (m : ℚ)) (ratSub v z) = 0) &&
            decide (z.1 < v.1))).getD 0 := (rfl)

theorem ratRayHitEdge_apply (z d a b : RatPt) :
    ratRayHitEdge z d a b =
      (let u := ratSub b a
      let denom := ratCross u d
      if decide (denom = 0) then none
      else
        let w := ratSub a z
        let t := ratCross u w / denom
        let s := ratCross d w / denom
        if decide (0 < t) && decide (0 ≤ s) && decide (s ≤ 1) then some (t, decide (denom < 0))
        else none) := (rfl)

theorem ratPointInPoly_apply (verts : List RatPt) (z : RatPt) :
    ratPointInPoly verts z =
      (if ratOnBoundary verts z then true
      else
        let m := ratRaySlope verts z
        let d : RatPt := (1, (m : ℚ))
        let hits := (ratEdgeList verts).flatMap fun e =>
          Option.elim (ratRayHitEdge z d e.1 e.2) [] (fun h => [h])
        if hits.isEmpty then false
        else
          (hits.tail.foldl (fun acc h => if decide (h.1 < acc.1) then h else acc)
            (hits.headD (0, false))).2) := (rfl)

end Papers.arxiv_2412_15053
