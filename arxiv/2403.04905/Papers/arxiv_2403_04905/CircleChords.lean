module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.PolylineTubes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Algebraic Circle-Chord Crossing Theory

Purely algebraic 2D geometry for straight chords on a circle `Metric.sphere z r` in `ℂ`,
supporting the extremal chord-swapping proof of Lemma 2.7 (`ProperPathSet.lean`):

- `chord_norm_sq_sub`, `openSeg_subset_ball`, `circle_not_collinear`;
- `openSeg_inter_subsingleton`, `openSeg_disjoint_of_shared_endpoint`;
- `openSeg_inter_iff_cross2`, `quad_swap_crossing_le` (4-arc convex-quadrilateral crossing count
  inequality), and `line_inter_sphere_finite` (general-position finiteness).
-/


namespace Papers.arxiv_2403_04905

public section

namespace PolylineTubes

/-! ### 2. Purely Algebraic Circle-Chord Crossing Theory -/

private lemma cross2_neg_left (u v : ℂ) : cross2 (-u) v = -cross2 u v := by
  have h : -u = (-1 : ℝ) • u := by simp
  rw [h, cross2_smul_left]; ring

private lemma cross2_neg_right (u v : ℂ) : cross2 u (-v) = -cross2 u v := by
  have h : -v = (-1 : ℝ) • v := by simp
  rw [h, cross2_smul_right]; ring

private lemma eq_smul_of_cross2_eq_zero {u v : ℂ} (hu : u ≠ 0) (h0 : cross2 u v = 0) :
    v = (dot2 v u / dot2 u u) • u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e : ℂ := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hrot : dot2 v (rot90 e) = 0 := by
    rw [dot2_comm, dot2_rot90_eq_cross2]
    simp only [e, cross2_smul_left, h0, mul_zero]
  have hdec := eq_ortho_decomp e v he
  rw [hrot, zero_smul, add_zero] at hdec
  conv_lhs => rw [hdec]
  simp only [e, dot2_smul_right, smul_smul, dot2_self]
  congr 1
  field_simp [hu_pos.ne']

/-- Exact norm-squared identity along the line through two points on `sphere z r`:
`‖seg a b t - z‖² - r² = t * (t - 1) * ‖a - b‖²`. -/
lemma chord_norm_sq_sub {z a b : ℂ} {r : ℝ} (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (t : ℝ) :
    ‖seg a b t - z‖ ^ 2 - r ^ 2 = t * (t - 1) * ‖a - b‖ ^ 2 := by
  have hvec : seg a b t - z = (1 - t) • (a - z) + t • (b - z) := by
    rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
  have hab : a - b = (a - z) - (b - z) := by ring
  rw [hvec, norm_sq_add_dot2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, ha, hb, dot2_smul_left, dot2_smul_right,
    hab, norm_sq_sub_dot2, ha, hb]
  ring

/-- Open chord between two distinct points on `sphere z r` lies strictly inside `ball z r`. -/
lemma openSeg_subset_ball {z a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hab : a ≠ b) :
    openSegSet a b ⊆ Metric.ball z r := by
  rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  have hsq : ‖seg a b t - z‖ ^ 2 < r ^ 2 := by
    have := chord_norm_sq_sub ha hb t
    have hneg : t * (t - 1) < 0 := mul_neg_of_pos_of_neg ht0 (sub_neg.mpr ht1)
    nlinarith
  nlinarith [norm_nonneg (seg a b t - z)]

/-- No three distinct points on a circle are collinear (`cross2 (b - a) (c - a) ≠ 0`). -/
lemma circle_not_collinear {z a b c : ℂ} {r : ℝ}
    (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hc : ‖c - z‖ = r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross2 (b - a) (c - a) ≠ 0 := by
  intro h0
  set u := b - a
  set v := c - a
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  let t : ℝ := dot2 v u / dot2 u u
  have hv_eq : v = t • u := eq_smul_of_cross2_eq_zero hu h0
  have hc_seg : c = seg a b t := by
    rw [seg_eq_add_smul]; change c = a + t • u; rw [← hv_eq]; ring
  have hsq := chord_norm_sq_sub ha hb t
  rw [← hc_seg, hc, sub_self] at hsq
  have hnorm_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  have ht01 : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases ht01 with ht0 | ht1
  · rw [ht0, seg_zero] at hc_seg; exact hac hc_seg.symm
  · rw [ht1, seg_one] at hc_seg; exact hbc hc_seg.symm

/-- Two distinct open chords on `sphere z r` intersect in at most one point. -/
lemma openSeg_inter_subsingleton {z a b c d : ℂ} {r : ℝ}
    (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hc : ‖c - z‖ = r) (hd : ‖d - z‖ = r)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Set ℂ) ≠ {c, d}) :
    (openSegSet a b ∩ openSegSet c d).Subsingleton := by
  rintro x ⟨⟨s₁, hs₁, rfl⟩, ⟨t₁, ht₁, hx1⟩⟩ y ⟨⟨s₂, hs₂, rfl⟩, ⟨t₂, ht₂, hy1⟩⟩
  by_contra hxy
  have hs12 : s₁ ≠ s₂ := fun h ↦ hxy (by rw [h])
  -- Both `seg a b s₁` and `seg a b s₂` lie on line `c d`, so `a, b, c, d` are collinear!
  have hcol : ∀ w ∈ ({a, b, c, d} : Set ℂ), cross2 (d - c) (w - c) = 0 := by
    -- Compute `cross2 (d - c) (seg a b s₁ - c) = 0` and same for `s₂`
    have h1 : cross2 (d - c) (seg a b s₁ - c) = 0 := by
      rw [← hx1, seg_eq_add_smul, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have h2 : cross2 (d - c) (seg a b s₂ - c) = 0 := by
      rw [← hy1, seg_eq_add_smul, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hdiff : seg a b s₂ - seg a b s₁ = (s₂ - s₁) • (b - a) := by
      rw [seg_eq_add_smul, seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
    have hba0 : cross2 (d - c) (b - a) = 0 := by
      have hc0 : cross2 (d - c) (seg a b s₂ - seg a b s₁) = 0 := by
        have : seg a b s₂ - seg a b s₁ = (seg a b s₂ - c) - (seg a b s₁ - c) := by ring
        rw [this, cross2_sub_right, h2, h1, sub_self]
      rw [hdiff, cross2_smul_right] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left (sub_ne_zero.mpr hs12.symm)
    have ha0 : cross2 (d - c) (a - c) = 0 := by
      have : a - c = (seg a b s₁ - c) - s₁ • (b - a) := by
        rw [seg_eq_add_smul]; ring
      rw [this, cross2_sub_right, h1, cross2_smul_right, hba0]; ring
    have hb0 : cross2 (d - c) (b - c) = 0 := by
      have : b - c = (a - c) + (b - a) := by ring
      rw [this, cross2_add_right, ha0, hba0, add_zero]
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ha0
    · exact hb0
    · rw [sub_self, ← zero_smul ℝ (0 : ℂ), cross2_smul_right, zero_mul]
    · exact cross2_self _
  -- Either `a ∉ {c, d}` or `b ∉ {c, d}` (since `{a, b} ≠ {c, d}` and `a ≠ b, c ≠ d`)
  by_cases ha_in : a = c ∨ a = d
  · by_cases hb_in : b = c ∨ b = d
    · apply hne; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact (hab rfl).elim
      · tauto
      · tauto
      · exact (hab rfl).elim
    · push Not at hb_in
      exact circle_not_collinear hc hd hb hcd hb_in.1.symm hb_in.2.symm
        (hcol b (Or.inr (Or.inl rfl)))
  · push Not at ha_in
    exact circle_not_collinear hc hd ha hcd ha_in.1.symm ha_in.2.symm
      (hcol a (Or.inl rfl))

/-- Two open chords sharing an endpoint on `sphere z r` are disjoint. -/
lemma openSeg_disjoint_of_shared_endpoint {z a b c : ℂ} {r : ℝ}
    (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hc : ‖c - z‖ = r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Disjoint (openSegSet a b) (openSegSet a c) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, ⟨hs0, _⟩, rfl⟩ ⟨t, ⟨ht0, _⟩, hst⟩
  have hcol : cross2 (b - a) (c - a) = 0 := by
    have h1 : s • (b - a) = t • (c - a) := by
      rw [seg_eq_add_smul, seg_eq_add_smul] at hst
      exact (add_left_cancel hst).symm
    have h2 := congrArg (fun w ↦ cross2 (b - a) w) h1
    rw [cross2_smul_right, cross2_smul_right, cross2_self, mul_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (ne_of_gt ht0)
  exact circle_not_collinear ha hb hc hab hac hbc hcol

/-- Two open chords with four pairwise distinct endpoints on `sphere z r` intersect **iff**
`cross2 (b - a) (c - a) * cross2 (b - a) (d - a) < 0`. -/
theorem openSeg_inter_iff_cross2 {z a b c d : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hc : ‖c - z‖ = r) (hd : ‖d - z‖ = r)
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d) :
    (openSegSet a b ∩ openSegSet c d).Nonempty ↔
      cross2 (b - a) (c - a) * cross2 (b - a) (d - a) < 0 := by
  constructor
  · rintro ⟨x, ⟨s, ⟨hs0, hs1⟩, rfl⟩, ⟨t, ⟨ht0, ht1⟩, hst⟩⟩
    have hcx : cross2 (b - a) (seg a b s - a) = 0 := by
      rw [seg_eq_add_smul, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hcomb : (1 - t) * cross2 (b - a) (c - a) + t * cross2 (b - a) (d - a) = 0 := by
      have hvec : seg c d t - a = (1 - t) • (c - a) + t • (d - a) := by
        rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
      rw [← hcx, ← hst, hvec, cross2_add_right, cross2_smul_right, cross2_smul_right]
    have hc_ne : cross2 (b - a) (c - a) ≠ 0 := circle_not_collinear ha hb hc hab hac hbc
    have hd_eq : cross2 (b - a) (d - a) = -((1 - t) / t) * cross2 (b - a) (c - a) := by
      field_simp [ne_of_gt ht0]; linarith
    rw [hd_eq]
    have hfrac : 0 < (1 - t) / t := div_pos (by linarith) ht0
    nlinarith [sq_pos_of_ne_zero hc_ne]
  · intro hneg
    set c1 := cross2 (b - a) (c - a)
    set c2 := cross2 (b - a) (d - a)
    have hne_diff : c1 - c2 ≠ 0 := by
      intro h; have heq : c1 = c2 := sub_eq_zero.mp h
      rw [heq] at hneg; nlinarith [sq_nonneg c2]
    let t : ℝ := c1 / (c1 - c2)
    have ht0 : 0 < t := by
      dsimp [t]
      rcases lt_or_gt_of_ne (show c1 ≠ 0 from fun h ↦ by simp [h] at hneg) with h1 | h1
      · have h2 : 0 < c2 := by nlinarith
        exact div_pos_of_neg_of_neg h1 (by linarith)
      · have h2 : c2 < 0 := by nlinarith
        exact div_pos h1 (by linarith)
    have ht1 : t < 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne (show c1 ≠ 0 from fun h ↦ by simp [h] at hneg) with h1 | h1
      · have h2 : 0 < c2 := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have h2 : c2 < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    set x := seg c d t
    have hx_ball : ‖x - z‖ < r := by
      have := openSeg_subset_ball hr hc hd hcd ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have hx_col : cross2 (b - a) (x - a) = 0 := by
      have hvec : x - a = (1 - t) • (c - a) + t • (d - a) := by
        dsimp only [x]; rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
      rw [hvec, cross2_add_right, cross2_smul_right, cross2_smul_right]
      change (1 - c1 / (c1 - c2)) * c1 + c1 / (c1 - c2) * c2 = 0
      field_simp [hne_diff]; ring
    set u := b - a
    have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
    let s : ℝ := dot2 (x - a) u / dot2 u u
    have hx_eq_s : x = seg a b s := by
      rw [seg_eq_add_smul]
      have hv : x - a = s • u := eq_smul_of_cross2_eq_zero hu hx_col
      change x = a + s • u; rw [← hv]; ring
    have hsq := chord_norm_sq_sub ha hb s
    rw [← hx_eq_s] at hsq
    have hneg_prod : s * (s - 1) < 0 := by
      have hlt0 : ‖x - z‖ ^ 2 - r ^ 2 < 0 := by nlinarith [norm_nonneg (x - z)]
      have hnorm_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
      nlinarith
    have hs0 : 0 < s := by nlinarith
    have hs1 : s < 1 := by nlinarith
    exact ⟨x, ⟨s, ⟨hs0, hs1⟩, hx_eq_s.symm⟩, ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩

/-- Key triangle-convexity sign lemma on `sphere z r`: if `x ∈ ball z r`, `a, b ∈ sphere z r`,
and `p ∈ sphere z r` satisfies `p - x = λ • (a - x) + μ • (b - x)` with `a ≠ b`, then
`1 - λ - μ < 0 ↔ 0 < λ ∧ 0 < μ`. -/
private lemma circle_barycentric_sign_iff {z x a b p : ℂ} {r lam mu : ℝ} (hr : 0 < r)
    (hx : ‖x - z‖ < r) (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hp : ‖p - z‖ = r) (hab : a ≠ b)
    (hcomb : p - x = lam • (a - x) + mu • (b - x)) :
    1 - lam - mu < 0 ↔ 0 < lam ∧ 0 < mu := by
  have hstrict_conv : ∀ {w₁ w₂ w₃ : ℂ} {c₁ c₂ c₃ : ℝ},
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      ‖w₁ - z‖ < r → ‖w₂ - z‖ ≤ r → ‖w₃ - z‖ ≤ r → 0 < c₁ →
      ‖(c₁ • w₁ + c₂ • w₂ + c₃ • w₃) - z‖ < r := by
    intro w₁ w₂ w₃ c₁ c₂ c₃ hc1 hc2 hc3 hsum hw1 hw2 hw3 hc1_pos
    have hsub : (c₁ • w₁ + c₂ • w₂ + c₃ • w₃) - z =
        c₁ • (w₁ - z) + c₂ • (w₂ - z) + c₃ • (w₃ - z) := by
      have : z = (c₁ + c₂ + c₃) • z := by rw [hsum, one_smul]
      conv_lhs => rw [this]
      apply Complex.ext <;> simp <;> ring
    rw [hsub]
    calc ‖c₁ • (w₁ - z) + c₂ • (w₂ - z) + c₃ • (w₃ - z)‖
        ≤ ‖c₁ • (w₁ - z) + c₂ • (w₂ - z)‖ + ‖c₃ • (w₃ - z)‖ := norm_add_le _ _
      _ ≤ ‖c₁ • (w₁ - z)‖ + ‖c₂ • (w₂ - z)‖ + ‖c₃ • (w₃ - z)‖ := by
          linarith [norm_add_le (c₁ • (w₁ - z)) (c₂ • (w₂ - z))]
      _ = c₁ * ‖w₁ - z‖ + c₂ * ‖w₂ - z‖ + c₃ * ‖w₃ - z‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc1,
            Real.norm_of_nonneg hc2, Real.norm_of_nonneg hc3]
      _ < c₁ * r + c₂ * r + c₃ * r := by nlinarith
      _ = r := by linear_combination r * hsum
  constructor
  · intro hlt
    constructor
    · by_contra hle; push Not at hle
      have hmu_pos : 0 < mu := by linarith
      have hb_eq : b = ((mu - 1 + lam) / mu) • x + (1 / mu) • p + ((-lam) / mu) • a := by
        have h1 : mu • (b - x) = (p - x) - lam • (a - x) := by
          rw [hcomb]; ring
        have h2 : mu • b = (mu - 1 + lam) • x + p + (-lam) • a := by
          apply Complex.ext
          · have := congrArg Complex.re h1; simp at this ⊢; linarith
          · have := congrArg Complex.im h1; simp at this ⊢; linarith
        apply Complex.ext
        · have := congrArg Complex.re h2; simp at this ⊢; field_simp [ne_of_gt hmu_pos]; linarith
        · have := congrArg Complex.im h2; simp at this ⊢; field_simp [ne_of_gt hmu_pos]; linarith
      have hlt_b := hstrict_conv (w₁ := x) (w₂ := p) (w₃ := a)
        (c₁ := (mu - 1 + lam) / mu) (c₂ := 1 / mu) (c₃ := (-lam) / mu)
        (div_nonneg (by linarith) (le_of_lt hmu_pos))
        (div_nonneg zero_le_one (le_of_lt hmu_pos))
        (div_nonneg (by linarith) (le_of_lt hmu_pos))
        (by field_simp [ne_of_gt hmu_pos]; ring)
        hx (le_of_eq hp) (le_of_eq ha) (div_pos (by linarith) hmu_pos)
      rw [← hb_eq, hb] at hlt_b; exact lt_irrefl r hlt_b
    · by_contra hle; push Not at hle
      have hlam_pos : 0 < lam := by linarith
      have ha_eq : a = ((lam - 1 + mu) / lam) • x + (1 / lam) • p + ((-mu) / lam) • b := by
        have h1 : lam • (a - x) = (p - x) - mu • (b - x) := by
          rw [hcomb]; ring
        have h2 : lam • a = (lam - 1 + mu) • x + p + (-mu) • b := by
          apply Complex.ext
          · have := congrArg Complex.re h1; simp at this ⊢; linarith
          · have := congrArg Complex.im h1; simp at this ⊢; linarith
        apply Complex.ext
        · have := congrArg Complex.re h2; simp at this ⊢; field_simp [ne_of_gt hlam_pos]; linarith
        · have := congrArg Complex.im h2; simp at this ⊢; field_simp [ne_of_gt hlam_pos]; linarith
      have hlt_a := hstrict_conv (w₁ := x) (w₂ := p) (w₃ := b)
        (c₁ := (lam - 1 + mu) / lam) (c₂ := 1 / lam) (c₃ := (-mu) / lam)
        (div_nonneg (by linarith) (le_of_lt hlam_pos))
        (div_nonneg zero_le_one (le_of_lt hlam_pos))
        (div_nonneg (by linarith) (le_of_lt hlam_pos))
        (by field_simp [ne_of_gt hlam_pos]; ring)
        hx (le_of_eq hp) (le_of_eq hb) (div_pos (by linarith) hlam_pos)
      rw [← ha_eq, ha] at hlt_a; exact lt_irrefl r hlt_a
  · rintro ⟨hlam, hmu⟩
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hpos
    · have hp_seg : p = seg a b mu := by
        have h1 : lam = 1 - mu := by linarith
        apply Complex.ext
        · have hre := congrArg Complex.re hcomb
          rw [seg_eq_add_smul]
          simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
          rw [h1] at hre; linarith
        · have him := congrArg Complex.im hcomb
          rw [seg_eq_add_smul]
          simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him ⊢
          rw [h1] at him; linarith
      have hlt_p := openSeg_subset_ball hr ha hb hab ⟨mu, ⟨hmu, by linarith⟩, hp_seg.symm⟩
      rw [Metric.mem_ball, dist_eq_norm, hp] at hlt_p
      exact lt_irrefl r hlt_p
    · have hp_eq : p = (1 - lam - mu) • x + lam • a + mu • b := by
        apply Complex.ext
        · have := congrArg Complex.re hcomb; simp at this ⊢; linarith
        · have := congrArg Complex.im hcomb; simp at this ⊢; linarith
      have hlt_p := hstrict_conv (w₁ := x) (w₂ := a) (w₃ := b)
        (c₁ := 1 - lam - mu) (c₂ := lam) (c₃ := mu)
        (le_of_lt hpos) (le_of_lt hlam) (le_of_lt hmu) (by ring)
        hx (le_of_eq ha) (le_of_eq hb) hpos
      rw [← hp_eq, hp] at hlt_p; exact lt_irrefl r hlt_p

private lemma mul_neg_of_pos_left_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg ha h⟩

private lemma mul_neg_iff_decide {u v : ℝ} [Decidable (0 < u)] [Decidable (0 < v)]
    (hu : u ≠ 0) (hv : v ≠ 0) :
    u * v < 0 ↔ decide (0 < u) ≠ decide (0 < v) := by
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · simp [not_lt.mpr (le_of_lt hu'), not_lt.mpr (le_of_lt hv'),
      not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hu' hv'))]
  · simp [not_lt.mpr (le_of_lt hu'), hv', mul_neg_of_neg_of_pos hu' hv']
  · simp [hu', not_lt.mpr (le_of_lt hv'), mul_neg_of_pos_of_neg hu' hv']
  · simp [hu', hv', not_lt.mpr (le_of_lt (mul_pos hu' hv'))]

private lemma bool_quad_ineq (lp mp lq mq : Bool) :
    ((if (lp && mp) ≠ (lq && mq) then 1 else 0) +
     (if (!lp && !mp) ≠ (!lq && !mq) then 1 else 0) : ℕ) ≤
    ((if mp ≠ mq then 1 else 0) + (if lp ≠ lq then 1 else 0) : ℕ) := by
  cases lp <;> cases mp <;> cases lq <;> cases mq <;> decide

private lemma decide_eq_not_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ P ↔ Q ∧ R) : decide P = !(decide Q && decide R) := by
  by_cases hp : P
  · have hnot : ¬ (Q ∧ R) := fun hqr ↦ h.mpr hqr hp
    by_cases hq : Q <;> by_cases hr : R
    · exact (hnot ⟨hq, hr⟩).elim
    · simp [hp, hq, hr]
    · simp [hp, hq, hr]
    · simp [hp, hq, hr]
  · obtain ⟨hq, hr⟩ := h.mp hp
    simp [hp, hq, hr]

private lemma quad_swap_general_case {z a₁ b₁ a₂ b₂ p q : ℂ} {r α β D : ℝ}
    {lam mu : ℂ → ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hD_ne : D ≠ 0)
    (ha₁ : ‖a₁ - z‖ = r) (hb₁ : ‖b₁ - z‖ = r) (ha₂ : ‖a₂ - z‖ = r) (hb₂ : ‖b₂ - z‖ = r)
    (hab1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂) (hb1a2 : b₁ ≠ a₂) (hab2 : a₂ ≠ b₂)
    (hp : ‖p - z‖ = r) (hq : ‖q - z‖ = r) (hpq : p ≠ q)
    (hpa1 : p ≠ a₁) (hpb1 : p ≠ b₁) (hpa2 : p ≠ a₂) (hpb2 : p ≠ b₂)
    (hqa1 : q ≠ a₁) (hqb1 : q ≠ b₁) (hqa2 : q ≠ a₂) (hqb2 : q ≠ b₂)
    (hcr_a1b1 : ∀ w : ℂ, cross2 (b₁ - a₁) (w - a₁) = -(D / α) * mu w)
    (hcr_a2b2 : ∀ w : ℂ, cross2 (b₂ - a₂) (w - a₂) = -(D / (1 - β)) * lam w)
    (hcr_a1b2 : ∀ w : ℂ, cross2 (b₂ - a₁) (w - a₁) = D * (1 - lam w - mu w))
    (hcr_a2b1 : ∀ w : ℂ, cross2 (b₁ - a₂) (w - a₂) =
      -(((1 - α) / α) * (β / (1 - β)) * D *
        (1 + (α / (1 - α)) * lam w + ((1 - β) / β) * mu w)))
    (hsgn_a1b2 : ∀ w : ℂ, ‖w - z‖ = r → (1 - lam w - mu w < 0 ↔ 0 < lam w ∧ 0 < mu w))
    (hsgn_a2b1 : ∀ w : ℂ, ‖w - z‖ = r →
      (1 + (α / (1 - α)) * lam w + ((1 - β) / β) * mu w < 0 ↔ lam w < 0 ∧ mu w < 0)) :
    ((@ite ℕ (openSegSet p q ∩ openSegSet a₁ b₂).Nonempty (Classical.propDecidable _) 1 0) +
     (@ite ℕ (openSegSet p q ∩ openSegSet a₂ b₁).Nonempty (Classical.propDecidable _) 1 0) : ℕ) ≤
    ((@ite ℕ (openSegSet p q ∩ openSegSet a₁ b₁).Nonempty (Classical.propDecidable _) 1 0) +
     (@ite ℕ (openSegSet p q ∩ openSegSet a₂ b₂).Nonempty
       (Classical.propDecidable _) 1 0) : ℕ) := by
  classical
  have hcross_sign : ∀ {u₁ v₁ u₂ v₂ : ℂ},
      ‖u₁ - z‖ = r → ‖v₁ - z‖ = r → ‖u₂ - z‖ = r → ‖v₂ - z‖ = r →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → u₂ ≠ v₂ →
      ((openSegSet u₂ v₂ ∩ openSegSet u₁ v₁).Nonempty ↔
        cross2 (v₁ - u₁) (u₂ - u₁) * cross2 (v₁ - u₁) (v₂ - u₁) < 0) := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 h1 h2 h3 h4 h5 h6
    rw [Set.inter_comm]
    exact openSeg_inter_iff_cross2 hr hu1 hv1 hu2 hv2 h1 h2 h3 h4 h5 h6
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne
  have hpos_c12 : 0 < ((1 - α) / α) * (β / (1 - β)) :=
    mul_pos (div_pos (by linarith) hα0) (div_pos hβ0 (by linarith))
  have hlam_ne : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₂ → w ≠ b₂ → lam w ≠ 0 := by
    intro w hw hwa2 hwb2 h0
    have := hcr_a2b2 w; rw [h0, mul_zero] at this
    exact circle_not_collinear ha₂ hb₂ hw hab2 hwa2.symm hwb2.symm this
  have hmu_ne : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₁ → w ≠ b₁ → mu w ≠ 0 := by
    intro w hw hwa1 hwb1 h0
    have := hcr_a1b1 w; rw [h0, mul_zero] at this
    exact circle_not_collinear ha₁ hb₁ hw hab1 hwa1.symm hwb1.symm this
  have hf1_ne : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₁ → w ≠ b₂ → 1 - lam w - mu w ≠ 0 := by
    intro w hw hwa1 hwb2 h0
    have := hcr_a1b2 w; rw [h0, mul_zero] at this
    exact circle_not_collinear ha₁ hb₂ hw ha1b2 hwa1.symm hwb2.symm this
  have hf2_ne : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₂ → w ≠ b₁ →
      1 + α / (1 - α) * lam w + (1 - β) / β * mu w ≠ 0 := by
    intro w hw hwa2 hwb1 h0
    have := hcr_a2b1 w; rw [h0, mul_zero, neg_zero] at this
    exact circle_not_collinear ha₂ hb₁ hw hb1a2.symm hwa2.symm hwb1.symm this
  let lp : Bool := decide (0 < lam p)
  let mp : Bool := decide (0 < mu p)
  let lq : Bool := decide (0 < lam q)
  let mq : Bool := decide (0 < mu q)
  have h_old1 : (openSegSet p q ∩ openSegSet a₁ b₁).Nonempty ↔ mp ≠ mq := by
    rw [hcross_sign ha₁ hb₁ hp hq hab1 hpa1.symm hqa1.symm hpb1.symm hqb1.symm hpq,
      hcr_a1b1 p, hcr_a1b1 q]
    have hfac : -(D / α) * mu p * (-(D / α) * mu q) = (D / α) ^ 2 * (mu p * mu q) := by ring
    rw [hfac, mul_neg_of_pos_left_iff (sq_pos_of_ne_zero (div_ne_zero hD_ne (ne_of_gt hα0)))]
    exact mul_neg_iff_decide (hmu_ne p hp hpa1 hpb1) (hmu_ne q hq hqa1 hqb1)
  have h_old2 : (openSegSet p q ∩ openSegSet a₂ b₂).Nonempty ↔ lp ≠ lq := by
    rw [hcross_sign ha₂ hb₂ hp hq hab2 hpa2.symm hqa2.symm hpb2.symm hqb2.symm hpq,
      hcr_a2b2 p, hcr_a2b2 q]
    have hfac : -(D / (1 - β)) * lam p * (-(D / (1 - β)) * lam q) =
        (D / (1 - β)) ^ 2 * (lam p * lam q) := by ring
    rw [hfac, mul_neg_of_pos_left_iff
      (sq_pos_of_ne_zero (div_ne_zero hD_ne (ne_of_gt (sub_pos.mpr hβ1))))]
    exact mul_neg_iff_decide (hlam_ne p hp hpa2 hpb2) (hlam_ne q hq hqa2 hqb2)
  have h_new1 : (openSegSet p q ∩ openSegSet a₁ b₂).Nonempty ↔ (lp && mp) ≠ (lq && mq) := by
    rw [hcross_sign ha₁ hb₂ hp hq ha1b2 hpa1.symm hqa1.symm hpb2.symm hqb2.symm hpq,
      hcr_a1b2 p, hcr_a1b2 q]
    have hfac : D * (1 - lam p - mu p) * (D * (1 - lam q - mu q)) =
        D ^ 2 * ((1 - lam p - mu p) * (1 - lam q - mu q)) := by ring
    rw [hfac, mul_neg_of_pos_left_iff hD2,
      mul_neg_iff_decide (hf1_ne p hp hpa1 hpb2) (hf1_ne q hq hqa1 hqb2)]
    have hdec : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₁ → w ≠ b₂ →
        decide (0 < 1 - lam w - mu w) = !(decide (0 < lam w) && decide (0 < mu w)) := by
      intro w hw hwa1 hwb2
      refine decide_eq_not_and ?_
      rw [← hsgn_a1b2 w hw]
      have hne := hf1_ne w hw hwa1 hwb2
      exact ⟨fun h0 ↦ lt_of_le_of_ne (not_lt.mp h0) hne, fun hlt hgt ↦ by linarith⟩
    rw [hdec p hp hpa1 hpb2, hdec q hq hqa1 hqb2]
    simp only [ne_eq, Bool.not_inj_iff]; rfl
  have h_new2 : (openSegSet p q ∩ openSegSet a₂ b₁).Nonempty ↔ (!lp && !mp) ≠ (!lq && !mq) := by
    rw [hcross_sign ha₂ hb₁ hp hq hb1a2.symm hpa2.symm hqa2.symm hpb1.symm hqb1.symm hpq,
      hcr_a2b1 p, hcr_a2b1 q]
    let K : ℝ := ((1 - α) / α) * (β / (1 - β)) * D
    have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hpos_c12) hD_ne)
    have hfac : -(K * (1 + α / (1 - α) * lam p + (1 - β) / β * mu p)) *
        -(K * (1 + α / (1 - α) * lam q + (1 - β) / β * mu q)) =
        K ^ 2 * ((1 + α / (1 - α) * lam p + (1 - β) / β * mu p) *
          (1 + α / (1 - α) * lam q + (1 - β) / β * mu q)) := by ring
    change -(K * (1 + α / (1 - α) * lam p + (1 - β) / β * mu p)) *
        -(K * (1 + α / (1 - α) * lam q + (1 - β) / β * mu q)) < 0 ↔ _
    rw [hfac, mul_neg_of_pos_left_iff hK2,
      mul_neg_iff_decide (hf2_ne p hp hpa2 hpb1) (hf2_ne q hq hqa2 hqb1)]
    have hdec : ∀ w : ℂ, ‖w - z‖ = r → w ≠ a₁ → w ≠ b₁ → w ≠ a₂ → w ≠ b₂ →
        decide (0 < 1 + α / (1 - α) * lam w + (1 - β) / β * mu w) =
          !(!decide (0 < lam w) && !decide (0 < mu w)) := by
      intro w hw hwa1 hwb1 hwa2 hwb2
      rw [← decide_not (p := 0 < lam w), ← decide_not (p := 0 < mu w)]
      refine decide_eq_not_and ?_
      have hne := hf2_ne w hw hwa2 hwb1
      have hlne := hlam_ne w hw hwa2 hwb2
      have hmne := hmu_ne w hw hwa1 hwb1
      have hlt := hsgn_a2b1 w hw
      constructor
      · intro h0
        have hlm := hlt.mp (lt_of_le_of_ne (not_lt.mp h0) hne)
        exact ⟨not_lt.mpr (le_of_lt hlm.1), not_lt.mpr (le_of_lt hlm.2)⟩
      · rintro ⟨hl, hm⟩ hgt
        have hneg := hlt.mpr ⟨lt_of_le_of_ne (not_lt.mp hl) hlne,
          lt_of_le_of_ne (not_lt.mp hm) hmne⟩
        linarith
    rw [hdec p hp hpa1 hpb1 hpa2 hpb2, hdec q hq hqa1 hqb1 hqa2 hqb2]
    simp only [ne_eq, Bool.not_inj_iff]; rfl
  simp only [h_old1, h_old2, h_new1, h_new2]
  exact bool_quad_ineq lp mp lq mq

/-- **4-Arc Convex-Quadrilateral Crossing Inequality**: if two open chords `(a₁, b₁)` and
`(a₂, b₂)` on `sphere z r` intersect, then swapping them to `(a₁, b₂)` and `(a₂, b₁)`:
1. makes `(a₁, b₂)` and `(a₂, b₁)` disjoint;
2. for EVERY third chord `(p, q)` on `sphere z r` whose endpoints satisfy `p, q ∉ {a₁, a₂}`,
   the number of new chords crossed by `(p, q)` is at most the number of old chords crossed by
   `(p, q)`! -/
theorem quad_swap_crossing_le {z a₁ b₁ a₂ b₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (ha₁ : ‖a₁ - z‖ = r) (hb₁ : ‖b₁ - z‖ = r) (ha₂ : ‖a₂ - z‖ = r) (hb₂ : ‖b₂ - z‖ = r)
    (hdist4 : a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂)
    (hcross : (openSegSet a₁ b₁ ∩ openSegSet a₂ b₂).Nonempty) :
    Disjoint (openSegSet a₁ b₂) (openSegSet a₂ b₁) ∧
    ∀ p q : ℂ, ‖p - z‖ = r → ‖q - z‖ = r → p ≠ q →
      p ≠ a₁ → p ≠ a₂ → q ≠ a₁ → q ≠ a₂ →
      ((@ite ℕ (openSegSet p q ∩ openSegSet a₁ b₂).Nonempty (Classical.propDecidable _) 1 0) +
       (@ite ℕ (openSegSet p q ∩ openSegSet a₂ b₁).Nonempty
         (Classical.propDecidable _) 1 0) : ℕ) ≤
      ((@ite ℕ (openSegSet p q ∩ openSegSet a₁ b₁).Nonempty (Classical.propDecidable _) 1 0) +
       (@ite ℕ (openSegSet p q ∩ openSegSet a₂ b₂).Nonempty
         (Classical.propDecidable _) 1 0) : ℕ) := by
  classical
  obtain ⟨hab1, ha12, ha1b2, hb1a2, hb12, hab2⟩ := hdist4
  obtain ⟨x, ⟨α, ⟨hα0, hα1⟩, hx1⟩, ⟨β, ⟨hβ0, hβ1⟩, hx2⟩⟩ := hcross
  have hx_ball : ‖x - z‖ < r := by
    have := openSeg_subset_ball hr ha₁ hb₁ hab1 ⟨α, ⟨hα0, hα1⟩, hx1⟩
    rwa [Metric.mem_ball, dist_eq_norm] at this
  set e₁ := a₁ - x
  set e₂ := b₂ - x
  have hb1_x : b₁ - x = -(((1 - α) / α) • e₁) := by
    have h1 : x - a₁ = α • (b₁ - a₁) := by rw [← hx1, seg_eq_add_smul]; ring
    apply Complex.ext
    · have := congrArg Complex.re h1; simp [e₁] at this ⊢; field_simp [ne_of_gt hα0]; linarith
    · have := congrArg Complex.im h1; simp [e₁] at this ⊢; field_simp [ne_of_gt hα0]; linarith
  have ha2_x : a₂ - x = -((β / (1 - β)) • e₂) := by
    have h1 : x - a₂ = β • (b₂ - a₂) := by rw [← hx2, seg_eq_add_smul]; ring
    apply Complex.ext
    · have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.neg_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, e₂] at hre ⊢
      field_simp [ne_of_gt (sub_pos.mpr hβ1)]; linarith
    · have him := congrArg Complex.im h1
      simp only [Complex.sub_im, Complex.neg_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, e₂] at him ⊢
      field_simp [ne_of_gt (sub_pos.mpr hβ1)]; linarith
  have hba1_e1 : b₁ - a₁ = -(α⁻¹ • e₁) := by
    have h1 : b₁ - a₁ = (b₁ - x) - (a₁ - x) := by ring
    rw [h1, hb1_x]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.neg_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, e₁]
      field_simp [ne_of_gt hα0]; ring
    · simp only [Complex.sub_im, Complex.neg_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, e₁]
      field_simp [ne_of_gt hα0]; ring
  have hba2_e2 : b₂ - a₂ = (1 - β)⁻¹ • e₂ := by
    have h1 : b₂ - a₂ = (b₂ - x) - (a₂ - x) := by ring
    rw [h1, ha2_x]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.neg_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, e₂]
      field_simp [ne_of_gt (sub_pos.mpr hβ1)]; ring
    · simp only [Complex.sub_im, Complex.neg_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, e₂]
      field_simp [ne_of_gt (sub_pos.mpr hβ1)]; ring
  set D := cross2 e₁ e₂
  have hD_ne : D ≠ 0 := by
    intro h0
    have h0' : cross2 e₁ e₂ = 0 := h0
    have hcol : cross2 (b₁ - a₁) (b₂ - a₁) = 0 := by
      have h1 : b₂ - a₁ = e₂ - e₁ := by simp [e₁, e₂]
      rw [hba1_e1, h1, cross2_neg_left, cross2_smul_left, cross2_sub_right, h0', cross2_self]
      ring
    exact circle_not_collinear ha₁ hb₁ hb₂ hab1 ha1b2 hb12 hcol
  -- Express any `w ∈ ℂ` in basis `(e₁, e₂)`: `w - x = lam w • e₁ + mu w • e₂`
  let lam : ℂ → ℝ := fun w ↦ cross2 (w - x) e₂ / D
  let mu : ℂ → ℝ := fun w ↦ cross2 e₁ (w - x) / D
  have hdecomp : ∀ w : ℂ, w - x = lam w • e₁ + mu w • e₂ := by
    intro w
    have hmul : D • (w - x) = cross2 (w - x) e₂ • e₁ + cross2 e₁ (w - x) • e₂ :=
      cross2_smul_eq e₁ e₂ (w - x)
    have hinv := congrArg (fun z : ℂ ↦ D⁻¹ • z) hmul
    rw [smul_smul, inv_mul_cancel₀ hD_ne, one_smul, smul_add, smul_smul, smul_smul] at hinv
    simpa only [lam, mu, div_eq_inv_mul] using hinv
  -- Cross-product formulas in terms of `(lam w, mu w)`!
  have hcr_a1b1 : ∀ w : ℂ, cross2 (b₁ - a₁) (w - a₁) = -(D / α) * mu w := by
    intro w
    have hw : w - a₁ = (w - x) - e₁ := by simp [e₁]
    rw [hba1_e1, hw, hdecomp w, cross2_neg_left, cross2_smul_left, cross2_sub_right,
      cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self]
    change -(α⁻¹ * (lam w * 0 + mu w * D - 0)) = -(D / α) * mu w
    field_simp [ne_of_gt hα0]; ring
  have hcr_a2b2 : ∀ w : ℂ, cross2 (b₂ - a₂) (w - a₂) = -(D / (1 - β)) * lam w := by
    intro w
    have hw : w - a₂ = (w - x) - (a₂ - x) := by ring
    rw [hba2_e2, hw, ha2_x, hdecomp w, cross2_smul_left, cross2_sub_right,
      cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_neg_right,
      cross2_smul_right, cross2_self, cross2_antisymm e₂ e₁]
    change (1 - β)⁻¹ * (lam w * -D + mu w * 0 - -(β / (1 - β) * 0)) = -(D / (1 - β)) * lam w
    field_simp [ne_of_gt (sub_pos.mpr hβ1)]; ring
  have hcr_a1b2 : ∀ w : ℂ, cross2 (b₂ - a₁) (w - a₁) = D * (1 - lam w - mu w) := by
    intro w
    have h1 : b₂ - a₁ = e₂ - e₁ := by simp [e₁, e₂]
    have h2 : w - a₁ = (lam w - 1) • e₁ + mu w • e₂ := by
      have : w - a₁ = (w - x) - e₁ := by simp [e₁]
      rw [this, hdecomp w]; apply Complex.ext <;> simp <;> ring
    rw [h1, h2, cross2_sub_left, cross2_add_right, cross2_add_right,
      cross2_smul_right, cross2_smul_right, cross2_smul_right, cross2_smul_right,
      cross2_self, cross2_self, cross2_antisymm e₂ e₁]
    change (lam w - 1) * -D + mu w * 0 - ((lam w - 1) * 0 + mu w * D) = D * (1 - lam w - mu w)
    ring
  have hcr_a2b1 : ∀ w : ℂ, cross2 (b₁ - a₂) (w - a₂) =
      -(((1 - α) / α) * (β / (1 - β)) * D *
        (1 + (α / (1 - α)) * lam w + ((1 - β) / β) * mu w)) := by
    intro w
    set c₁ := (1 - α) / α
    set c₂ := β / (1 - β)
    have h1 : b₁ - a₂ = c₂ • e₂ - c₁ • e₁ := by
      have : b₁ - a₂ = (b₁ - x) - (a₂ - x) := by ring
      rw [this, hb1_x, ha2_x]; ring
    have h2 : w - a₂ = lam w • e₁ + (mu w + c₂) • e₂ := by
      have : w - a₂ = (w - x) - (a₂ - x) := by ring
      rw [this, hdecomp w, ha2_x]; apply Complex.ext <;> simp [c₂] <;> ring
    rw [h1, h2, cross2_sub_left, cross2_add_right, cross2_add_right,
      cross2_smul_left, cross2_smul_left, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_smul_right, cross2_smul_right,
      cross2_self, cross2_self, cross2_antisymm e₂ e₁]
    change c₂ * (lam w * -D) + c₂ * ((mu w + c₂) * 0) -
        (c₁ * (lam w * 0) + c₁ * ((mu w + c₂) * D)) =
      -(c₁ * c₂ * D * (1 + α / (1 - α) * lam w + (1 - β) / β * mu w))
    have hc1_inv : c₁ * (α / (1 - α)) = 1 := by
      dsimp [c₁]; field_simp [ne_of_gt hα0, ne_of_gt (sub_pos.mpr hα1)]
    have hc2_inv : c₂ * ((1 - β) / β) = 1 := by
      dsimp [c₂]; field_simp [ne_of_gt hβ0, ne_of_gt (sub_pos.mpr hβ1)]
    have hL : c₁ * c₂ * D * (1 + α / (1 - α) * lam w + (1 - β) / β * mu w) =
        c₁ * c₂ * D + (c₁ * (α / (1 - α))) * c₂ * D * lam w +
        (c₂ * ((1 - β) / β)) * c₁ * D * mu w := by ring
    rw [hL, hc1_inv, hc2_inv]; ring
  -- Values of `(lam, mu)` at `a₂, b₁, b₂`
  have hlam_b1 : lam b₁ = -((1 - α) / α) := by
    dsimp [lam]; rw [hb1_x, cross2_neg_left, cross2_smul_left]
    change -((1 - α) / α * D) / D = -((1 - α) / α); field_simp [hD_ne]
  have hmu_b1 : mu b₁ = 0 := by
    dsimp [mu]; rw [hb1_x, cross2_neg_right, cross2_smul_right, cross2_self]; simp
  have hlam_a2 : lam a₂ = 0 := by
    dsimp [lam]; rw [ha2_x, cross2_neg_left, cross2_smul_left, cross2_self]; simp
  have hmu_a2 : mu a₂ = -(β / (1 - β)) := by
    dsimp [mu]; rw [ha2_x, cross2_neg_right, cross2_smul_right]
    change -(β / (1 - β) * D) / D = -(β / (1 - β)); field_simp [hD_ne]
  have hlam_b2 : lam b₂ = 0 := by dsimp [lam]; rw [cross2_self]; simp
  have hmu_b2 : mu b₂ = 1 := by
    dsimp [mu]; change D / D = 1; exact div_self hD_ne
  -- Barycentric sign equivalences on `sphere z r`
  have hsgn_a1b2 : ∀ w : ℂ, ‖w - z‖ = r →
      (1 - lam w - mu w < 0 ↔ 0 < lam w ∧ 0 < mu w) := fun w hw ↦
    circle_barycentric_sign_iff hr hx_ball ha₁ hb₂ hw ha1b2 (hdecomp w)
  have hsgn_a2b1 : ∀ w : ℂ, ‖w - z‖ = r →
      (1 + (α / (1 - α)) * lam w + ((1 - β) / β) * mu w < 0 ↔ lam w < 0 ∧ mu w < 0) := by
    intro w hw
    have hcomb' : w - x = (-(α / (1 - α)) * lam w) • (b₁ - x) +
        (-((1 - β) / β) * mu w) • (a₂ - x) := by
      rw [hb1_x, ha2_x, smul_neg, smul_neg, smul_smul, smul_smul, hdecomp w]
      have h1 : (-(α / (1 - α)) * lam w) * ((1 - α) / α) = -lam w := by
        field_simp [ne_of_gt hα0, ne_of_gt (sub_pos.mpr hα1)]
      have h2 : (-((1 - β) / β) * mu w) * (β / (1 - β)) = -mu w := by
        field_simp [ne_of_gt hβ0, ne_of_gt (sub_pos.mpr hβ1)]
      rw [h1, h2, neg_smul, neg_smul, neg_neg, neg_neg]
    have hiff := circle_barycentric_sign_iff hr hx_ball hb₁ ha₂ hw hb1a2 hcomb'
    have h1 : 1 - -(α / (1 - α)) * lam w - -((1 - β) / β) * mu w =
        1 + (α / (1 - α)) * lam w + ((1 - β) / β) * mu w := by ring
    rw [h1] at hiff
    have hc1 : 0 < α / (1 - α) := div_pos hα0 (by linarith)
    have hc2 : 0 < (1 - β) / β := div_pos (by linarith) hβ0
    rw [hiff]
    constructor
    · rintro ⟨hA, hB⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hA, hB⟩; exact ⟨by nlinarith, by nlinarith⟩
  -- Part 1: `(a₁, b₂)` and `(a₂, b₁)` are disjoint!
  have hpart1 : Disjoint (openSegSet a₁ b₂) (openSegSet a₂ b₁) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      openSeg_inter_iff_cross2 hr ha₁ hb₂ ha₂ hb₁ ha1b2 ha12 hab1 hab2.symm hb12.symm hb1a2.symm]
    push Not
    rw [hcr_a1b2 a₂, hcr_a1b2 b₁, hlam_a2, hmu_a2, hlam_b1, hmu_b1]
    have h1 : 0 < 1 - 0 - -(β / (1 - β)) := by linarith [div_pos hβ0 (sub_pos.mpr hβ1)]
    have h2 : 0 < 1 - -((1 - α) / α) - 0 := by linarith [div_pos (sub_pos.mpr hα1) hα0]
    have hprod : D * (1 - 0 - -(β / (1 - β))) * (D * (1 - -((1 - α) / α) - 0)) =
        D ^ 2 * ((1 - 0 - -(β / (1 - β))) * (1 - -((1 - α) / α) - 0)) := by ring
    rw [hprod]
    exact mul_nonneg (sq_nonneg D) (le_of_lt (mul_pos h1 h2))
  refine ⟨hpart1, ?_⟩
  -- Part 2: Crossing count inequality for any chord `(p, q)` with `p, q ∉ {a₁, a₂}`!
  have hcross_sign : ∀ {u₁ v₁ u₂ v₂ : ℂ},
      ‖u₁ - z‖ = r → ‖v₁ - z‖ = r → ‖u₂ - z‖ = r → ‖v₂ - z‖ = r →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → u₂ ≠ v₂ →
      ((openSegSet u₂ v₂ ∩ openSegSet u₁ v₁).Nonempty ↔
        cross2 (v₁ - u₁) (u₂ - u₁) * cross2 (v₁ - u₁) (v₂ - u₁) < 0) := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 h1 h2 h3 h4 h5 h6
    rw [Set.inter_comm]
    exact openSeg_inter_iff_cross2 hr hu1 hv1 hu2 hv2 h1 h2 h3 h4 h5 h6
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne
  have hpos_c12 : 0 < ((1 - α) / α) * (β / (1 - β)) :=
    mul_pos (div_pos (by linarith) hα0) (div_pos hβ0 (by linarith))
  -- Helper when one endpoint is `b₁` and the other `w ∉ {a₁, b₁, a₂, b₂}`
  have hb1_case : ∀ w : ℂ, ‖w - z‖ = r →
      w ≠ a₁ → w ≠ b₁ → w ≠ a₂ → w ≠ b₂ →
      ((if (openSegSet b₁ w ∩ openSegSet a₁ b₂).Nonempty then 1 else 0) +
       (if (openSegSet b₁ w ∩ openSegSet a₂ b₁).Nonempty then 1 else 0) : ℕ) ≤
      ((if (openSegSet b₁ w ∩ openSegSet a₁ b₁).Nonempty then 1 else 0) +
       (if (openSegSet b₁ w ∩ openSegSet a₂ b₂).Nonempty then 1 else 0) : ℕ) := by
    intro w hw hwa1 hwb1 hwa2 hwb2
    have hdisj1 : ¬ (openSegSet b₁ w ∩ openSegSet a₂ b₁).Nonempty := by
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm a₂ b₁]
      exact openSeg_disjoint_of_shared_endpoint hb₁ hw ha₂ hwb1.symm hb1a2 hwa2
    have hdisj2 : ¬ (openSegSet b₁ w ∩ openSegSet a₁ b₁).Nonempty := by
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm a₁ b₁]
      exact openSeg_disjoint_of_shared_endpoint hb₁ hw ha₁ hwb1.symm hab1.symm hwa1
    simp only [hdisj1, hdisj2, ↓reduceIte, add_zero, zero_add]
    split_ifs with hnew hold
    · exact le_refl 1
    · exfalso; apply hold
      rw [hcross_sign ha₁ hb₂ hb₁ hw ha1b2 hab1 hwa1.symm hb12.symm hwb2.symm hwb1.symm,
        hcr_a1b2 b₁, hcr_a1b2 w, hlam_b1, hmu_b1] at hnew
      have hpos_b1 : 0 < 1 - -((1 - α) / α) - 0 := by linarith [div_pos (sub_pos.mpr hα1) hα0]
      have hw_neg : 1 - lam w - mu w < 0 := by
        have hmul : D * (1 - -((1 - α) / α) - 0) * (D * (1 - lam w - mu w)) =
            D ^ 2 * (1 - -((1 - α) / α) - 0) * (1 - lam w - mu w) := by ring
        rw [hmul] at hnew
        nlinarith [mul_pos hD2 hpos_b1]
      have hlam_pos : 0 < lam w := ((hsgn_a1b2 w hw).mp hw_neg).1
      rw [hcross_sign ha₂ hb₂ hb₁ hw hab2 hb1a2.symm hwa2.symm hb12.symm hwb2.symm hwb1.symm,
        hcr_a2b2 b₁, hcr_a2b2 w, hlam_b1]
      have hmul : -(D / (1 - β)) * -((1 - α) / α) * (-(D / (1 - β)) * lam w) =
          -((D / (1 - β)) ^ 2 * ((1 - α) / α) * lam w) := by ring
      rw [hmul]
      have hd2 : 0 < (D / (1 - β)) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero hD_ne (ne_of_gt (sub_pos.mpr hβ1)))
      have hc1 : 0 < (1 - α) / α := div_pos (by linarith) hα0
      nlinarith [mul_pos (mul_pos hd2 hc1) hlam_pos]
    · exact Nat.zero_le _
    · exact le_refl 0
  have hb2_case : ∀ w : ℂ, ‖w - z‖ = r →
      w ≠ a₁ → w ≠ b₁ → w ≠ a₂ → w ≠ b₂ →
      ((if (openSegSet b₂ w ∩ openSegSet a₁ b₂).Nonempty then 1 else 0) +
       (if (openSegSet b₂ w ∩ openSegSet a₂ b₁).Nonempty then 1 else 0) : ℕ) ≤
      ((if (openSegSet b₂ w ∩ openSegSet a₁ b₁).Nonempty then 1 else 0) +
       (if (openSegSet b₂ w ∩ openSegSet a₂ b₂).Nonempty then 1 else 0) : ℕ) := by
    intro w hw hwa1 hwb1 hwa2 hwb2
    have hdisj1 : ¬ (openSegSet b₂ w ∩ openSegSet a₁ b₂).Nonempty := by
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm a₁ b₂]
      exact openSeg_disjoint_of_shared_endpoint hb₂ hw ha₁ hwb2.symm ha1b2.symm hwa1
    have hdisj2 : ¬ (openSegSet b₂ w ∩ openSegSet a₂ b₂).Nonempty := by
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm a₂ b₂]
      exact openSeg_disjoint_of_shared_endpoint hb₂ hw ha₂ hwb2.symm hab2.symm hwa2
    simp only [hdisj1, hdisj2, ↓reduceIte, add_zero, zero_add]
    split_ifs with hnew hold
    · exact le_refl 1
    · exfalso; apply hold
      rw [hcross_sign ha₂ hb₁ hb₂ hw hb1a2.symm hab2 hwa2.symm hb12 hwb1.symm hwb2.symm,
        hcr_a2b1 b₂, hcr_a2b1 w, hlam_b2, hmu_b2] at hnew
      have hpos_b2 : 0 < 1 + α / (1 - α) * 0 + (1 - β) / β * 1 := by
        linarith [div_pos (sub_pos.mpr hβ1) hβ0]
      set K := ((1 - α) / α) * (β / (1 - β)) * D
      have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hpos_c12) hD_ne)
      have hw_neg : 1 + α / (1 - α) * lam w + (1 - β) / β * mu w < 0 := by
        have hmul : -(K * (1 + α / (1 - α) * 0 + (1 - β) / β * 1)) *
            -(K * (1 + α / (1 - α) * lam w + (1 - β) / β * mu w)) =
            K ^ 2 * (1 + α / (1 - α) * 0 + (1 - β) / β * 1) *
              (1 + α / (1 - α) * lam w + (1 - β) / β * mu w) := by ring
        change -(K * (1 + α / (1 - α) * 0 + (1 - β) / β * 1)) *
            -(K * (1 + α / (1 - α) * lam w + (1 - β) / β * mu w)) < 0 at hnew
        rw [hmul] at hnew
        nlinarith [mul_pos hK2 hpos_b2]
      have hmu_neg : mu w < 0 := ((hsgn_a2b1 w hw).mp hw_neg).2
      rw [hcross_sign ha₁ hb₁ hb₂ hw hab1 ha1b2 hwa1.symm hb12 hwb1.symm hwb2.symm,
        hcr_a1b1 b₂, hcr_a1b1 w, hmu_b2]
      have hmul : -(D / α) * 1 * (-(D / α) * mu w) = (D / α) ^ 2 * mu w := by ring
      rw [hmul]
      have hd2 : 0 < (D / α) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hD_ne (ne_of_gt hα0))
      nlinarith
    · exact Nat.zero_le _
    · exact le_refl 0
  intro p q hp hq hpq hpa1 hpa2 hqa1 hqa2
  by_cases hpb1 : p = b₁
  · rw [hpb1]
    by_cases hqb2 : q = b₂
    · rw [hqb2]
      have h1 : ¬ (openSegSet b₁ b₂ ∩ openSegSet a₁ b₂).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm b₁ b₂,
          openSegSet_symm a₁ b₂]
        exact openSeg_disjoint_of_shared_endpoint hb₂ hb₁ ha₁ hb12.symm ha1b2.symm hab1.symm
      have h2 : ¬ (openSegSet b₁ b₂ ∩ openSegSet a₂ b₁).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, openSegSet_symm a₂ b₁]
        exact openSeg_disjoint_of_shared_endpoint hb₁ hb₂ ha₂ hb12 hb1a2 hab2.symm
      simp only [h1, h2, ↓reduceIte, add_zero]; exact Nat.zero_le _
    · exact hb1_case q hq hqa1 (hpb1 ▸ hpq).symm hqa2 hqb2
  · by_cases hpb2 : p = b₂
    · rw [hpb2]
      by_cases hqb1 : q = b₁
      · rw [hqb1]
        have h1 : ¬ (openSegSet b₂ b₁ ∩ openSegSet a₁ b₂).Nonempty := by
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
            openSegSet_symm a₁ b₂]
          exact openSeg_disjoint_of_shared_endpoint hb₂ hb₁ ha₁ hb12.symm ha1b2.symm hab1.symm
        have h2 : ¬ (openSegSet b₂ b₁ ∩ openSegSet a₂ b₁).Nonempty := by
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
            openSegSet_symm b₂ b₁, openSegSet_symm a₂ b₁]
          exact openSeg_disjoint_of_shared_endpoint hb₁ hb₂ ha₂ hb12 hb1a2 hab2.symm
        simp only [h1, h2, ↓reduceIte, add_zero]; exact Nat.zero_le _
      · exact hb2_case q hq hqa1 hqb1 hqa2 (hpb2 ▸ hpq).symm
    · by_cases hqb1 : q = b₁
      · rw [hqb1, openSegSet_symm p b₁]; exact hb1_case p hp hpa1 (hqb1 ▸ hpq) hpa2 hpb2
      · by_cases hqb2 : q = b₂
        · rw [hqb2, openSegSet_symm p b₂]; exact hb2_case p hp hpa1 hpb1 hpa2 (hqb2 ▸ hpq)
        · exact quad_swap_general_case hr hα0 hα1 hβ0 hβ1 hD_ne ha₁ hb₁ ha₂ hb₂
            hab1 ha1b2 hb1a2 hab2 hp hq hpq hpa1 hpb1 hpa2 hpb2 hqa1 hqb1 hqa2 hqb2
            hcr_a1b1 hcr_a2b2 hcr_a1b2 hcr_a2b1 hsgn_a1b2 hsgn_a2b1

/-- A line through two distinct points in `ℂ` intersects any circle `sphere z r` in at most 2
points (hence a finite set). -/
theorem line_inter_sphere_finite {z p q : ℂ} {r : ℝ} (hpq : p ≠ q) :
    { w : ℂ | ‖w - z‖ = r ∧ cross2 (q - p) (w - p) = 0 }.Finite := by
  set u := q - p
  have hu : u ≠ 0 := sub_ne_zero.mpr hpq.symm
  -- Map `w` to parameter `t = dot2 (w - p) u / dot2 u u`; then `t` satisfies a nondegenerate
  -- quadratic equation `a t² + b t + c = 0`, which has at most 2 roots!
  set a := ‖u‖ ^ 2
  set b := 2 * dot2 (p - z) u
  set c := ‖p - z‖ ^ 2 - r ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hu)
  let roots : Set ℝ := { t : ℝ | a * t ^ 2 + b * t + c = 0 }
  have hroots_fin : roots.Finite := by
    have hsub : roots ⊆ { (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a),
                          (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) } := by
      intro t ht
      change a * t ^ 2 + b * t + c = 0 at ht
      have hsq : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by nlinarith
      have hnn : 0 ≤ b ^ 2 - 4 * a * c := by linarith [sq_nonneg (2 * a * t + b)]
      have habs : 2 * a * t + b = Real.sqrt (b ^ 2 - 4 * a * c) ∨
          2 * a * t + b = -Real.sqrt (b ^ 2 - 4 * a * c) := by
        have h1 : (2 * a * t + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
          rw [hsq, Real.sq_sqrt hnn]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
        · exact Or.inl h
        · exact Or.inr h
      rcases habs with h | h
      · left; field_simp [ne_of_gt ha_pos]; linarith
      · right; simp only [Set.mem_singleton_iff]; field_simp [ne_of_gt ha_pos]; linarith
    exact ((Set.finite_singleton _).insert _).subset hsub
  have hsub_img : { w : ℂ | ‖w - z‖ = r ∧ cross2 (q - p) (w - p) = 0 } ⊆
      (fun t : ℝ ↦ p + t • u) '' roots := by
    rintro w ⟨hw_norm, hw_col⟩
    let t : ℝ := dot2 (w - p) u / dot2 u u
    have hw_eq : w = p + t • u := by
      have hv : w - p = t • u := eq_smul_of_cross2_eq_zero hu hw_col
      rw [← hv]; ring
    refine ⟨t, ?_, hw_eq.symm⟩
    change a * t ^ 2 + b * t + c = 0
    have hnorm2 : ‖(p - z) + t • u‖ ^ 2 = r ^ 2 := by
      have : (p - z) + t • u = w - z := by rw [hw_eq]; ring
      rw [this, hw_norm]
    rw [norm_sq_add_dot2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dot2_smul_right] at hnorm2
    dsimp [a, b, c]; linarith
  exact (hroots_fin.image _).subset hsub_img

end PolylineTubes

end

end Papers.arxiv_2403_04905
