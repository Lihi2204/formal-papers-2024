module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_13340.FlatTreeParams

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FlatTree Vertical Barriers and Crossing Lemmas (Section 2)

Validity and pairwise disjointness of the vertical red islands `V_{i, j}` in `FlatTree(ℓ, ε, δ)`,
together with the segment and triangle barrier-crossing lemmas used to bound all candidate red
and blue islands in Section 2 (`main.tex:222-380`).

## Main results

* `Papers.arxiv_2402_13340.isMonochromaticIsland_verticalRedIsland`: every `V_{i, j}` is a
  valid monochromatic island of cardinality `2 * redCount i`.
* `Papers.arxiv_2402_13340.verticalRedIsland_pairwise_disjoint`: distinct vertical red islands
  have disjoint convex hulls.
* `Papers.arxiv_2402_13340.barrier_crossing_min_lt`,
  `Papers.arxiv_2402_13340.barrier_crossing_opposite_side`,
  `Papers.arxiv_2402_13340.triangle_crossing_xaxis_hits_barrier`: barrier-crossing theorems.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Vertical Red Islands Are Valid Pairwise-Disjoint Monochromatic Islands -/

theorem bluePt_in_square {ℓ : ℕ} {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {s : SquareIdx ℓ} {b : Point} (hb : b ∈ flatTreeBlueAt ε δ s) :
    |b 0 - (squareCenter s) 0| ≤ ε / 2 ∧ |b 1 - (squareCenter s) 1| ≤ ε / 2 ∧
    max |b 0 - (squareCenter s) 0| |b 1 - (squareCenter s) 1| = ε / 2 := by
  rcases mem_flatTreeBlueAt_iff.mp hb with ⟨nb, hnb, σ, rfl⟩
  have hne : squareCenter s ≠ squareCenter nb := fun heq ↦
    self_notMem_squareNeighbors s (squareCenter_inj heq ▸ hnb)
  obtain ⟨_, _, _, _, h1, h2, h3⟩ := outerTangentSqPt_spec hδ hδε hne σ
  exact ⟨h1, h2, h3⟩

/-- No blue point of `FlatTree(ℓ, ε, δ)` lies strictly inside the open vertical strip
`|x - xCoord i j| < δ / 2`. -/
theorem bluePt_not_in_open_vertical_strip {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {i : Fin ℓ} {j : Fin (2 ^ (ℓ - 1 - i.val))} {b : Point} (hb : b ∈ flatTreeBlueSet ℓ ε δ) :
    δ / 2 ≤ |b 0 - (xCoord i.val j.val : ℝ)| := by
  rcases mem_flatTreeBlueSet_iff.mp hb with ⟨s, hbs⟩
  by_cases hx_eq : xCoord s.height.val s.pos.val = xCoord i.val j.val
  · -- `b` belongs to square `s` on the same vertical line `x = xCoord i j`.
    rcases mem_flatTreeBlueAt_iff.mp hbs with ⟨nb, hnb, σ, rfl⟩
    have hcenter_x : (squareCenter s) 0 = (xCoord i.val j.val : ℝ) := by
      simp [squareCenter_zero, hx_eq]
    rw [← hcenter_x]
    have hne : squareCenter s ≠ squareCenter nb := fun heq ↦
      self_notMem_squareNeighbors s (squareCenter_inj heq ▸ hnb)
    have hsgn : |(if σ then (1 : ℝ) else -1)| = 1 := by cases σ <;> simp
    let v := squareCenter nb - squareCenter s
    by_cases hdx : v 0 = 0
    · -- Opposing square (`nb.top = !s.top`, same `x`): `|b 0 - c₁ 0| = δ / 2`.
      have hdy : v 1 ≠ 0 := by
        intro hy0
        apply hne
        ext c; fin_cases c
        · change (squareCenter s) 0 = (squareCenter nb) 0
          simp only [v, PiLp.sub_apply] at hdx; linarith
        · change (squareCenter s) 1 = (squareCenter nb) 1
          simp only [v, PiLp.sub_apply] at hy0; linarith
      obtain ⟨t, hb_eq, _, _, _, _, _⟩ := outerTangentSqPt_spec hδ hδε hne σ
      have hnorm : ‖v‖ = |v 1| := by
        have hsq : ‖v‖ ^ 2 = (v 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, hdx]
        nlinarith [norm_nonneg v, sq_abs (v 1), abs_nonneg (v 1)]
      have hu0 : ((1 / ‖v‖) • v) 0 = 0 := by simp [hdx]
      have hu1_abs : |((1 / ‖v‖) • v) 1| = 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, hnorm, abs_abs]
        exact inv_mul_cancel₀ (abs_ne_zero.mpr hdy)
      have hdiff0 :
          outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 0 - (squareCenter s) 0 =
          (if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1) := by
        rw [hb_eq]; dsimp only [v]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
        rw [show (squareCenter nb - squareCenter s) 0 = 0 from hdx]; ring
      rw [hdiff0, abs_mul, abs_mul, abs_neg, hu1_abs, mul_one, hsgn, one_mul,
        abs_of_pos (half_pos hδ)]
    · -- Non-vertical neighbor (`|v 0| ≥ 1`, `|v 1| ≤ 5`): `|u 0| ≥ 1 / 6`.
      have hv0_ge : 1 ≤ |v 0| := by
        have h1 : (squareCenter nb) 0 ≠ (squareCenter s) 0 := by
          intro heq; apply hdx; simp [v, heq]
        simp only [v, PiLp.sub_apply, squareCenter_zero] at h1 ⊢
        have hne_nat : xCoord nb.height.val nb.pos.val ≠ xCoord s.height.val s.pos.val :=
          fun h ↦ h1 (by exact_mod_cast h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : (xCoord nb.height.val nb.pos.val : ℝ) + 1 ≤
              (xCoord s.height.val s.pos.val : ℝ) := by
            exact_mod_cast (by omega :
              xCoord nb.height.val nb.pos.val + 1 ≤ xCoord s.height.val s.pos.val)
          rw [abs_of_neg (by linarith)]; linarith
        · have : (xCoord s.height.val s.pos.val : ℝ) + 1 ≤
              (xCoord nb.height.val nb.pos.val : ℝ) := by
            exact_mod_cast (by omega :
              xCoord s.height.val s.pos.val + 1 ≤ xCoord nb.height.val nb.pos.val)
          rw [abs_of_pos (by linarith)]; linarith
      have hv1_le : |v 1| ≤ 5 := by
        simp only [v, PiLp.sub_apply, squareCenter_one]
        have h1 := yHeight_bounds nb.height.val
        have h2 := yHeight_bounds s.height.val
        cases nb.top <;> cases s.top <;>
          simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;>
          rw [abs_le] <;> constructor <;> linarith
      have hnorm_le : ‖v‖ ≤ 6 * |v 0| := by
        have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
        nlinarith [norm_nonneg v, sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
      have hL : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      obtain ⟨t, hb_eq, ht_lo, _, _, _, _⟩ := outerTangentSqPt_spec hδ hδε hne σ
      have hu0_ge : 1 / 6 ≤ |((1 / ‖v‖) • v) 0| := by
        have hfrac : 1 / 6 ≤ |v 0| / ‖v‖ := by
          rw [div_le_div_iff₀ (by norm_num) hL]; linarith
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hL]
        rw [← one_div, inv_mul_eq_div]
        exact hfrac
      have hdiff0 :
          outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 0 - (squareCenter s) 0 =
          t * ((1 / ‖v‖) • v) 0 +
            (if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1) := by
        rw [hb_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]; ring
      have hu1_le : |((1 / ‖v‖) • v) 1| ≤ 1 := by
        have h1 : ‖(1 / ‖v‖) • v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]; field_simp [hL.ne']
        have hsq : ‖(1 / ‖v‖) • v‖ ^ 2 =
            (((1 / ‖v‖) • v) 0) ^ 2 + (((1 / ‖v‖) • v) 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [sq_abs (((1 / ‖v‖) • v) 1)]
      have h2nd :
          |(if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1)| ≤ δ / 2 := by
        rw [abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_pos (half_pos hδ)]
        nlinarith
      have h1st : (ε - δ) / 12 ≤ |t * ((1 / ‖v‖) • v) 0| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith
      have htri :
          |t * ((1 / ‖v‖) • v) 0| -
            |(if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1)| ≤
          |outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 0 - (squareCenter s) 0| := by
        have hadd := abs_add_le
          (t * ((1 / ‖v‖) • v) 0 +
            (if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1))
          (- ((if σ then (1 : ℝ) else -1) * (δ / 2) * (- ((1 / ‖v‖) • v) 1)))
        rw [add_neg_cancel_right, abs_neg] at hadd
        rw [hdiff0]
        linarith
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
      have hδ_tiny : 64 * δ < ε := by
        have : δ * (64 * (2 : ℝ) ^ (2 * ℓ)) < ε := (lt_div_iff₀ (by positivity)).mp hδ_small
        nlinarith
      linarith
  · -- `b` belongs to a square `s` on a different vertical line (`|x(s) - x(i, j)| ≥ 1`).
    have hsq := (bluePt_in_square hδ hδε hbs).1
    have hsep : 1 ≤ |(squareCenter s) 0 - (xCoord i.val j.val : ℝ)| := by
      simp only [squareCenter_zero]
      rcases lt_or_gt_of_ne hx_eq with hlt | hgt
      · have : (xCoord s.height.val s.pos.val : ℝ) + 1 ≤ (xCoord i.val j.val : ℝ) := by
          exact_mod_cast (by omega : xCoord s.height.val s.pos.val + 1 ≤ xCoord i.val j.val)
        rw [abs_of_neg (by linarith)]; linarith
      · have : (xCoord i.val j.val : ℝ) + 1 ≤ (xCoord s.height.val s.pos.val : ℝ) := by
          exact_mod_cast (by omega : xCoord i.val j.val + 1 ≤ xCoord s.height.val s.pos.val)
        rw [abs_of_pos (by linarith)]; linarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
    have hε_tiny : ε < 1 / 64 := by
      have : 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) ≤ 1 / 64 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have htri := abs_sub_abs_le_abs_sub ((squareCenter s) 0 - (xCoord i.val j.val : ℝ))
      ((squareCenter s) 0 - b 0)
    rw [show ((squareCenter s) 0 - (xCoord i.val j.val : ℝ)) - ((squareCenter s) 0 - b 0) =
        b 0 - (xCoord i.val j.val : ℝ) by ring, abs_sub_comm ((squareCenter s) 0) (b 0)] at htri
    linarith

theorem redPt_in_open_ball_coords {ℓ : ℕ} {δ : ℝ} {R : SquareIdx ℓ → Finset Point}
    (hR : IsValidFlatTreeRed δ R) {s : SquareIdx ℓ} {p : Point} (hp : p ∈ R s) :
    |p 0 - (squareCenter s) 0| < δ / 2 ∧ |p 1 - (squareCenter s) 1| < δ / 2 := by
  rw [isValidFlatTreeRed_iff] at hR
  have hd := (hR s).2 p hp
  rw [dist_eq_norm] at hd
  have hsq : ‖p - squareCenter s‖ ^ 2 = (p 0 - (squareCenter s) 0) ^ 2 +
      (p 1 - (squareCenter s) 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have h0 : |p 0 - (squareCenter s) 0| ≤ ‖p - squareCenter s‖ := by
    nlinarith [sq_abs (p 0 - (squareCenter s) 0), sq_nonneg (p 1 - (squareCenter s) 1),
      norm_nonneg (p - squareCenter s), abs_nonneg (p 0 - (squareCenter s) 0)]
  have h1 : |p 1 - (squareCenter s) 1| ≤ ‖p - squareCenter s‖ := by
    nlinarith [sq_abs (p 1 - (squareCenter s) 1), sq_nonneg (p 0 - (squareCenter s) 0),
      norm_nonneg (p - squareCenter s), abs_nonneg (p 1 - (squareCenter s) 1)]
  exact ⟨lt_of_le_of_lt h0 hd, lt_of_le_of_lt h1 hd⟩

theorem disjoint_red_sets {ℓ : ℕ} {ε δ : ℝ} (_hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    {s₁ s₂ : SquareIdx ℓ} (hne : s₁ ≠ s₂) : Disjoint (R s₁) (R s₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := redPt_in_open_ball_coords hR hp₁
  have h2 := redPt_in_open_ball_coords hR hp₂
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
  have hδ_tiny : δ < 1 / (64 * (2 : ℝ) ^ ℓ) := by
    have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) ≤ 1 / (64 * (2 : ℝ) ^ ℓ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  by_cases hx : xCoord s₁.height.val s₁.pos.val = xCoord s₂.height.val s₂.pos.val
  · obtain ⟨hi, hj⟩ := xCoord_inj hx
    have htop : s₁.top ≠ s₂.top := by
      intro htop; apply hne
      rcases s₁ with ⟨t₁, i₁, j₁⟩; rcases s₂ with ⟨t₂, i₂, j₂⟩
      simp only at htop hi hj; subst htop
      have : i₁ = i₂ := Fin.ext hi; subst this
      have : j₁ = j₂ := Fin.ext hj; subst this; rfl
    have hy_sep : 1 ≤ |(squareCenter s₁) 1 - (squareCenter s₂) 1| := by
      simp only [squareCenter_one, hi]
      cases h1t : s₁.top <;> cases h2t : s₂.top
      · exact absurd (h1t.trans h2t.symm) htop
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_neg (by linarith [(yHeight_bounds s₂.height.val).1])]
        linarith [(yHeight_bounds s₂.height.val).1]
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
        rw [abs_of_pos (by linarith [(yHeight_bounds s₂.height.val).1])]
        linarith [(yHeight_bounds s₂.height.val).1]
      · exact absurd (h1t.trans h2t.symm) htop
    have htri : |(squareCenter s₁) 1 - (squareCenter s₂) 1| ≤
        |p 1 - (squareCenter s₁) 1| + |p 1 - (squareCenter s₂) 1| := by
      rw [show (squareCenter s₁) 1 - (squareCenter s₂) 1 =
          (p 1 - (squareCenter s₂) 1) - (p 1 - (squareCenter s₁) 1) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have h2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    have : δ < 1 / 64 := lt_of_lt_of_le hδ_tiny
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  · have hx_sep : 1 ≤ |(squareCenter s₁) 0 - (squareCenter s₂) 0| := by
      simp only [squareCenter_zero]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have : (xCoord s₁.height.val s₁.pos.val : ℝ) + 1 ≤
        (xCoord s₂.height.val s₂.pos.val : ℝ) := by
          exact_mod_cast (by omega : xCoord s₁.height.val s₁.pos.val + 1 ≤
            xCoord s₂.height.val s₂.pos.val)
        rw [abs_of_neg (by linarith)]; linarith
      · have : (xCoord s₂.height.val s₂.pos.val : ℝ) + 1 ≤
        (xCoord s₁.height.val s₁.pos.val : ℝ) := by
          exact_mod_cast (by omega : xCoord s₂.height.val s₂.pos.val + 1 ≤
            xCoord s₁.height.val s₁.pos.val)
        rw [abs_of_pos (by linarith)]; linarith
    have htri : |(squareCenter s₁) 0 - (squareCenter s₂) 0| ≤
        |p 0 - (squareCenter s₁) 0| + |p 0 - (squareCenter s₂) 0| := by
      rw [show (squareCenter s₁) 0 - (squareCenter s₂) 0 =
          (p 0 - (squareCenter s₂) 0) - (p 0 - (squareCenter s₁) 0) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have h2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    have : δ < 1 / 64 := lt_of_lt_of_le hδ_tiny
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith

theorem disjoint_red_blue {ℓ : ℕ} {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R) :
    Disjoint (flatTreeRedSet R) (flatTreeBlueSet ℓ ε δ) := by
  rw [Finset.disjoint_left]
  intro p hpR hpB
  rcases mem_flatTreeRedSet_iff.mp hpR with ⟨s, hps⟩
  have hred := (redPt_in_open_ball_coords hR hps).1
  have hblue := bluePt_not_in_open_vertical_strip hδ hδε hε_small hδ_small
    (i := s.height) (j := s.pos) hpB
  simp only [squareCenter_zero] at hred
  linarith

theorem verticalRedIsland_card {ℓ : ℕ} {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) :
    (verticalRedIsland R i j).card = 2 * redCount i.val := by
  have hne : (⟨false, i, j⟩ : SquareIdx ℓ) ≠ ⟨true, i, j⟩ := by simp
  rw [card_verticalRedIsland_of_disjoint (disjoint_red_sets hδ hδε hε_small hR hne)]
  rw [isValidFlatTreeRed_iff] at hR
  rw [(hR _).1, (hR _).1]
  ring

theorem isMonochromaticIsland_verticalRedIsland {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) :
    IsMonochromaticIsland (flatTreePoints ε δ R) (flatTreeColor R) (verticalRedIsland R i j) := by
  rw [isMonochromaticIsland_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨?_, fun p hpS hpH ↦ ?_⟩
    · intro p hp
      rw [mem_flatTreePoints_iff]
      left
      rw [mem_flatTreeRedSet_iff]
      rcases mem_verticalRedIsland_iff.mp hp with hp | hp
      · exact ⟨⟨false, i, j⟩, hp⟩
      · exact ⟨⟨true, i, j⟩, hp⟩
    · -- Every point in `convexHull ℝ (verticalRedIsland R i j)` lies in `|x - xCoord i j| < δ / 2`.
      have hconv_strip : Convex ℝ {q : Point | |q 0 - (xCoord i.val j.val : ℝ)| < δ / 2} := by
        intro a ha b hb u v hu hv huv
        change |(u • a + v • b) 0 - (xCoord i.val j.val : ℝ)| < δ / 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrew : u * a 0 + v * b 0 - (xCoord i.val j.val : ℝ) =
            u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ)) := by
          linear_combination (xCoord i.val j.val : ℝ) * huv
        rw [hrew]
        have htri :
            |u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ))| ≤
            u * |a 0 - (xCoord i.val j.val : ℝ)| + v * |b 0 - (xCoord i.val j.val : ℝ)| := by
          calc |u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ))|
              ≤ |u * (a 0 - (xCoord i.val j.val : ℝ))| +
                |v * (b 0 - (xCoord i.val j.val : ℝ))| := abs_add_le _ _
            _ = u * |a 0 - (xCoord i.val j.val : ℝ)| + v * |b 0 - (xCoord i.val j.val : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        have ha' : |a 0 - (xCoord i.val j.val : ℝ)| < δ / 2 := ha
        have hb' : |b 0 - (xCoord i.val j.val : ℝ)| < δ / 2 := hb
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · have hv1 : v = 1 := by linarith
          subst hv1; simp [hb']
        · nlinarith
      have hsub_strip : (verticalRedIsland R i j : Set Point) ⊆
          {q : Point | |q 0 - (xCoord i.val j.val : ℝ)| < δ / 2} := by
        intro q hq
        rcases mem_verticalRedIsland_iff.mp (Finset.mem_coe.mp hq) with hq | hq <;>
          simpa [squareCenter_zero] using (redPt_in_open_ball_coords hR hq).1
      have hp_strip : |p 0 - (xCoord i.val j.val : ℝ)| < δ / 2 :=
        convexHull_min hsub_strip hconv_strip hpH
      rcases mem_flatTreePoints_iff.mp hpS with hpR | hpB
      · rcases mem_flatTreeRedSet_iff.mp hpR with ⟨s, hps⟩
        have hs_x : |p 0 - (xCoord s.height.val s.pos.val : ℝ)| < δ / 2 := by
          simpa [squareCenter_zero] using (redPt_in_open_ball_coords hR hps).1
        have hx_eq : xCoord s.height.val s.pos.val = xCoord i.val j.val := by
          by_contra hne
          have hsep : 1 ≤ |(xCoord s.height.val s.pos.val : ℝ) - (xCoord i.val j.val : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (xCoord s.height.val s.pos.val : ℝ) + 1 ≤ (xCoord i.val j.val : ℝ) := by
                exact_mod_cast (by omega : xCoord s.height.val s.pos.val + 1 ≤ xCoord i.val j.val)
              rw [abs_of_neg (by linarith)]; linarith
            · have : (xCoord i.val j.val : ℝ) + 1 ≤ (xCoord s.height.val s.pos.val : ℝ) := by
                exact_mod_cast (by omega : xCoord i.val j.val + 1 ≤ xCoord s.height.val s.pos.val)
              rw [abs_of_pos (by linarith)]; linarith
          have htri : |(xCoord s.height.val s.pos.val : ℝ) - (xCoord i.val j.val : ℝ)| ≤
              |p 0 - (xCoord s.height.val s.pos.val : ℝ)| + |p 0 - (xCoord i.val j.val : ℝ)| := by
            rw [show (xCoord s.height.val s.pos.val : ℝ) - (xCoord i.val j.val : ℝ) =
                (p 0 - (xCoord i.val j.val : ℝ)) -
                  (p 0 - (xCoord s.height.val s.pos.val : ℝ)) by ring]
            exact (abs_sub _ _).trans (by linarith)
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
          have : ε < 1 / 64 := lt_of_lt_of_le hε_small
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
          linarith
        obtain ⟨hi, hj⟩ := xCoord_inj hx_eq
        rcases s with ⟨ts, is, js⟩
        simp only at hi hj
        have hi' : is = i := Fin.ext hi; subst hi'
        have hj' : js = j := Fin.ext hj; subst hj'
        rw [mem_verticalRedIsland_iff]
        cases ts
        · exact Or.inl hps
        · exact Or.inr hps
      · exfalso
        have hblue := bluePt_not_in_open_vertical_strip hδ hδε hε_small hδ_small
          (i := i) (j := j) hpB
        linarith
  · rw [← Finset.card_pos, verticalRedIsland_card hδ hδε hε_small hR i j]
    simp only [redCount_eq]; positivity
  · rw [isMonochromatic_iff]
    intro p hp q hq
    have hpR : p ∈ flatTreeRedSet R := by
      rw [mem_flatTreeRedSet_iff]
      rcases mem_verticalRedIsland_iff.mp hp with hp | hp
      · exact ⟨⟨false, i, j⟩, hp⟩
      · exact ⟨⟨true, i, j⟩, hp⟩
    have hqR : q ∈ flatTreeRedSet R := by
      rw [mem_flatTreeRedSet_iff]
      rcases mem_verticalRedIsland_iff.mp hq with hq | hq
      · exact ⟨⟨false, i, j⟩, hq⟩
      · exact ⟨⟨true, i, j⟩, hq⟩
    rw [flatTreeColor_of_mem_red hpR, flatTreeColor_of_mem_red hqR]

theorem verticalRedIsland_pairwise_disjoint {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    {i₁ i₂ : Fin ℓ} {j₁ : Fin (2 ^ (ℓ - 1 - i₁.val))} {j₂ : Fin (2 ^ (ℓ - 1 - i₂.val))}
    (hne : (i₁.val, j₁.val) ≠ (i₂.val, j₂.val)) :
    Disjoint (convexHull ℝ (verticalRedIsland R i₁ j₁ : Set Point))
      (convexHull ℝ (verticalRedIsland R i₂ j₂ : Set Point)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hstrip : ∀ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) (q : Point),
      q ∈ convexHull ℝ (verticalRedIsland R i j : Set Point) →
      |q 0 - (xCoord i.val j.val : ℝ)| < δ / 2 := by
    intro i j q hq
    have hconv : Convex ℝ {x : Point | |x 0 - (xCoord i.val j.val : ℝ)| < δ / 2} := by
      intro a ha b hb u v hu hv huv
      change |(u • a + v • b) 0 - (xCoord i.val j.val : ℝ)| < δ / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hrew : u * a 0 + v * b 0 - (xCoord i.val j.val : ℝ) =
          u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ)) := by
        linear_combination (xCoord i.val j.val : ℝ) * huv
      rw [hrew]
      have htri :
          |u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ))| ≤
          u * |a 0 - (xCoord i.val j.val : ℝ)| + v * |b 0 - (xCoord i.val j.val : ℝ)| := by
        calc |u * (a 0 - (xCoord i.val j.val : ℝ)) + v * (b 0 - (xCoord i.val j.val : ℝ))|
            ≤ |u * (a 0 - (xCoord i.val j.val : ℝ))| +
              |v * (b 0 - (xCoord i.val j.val : ℝ))| := abs_add_le _ _
          _ = u * |a 0 - (xCoord i.val j.val : ℝ)| + v * |b 0 - (xCoord i.val j.val : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      have ha' : |a 0 - (xCoord i.val j.val : ℝ)| < δ / 2 := ha
      have hb' : |b 0 - (xCoord i.val j.val : ℝ)| < δ / 2 := hb
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hb'
      · nlinarith
    exact convexHull_min (fun x hx ↦ by
      rcases mem_verticalRedIsland_iff.mp (Finset.mem_coe.mp hx) with hx | hx <;>
        simpa [squareCenter_zero] using (redPt_in_open_ball_coords hR hx).1) hconv hq
  have h1 := hstrip i₁ j₁ p hp₁
  have h2 := hstrip i₂ j₂ p hp₂
  have hx_ne : xCoord i₁.val j₁.val ≠ xCoord i₂.val j₂.val := by
    intro h; obtain ⟨hi, hj⟩ := xCoord_inj h; exact hne (Prod.ext hi hj)
  have hsep : 1 ≤ |(xCoord i₁.val j₁.val : ℝ) - (xCoord i₂.val j₂.val : ℝ)| := by
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have : (xCoord i₁.val j₁.val : ℝ) + 1 ≤ (xCoord i₂.val j₂.val : ℝ) := by
        exact_mod_cast (by omega : xCoord i₁.val j₁.val + 1 ≤ xCoord i₂.val j₂.val)
      rw [abs_of_neg (by linarith)]; linarith
    · have : (xCoord i₂.val j₂.val : ℝ) + 1 ≤ (xCoord i₁.val j₁.val : ℝ) := by
        exact_mod_cast (by omega : xCoord i₂.val j₂.val + 1 ≤ xCoord i₁.val j₁.val)
      rw [abs_of_pos (by linarith)]; linarith
  have htri : |(xCoord i₁.val j₁.val : ℝ) - (xCoord i₂.val j₂.val : ℝ)| ≤
      |p 0 - (xCoord i₁.val j₁.val : ℝ)| + |p 0 - (xCoord i₂.val j₂.val : ℝ)| := by
    rw [show (xCoord i₁.val j₁.val : ℝ) - (xCoord i₂.val j₂.val : ℝ) =
        (p 0 - (xCoord i₂.val j₂.val : ℝ)) - (p 0 - (xCoord i₁.val j₁.val : ℝ)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
  have : ε < 1 / 64 := lt_of_lt_of_le hε_small
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  linarith

/-! ### Barrier Crossing Lemma (for Red Islands and Blue Inter-Region Islands) -/

/-- If a segment `[a, b]` crosses `x = xCoord m j_m` at a `y`-value strictly inside
`(-(yHeight m - δ/2), +(yHeight m - δ/2))` throughout `[x_m - δ/2, x_m + δ/2]`, then
`segment ℝ a b` intersects `convexHull ℝ (verticalRedIsland R m j_m)`. -/
theorem segment_intersects_verticalRedIsland {ℓ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val)))
    {a b : Point}
    (ha_x : a 0 < (xCoord m.val jm.val : ℝ) - δ / 2)
    (hb_x : (xCoord m.val jm.val : ℝ) + δ / 2 < b 0)
    (hy_bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(1 - t) * a 0 + t * b 0 - (xCoord m.val jm.val : ℝ)| < δ / 2 →
      |(1 - t) * a 1 + t * b 1| < yHeight m.val - δ / 2) :
    (segment ℝ a b ∩ convexHull ℝ (verticalRedIsland R m jm : Set Point)).Nonempty := by
  have hR' := isValidFlatTreeRed_iff.mp hR
  have hne_top : (R ⟨true, m, jm⟩).Nonempty := by
    rw [← Finset.card_pos, (hR' _).1]; simp only [redCount_eq]; positivity
  have hne_bot : (R ⟨false, m, jm⟩).Nonempty := by
    rw [← Finset.card_pos, (hR' _).1]; simp only [redCount_eq]; positivity
  obtain ⟨qTop, hqTop⟩ := hne_top
  obtain ⟨qBot, hqBot⟩ := hne_bot
  have hqTop_c := redPt_in_open_ball_coords hR hqTop
  have hqBot_c := redPt_in_open_ball_coords hR hqBot
  simp only [squareCenter_zero, squareCenter_one, ↓reduceIte, Bool.false_eq_true] at hqTop_c hqBot_c
  have hab : 0 < b 0 - a 0 := by linarith
  let t₀ : ℝ := (qBot 0 - a 0) / (b 0 - a 0)
  let t₁ : ℝ := (qTop 0 - a 0) / (b 0 - a 0)
  have ht₀_bounds : 0 < t₀ ∧ t₀ < 1 := by
    have hx : |(qBot 0) - (xCoord m.val jm.val : ℝ)| < δ / 2 := hqBot_c.1
    have h1 := (abs_lt.mp hx).1
    have h2 := (abs_lt.mp hx).2
    exact ⟨div_pos (by linarith) hab, (div_lt_one hab).mpr (by linarith)⟩
  have ht₁_bounds : 0 < t₁ ∧ t₁ < 1 := by
    have hx : |(qTop 0) - (xCoord m.val jm.val : ℝ)| < δ / 2 := hqTop_c.1
    have h1 := (abs_lt.mp hx).1
    have h2 := (abs_lt.mp hx).2
    exact ⟨div_pos (by linarith) hab, (div_lt_one hab).mpr (by linarith)⟩
  have hqBot_x : (1 - t₀) * a 0 + t₀ * b 0 = qBot 0 := by
    simp only [t₀]; field_simp [hab.ne']; ring
  have hqTop_x : (1 - t₁) * a 0 + t₁ * b 0 = qTop 0 := by
    simp only [t₁]; field_simp [hab.ne']; ring
  have hg₀ : qBot 1 < (1 - t₀) * a 1 + t₀ * b 1 := by
    have hy0 := hy_bound t₀ ht₀_bounds.1.le ht₀_bounds.2.le (by rw [hqBot_x]; exact hqBot_c.1)
    have hqBot_y : qBot 1 < - yHeight m.val + δ / 2 := by linarith [(abs_lt.mp hqBot_c.2).2]
    linarith [(abs_lt.mp hy0).1]
  have hg₁ : (1 - t₁) * a 1 + t₁ * b 1 < qTop 1 := by
    have hy1 := hy_bound t₁ ht₁_bounds.1.le ht₁_bounds.2.le (by rw [hqTop_x]; exact hqTop_c.1)
    have hqTop_y : yHeight m.val - δ / 2 < qTop 1 := by linarith [(abs_lt.mp hqTop_c.2).1]
    linarith [(abs_lt.mp hy1).2]
  let g0 : ℝ := qBot 1 - ((1 - t₀) * a 1 + t₀ * b 1)
  let g1 : ℝ := qTop 1 - ((1 - t₁) * a 1 + t₁ * b 1)
  have hden : 0 < g1 - g0 := by linarith
  let s : ℝ := (- g0) / (g1 - g0)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
  let t : ℝ := (1 - s) * t₀ + s * t₁
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  let z := (1 - t) • a + t • b
  refine ⟨z, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
  have hz_eq : z = (1 - s) • qBot + s • qTop := by
    ext c
    fin_cases c
    · change z 0 = ((1 - s) • qBot + s • qTop) 0
      simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 - s) * hqBot_x + s * hqTop_x
    · change z 1 = ((1 - s) • qBot + s • qTop) 1
      simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : g1 - g0 ≠ 0 := hden.ne'
      have hlin : (1 - s) * g0 + s * g1 = 0 := by
        simp only [s]; field_simp [hne]; ring
      linear_combination - hlin
  rw [hz_eq]
  have hqBot_mem : qBot ∈ convexHull ℝ (verticalRedIsland R m jm : Set Point) :=
    subset_convexHull ℝ _ (mem_verticalRedIsland_iff.mpr (Or.inl hqBot))
  have hqTop_mem : qTop ∈ convexHull ℝ (verticalRedIsland R m jm : Set Point) :=
    subset_convexHull ℝ _ (mem_verticalRedIsland_iff.mpr (Or.inr hqTop))
  exact (convex_convexHull ℝ _) hqBot_mem hqTop_mem (by linarith) hs0 (by ring)

/-- Given two integers `1 ≤ x₀ < x₁ < 2^ℓ`, there exists a unique integer `x_m ∈ (x₀, x₁)`
maximizing 2-adic valuation (i.e. square height `m`), and `x_m - x₀ ≤ 2^m`, `x₁ - x_m ≤ 2^m`, and
every `x ∈ (x₀, x₁)` has height `≤ m` (strictly `< m` when `x ≠ x_m`). -/
theorem exists_max_height_between {ℓ : ℕ} {x₀ x₁ : ℕ}
    (hx₀ : 1 ≤ x₀) (_hlt : x₀ < x₁) (hx₁ : x₁ < 2 ^ ℓ)
    (hgap : x₀ + 1 < x₁) :
    ∃ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))),
      let xm := xCoord m.val jm.val
      x₀ < xm ∧ xm < x₁ ∧
      xm - x₀ ≤ 2 ^ m.val ∧ x₁ - xm ≤ 2 ^ m.val ∧
      ∀ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))),
        x₀ < xCoord i.val j.val → xCoord i.val j.val < x₁ →
          i.val ≤ m.val ∧ (xCoord i.val j.val ≠ xm → i.val < m.val) := by
  classical
  let S := (Finset.univ : Finset (Σ i : Fin ℓ, Fin (2 ^ (ℓ - 1 - i.val)))).filter fun p ↦
    x₀ < xCoord p.1.val p.2.val ∧ xCoord p.1.val p.2.val < x₁
  have hSne : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := xCoord_surj (show 1 ≤ x₀ + 1 by omega) (show x₀ + 1 < 2 ^ ℓ by omega)
    exact ⟨⟨i, j⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩⟩
  obtain ⟨⟨m, jm⟩, hmem, hmax⟩ := Finset.exists_max_image S (fun p ↦ p.1.val) hSne
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hmem).2
  set xm := xCoord m.val jm.val
  have hstep_le : xm - x₀ ≤ 2 ^ m.val ∧ x₁ - xm ≤ 2 ^ m.val := by
    constructor
    · by_contra hgt
      push Not at hgt
      -- `xm - 2^m ∈ (x₀, x₁)` is a positive EVEN multiple of `2^m`, so has height `≥ m + 1`!
      have hy_pos : 1 ≤ xm - 2 ^ m.val := by omega
      have hsub_le : xm - 2 ^ m.val ≤ xm := Nat.sub_le _ _
      have hy_lt : xm - 2 ^ m.val < 2 ^ ℓ := lt_of_le_of_lt hsub_le (lt_trans hhi hx₁)
      obtain ⟨i', j', hij'⟩ := xCoord_surj hy_pos hy_lt
      have hi'_mem : ⟨i', j'⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; exact lt_of_le_of_lt (hij' ▸ hsub_le) hhi⟩
      have hi'_le : i'.val ≤ m.val := hmax ⟨i', j'⟩ hi'_mem
      have hdiv : 2 ^ (m.val + 1) ∣ (xm - 2 ^ m.val) := by
        have : xm - 2 ^ m.val = jm.val * 2 ^ (m.val + 1) := by
          simp only [xm, xCoord_eq]; omega
        rw [this]; exact dvd_mul_left _ _
      rw [← hij'] at hdiv
      have hrew : xCoord i'.val j'.val = 2 ^ i'.val * (2 * j'.val + 1) := by
        simp only [xCoord_eq]; rw [pow_succ]; ring
      rw [hrew] at hdiv
      have hdiv2 : 2 ^ (m.val + 1 - i'.val) ∣ (2 * j'.val + 1) := by
        have hpow : 2 ^ (m.val + 1) = 2 ^ i'.val * 2 ^ (m.val + 1 - i'.val) := by
          rw [← pow_add, show i'.val + (m.val + 1 - i'.val) = m.val + 1 by omega]
        rw [hpow] at hdiv
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ i'.val)).mp hdiv
      have h2dvd : 2 ∣ (2 * j'.val + 1) := (dvd_pow_self 2 (by omega)).trans hdiv2
      omega
    · by_contra hgt
      push Not at hgt
      have h2m_pos : 0 < 2 ^ m.val := by positivity
      have hy_pos : 1 ≤ xm + 2 ^ m.val := by omega
      have hy_lt : xm + 2 ^ m.val < 2 ^ ℓ := by omega
      obtain ⟨i', j', hij'⟩ := xCoord_surj hy_pos hy_lt
      have hi'_mem : ⟨i', j'⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      have hi'_le : i'.val ≤ m.val := hmax ⟨i', j'⟩ hi'_mem
      have hdiv : 2 ^ (m.val + 1) ∣ (xm + 2 ^ m.val) := by
        have : xm + 2 ^ m.val = (jm.val + 1) * 2 ^ (m.val + 1) := by
          simp only [xm, xCoord_eq, pow_succ]; ring
        rw [this]; exact dvd_mul_left _ _
      rw [← hij'] at hdiv
      have hrew : xCoord i'.val j'.val = 2 ^ i'.val * (2 * j'.val + 1) := by
        simp only [xCoord_eq]; rw [pow_succ]; ring
      rw [hrew] at hdiv
      have hdiv2 : 2 ^ (m.val + 1 - i'.val) ∣ (2 * j'.val + 1) := by
        have hpow : 2 ^ (m.val + 1) = 2 ^ i'.val * 2 ^ (m.val + 1 - i'.val) := by
          rw [← pow_add, show i'.val + (m.val + 1 - i'.val) = m.val + 1 by omega]
        rw [hpow] at hdiv
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ i'.val)).mp hdiv
      have h2dvd : 2 ∣ (2 * j'.val + 1) := (dvd_pow_self 2 (by omega)).trans hdiv2
      omega
  refine ⟨m, jm, hlo, hhi, hstep_le.1, hstep_le.2, fun i j hlo' hhi' ↦ ?_⟩
  have hle : i.val ≤ m.val :=
    hmax ⟨i, j⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo', hhi'⟩)
  refine ⟨hle, fun hne ↦ ?_⟩
  by_contra hge
  have heq : i.val = m.val := by omega
  -- If `xCoord m j ≠ xCoord m jm`, they differ by at least `2^(m+1)`, contradicting `xm - x₀ ≤ 2^m`
  -- and `x₁ - xm ≤ 2^m`!
  have hdist : 2 ^ (m.val + 1) ≤ (if xCoord i.val j.val < xm then xm - xCoord i.val j.val
      else xCoord i.val j.val - xm) := by
    simp only [xm, xCoord_eq, heq]
    have hjne : j.val ≠ jm.val := fun h ↦ hne (by simp [xCoord_eq, heq, h])
    rcases lt_or_gt_of_ne hjne with hlt' | hgt'
    · have h1 : 2 ^ m.val + j.val * 2 ^ (m.val + 1) < 2 ^ m.val + jm.val * 2 ^ (m.val + 1) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt' (by positivity)) _
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      have : (2 ^ m.val + jm.val * 2 ^ (m.val + 1)) - (2 ^ m.val + j.val * 2 ^ (m.val + 1)) =
          (jm.val - j.val) * 2 ^ (m.val + 1) := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      rw [this]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have h1 : ¬ 2 ^ m.val + j.val * 2 ^ (m.val + 1) < 2 ^ m.val + jm.val * 2 ^ (m.val + 1) :=
        not_lt_of_gt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hgt' (by positivity)) _)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      have : (2 ^ m.val + j.val * 2 ^ (m.val + 1)) - (2 ^ m.val + jm.val * 2 ^ (m.val + 1)) =
          (j.val - jm.val) * 2 ^ (m.val + 1) := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      rw [this]
      exact Nat.le_mul_of_pos_left _ (by omega)
  rw [pow_succ] at hdist
  split_ifs at hdist <;> omega

/-- Exact distance from `xm = xCoord m jm` to a strictly higher square `x = xCoord h j`
(`h > m`) within `2^m` is `2^m`, and to a square at height `m - 1` within `2^m` is `2^(m - 1)`. -/
private lemma xCoord_dist_to_higher_or_prev {ℓ : ℕ}
    {m : Fin ℓ} {jm : Fin (2 ^ (ℓ - 1 - m.val))}
    {s : SquareIdx ℓ}
    (hdist : (xCoord s.height.val s.pos.val < xCoord m.val jm.val ∧
        xCoord m.val jm.val - xCoord s.height.val s.pos.val ≤ 2 ^ m.val) ∨
      (xCoord m.val jm.val < xCoord s.height.val s.pos.val ∧
        xCoord s.height.val s.pos.val - xCoord m.val jm.val ≤ 2 ^ m.val)) :
    (m.val < s.height.val →
      (if xCoord m.val jm.val < xCoord s.height.val s.pos.val
        then xCoord s.height.val s.pos.val - xCoord m.val jm.val
        else xCoord m.val jm.val - xCoord s.height.val s.pos.val) = 2 ^ m.val) ∧
    (0 < m.val → s.height.val = m.val - 1 →
      (if xCoord s.height.val s.pos.val < xCoord m.val jm.val
        then xCoord m.val jm.val - xCoord s.height.val s.pos.val
        else xCoord s.height.val s.pos.val - xCoord m.val jm.val) = 2 ^ (m.val - 1)) := by
  set xm := xCoord m.val jm.val
  set xs := xCoord s.height.val s.pos.val
  have hxm_f : xm = 2 ^ m.val * (2 * jm.val + 1) := by
    simp only [xm, xCoord_eq, pow_succ]; ring
  constructor
  · intro hgt
    have hxs_div : 2 ^ (m.val + 1) ∣ xs := by
      have h1 : xs = 2 ^ s.height.val * (2 * s.pos.val + 1) := by
        simp only [xs, xCoord_eq, pow_succ]; ring
      rw [h1]
      have hpow : 2 ^ (m.val + 1) ∣ 2 ^ s.height.val :=
        Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left hpow _
    have hdiv_m : 2 ^ m.val ∣ xs :=
      (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans hxs_div
    have hxm_div : 2 ^ m.val ∣ xm := ⟨2 * jm.val + 1, hxm_f⟩
    rcases hdist with ⟨hlt, hle⟩ | ⟨hgt', hle⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hd_div : 2 ^ m.val ∣ xm - xs := Nat.dvd_sub hxm_div hdiv_m
      have hd_ge := Nat.le_of_dvd (by omega : 0 < xm - xs) hd_div
      omega
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hgt').elim]
      have hd_div : 2 ^ m.val ∣ xs - xm := Nat.dvd_sub hdiv_m hxm_div
      have hd_ge := Nat.le_of_dvd (by omega : 0 < xs - xm) hd_div
      omega
  · intro hm_pos hprev
    have hxs_f : xs = 2 ^ (m.val - 1) * (2 * s.pos.val + 1) := by
      simp only [xs, xCoord_eq, hprev, pow_succ]; ring
    have hxm_f2 : xm = 2 ^ (m.val - 1) * (2 * (2 * jm.val + 1)) := by
      rw [hxm_f]
      have h2m : 2 ^ m.val = 2 ^ (m.val - 1) * 2 := by
        conv_lhs => rw [show m.val = (m.val - 1) + 1 by omega, pow_succ]
      rw [h2m]; ring
    have hpow_pos : 0 < 2 ^ (m.val - 1) := by positivity
    have h2m : 2 ^ m.val = 2 * 2 ^ (m.val - 1) := by
      conv_lhs => rw [show m.val = (m.val - 1) + 1 by omega, pow_succ, mul_comm]
    rcases hdist with ⟨hlt, hle⟩ | ⟨hgt', hle⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      have hsub : xm - xs = 2 ^ (m.val - 1) * (2 * (2 * jm.val + 1) - (2 * s.pos.val + 1)) := by
        rw [hxm_f2, hxs_f, ← Nat.mul_sub]
      have hlt_q : 2 * s.pos.val + 1 < 2 * (2 * jm.val + 1) := by
        have := hlt; rw [hxm_f2, hxs_f] at this
        exact Nat.lt_of_mul_lt_mul_left this
      have hdiff_le : 2 * (2 * jm.val + 1) - (2 * s.pos.val + 1) ≤ 2 := by
        rw [hsub, h2m] at hle
        exact Nat.le_of_mul_le_mul_left (by linarith) hpow_pos
      have hdiff_odd : (2 * (2 * jm.val + 1) - (2 * s.pos.val + 1)) % 2 = 1 := by omega
      have hdiff_eq : 2 * (2 * jm.val + 1) - (2 * s.pos.val + 1) = 1 := by omega
      rw [hsub, hdiff_eq, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hsub : xs - xm = 2 ^ (m.val - 1) * ((2 * s.pos.val + 1) - 2 * (2 * jm.val + 1)) := by
        rw [hxm_f2, hxs_f, ← Nat.mul_sub]
      have hlt_q : 2 * (2 * jm.val + 1) < 2 * s.pos.val + 1 := by
        have := hgt'; rw [hxm_f2, hxs_f] at this
        exact Nat.lt_of_mul_lt_mul_left this
      have hdiff_le : (2 * s.pos.val + 1) - 2 * (2 * jm.val + 1) ≤ 2 := by
        rw [hsub, h2m] at hle
        exact Nat.le_of_mul_le_mul_left (by linarith) hpow_pos
      have hdiff_odd : ((2 * s.pos.val + 1) - 2 * (2 * jm.val + 1)) % 2 = 1 := by omega
      have hdiff_eq : (2 * s.pos.val + 1) - 2 * (2 * jm.val + 1) = 1 := by omega
      rw [hsub, hdiff_eq, mul_one]

/-- **Barrier Crossing Lemma (minimum height strictly below barrier)**: For any two points
`b₀ ∈ Q̄_ε(s₀)` and `b₁ ∈ Q̄_ε(s₁)` (same or opposite half-planes) straddling `x_m = xCoord m jm`
with `x_m - x₀ ≤ 2^m`, `x₁ - x_m ≤ 2^m`, and `min(s₀.height, s₁.height) < m`, the segment
`[b₀, b₁]` intersects `convexHull ℝ (verticalRedIsland R m jm)`. -/
theorem barrier_crossing_min_lt {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    {s₀ s₁ : SquareIdx ℓ}
    {b₀ b₁ : Point}
    (hb₀ : |b₀ 0 - (squareCenter s₀) 0| ≤ ε / 2 ∧ |b₀ 1 - (squareCenter s₀) 1| ≤ ε / 2)
    (hb₁ : |b₁ 0 - (squareCenter s₁) 0| ≤ ε / 2 ∧ |b₁ 1 - (squareCenter s₁) 1| ≤ ε / 2)
    {m : Fin ℓ} {jm : Fin (2 ^ (ℓ - 1 - m.val))}
    (hlo : xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val)
    (hhi : xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val)
    (hd₀ : xCoord m.val jm.val - xCoord s₀.height.val s₀.pos.val ≤ 2 ^ m.val)
    (hd₁ : xCoord s₁.height.val s₁.pos.val - xCoord m.val jm.val ≤ 2 ^ m.val)
    (hmin_lt : s₀.height.val < m.val ∨ s₁.height.val < m.val) :
    (segment ℝ b₀ b₁ ∩ convexHull ℝ (verticalRedIsland R m jm : Set Point)).Nonempty := by
  set x₀ := xCoord s₀.height.val s₀.pos.val
  set x₁ := xCoord s₁.height.val s₁.pos.val
  set xm := xCoord m.val jm.val
  have hpow2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
  have hε_tiny : ε < 1 / 64 := lt_of_lt_of_le hε_small
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hb₀_x : b₀ 0 < (xm : ℝ) - δ / 2 := by
    have h1 := (abs_le.mp hb₀.1).2
    simp only [squareCenter_zero] at h1
    have : (x₀ : ℝ) + 1 ≤ (xm : ℝ) := by exact_mod_cast (by omega : x₀ + 1 ≤ xm)
    linarith
  have hb₁_x : (xm : ℝ) + δ / 2 < b₁ 0 := by
    have h1 := (abs_le.mp hb₁.1).1
    simp only [squareCenter_zero] at h1
    have : (xm : ℝ) + 1 ≤ (x₁ : ℝ) := by exact_mod_cast (by omega : xm + 1 ≤ x₁)
    linarith
  apply segment_intersects_verticalRedIsland hδ hR m jm hb₀_x hb₁_x
  intro t ht0 ht1 htx
  have habs₀ : |b₀ 1| ≤ yHeight s₀.height.val + ε / 2 := by
    have h1 := abs_le.mp hb₀.2
    simp only [squareCenter_one] at h1
    have hy0 := (yHeight_bounds s₀.height.val).1
    cases ht : s₀.top <;> simp [ht] at h1 <;> rw [abs_le] <;> constructor <;> linarith
  have habs₁ : |b₁ 1| ≤ yHeight s₁.height.val + ε / 2 := by
    have h1 := abs_le.mp hb₁.2
    simp only [squareCenter_one] at h1
    have hy1 := (yHeight_bounds s₁.height.val).1
    cases ht : s₁.top <;> simp [ht] at h1 <;> rw [abs_le] <;> constructor <;> linarith
  have hcomb : |(1 - t) * b₀ 1 + t * b₁ 1| ≤
      (1 - t) * yHeight s₀.height.val + t * yHeight s₁.height.val + ε / 2 := by
    have htri : |(1 - t) * b₀ 1 + t * b₁ 1| ≤ (1 - t) * |b₀ 1| + t * |b₁ 1| := by
      calc |(1 - t) * b₀ 1 + t * b₁ 1|
          ≤ |(1 - t) * b₀ 1| + |t * b₁ 1| := abs_add_le _ _
        _ = (1 - t) * |b₀ 1| + t * |b₁ 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht0]
    nlinarith only [htri, habs₀, habs₁, ht0, ht1]
  have htx_centers : |(1 - t) * (x₀ : ℝ) + t * (x₁ : ℝ) - (xm : ℝ)| ≤ ε := by
    have h0 := abs_le.mp hb₀.1
    have h1 := abs_le.mp hb₁.1
    simp only [squareCenter_zero] at h0 h1
    have htx' := abs_lt.mp htx
    rw [abs_le]
    constructor <;> nlinarith
  have hmain : ∀ (a_h b_h : Fin ℓ) (a_x b_x : ℕ) (w : ℝ),
      a_h.val < m.val →
      (1 ≤ a_x ∧ a_x < 2 ^ ℓ) → (1 ≤ b_x ∧ b_x < 2 ^ ℓ) →
      (a_x < xm ∧ xm - a_x ≤ 2 ^ m.val) ∨ (xm < a_x ∧ a_x - xm ≤ 2 ^ m.val) →
      ((a_x < xm ∧ xm < b_x) ∨ (b_x < xm ∧ xm < a_x)) →
      (b_h.val > m.val → (if xm < b_x then b_x - xm else xm - b_x) = 2 ^ m.val) →
      (a_h.val = m.val - 1 → (if a_x < xm then xm - a_x else a_x - xm) = 2 ^ (m.val - 1)) →
      0 ≤ w → w ≤ 1 →
      |(1 - w) * (a_x : ℝ) + w * (b_x : ℝ) - (xm : ℝ)| ≤ ε →
      (1 - w) * yHeight a_h.val + w * yHeight b_h.val < yHeight m.val - ε := by
    intro ah bh ax bx w hah_lt hax hbx ha_near hab_side hb_far ha_mid hw0 hw1 hwx
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m.val := by positivity
    have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have h2m_le : (2 : ℝ) ^ m.val ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) m.isLt.le
    have hε_m : ε < (1 / 64 : ℝ) / ((2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ) := by
      have : (2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) := by
        rw [show 2 * ℓ = ℓ + ℓ by omega, pow_add]
        exact mul_le_mul_of_nonneg_right h2m_le h2ℓ_pos.le
      exact lt_of_lt_of_le hε_small (by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
    have hε_pos : 0 < ε := lt_trans hδ hδε
    let da : ℕ := if ax < xm then xm - ax else ax - xm
    let db : ℕ := if xm < bx then bx - xm else xm - bx
    have hda_pos : 1 ≤ da := by
      dsimp only [da]; rcases ha_near with ⟨h, _⟩ | ⟨h, _⟩ <;> split_ifs <;> omega
    have hda_le : da ≤ 2 ^ m.val := by
      dsimp only [da]; rcases ha_near with ⟨h, hle⟩ | ⟨h, hle⟩ <;> split_ifs <;> omega
    have hdb_pos : 1 ≤ db := by
      dsimp only [db]; rcases hab_side with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega
    have hdb_lt : db < 2 ^ ℓ := by
      have hxm_lt : xm < 2 ^ ℓ := xCoord_lt m jm
      dsimp only [db]; rcases hab_side with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega
    have hw_rel : |(1 - w) * (da : ℝ) - w * (db : ℝ)| ≤ ε := by
      rcases hab_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hda_r : (da : ℝ) = (xm : ℝ) - (ax : ℝ) := by
          simp only [da, h1, ↓reduceIte]; rw [Nat.cast_sub h1.le]
        have hdb_r : (db : ℝ) = (bx : ℝ) - (xm : ℝ) := by
          simp only [db, h2, ↓reduceIte]; rw [Nat.cast_sub h2.le]
        have hrew : (1 - w) * (da : ℝ) - w * (db : ℝ) =
            - ((1 - w) * (ax : ℝ) + w * (bx : ℝ) - (xm : ℝ)) := by
          rw [hda_r, hdb_r]; ring
        rw [hrew, abs_neg]; exact hwx
      · have hda_r : (da : ℝ) = (ax : ℝ) - (xm : ℝ) := by
          simp only [da, show ¬ ax < xm by omega, ↓reduceIte]; rw [Nat.cast_sub h2.le]
        have hdb_r : (db : ℝ) = (xm : ℝ) - (bx : ℝ) := by
          simp only [db, show ¬ xm < bx by omega, ↓reduceIte]; rw [Nat.cast_sub h1.le]
        have hrew : (1 - w) * (da : ℝ) - w * (db : ℝ) =
            (1 - w) * (ax : ℝ) + w * (bx : ℝ) - (xm : ℝ) := by
          rw [hda_r, hdb_r]; ring
        rw [hrew]; exact hwx
    -- Subcase 1: `bh ≤ m` (so `yHeight bh ≤ yHeight m`).
    by_cases hbh : bh.val ≤ m.val
    · have hyb : yHeight bh.val ≤ yHeight m.val := by
        rcases eq_or_lt_of_le hbh with h | h
        · rw [h]
        · exact (yHeight_strictMono h).le
      have hya : yHeight ah.val ≤ yHeight m.val - 2 / (2 : ℝ) ^ m.val := by
        have h1 : yHeight ah.val ≤ yHeight (m.val - 1) := by
          rcases eq_or_lt_of_le (show ah.val ≤ m.val - 1 by omega) with h | h
          · rw [h]
          · exact (yHeight_strictMono h).le
        have h2 : yHeight m.val - yHeight (m.val - 1) = 2 / (2 : ℝ) ^ m.val := by
          simp only [yHeight_eq]
          have hpm : (2 : ℝ) ^ m.val = 2 * (2 : ℝ) ^ (m.val - 1) := by
            conv_lhs => rw [show m.val = (m.val - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpm]; field_simp; ring
        linarith only [h1, h2]
      have h1w : 1 / (4 * (2 : ℝ) ^ ℓ) ≤ 1 - w := by
        have h1 := (abs_le.mp hw_rel).1
        have hda_r : (da : ℝ) ≤ (2 : ℝ) ^ m.val := by exact_mod_cast hda_le
        have hdb_r : (1 : ℝ) ≤ (db : ℝ) := by exact_mod_cast hdb_pos
        have hdb_ub : (db : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hdb_lt.le
        have hsum_ub : (da : ℝ) + (db : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
          linarith only [hda_r, h2m_le, hdb_ub]
        have h1' : (db : ℝ) - ε ≤ (1 - w) * ((da : ℝ) + (db : ℝ)) := by linarith only [h1]
        have hnum : 1 / 2 ≤ (1 - w) * (2 * (2 : ℝ) ^ ℓ) := by
          nlinarith only [h1', hsum_ub, hdb_r, hε_tiny, hw1]
        rw [div_le_iff₀ (by positivity)]
        linarith only [hnum]
      have hdrop : ε < (1 - w) * (2 / (2 : ℝ) ^ m.val) := by
        have hstep : 1 / (2 * ((2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ)) ≤
            (1 - w) * (2 / (2 : ℝ) ^ m.val) := by
          have heq : 1 / (2 * ((2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ)) =
              (1 / (4 * (2 : ℝ) ^ ℓ)) * (2 / (2 : ℝ) ^ m.val) := by
            field_simp [h2m_pos.ne', h2ℓ_pos.ne']; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right h1w (by positivity)
        have hprod_pos : 0 < (2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ := mul_pos h2m_pos h2ℓ_pos
        have hcmp : (1 / 64 : ℝ) / ((2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ) <
            1 / (2 * ((2 : ℝ) ^ m.val * (2 : ℝ) ^ ℓ)) := by
          rw [div_div]
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith only [hprod_pos])
        linarith only [hε_m, hcmp, hstep]
      nlinarith only [hya, hyb, hw0, hw1, hdrop]
    · -- Subcase 2: `bh > m`, so `db = 2^m`.
      have hbh_gt : bh.val > m.val := by omega
      have hdb_eq : db = 2 ^ m.val := hb_far hbh_gt
      have hdb_r : (db : ℝ) = (2 : ℝ) ^ m.val := by exact_mod_cast hdb_eq
      have hyb_lt : yHeight bh.val < 5 / 2 := (yHeight_bounds bh.val).2
      have h1 := (abs_le.mp hw_rel).1
      by_cases hah_prev : ah.val = m.val - 1
      · have hda_eq : da = 2 ^ (m.val - 1) := ha_mid hah_prev
        have hpm : (2 : ℝ) ^ m.val = 2 * (2 : ℝ) ^ (m.val - 1) := by
          conv_lhs => rw [show m.val = (m.val - 1) + 1 by omega, pow_succ, mul_comm]
        have hda_r : (da : ℝ) = (2 : ℝ) ^ (m.val - 1) := by exact_mod_cast hda_eq
        have h1w : (2 / 3 : ℝ) - ε / (2 : ℝ) ^ m.val ≤ 1 - w := by
          have h1' : -ε ≤ (1 - w) * (2 : ℝ) ^ (m.val - 1) - w * (2 : ℝ) ^ m.val := by
            rwa [hda_r, hdb_r] at h1
          have hlin : (2 : ℝ) ^ m.val - ε ≤ (1 - w) * ((3 / 2 : ℝ) * (2 : ℝ) ^ m.val) := by
            have hhalf : (2 : ℝ) ^ (m.val - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ m.val := by
              linarith only [hpm]
            rw [hhalf] at h1'
            linarith only [h1']
          have hdiv : ((2 : ℝ) ^ m.val - ε) / ((3 / 2 : ℝ) * (2 : ℝ) ^ m.val) ≤ 1 - w :=
            (div_le_iff₀ (by positivity)).mpr (by linarith only [hlin])
          have hsimp : ((2 : ℝ) ^ m.val - ε) / ((3 / 2 : ℝ) * (2 : ℝ) ^ m.val) =
              2 / 3 - (2 / 3) * (ε / (2 : ℝ) ^ m.val) := by
            field_simp [h2m_pos.ne']
          have hε0 : 0 ≤ ε / (2 : ℝ) ^ m.val := by positivity
          linarith only [hdiv, hsimp, hε0]
        have hya_eq : yHeight ah.val = 5 / 2 - 4 / (2 : ℝ) ^ m.val := by
          rw [hah_prev]; simp only [yHeight_eq]; rw [hpm]; field_simp; ring
        have hym_eq : yHeight m.val = 5 / 2 - 2 / (2 : ℝ) ^ m.val := rfl
        have hε_bd : ε < 1 / (64 * (2 : ℝ) ^ m.val) := by
          have : (2 : ℝ) ^ m.val ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact lt_of_lt_of_le hε_small
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [this]))
        have hε_1 : ε / (2 : ℝ) ^ m.val ≤ ε :=
          div_le_self (by linarith only [hδ, hδε]) (one_le_pow₀ (by norm_num))
        have hstep : (1 - w) * yHeight ah.val + w * yHeight bh.val ≤
            5 / 2 - (1 - w) * (4 / (2 : ℝ) ^ m.val) := by
          rw [hya_eq]; nlinarith only [hyb_lt, hw0]
        have h4div : (2 / 3 - ε) * (4 / (2 : ℝ) ^ m.val) ≤ (1 - w) * (4 / (2 : ℝ) ^ m.val) := by
          have hpos4 : 0 ≤ 4 / (2 : ℝ) ^ m.val := by positivity
          nlinarith only [h1w, hε_1, hpos4]
        have h64 : 64 * ε * (2 : ℝ) ^ m.val < 1 := by
          have := (lt_div_iff₀ (by positivity : 0 < 64 * (2 : ℝ) ^ m.val)).mp hε_bd
          linarith only [this]
        have hmargin : 2 / (2 : ℝ) ^ m.val + ε < (2 / 3 - ε) * (4 / (2 : ℝ) ^ m.val) := by
          have h1' : (2 / 3 - ε) * (4 / (2 : ℝ) ^ m.val) - (2 / (2 : ℝ) ^ m.val + ε) =
              (2 / 3 - 4 * ε - ε * (2 : ℝ) ^ m.val) / (2 : ℝ) ^ m.val := by
            field_simp [h2m_pos.ne']; ring
          have hpos : 0 < (2 / 3 - 4 * ε - ε * (2 : ℝ) ^ m.val) / (2 : ℝ) ^ m.val :=
            div_pos (by linarith only [hε_tiny, h64]) h2m_pos
          linarith only [h1', hpos]
        rw [hym_eq]; linarith only [hstep, h4div, hmargin]
      · have hm2 : 2 ≤ m.val := by omega
        have hah_le2 : ah.val ≤ m.val - 2 := by omega
        have hpm4 : (2 : ℝ) ^ m.val = 4 * (2 : ℝ) ^ (m.val - 2) := by
          rw [show m.val = (m.val - 2) + 2 by omega, pow_add]; norm_num; rw [mul_comm]
        have hya_le : yHeight ah.val ≤ 5 / 2 - 8 / (2 : ℝ) ^ m.val := by
          have h1 : yHeight ah.val ≤ yHeight (m.val - 2) := by
            rcases eq_or_lt_of_le hah_le2 with h | h
            · rw [h]
            · exact (yHeight_strictMono h).le
          have h2 : yHeight (m.val - 2) = 5 / 2 - 8 / (2 : ℝ) ^ m.val := by
            simp only [yHeight_eq]; rw [hpm4]; field_simp; ring
          linarith only [h1, h2]
        have hda_r : (da : ℝ) ≤ (2 : ℝ) ^ m.val := by exact_mod_cast hda_le
        have h1w : (1 / 2 : ℝ) - ε / (2 : ℝ) ^ m.val ≤ 1 - w := by
          have hlin : (2 : ℝ) ^ m.val - ε ≤ (1 - w) * (2 * (2 : ℝ) ^ m.val) := by
            nlinarith only [h1, hda_r, hdb_r, hw1]
          have hdiv : ((2 : ℝ) ^ m.val - ε) / (2 * (2 : ℝ) ^ m.val) ≤ 1 - w :=
            (div_le_iff₀ (by positivity)).mpr (by linarith only [hlin])
          have hsimp : ((2 : ℝ) ^ m.val - ε) / (2 * (2 : ℝ) ^ m.val) =
              1 / 2 - (1 / 2) * (ε / (2 : ℝ) ^ m.val) := by
            field_simp [h2m_pos.ne']
          have hε0 : 0 ≤ ε / (2 : ℝ) ^ m.val := by positivity
          linarith only [hdiv, hsimp, hε0]
        have hε_bd : ε < 1 / (64 * (2 : ℝ) ^ m.val) := by
          have : (2 : ℝ) ^ m.val ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact lt_of_lt_of_le hε_small
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [this]))
        have hε_1 : ε / (2 : ℝ) ^ m.val ≤ ε :=
          div_le_self (by linarith only [hδ, hδε]) (one_le_pow₀ (by norm_num))
        have hstep : (1 - w) * yHeight ah.val + w * yHeight bh.val ≤
            5 / 2 - (1 - w) * (8 / (2 : ℝ) ^ m.val) := by
          nlinarith only [hya_le, hyb_lt, hw0, hw1]
        have h8div : (1 / 2 - ε) * (8 / (2 : ℝ) ^ m.val) ≤ (1 - w) * (8 / (2 : ℝ) ^ m.val) := by
          have hpos8 : 0 ≤ 8 / (2 : ℝ) ^ m.val := by positivity
          nlinarith only [h1w, hε_1, hpos8]
        have h64 : 64 * ε * (2 : ℝ) ^ m.val < 1 := by
          have := (lt_div_iff₀ (by positivity : 0 < 64 * (2 : ℝ) ^ m.val)).mp hε_bd
          linarith only [this]
        have hmargin : 2 / (2 : ℝ) ^ m.val + ε < (1 / 2 - ε) * (8 / (2 : ℝ) ^ m.val) := by
          have h1' : (1 / 2 - ε) * (8 / (2 : ℝ) ^ m.val) - (2 / (2 : ℝ) ^ m.val + ε) =
              (2 - 8 * ε - ε * (2 : ℝ) ^ m.val) / (2 : ℝ) ^ m.val := by
            field_simp [h2m_pos.ne']; ring
          have hpos : 0 < (2 - 8 * ε - ε * (2 : ℝ) ^ m.val) / (2 : ℝ) ^ m.val :=
            div_pos (by linarith only [hε_tiny, h64]) h2m_pos
          linarith only [h1', hpos]
        have hym_eq : yHeight m.val = 5 / 2 - 2 / (2 : ℝ) ^ m.val := rfl
        linarith only [hym_eq, hstep, h8div, hmargin]
  have hdist0 := xCoord_dist_to_higher_or_prev (m := m) (jm := jm) (s := s₀) (Or.inl ⟨hlo, hd₀⟩)
  have hdist1 := xCoord_dist_to_higher_or_prev (m := m) (jm := jm) (s := s₁) (Or.inr ⟨hhi, hd₁⟩)
  have hbound : (1 - t) * yHeight s₀.height.val +
    t * yHeight s₁.height.val < yHeight m.val - ε := by
    rcases hmin_lt with h0 | h1
    · exact hmain s₀.height s₁.height x₀ x₁ t h0
        ⟨xCoord_pos _ _, xCoord_lt _ _⟩ ⟨xCoord_pos _ _, xCoord_lt _ _⟩
        (Or.inl ⟨hlo, hd₀⟩) (Or.inl ⟨hlo, hhi⟩) hdist1.1 (hdist0.2 (by omega))
        ht0 ht1 htx_centers
    · have hsym := hmain s₁.height s₀.height x₁ x₀ (1 - t) h1
        ⟨xCoord_pos _ _, xCoord_lt _ _⟩ ⟨xCoord_pos _ _, xCoord_lt _ _⟩
        (Or.inr ⟨hhi, hd₁⟩) (Or.inr ⟨hlo, hhi⟩) hdist0.1 (hdist1.2 (by omega))
        (by linarith) (by linarith) (by
          have : (1 - (1 - t)) * (x₁ : ℝ) + (1 - t) * (x₀ : ℝ) - (xm : ℝ) =
              (1 - t) * (x₀ : ℝ) + t * (x₁ : ℝ) - (xm : ℝ) := by ring
          rw [this]; exact htx_centers)
      linarith
  linarith

/-- **Barrier Crossing Lemma (opposite half-planes)**: For ANY two points `b₀ ∈ Q̄_ε(s₀)` and
`b₁ ∈ Q̄_ε(s₁)` in opposite half-planes (`s₀.top ≠ s₁.top`) straddling `x_m = xCoord m jm` with
`x_m - x₀ ≤ 2^m` and `x₁ - x_m ≤ 2^m`, `[b₀, b₁]` ALWAYS intersects
`convexHull ℝ (verticalRedIsland R m jm)`. -/
theorem barrier_crossing_opposite_side {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    {s₀ s₁ : SquareIdx ℓ} (hopp : s₀.top ≠ s₁.top)
    {b₀ b₁ : Point}
    (hb₀ : |b₀ 0 - (squareCenter s₀) 0| ≤ ε / 2 ∧ |b₀ 1 - (squareCenter s₀) 1| ≤ ε / 2)
    (hb₁ : |b₁ 0 - (squareCenter s₁) 0| ≤ ε / 2 ∧ |b₁ 1 - (squareCenter s₁) 1| ≤ ε / 2)
    {m : Fin ℓ} {jm : Fin (2 ^ (ℓ - 1 - m.val))}
    (hlo : xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val)
    (hhi : xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val)
    (hd₀ : xCoord m.val jm.val - xCoord s₀.height.val s₀.pos.val ≤ 2 ^ m.val)
    (hd₁ : xCoord s₁.height.val s₁.pos.val - xCoord m.val jm.val ≤ 2 ^ m.val) :
    (segment ℝ b₀ b₁ ∩ convexHull ℝ (verticalRedIsland R m jm : Set Point)).Nonempty := by
  by_cases hmin : s₀.height.val < m.val ∨ s₁.height.val < m.val
  · exact barrier_crossing_min_lt hδ hδε hε_small hR hb₀ hb₁ hlo hhi hd₀ hd₁ hmin
  · -- Both `s₀.height` and `s₁.height` are `≥ m`, and strictly `> m` since distance `≤ 2^m`.
    push Not at hmin
    have hgt0 : m.val < s₀.height.val := by
      rcases eq_or_lt_of_le hmin.1 with heq | hgt
      · exfalso
        have hpos_lt : s₀.pos.val < jm.val := by
          have : 2 ^ m.val + s₀.pos.val * 2 ^ (m.val + 1) <
              2 ^ m.val + jm.val * 2 ^ (m.val + 1) := by simpa [xCoord_eq, heq] using hlo
          have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left this)
          exact this
        have hdiff : xCoord m.val jm.val - xCoord s₀.height.val s₀.pos.val =
            (jm.val - s₀.pos.val) * 2 ^ (m.val + 1) := by
          simp only [xCoord_eq, ← heq]; rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        have hge : 2 ^ (m.val + 1) ≤ (jm.val - s₀.pos.val) * 2 ^ (m.val + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        rw [hdiff, pow_succ] at hd₀; rw [pow_succ] at hge; omega
      · exact hgt
    have hgt1 : m.val < s₁.height.val := by
      rcases eq_or_lt_of_le hmin.2 with heq | hgt
      · exfalso
        have hpos_lt : jm.val < s₁.pos.val := by
          have : 2 ^ m.val + jm.val * 2 ^ (m.val + 1) <
              2 ^ m.val + s₁.pos.val * 2 ^ (m.val + 1) := by simpa [xCoord_eq, heq] using hhi
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left this)
        have hdiff : xCoord s₁.height.val s₁.pos.val - xCoord m.val jm.val =
            (s₁.pos.val - jm.val) * 2 ^ (m.val + 1) := by
          simp only [xCoord_eq, ← heq]; rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        have hge : 2 ^ (m.val + 1) ≤ (s₁.pos.val - jm.val) * 2 ^ (m.val + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        rw [hdiff, pow_succ] at hd₁; rw [pow_succ] at hge; omega
      · exact hgt
    set x₀ := xCoord s₀.height.val s₀.pos.val
    set x₁ := xCoord s₁.height.val s₁.pos.val
    set xm := xCoord m.val jm.val
    have hdist0 : (if xm < x₀ then x₀ - xm else xm - x₀) = 2 ^ m.val :=
      (xCoord_dist_to_higher_or_prev (m := m) (jm := jm) (s := s₀) (Or.inl ⟨hlo, hd₀⟩)).1 hgt0
    have hdist1 : (if xm < x₁ then x₁ - xm else xm - x₁) = 2 ^ m.val :=
      (xCoord_dist_to_higher_or_prev (m := m) (jm := jm) (s := s₁) (Or.inr ⟨hhi, hd₁⟩)).1 hgt1
    simp only [show ¬ xm < x₀ by omega, hhi, ↓reduceIte] at hdist0 hdist1
    have hpow2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
    have hε_tiny : ε < 1 / 64 := lt_of_lt_of_le hε_small
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have hb₀_x : b₀ 0 < (xm : ℝ) - δ / 2 := by
      have h1 := (abs_le.mp hb₀.1).2
      simp only [squareCenter_zero] at h1
      have : (x₀ : ℝ) + 1 ≤ (xm : ℝ) := by exact_mod_cast (by omega : x₀ + 1 ≤ xm)
      linarith
    have hb₁_x : (xm : ℝ) + δ / 2 < b₁ 0 := by
      have h1 := (abs_le.mp hb₁.1).1
      simp only [squareCenter_zero] at h1
      have : (xm : ℝ) + 1 ≤ (x₁ : ℝ) := by exact_mod_cast (by omega : xm + 1 ≤ x₁)
      linarith
    apply segment_intersects_verticalRedIsland hδ hR m jm hb₀_x hb₁_x
    intro t ht0 ht1 htx
    -- Exact midpoint: `xm - x₀ = 2^m = x₁ - xm`, so `|t - 1/2| ≤ ε / 2`.
    have ht_mid : |t - 1 / 2| ≤ ε / 2 := by
      have h0 := abs_le.mp hb₀.1
      have h1 := abs_le.mp hb₁.1
      simp only [squareCenter_zero] at h0 h1
      have htx' := abs_lt.mp htx
      have hx₀_r : (xm : ℝ) - (x₀ : ℝ) = (2 : ℝ) ^ m.val := by
        rw [← Nat.cast_sub hlo.le]; exact_mod_cast hdist0
      have hx₁_r : (x₁ : ℝ) - (xm : ℝ) = (2 : ℝ) ^ m.val := by
        rw [← Nat.cast_sub hhi.le]; exact_mod_cast hdist1
      have hdiff : |(2 * t - 1) * (2 : ℝ) ^ m.val| ≤ ε := by
        have heq : (2 * t - 1) * (2 : ℝ) ^ m.val =
          (1 - t) * (x₀ : ℝ) + t * (x₁ : ℝ) - (xm : ℝ) := by
          linear_combination (1 - t) * hx₀_r - t * hx₁_r
        rw [heq, abs_le]
        constructor <;> nlinarith
      have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m.val := one_le_pow₀ (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.val)] at hdiff
      have : |2 * t - 1| ≤ ε := by nlinarith [abs_nonneg (2 * t - 1)]
      rw [abs_le] at this ⊢
      constructor <;> linarith
    -- Height bounds: `yHeight s₀, yHeight s₁ ∈ [3/2, 5/2 - 4/2^ℓ]`.
    have hℓ2 : 2 ≤ ℓ := by omega
    have h2ℓ_ge : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ2
    have hy_range : ∀ s : SquareIdx ℓ, 1 ≤ s.height.val →
        (3 / 2 : ℝ) ≤ yHeight s.height.val ∧ yHeight s.height.val ≤ 5 / 2 - 4 / (2 : ℝ) ^ ℓ := by
      intro s hs1
      constructor
      · have h1 : yHeight 1 ≤ yHeight s.height.val := by
          rcases eq_or_lt_of_le hs1 with h | h
          · rw [h]
          · exact (yHeight_strictMono h).le
        have : yHeight 1 = 3 / 2 := by simp only [yHeight_eq]; norm_num
        linarith
      · have hle : yHeight s.height.val ≤ yHeight (ℓ - 1) := by
          rcases eq_or_lt_of_le (show s.height.val ≤ ℓ - 1 by omega) with h | h
          · rw [h]
          · exact (yHeight_strictMono h).le
        have htop_eq : yHeight (ℓ - 1) = 5 / 2 - 4 / (2 : ℝ) ^ ℓ := by
          simp only [yHeight_eq]
          have hpow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
            conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow]; field_simp; ring
        linarith
    have hr0 := hy_range s₀ (by omega)
    have hr1 := hy_range s₁ (by omega)
    have hε_ℓ : 4 * ε < 2 / (2 : ℝ) ^ ℓ := by
      have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : ε < 1 / (64 * (2 : ℝ) ^ ℓ) := lt_of_lt_of_le hε_small
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hle]))
      have h2 : (1 : ℝ) / (64 * (2 : ℝ) ^ ℓ) = (1 / 64) * (1 / (2 : ℝ) ^ ℓ) := by ring
      have h3 : 2 / (2 : ℝ) ^ ℓ = 2 * (1 / (2 : ℝ) ^ ℓ) := by ring
      have hpos : 0 < 1 / (2 : ℝ) ^ ℓ := by positivity
      linarith only [h1, h2, h3, hpos]
    have h4_le1 : 4 / (2 : ℝ) ^ ℓ ≤ 1 := (div_le_one (by positivity)).mpr h2ℓ_ge
    have h2ε_le : (ε / 2) * (4 / (2 : ℝ) ^ ℓ) ≤ ε / 2 := by
      have hε_pos : 0 < ε := lt_trans hδ hδε
      nlinarith only [h4_le1, hε_pos]
    have h_t4 : 2 / (2 : ℝ) ^ ℓ - (ε / 2) * (4 / (2 : ℝ) ^ ℓ) ≤ t * (4 / (2 : ℝ) ^ ℓ) := by
      have hpos4 : 0 < 4 / (2 : ℝ) ^ ℓ := by positivity
      have ht_lo : 1 / 2 - ε / 2 ≤ t := by linarith only [(abs_le.mp ht_mid).1]
      have h1 : (1 / 2 - ε / 2) * (4 / (2 : ℝ) ^ ℓ) ≤ t * (4 / (2 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right ht_lo hpos4.le
      have h2 : (1 / 2 - ε / 2) * (4 / (2 : ℝ) ^ ℓ) =
          2 / (2 : ℝ) ^ ℓ - (ε / 2) * (4 / (2 : ℝ) ^ ℓ) := by ring
      linarith only [h1, h2]
    have h_1t4 : 2 / (2 : ℝ) ^ ℓ - (ε / 2) * (4 / (2 : ℝ) ^ ℓ) ≤ (1 - t) * (4 / (2 : ℝ) ^ ℓ) := by
      have hpos4 : 0 < 4 / (2 : ℝ) ^ ℓ := by positivity
      have h1t_lo : 1 / 2 - ε / 2 ≤ 1 - t := by linarith only [(abs_le.mp ht_mid).2]
      have h1 : (1 / 2 - ε / 2) * (4 / (2 : ℝ) ^ ℓ) ≤ (1 - t) * (4 / (2 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right h1t_lo hpos4.le
      have h2 : (1 / 2 - ε / 2) * (4 / (2 : ℝ) ^ ℓ) =
          2 / (2 : ℝ) ^ ℓ - (ε / 2) * (4 / (2 : ℝ) ^ ℓ) := by ring
      linarith only [h1, h2]
    have hym_ge : (1 / 2 : ℝ) ≤ yHeight m.val := (yHeight_bounds m.val).1
    have ht_b := abs_le.mp ht_mid
    have hb₀_y := abs_le.mp hb₀.2
    have hb₁_y := abs_le.mp hb₁.2
    simp only [squareCenter_one] at hb₀_y hb₁_y
    rw [abs_lt]
    cases hs0 : s₀.top <;> cases hs1 : s₁.top <;>
      simp only [hs0, hs1, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at hopp hb₀_y hb₁_y
    · exact absurd rfl hopp
    · -- `s₀.top = false`, `s₁.top = true`
      have hb0_lo : -(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2 ≤ b₀ 1 := by linarith only [hb₀_y.1, hr0.2]
      have hb0_hi : b₀ 1 ≤ -(3 / 2) + ε / 2 := by linarith only [hb₀_y.2, hr0.1]
      have hb1_lo : 3 / 2 - ε / 2 ≤ b₁ 1 := by linarith only [hb₁_y.1, hr1.1]
      have hb1_hi : b₁ 1 ≤ 5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2 := by linarith only [hb₁_y.2, hr1.2]
      constructor
      · have hlo1 : (1 - t) * (-(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2) + t * (3 / 2 - ε / 2) ≤
            (1 - t) * b₀ 1 + t * b₁ 1 := by nlinarith only [hb0_lo, hb1_lo, ht0, ht1]
        have hring : (1 - t) * (-(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2) + t * (3 / 2 - ε / 2) =
            4 * (t - 1 / 2) - 1 / 2 + (1 - t) * (4 / (2 : ℝ) ^ ℓ) - ε / 2 := by ring
        linarith only [hlo1, hring, h_1t4, h2ε_le, hε_ℓ, hym_ge, ht_b.1, hδε, hδ]
      · have hhi1 : (1 - t) * b₀ 1 + t * b₁ 1 ≤
            (1 - t) * (-(3 / 2) + ε / 2) + t * (5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2) := by
          nlinarith only [hb0_hi, hb1_hi, ht0, ht1]
        have hring : (1 - t) * (-(3 / 2) + ε / 2) + t * (5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2) =
            4 * (t - 1 / 2) + 1 / 2 - t * (4 / (2 : ℝ) ^ ℓ) + ε / 2 := by ring
        linarith only [hhi1, hring, h_t4, h2ε_le, hε_ℓ, hym_ge, ht_b.2, hδε, hδ]
    · -- `s₀.top = true`, `s₁.top = false`
      have hb0_lo : 3 / 2 - ε / 2 ≤ b₀ 1 := by linarith only [hb₀_y.1, hr0.1]
      have hb0_hi : b₀ 1 ≤ 5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2 := by linarith only [hb₀_y.2, hr0.2]
      have hb1_lo : -(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2 ≤ b₁ 1 := by linarith only [hb₁_y.1, hr1.2]
      have hb1_hi : b₁ 1 ≤ -(3 / 2) + ε / 2 := by linarith only [hb₁_y.2, hr1.1]
      constructor
      · have hlo1 : (1 - t) * (3 / 2 - ε / 2) + t * (-(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2) ≤
            (1 - t) * b₀ 1 + t * b₁ 1 := by nlinarith only [hb0_lo, hb1_lo, ht0, ht1]
        have hring : (1 - t) * (3 / 2 - ε / 2) + t * (-(5 / 2 - 4 / (2 : ℝ) ^ ℓ) - ε / 2) =
            -4 * (t - 1 / 2) - 1 / 2 + t * (4 / (2 : ℝ) ^ ℓ) - ε / 2 := by ring
        linarith only [hlo1, hring, h_t4, h2ε_le, hε_ℓ, hym_ge, ht_b.2, hδε, hδ]
      · have hhi1 : (1 - t) * b₀ 1 + t * b₁ 1 ≤
            (1 - t) * (5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2) + t * (-(3 / 2) + ε / 2) := by
          nlinarith only [hb0_hi, hb1_hi, ht0, ht1]
        have hring : (1 - t) * (5 / 2 - 4 / (2 : ℝ) ^ ℓ + ε / 2) + t * (-(3 / 2) + ε / 2) =
            -4 * (t - 1 / 2) + 1 / 2 - (1 - t) * (4 / (2 : ℝ) ^ ℓ) + ε / 2 := by ring
        linarith only [hhi1, hring, h_1t4, h2ε_le, hε_ℓ, hym_ge, ht_b.1, hδε, hδ]
    · exact absurd rfl hopp

/-- **Triangle Crossing `x`-Axis Lemma**: If `b₀ ∈ Q̄_ε(s₀)` and `b₁ ∈ Q̄_ε(s₁)` lie in the same
half-plane straddling `x_m = xCoord m jm`, and `b₂ ∈ Q̄_ε(s₂)` lies in the opposite half-plane on
`x = x_m`, then `convexHull ℝ {b₀, b₁, b₂}` intersects `convexHull ℝ (verticalRedIsland R m jm)`. -/
theorem triangle_crossing_xaxis_hits_barrier {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    {s₀ s₁ s₂ : SquareIdx ℓ} (hsame : s₀.top = s₁.top) (hopp : s₂.top ≠ s₀.top)
    {b₀ b₁ b₂ : Point}
    (hb₀ : |b₀ 0 - (squareCenter s₀) 0| ≤ ε / 2 ∧ |b₀ 1 - (squareCenter s₀) 1| ≤ ε / 2)
    (hb₁ : |b₁ 0 - (squareCenter s₁) 0| ≤ ε / 2 ∧ |b₁ 1 - (squareCenter s₁) 1| ≤ ε / 2)
    (hb₂ : |b₂ 0 - (squareCenter s₂) 0| ≤ ε / 2 ∧ |b₂ 1 - (squareCenter s₂) 1| ≤ ε / 2)
    {m : Fin ℓ} {jm : Fin (2 ^ (ℓ - 1 - m.val))}
    (hlo : xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val)
    (hhi : xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val)
    (hmid : xCoord s₂.height.val s₂.pos.val = xCoord m.val jm.val) :
    (convexHull ℝ ({b₀, b₁, b₂} : Set Point) ∩
      convexHull ℝ (verticalRedIsland R m jm : Set Point)).Nonempty := by
  set xm := xCoord m.val jm.val
  have hpow2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
  have hε_tiny : ε < 1 / 64 := lt_of_lt_of_le hε_small
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  -- Intersect `[b₀, b₂]` and `[b₁, b₂]` with the `x`-axis `y = 0`.
  have hy_signs : (1 / 2 - ε / 2 ≤ |b₀ 1| ∧ |b₀ 1| ≤ 5 / 2 + ε / 2) ∧
      (1 / 2 - ε / 2 ≤ |b₁ 1| ∧ |b₁ 1| ≤ 5 / 2 + ε / 2) ∧
      (1 / 2 - ε / 2 ≤ |b₂ 1| ∧ |b₂ 1| ≤ 5 / 2 + ε / 2) := by
    have hpt : ∀ (s : SquareIdx ℓ) (b : Point), |b 1 - (squareCenter s) 1| ≤ ε / 2 →
        1 / 2 - ε / 2 ≤ |b 1| ∧ |b 1| ≤ 5 / 2 + ε / 2 := by
      intro s b hb
      have hb' := abs_le.mp hb
      simp only [squareCenter_one] at hb'
      have hy := yHeight_bounds s.height.val
      cases ht : s.top <;> simp [ht] at hb'
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
    exact ⟨hpt s₀ b₀ hb₀.2, hpt s₁ b₁ hb₁.2, hpt s₂ b₂ hb₂.2⟩
  have hden0 : 0 < |b₀ 1| + |b₂ 1| := by linarith [hy_signs.1.1, hy_signs.2.2.1]
  have hden1 : 0 < |b₁ 1| + |b₂ 1| := by linarith [hy_signs.2.1.1, hy_signs.2.2.1]
  let tL : ℝ := |b₀ 1| / (|b₀ 1| + |b₂ 1|)
  let tR : ℝ := |b₁ 1| / (|b₁ 1| + |b₂ 1|)
  have htL0 : 0 ≤ tL := div_nonneg (abs_nonneg _) hden0.le
  have htL1 : tL ≤ 1 := (div_le_one hden0).mpr (by linarith [abs_nonneg (b₂ 1)])
  have htR0 : 0 ≤ tR := div_nonneg (abs_nonneg _) hden1.le
  have htR1 : tR ≤ 1 := (div_le_one hden1).mpr (by linarith [abs_nonneg (b₂ 1)])
  let qL := (1 - tL) • b₀ + tL • b₂
  let qR := (1 - tR) • b₁ + tR • b₂
  have hqL_mem : qL ∈ convexHull ℝ ({b₀, b₁, b₂} : Set Point) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) htL0 (by ring)
  have hqR_mem : qR ∈ convexHull ℝ ({b₀, b₁, b₂} : Set Point) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) htR0 (by ring)
  have hq_y : qL 1 = 0 ∧ qR 1 = 0 := by
    have hb0y := abs_le.mp hb₀.2
    have hb1y := abs_le.mp hb₁.2
    have hb2y := abs_le.mp hb₂.2
    simp only [squareCenter_one] at hb0y hb1y hb2y
    have hy0 := yHeight_bounds s₀.height.val
    have hy1 := yHeight_bounds s₁.height.val
    have hy2 := yHeight_bounds s₂.height.val
    cases hs0 : s₀.top <;> cases hs1 : s₁.top <;> cases hs2 : s₂.top <;>
      simp [hs0, hs1, hs2] at hsame hopp hb0y hb1y hb2y
    · constructor
      · simp only [qL, tL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          abs_of_neg (by linarith : b₀ 1 < 0), abs_of_pos (by linarith : 0 < b₂ 1)]
        have hne : -b₀ 1 + b₂ 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      · simp only [qR, tR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          abs_of_neg (by linarith : b₁ 1 < 0), abs_of_pos (by linarith : 0 < b₂ 1)]
        have hne : -b₁ 1 + b₂ 1 ≠ 0 := by linarith
        field_simp [hne]; ring
    · constructor
      · simp only [qL, tL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          abs_of_pos (by linarith : 0 < b₀ 1), abs_of_neg (by linarith : b₂ 1 < 0)]
        have hne : b₀ 1 + -b₂ 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      · simp only [qR, tR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          abs_of_pos (by linarith : 0 < b₁ 1), abs_of_neg (by linarith : b₂ 1 < 0)]
        have hne : b₁ 1 + -b₂ 1 ≠ 0 := by linarith
        field_simp [hne]; ring
  have h1tL : 1 / 7 ≤ 1 - tL := by
    have heq : 1 - tL = |b₂ 1| / (|b₀ 1| + |b₂ 1|) := by
      simp only [tL]; field_simp [hden0.ne']; ring
    rw [heq, div_le_div_iff₀ (by norm_num) hden0]
    linarith [hy_signs.1.2, hy_signs.2.2.1]
  have h1tR : 1 / 7 ≤ 1 - tR := by
    have heq : 1 - tR = |b₂ 1| / (|b₁ 1| + |b₂ 1|) := by
      simp only [tR]; field_simp [hden1.ne']; ring
    rw [heq, div_le_div_iff₀ (by norm_num) hden1]
    linarith [hy_signs.2.1.2, hy_signs.2.2.1]
  have hqL_x : qL 0 < (xm : ℝ) - δ / 2 := by
    have h0 := (abs_le.mp hb₀.1).2
    have h2 := (abs_le.mp hb₂.1).2
    simp only [squareCenter_zero, hmid] at h0 h2
    have hle0 : (xCoord s₀.height.val s₀.pos.val : ℝ) ≤ (xm : ℝ) - 1 := by
      have : (xCoord s₀.height.val s₀.pos.val : ℝ) + 1 ≤ (xm : ℝ) := by
        exact_mod_cast (by omega : xCoord s₀.height.val s₀.pos.val + 1 ≤ xm)
      linarith
    simp only [qL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hqR_x : (xm : ℝ) + δ / 2 < qR 0 := by
    have h1 := (abs_le.mp hb₁.1).1
    have h2 := (abs_le.mp hb₂.1).1
    simp only [squareCenter_zero, hmid] at h1 h2
    have hge1 : (xm : ℝ) + 1 ≤ (xCoord s₁.height.val s₁.pos.val : ℝ) := by
      exact_mod_cast (by omega : xm + 1 ≤ xCoord s₁.height.val s₁.pos.val)
    simp only [qR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  obtain ⟨z, hz_seg, hz_V⟩ := segment_intersects_verticalRedIsland hδ hR m jm hqL_x hqR_x
    (fun t _ _ _ ↦ by
      rw [hq_y.1, hq_y.2, mul_zero, mul_zero, add_zero, abs_zero]
      linarith [(yHeight_bounds m.val).1])
  refine ⟨z, ?_, hz_V⟩
  exact (convex_convexHull ℝ _).segment_subset hqL_mem hqR_mem hz_seg

end Papers.arxiv_2402_13340
