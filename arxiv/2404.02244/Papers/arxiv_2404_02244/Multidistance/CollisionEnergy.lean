module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Collision Energy and Self-Difference Entropy Bounds

Self-difference distributions `diffPMF`, collision energy `collisionEnergy`, $L^2$ shift energy
identities and triangle inequalities, and relative-entropy / KL-divergence bounds relating
self-difference mass and uniform-support profiles to entropic Ruzsa self-distance
$\mathrm{d}[p; -p]$. All declarations are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2404_02244.diffPMF`: self-difference distribution
  `(p.prod p).map (fun x ↦ x.1 - x.2)`.
- `Papers.arxiv_2404_02244.collisionEnergy`: collision energy $E_0(p) = \sum_x p(x)^2$.
- `Papers.arxiv_2404_02244.entropyPMF_sub_self_quotient_bound`: entropy bound for distributions
  concentrating $> 3/4$ self-difference mass at `0`.
- `Papers.arxiv_2404_02244.l2_shift_energy_identity`,
  `Papers.arxiv_2404_02244.l2_shift_triangle`: $L^2$ shift energy identity and triangle bound.
- `Papers.arxiv_2404_02244.kl_collision_sum_le_of_uniform`: KL-divergence bound from collision
  energy under bounded support density ratios.

## Source correspondence
- `main.tex`: collision-energy prerequisites for
  `Proposition \label{multi-vsmall}` (`[Theorem 1.3]{gmt}`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section DiffPMFBase

/-- Total real-valued probability mass over `hp.toFinset` equals `1`. -/
lemma sum_toReal_toFinset {α : Type*} {p : PMF α} (hp : IsFinSupp p) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  have h1 : ∑' x : α, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun x ↦ p.apply_ne_top x, p.tsum_coe, ENNReal.toReal_one]
  rw [← h1, tsum_eq_sum (s := hp.toFinset) (L := .unconditional _) fun x hx ↦ by
    simp [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)]]

/-- Self-difference distribution `(p.prod p).map (fun x ↦ x.1 - x.2)`. -/
noncomputable def diffPMF {G : Type*} [AddCommGroup G] (p : PMF G) : PMF G :=
  (p.prod p).map fun x ↦ x.1 - x.2

/-- Definitional unfolding of `diffPMF`. -/
theorem diffPMF_def {G : Type*} [AddCommGroup G] (p : PMF G) :
    diffPMF p = (p.prod p).map fun x ↦ x.1 - x.2 := by
  unfold diffPMF; rfl

/-- The self-difference distribution of a finitely supported `PMF` has finite support. -/
lemma isFinSupp_diffPMF {G : Type*} [AddCommGroup G] {p : PMF G} (hp : IsFinSupp p) :
    IsFinSupp (diffPMF p) := by
  rw [diffPMF_def]; exact (hp.prod hp).map _

/-- Pointwise real probability mass of `diffPMF p` as a finite convolution sum. -/
lemma diffPMF_apply_toReal {G : Type*} [AddCommGroup G] {p : PMF G} (hp : IsFinSupp p)
    (h : G) :
    ((diffPMF p) h).toReal = ∑ x ∈ hp.toFinset, (p x).toReal * (p (x - h)).toReal := by
  classical
  have hpmf : (diffPMF p) h = ∑' x : G, p x * p (x - h) := by
    simp only [diffPMF, PMF.map_apply, PMF.prod_apply]; rw [tsum_prod']
    refine tsum_congr fun x ↦ ?_
    rw [tsum_eq_single (x - h) fun y hy ↦ by
      simp [show h ≠ x - y from fun heq ↦ hy (by rw [heq, sub_sub_cancel])]]
    simp
  rw [hpmf, ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
    (p.apply_ne_top (x - h))), tsum_eq_sum (s := hp.toFinset) (L := .unconditional _) fun x hx ↦ by
      simp [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)]]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Symmetry of the self-difference distribution under negation. -/
lemma diffPMF_apply_neg {G : Type*} [AddCommGroup G] (p : PMF G) (h : G) :
    (diffPMF p) (-h) = (diffPMF p) h := by
  classical
  simp only [diffPMF, PMF.map_apply, PMF.prod_apply]
  rw [tsum_prod', tsum_prod', tsum_comm]
  refine tsum_congr fun x ↦ tsum_congr fun y ↦ ?_; dsimp only
  have hiff : (-h = y - x) ↔ (h = x - y) :=
    ⟨fun heq ↦ by have := congrArg Neg.neg heq; simp only [neg_neg, neg_sub] at this; exact this,
      fun heq ↦ by rw [heq, neg_sub]⟩
  by_cases h1 : -h = y - x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp h1) h, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) h1]

/-- Entropy increment of `diffPMF p` over `p` equals the self-distance `d[p; -p]`. -/
lemma entropyPMF_diffPMF_sub_eq {G : Type*} [AddCommGroup G] (p : PMF G) :
    entropyPMF (diffPMF p) - entropyPMF p = ruzsaDistPMF p (p.map Neg.neg) := by
  classical
  have hconv : ((p.prod (p.map Neg.neg)).map fun x ↦ x.1 + x.2) = diffPMF p := by
    refine PMF.ext fun z ↦ ?_
    dsimp only [diffPMF]; rw [PMF.map_apply, PMF.map_apply, tsum_prod', tsum_prod']
    refine tsum_congr fun x ↦ ?_
    simp only [PMF.prod_apply]
    rw [tsum_eq_single (z - x) (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (eq_sub_of_add_eq' h.symm) hy),
      tsum_eq_single (x - z) (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by rw [h]; abel : y = x - z) hy)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_sub_cancel x z).symm h,
      ite_eq_left_iff.mpr fun h ↦ absurd (sub_sub_self x z).symm h, PMF.map_apply,
      tsum_eq_single (x - z) (fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by rw [← neg_neg w, ← h]; abel : w = x - z) hw),
      ite_eq_left_iff.mpr fun h ↦ absurd (neg_sub x z).symm h]
  rw [ruzsaDistPMF_def, hconv, entropyPMF_map_neg]; ring

end DiffPMFBase

section EntropyElemBounds

private lemma two_mul_log_two_le_neg_log {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) :
    2 * Real.log 2 ≤ -Real.log x := by
  have hle := Real.log_le_log hx0 hx4; rw [one_div, Real.log_inv] at hle
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith only [hle, h4]

private lemma log_three_bounds :
    (1066 / 1000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ Real.log 2 + 53 / 120 := by
  have h2_gt := Real.log_two_gt_d9
  have hp : Real.log 3 =
      Real.log 2 + Real.log (16 / 15) + Real.log (5 / 4) + Real.log (9 / 8) := by
    rw [← Real.log_mul two_ne_zero (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
  have hi1 : Real.log (15 / 16) = -Real.log (16 / 15) := by rw [← Real.log_inv]; norm_num
  have hi2 : Real.log (4 / 5) = -Real.log (5 / 4) := by rw [← Real.log_inv]; norm_num
  have hi3 : Real.log (8 / 9) = -Real.log (9 / 8) := by rw [← Real.log_inv]; norm_num
  have u1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
  have u2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have u3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  exact ⟨by linarith only [hp, h1, h2, h3, hi1, hi2, hi3, h2_gt], by linarith only [hp, u1, u2, u3]⟩

private lemma negMulLog_add_ge {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    Real.negMulLog (x₁ + x₂) ≥ Real.negMulLog x₁ + Real.negMulLog x₂ - Real.log 2 * (x₁ + x₂) := by
  rcases eq_or_lt_of_le hx₁ with rfl | h1
  · simp only [zero_add, Real.negMulLog_zero]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hx₂]
  rcases eq_or_lt_of_le hx₂ with rfl | h2
  · simp only [add_zero, Real.negMulLog_zero]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hx₁]
  have hs : 0 < x₁ + x₂ := add_pos h1 h2; set s := x₁ + x₂; set t := x₁ / s
  have ht0 : 0 < t := div_pos h1 hs
  have ht1 : t < 1 := (div_lt_one hs).mpr (lt_add_of_pos_right x₁ h2)
  have h1t : 1 - t = x₂ / s := by dsimp only [t]; rw [one_sub_div hs.ne']; ring
  have hlog1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos two_pos ht0))
  have hlog2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr ht1)))
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero ht0.ne'] at hlog1
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (sub_pos.mpr ht1).ne'] at hlog2
  have hb1 : t - 1 / 2 ≤ t * (Real.log 2 + Real.log t) := by
    have hm := mul_le_mul_of_nonneg_left hlog1 ht0.le
    have hc : t * ((2 * t)⁻¹ - 1) = 1 / 2 - t := by field_simp
    linarith only [hm, hc]
  have hb2 : (1 - t) - 1 / 2 ≤ (1 - t) * (Real.log 2 + Real.log (1 - t)) := by
    have hm := mul_le_mul_of_nonneg_left hlog2 (sub_pos.mpr ht1).le
    have hne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
    have hc : (1 - t) * ((2 * (1 - t))⁻¹ - 1) = 1 / 2 - (1 - t) := by field_simp
    linarith only [hm, hc]
  have hsum_t : 0 ≤ t * Real.log t + (1 - t) * Real.log (1 - t) + Real.log 2 := by
    linarith only [hb1, hb2]
  rw [h1t] at hsum_t; have hm_s := mul_le_mul_of_nonneg_left hsum_t hs.le
  have ht_log : s * (t * Real.log t) = x₁ * (Real.log x₁ - Real.log s) := by
    dsimp only [t]; rw [Real.log_div h1.ne' hs.ne']; field_simp
  have h1t_log : s * ((x₂ / s) * Real.log (x₂ / s)) = x₂ * (Real.log x₂ - Real.log s) := by
    rw [Real.log_div h2.ne' hs.ne']; field_simp
  simp only [Real.negMulLog]
  have hmul : s * (t * Real.log t + (x₂ / s) * Real.log (x₂ / s) + Real.log 2) =
      x₁ * Real.log x₁ + x₂ * Real.log x₂ - s * Real.log s + Real.log 2 * s := by
    calc s * (t * Real.log t + (x₂ / s) * Real.log (x₂ / s) + Real.log 2)
        = s * (t * Real.log t) + s * ((x₂ / s) * Real.log (x₂ / s)) + Real.log 2 * s := by ring
      _ = x₁ * Real.log x₁ + x₂ * Real.log x₂ - s * Real.log s + Real.log 2 * s := by
            rw [ht_log, h1t_log]; dsimp only [s]; ring
  linarith only [hm_s, hmul]

private lemma negMulLog_mono_on_third {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1 / 3) :
    Real.negMulLog y ≤ Real.negMulLog x := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [Real.negMulLog_zero]; exact Real.negMulLog_nonneg hyx (by linarith only [hx])
  have hx_pos : 0 < x := hy_pos.trans_le hyx
  have hlog_xy := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
  rw [Real.log_div hx_pos.ne' hy_pos.ne'] at hlog_xy
  have h1 : y - x ≤ y * (Real.log y - Real.log x) := by
    have hm := mul_le_mul_of_nonneg_left hlog_xy hy_pos.le
    have hxy_id : y * (x / y - 1) = x - y := by field_simp
    linarith only [hm, hxy_id]
  have hlog3 : 1 ≤ -Real.log x := by
    have hle := Real.log_le_log hx_pos hx; rw [one_div, Real.log_inv] at hle
    linarith only [hle, log_three_bounds.1]
  simp only [Real.negMulLog]
  have h2 : x - y ≤ (x - y) * (-Real.log x) := le_mul_of_one_le_right (sub_nonneg.mpr hyx) hlog3
  have hdist2 : (x - y) * (-Real.log x) = -x * Real.log x + y * Real.log x := by ring
  have hdist1 : y * (Real.log y - Real.log x) = y * Real.log y - y * Real.log x := by ring
  linarith only [h1, h2, hdist1, hdist2]

private lemma negMulLog_one_sub_le {r : ℝ} (_ : 0 ≤ r) (hr1 : r < 1) :
    Real.negMulLog (1 - r) ≤ r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1r)
  rw [one_div, Real.log_inv] at hlog; simp only [Real.negMulLog]
  have hm := mul_le_mul_of_nonneg_left hlog h1r.le
  have hc : (1 - r) * ((1 - r)⁻¹ - 1) = r := by field_simp; ring
  have hneg : -(1 - r) * Real.log (1 - r) = (1 - r) * -Real.log (1 - r) := by ring
  linarith only [hm, hc, hneg]

private lemma negMulLog_p0_ge {r p₀ : ℝ} (hr0 : 0 ≤ r) (hr11 : r ≤ 11 / 75)
    (hp_lo : (1 - r) ^ 2 ≤ p₀) (hp_hi : p₀ ≤ 1 - 2 * r + 2 * r ^ 2) :
    2 * r - 4 * r ^ 2 - 2 * r ^ 3 ≤ Real.negMulLog p₀ := by
  have hp_pos : 0 < p₀ := by nlinarith only [hr0, hr11, hp_lo]
  have hlog1 := Real.log_le_log hp_pos hp_hi
  have hlog2 : Real.log (1 - 2 * r + 2 * r ^ 2) ≤ -2 * r + 4 * r ^ 3 := by
    let t := 2 * r - 2 * r ^ 2
    have ht0 : 0 ≤ t := by dsimp only [t]; nlinarith only [hr0, hr11]
    have ht310 : t ≤ 3 / 10 := by dsimp only [t]; nlinarith only [hr0, hr11]
    have h1t : 0 < 1 - t := by linarith only [ht310]
    let x : ℝ := t + (1 / 2 : ℝ) * t ^ 2
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; dsimp only [x]; nlinarith only [ht0, ht310]
    have heb := Real.exp_bound hx1 (by norm_num : 0 < (3 : ℕ))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      abs_of_nonneg hx0] at heb
    norm_num at heb
    have hexp_hi : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9) := by
      linarith only [(abs_le.mp heb).2]
    have hsub_cub : 1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9) ≤ 1 + t + t ^ 2 + t ^ 3 := by
      have hid : (1 + t + t ^ 2 + t ^ 3) - (1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9)) =
          t ^ 3 * (5 / 18 - (11 / 24) * t - (1 / 6) * t ^ 2 - (1 / 36) * t ^ 3) := by
        dsimp only [x]; ring
      have ht3 : 0 ≤ t ^ 3 := by positivity
      have hfac : 0 ≤ 5 / 18 - (11 / 24) * t - (1 / 6) * t ^ 2 - (1 / 36) * t ^ 3 := by
        nlinarith only [ht0, ht310, sq_nonneg t]
      have hpos_fac := mul_nonneg ht3 hfac; linarith only [hid, hpos_fac]
    have hgeom : (1 - t) * (1 + t + t ^ 2 + t ^ 3) ≤ 1 := by
      have ht4 : 0 ≤ t ^ 4 := by positivity
      linarith only [show (1 - t) * (1 + t + t ^ 2 + t ^ 3) = 1 - t ^ 4 by ring, ht4]
    have hprod_le : (1 - t) * Real.exp x ≤ 1 := by nlinarith only [h1t, hexp_hi, hsub_cub, hgeom]
    have hexp_inv : Real.exp x ≤ (1 - t)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1t]; linarith only [hprod_le]
    have hx_log : x ≤ -Real.log (1 - t) := by
      rw [← Real.log_inv]; exact (Real.le_log_iff_exp_le (inv_pos.mpr h1t)).mpr hexp_inv
    have ht_id : 1 - t = 1 - 2 * r + 2 * r ^ 2 := by dsimp only [t]; ring
    have hcub : -x ≤ -2 * r + 4 * r ^ 3 := by
      have hid : -x = -2 * r + 4 * r ^ 3 - 2 * r ^ 4 := by dsimp only [x, t]; ring
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      linarith only [hid, hr4_nn]
    rw [ht_id] at hx_log; linarith only [hx_log, hcub]
  have hneglog : 2 * r - 4 * r ^ 3 ≤ -Real.log p₀ := by linarith only [hlog1, hlog2]
  have h2r_nn : 0 ≤ 2 * r - 4 * r ^ 3 := by
    rw [show 2 * r - 4 * r ^ 3 = 2 * r * (1 - 2 * r ^ 2) by ring]
    exact mul_nonneg (by linarith only [hr0]) (by nlinarith only [hr0, hr11])
  have hm := mul_le_mul hp_lo hneglog h2r_nn hp_pos.le
  simp only [Real.negMulLog]
  have hneg : -p₀ * Real.log p₀ = p₀ * -Real.log p₀ := by ring
  have hexp : (1 - r) ^ 2 * (2 * r - 4 * r ^ 3) =
      2 * r - 4 * r ^ 2 - 2 * r ^ 3 + 8 * r ^ 4 - 4 * r ^ 5 := by ring
  have hrem : 0 ≤ 8 * r ^ 4 - 4 * r ^ 5 := by
    have hr4_nn : 0 ≤ r ^ 4 := by positivity
    rw [show 8 * r ^ 4 - 4 * r ^ 5 = 4 * r ^ 4 * (2 - r) by ring]; nlinarith only [hr4_nn, hr11]
  linarith only [hm, hneg, hexp, hrem]

private lemma negMulLog_ge_of_third_to_three_eighths {x y : ℝ}
    (hx1 : 1 / 3 < x) (hx2 : x ≤ 3 / 8) (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4) :
    (16 / 15 : ℝ) * Real.negMulLog y - (1 / 16 : ℝ) * y ≤ Real.negMulLog x := by
  have h2_gt := Real.log_two_gt_d9; have h2_lt := Real.log_two_lt_d9
  obtain ⟨hlog3_lo, hlog3_hi⟩ := log_three_bounds
  have hml_13 : (3541 / 10000 : ℝ) ≤ Real.negMulLog (1 / 3) := by
    simp only [Real.negMulLog, one_div, Real.log_inv]; linarith only [hlog3_lo]
  have hml_38 : (3541 / 10000 : ℝ) ≤ Real.negMulLog (3 / 8) := by
    simp only [Real.negMulLog]; rw [show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have h83 : Real.log (8 / 3) = 3 * Real.log 2 - Real.log 3 := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [Real.log_div (by norm_num) (by norm_num), h8]
    linarith only [h83, hlog3_hi, h2_gt]
  have hml_x : (3541 / 10000 : ℝ) ≤ Real.negMulLog x := by
    let t : ℝ := 24 * (x - 1 / 3)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hx1]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hx2]
    have hx_comb : (1 - t) * (1 / 3 : ℝ) + t * (3 / 8 : ℝ) = x := by dsimp only [t]; ring
    have hconc := Real.concaveOn_negMulLog.2 (by norm_num : (1 / 3 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (3 / 8 : ℝ) ∈ Set.Ici 0) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hx_comb] at hconc
    nlinarith only [hconc, hml_13, hml_38, ht0, ht1]
  have hml_y : (16 / 15 : ℝ) * Real.negMulLog y - (1 / 16 : ℝ) * y ≤ (3541 / 10000 : ℝ) := by
    have htan : Real.negMulLog y ≤ (2 * Real.log 2 - 1) * y + 1 / 4 := by
      rcases eq_or_lt_of_le hy0 with rfl | hy_pos
      · simp
      · have hlog := Real.log_le_sub_one_of_pos
          (one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) hy_pos))
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hy_pos.ne'] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hy_pos.le
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have hc : y * ((4 * y)⁻¹ - 1) = 1 / 4 - y := by field_simp
        simp only [Real.negMulLog]; nlinarith only [hm, h4, hc, hy_pos]
    nlinarith only [htan, hy0, hy4, h2_gt, h2_lt]
  linarith only [hml_x, hml_y]

/-- If `(diffPMF Z) 0 > 3 / 4`, then the entropy of `Z` is at most `15 * d[Z; -Z]`. -/
lemma entropyPMF_sub_self_quotient_bound {Q : Type*} [AddCommGroup Q]
    {Z : PMF Q} (hZ : IsFinSupp Z)
    (hp0 : (3 / 4 : ℝ) < (((Z.prod Z).map fun u ↦ u.1 - u.2) 0).toReal) :
    entropyPMF Z ≤ 15 * ruzsaDistPMF Z (Z.map Neg.neg) := by
  classical
  let Zdiff : PMF Q := diffPMF Z; have hp0' : (3 / 4 : ℝ) < (Zdiff 0).toReal := hp0
  have hZdiff : IsFinSupp Zdiff := isFinSupp_diffPMF hZ
  let SZ : Finset Q := hZ.toFinset; let z : Q → ℝ := fun c ↦ (Z c).toReal
  have hz_nonneg : ∀ c : Q, 0 ≤ z c := fun _ ↦ ENNReal.toReal_nonneg
  have hz_not_mem : ∀ c ∉ SZ, z c = 0 := fun c hc ↦ by
    simp [z, (Z.apply_eq_zero_iff c).mpr fun hm ↦ hc (hZ.mem_toFinset.mpr hm)]
  have hz_mem_pos : ∀ c ∈ SZ, 0 < z c := fun c hc ↦
    ENNReal.toReal_pos ((Z.mem_support_iff c).mp (hZ.mem_toFinset.mp hc)) (Z.apply_ne_top c)
  have hz_sum : ∑ c ∈ SZ, z c = 1 := sum_toReal_toFinset hZ
  have hzdiff_apply : ∀ d : Q, (Zdiff d).toReal = ∑ a ∈ SZ, z a * z (a - d) :=
    diffPMF_apply_toReal hZ
  have hp0_eq : (Zdiff 0).toReal = ∑ a ∈ SZ, z a ^ 2 := by
    rw [hzdiff_apply 0]; refine Finset.sum_congr rfl fun a _ ↦ by simp [sq]
  have hex_c0 : ∃ c₀ ∈ SZ, (3 / 4 : ℝ) ≤ z c₀ := by
    by_contra hno; push Not at hno
    have hsq : ∑ a ∈ SZ, z a ^ 2 ≤ (3 / 4 : ℝ) * ∑ a ∈ SZ, z a := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
      have hlt := (hno a ha).le; nlinarith [hz_nonneg a]
    linarith only [hp0', hp0_eq, hsq, hz_sum]
  obtain ⟨c₀, hc₀_mem, hc₀_ge⟩ := hex_c0
  let D : Finset Q := SZ.erase c₀; let r : ℝ := 1 - z c₀
  have hr_sum : ∑ c ∈ D, z c = r := by
    have hadd := Finset.add_sum_erase SZ z hc₀_mem; dsimp only [D, r]; linarith only [hadd, hz_sum]
  have hr0 : 0 ≤ r := by
    have hle := Finset.single_le_sum (fun a _ ↦ hz_nonneg a) hc₀_mem
    dsimp only [r]; linarith only [hle, hz_sum]
  have hr4 : r ≤ 1 / 4 := by dsimp only [r]; linarith only [hc₀_ge]
  have hz_le_r : ∀ c ∈ D, z c ≤ r := fun c hc ↦ by
    rw [← hr_sum]; exact Finset.single_le_sum (fun a _ ↦ hz_nonneg a) hc
  have hp0_lo : (1 - r) ^ 2 ≤ (Zdiff 0).toReal := by
    have h1r : 1 - r = z c₀ := by dsimp only [r]; ring
    rw [h1r, hp0_eq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hc₀_mem
  have hp0_hi : (Zdiff 0).toReal ≤ 1 - 2 * r + 2 * r ^ 2 := by
    rw [hp0_eq, ← Finset.add_sum_erase SZ (fun a ↦ z a ^ 2) hc₀_mem]
    have h1r : z c₀ = 1 - r := by dsimp only [r]; ring
    have hsumD : ∑ c ∈ D, z c ^ 2 ≤ r ^ 2 := by
      calc ∑ c ∈ D, z c ^ 2 ≤ ∑ c ∈ D, r * z c :=
            Finset.sum_le_sum fun c hc ↦ by have := hz_le_r c hc; nlinarith [hz_nonneg c]
        _ = r ^ 2 := by rw [← Finset.mul_sum, hr_sum]; ring
    nlinarith only [h1r, hsumD]
  have hr11 : r ≤ 11 / 75 := by nlinarith only [hp0', hp0_hi, hr0, hr4]
  have hneg_p0 := negMulLog_p0_ge hr0 hr11 hp0_lo hp0_hi
  let E : Finset Q := D.image (· - c₀) ∪ D.image (c₀ - ·)
  have hE_ne0 : ∀ d ∈ E, d ≠ 0 := by
    intro d hd; rcases Finset.mem_union.mp hd with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hc)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h2
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hc).symm
  have hZdiff_d_lo : ∀ {d : Q}, d ≠ 0 →
      (1 - r) * (z (c₀ + d) + z (c₀ - d)) ≤ (Zdiff d).toReal := by
    intro d hd0; rw [hzdiff_apply d]
    have hsum_eq : ∑ a ∈ SZ, z a * z (a - d) = ∑ a ∈ insert (c₀ + d) SZ, z a * z (a - d) :=
      Finset.sum_subset (Finset.subset_insert _ _) fun a _ ha ↦ by rw [hz_not_mem a ha, zero_mul]
    rw [hsum_eq]
    have hne_c : c₀ + d ≠ c₀ := fun h ↦ hd0 (add_left_cancel (h.trans (add_zero c₀).symm))
    have hpair := Finset.add_le_sum (fun a _ ↦ mul_nonneg (hz_nonneg a) (hz_nonneg (a - d)))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc₀_mem) hne_c
    have h1r : z c₀ = 1 - r := by dsimp only [r]; ring
    rw [add_sub_cancel_right, h1r] at hpair; linarith only [hpair]
  have hZdiff_d_hi : ∀ {d : Q}, d ≠ 0 → (Zdiff d).toReal ≤ 3 / 8 := by
    intro d hd0
    rw [hzdiff_apply d, ← Finset.add_sum_erase SZ (fun a ↦ z a * z (a - d)) hc₀_mem]
    have hne_sub : c₀ - d ≠ c₀ := fun h ↦ hd0 (sub_eq_self.mp h)
    have hz_sub_le : z (c₀ - d) ≤ r := by
      by_cases hm : c₀ - d ∈ SZ
      · exact hz_le_r (c₀ - d) (Finset.mem_erase.mpr ⟨hne_sub, hm⟩)
      · rw [hz_not_mem (c₀ - d) hm]; exact hr0
    have hrest : ∑ a ∈ D, z a * z (a - d) ≤ r * (1 - z (c₀ - d)) := by
      have hsum_shift : ∑ a ∈ D, z (a - d) ≤ 1 - z (c₀ - d) := by
        let D' := D.image (· - d)
        have hinj : Set.InjOn (· - d) (D : Set Q) := fun _ _ _ _ h ↦ sub_left_inj.mp h
        have hnot_c0 : c₀ - d ∉ D' := by
          intro hmem; obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
          exact (Finset.ne_of_mem_erase ha) (sub_left_inj.mp haeq)
        have hsub_all : insert (c₀ - d) D' ⊆ SZ ∪ D' ∪ {c₀ - d} := by
          intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
        have hsum_union : ∑ b ∈ SZ ∪ D' ∪ {c₀ - d}, z b = 1 := by
          rw [← hz_sum]
          refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
            fun b _ hb ↦ hz_not_mem b hb).symm
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun b _ _ ↦ hz_nonneg b)
        rw [Finset.sum_insert hnot_c0, hsum_union, Finset.sum_image hinj] at hle1
        linarith only [hle1]
      calc ∑ a ∈ D, z a * z (a - d) ≤ ∑ a ∈ D, r * z (a - d) :=
            Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hz_le_r a ha) (hz_nonneg _)
        _ ≤ r * (1 - z (c₀ - d)) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_shift hr0
    have h1r : z c₀ = 1 - r := by dsimp only [r]; ring
    nlinarith only [h1r, hz_sub_le, hrest, hr0, hr4, hz_nonneg (c₀ - d)]
  have hE_sub : insert 0 E ⊆ hZdiff.toFinset := by
    intro d hd; rw [Finset.mem_insert] at hd; rw [hZdiff.mem_toFinset, PMF.mem_support_iff]
    rcases hd with rfl | hdE
    · intro h0; rw [h0, ENNReal.toReal_zero] at hp0'; linarith only [hp0']
    · have hlo := hZdiff_d_lo (hE_ne0 d hdE)
      have hpos_term : 0 < (1 - r) * (z (c₀ + d) + z (c₀ - d)) := by
        have h1r_pos : 0 < 1 - r := by linarith only [hr4]
        rcases Finset.mem_union.mp hdE with h1 | h2
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
          have hc_pos := hz_mem_pos c (Finset.mem_erase.mp hc).2
          rw [add_sub_cancel]; exact mul_pos h1r_pos (add_pos_of_pos_of_nonneg hc_pos (hz_nonneg _))
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h2
          have hc_pos := hz_mem_pos c (Finset.mem_erase.mp hc).2
          rw [sub_sub_self c₀ c]
          exact mul_pos h1r_pos (add_pos_of_nonneg_of_pos (hz_nonneg _) hc_pos)
      intro h0; rw [h0, ENNReal.toReal_zero] at hlo; linarith only [hlo, hpos_term]
  have hZdiff_ge_split :
      Real.negMulLog (Zdiff 0).toReal + ∑ d ∈ E, Real.negMulLog (Zdiff d).toReal ≤
        entropyPMF Zdiff := by
    rw [entropyPMF_eq_sum hZdiff]
    rw [← Finset.sum_insert (f := fun d ↦ Real.negMulLog (Zdiff d).toReal)
      (fun h0 ↦ hE_ne0 0 h0 rfl)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun d _ _ ↦ Real.negMulLog_nonneg
      ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (Zdiff.coe_le_one d))
  have hE_bound : ∀ d ∈ E,
      (if d + d = 0 then (16 / 15 : ℝ) * Real.negMulLog (z (c₀ + d)) - (1 / 16 : ℝ) * z (c₀ + d)
      else Real.negMulLog ((1 - r) * z (c₀ + d)) + Real.negMulLog ((1 - r) * z (c₀ - d)) -
        Real.log 2 * ((1 - r) * (z (c₀ + d) + z (c₀ - d)))) ≤ Real.negMulLog (Zdiff d).toReal := by
    intro d hd; have hd0 := hE_ne0 d hd; have hlo := hZdiff_d_lo hd0; have hhi := hZdiff_d_hi hd0
    split_ifs with h2d
    · have hc_eq : c₀ - d = c₀ + d := by
        rw [sub_eq_add_neg]; congr 1; exact (eq_neg_of_add_eq_zero_right h2d).symm
      rw [hc_eq] at hlo
      have hge32 : (3 / 2 : ℝ) * z (c₀ + d) ≤ (Zdiff d).toReal := by
        have h1r : (3 / 4 : ℝ) ≤ 1 - r := by linarith only [hr4]
        nlinarith only [hlo, h1r, hz_nonneg (c₀ + d)]
      have hc_mem : c₀ + d ∈ D := by
        rcases Finset.mem_union.mp hd with h1 | h2
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1; rwa [add_sub_cancel]
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h2; rw [← hc_eq, sub_sub_cancel]; exact hc
      have hzc_le : z (c₀ + d) ≤ 1 / 4 := (hz_le_r (c₀ + d) hc_mem).trans hr4
      by_cases hx3 : (Zdiff d).toReal ≤ 1 / 3
      · have hmono := negMulLog_mono_on_third (by positivity) hge32 hx3
        rcases eq_or_lt_of_le (hz_nonneg (c₀ + d)) with hz0 | hz_pos
        · simp only [← hz0, Real.negMulLog_zero, mul_zero, sub_zero]
          exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (Zdiff.coe_le_one d))
        · have hlogc := two_mul_log_two_le_neg_log hz_pos hzc_le
          have hlog32 : Real.log (3 / 2) ≤ 53 / 120 := by
            have hprod : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
              rw [← Real.log_mul two_ne_zero (by norm_num)]; norm_num
            linarith only [hprod, log_three_bounds.2]
          have hmul_id : Real.negMulLog ((3 / 2 : ℝ) * z (c₀ + d)) =
              (16 / 15 : ℝ) * Real.negMulLog (z (c₀ + d)) +
                z (c₀ + d) * ((13 / 30 : ℝ) * (-Real.log (z (c₀ + d))) -
                  (3 / 2 : ℝ) * Real.log (3 / 2)) := by
            simp only [Real.negMulLog]; rw [Real.log_mul (by norm_num) hz_pos.ne']; ring
          have h2_gt := Real.log_two_gt_d9
          have hslack : -(1 / 16 : ℝ) * z (c₀ + d) ≤
              z (c₀ + d) * ((13 / 30 : ℝ) * (-Real.log (z (c₀ + d))) -
                (3 / 2 : ℝ) * Real.log (3 / 2)) := by nlinarith only [hz_pos, hlogc, hlog32, h2_gt]
          linarith only [hmono, hmul_id, hslack]
      · push Not at hx3; exact negMulLog_ge_of_third_to_three_eighths hx3 hhi (hz_nonneg _) hzc_le
    · have hneq_pm : c₀ + d ≠ c₀ - d := fun heq ↦ h2d (by
        have hsub := sub_eq_zero.mpr heq; have : d + d = (c₀ + d) - (c₀ - d) := by abel
        rw [this, hsub])
      have hsum_le_r : z (c₀ + d) + z (c₀ - d) ≤ r := by
        rw [← hr_sum]
        have hne1 : c₀ + d ≠ c₀ := fun h ↦ hd0 (add_left_cancel (h.trans (add_zero c₀).symm))
        have hne2 : c₀ - d ≠ c₀ := fun h ↦ hd0 (sub_eq_self.mp h)
        by_cases hm1 : c₀ + d ∈ SZ <;> by_cases hm2 : c₀ - d ∈ SZ
        · exact Finset.add_le_sum (fun a _ ↦ hz_nonneg a)
            (Finset.mem_erase.mpr ⟨hne1, hm1⟩) (Finset.mem_erase.mpr ⟨hne2, hm2⟩) hneq_pm
        · rw [hz_not_mem (c₀ - d) hm2, add_zero]
          exact Finset.single_le_sum (fun a _ ↦ hz_nonneg a) (Finset.mem_erase.mpr ⟨hne1, hm1⟩)
        · rw [hz_not_mem (c₀ + d) hm1, zero_add]
          exact Finset.single_le_sum (fun a _ ↦ hz_nonneg a) (Finset.mem_erase.mpr ⟨hne2, hm2⟩)
        · rw [hz_not_mem (c₀ + d) hm1, hz_not_mem (c₀ - d) hm2, add_zero, hr_sum]; exact hr0
      have hle11 : (1 - r) * (z (c₀ + d) + z (c₀ - d)) ≤ 11 / 75 := by
        have h1 := mul_le_mul (by linarith only [hr0]) hsum_le_r
          (add_nonneg (hz_nonneg _) (hz_nonneg _)) zero_le_one
        linarith only [h1, hr11]
      have hadd := negMulLog_add_ge (mul_nonneg (by linarith only [hr4]) (hz_nonneg (c₀ + d)))
        (mul_nonneg (by linarith only [hr4]) (hz_nonneg (c₀ - d)))
      have h1r_z : z c₀ = 1 - r := by dsimp only [r]; ring
      change Real.negMulLog (z c₀ * z (c₀ + d) + z c₀ * z (c₀ - d)) ≥
        Real.negMulLog (z c₀ * z (c₀ + d)) + Real.negMulLog (z c₀ * z (c₀ - d)) -
          Real.log 2 * (z c₀ * z (c₀ + d) + z c₀ * z (c₀ - d)) at hadd
      have hring : (1 - r) * z (c₀ + d) + (1 - r) * z (c₀ - d) =
          (1 - r) * (z (c₀ + d) + z (c₀ - d)) := by ring
      rw [h1r_z, hring] at hadd
      by_cases hx3' : (Zdiff d).toReal ≤ 1 / 3
      · have hmono := negMulLog_mono_on_third
          (mul_nonneg (by linarith only [hr4]) (add_nonneg (hz_nonneg _) (hz_nonneg _))) hlo hx3'
        linarith only [hmono, hadd]
      · push Not at hx3'
        have hhi_ml := negMulLog_ge_of_third_to_three_eighths hx3' hhi (by norm_num) le_rfl
        have h14_val : Real.negMulLog (1 / 4) = (1 / 2 : ℝ) * Real.log 2 := by
          simp only [Real.negMulLog]
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; norm_num; ring
        have hmono11 := negMulLog_mono_on_third
          (mul_nonneg (by linarith only [hr4]) (add_nonneg (hz_nonneg _) (hz_nonneg _)))
          hle11 (by norm_num : (11 / 75 : ℝ) ≤ 1 / 3)
        have hml11 : Real.negMulLog (11 / 75) ≤ 3540 / 10000 := by
          simp only [Real.negMulLog]
          rw [show (11 / 75 : ℝ) = (75 / 11 : ℝ)⁻¹ by norm_num, Real.log_inv]
          have hlog75 : Real.log (75 / 11) ≤ 3 * Real.log 2 := by
            have h8 : Real.log 8 = 3 * Real.log 2 := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            rw [← h8]; exact Real.log_le_log (by norm_num) (by norm_num)
          have h2_lt := Real.log_two_lt_d9; nlinarith only [hlog75, h2_lt]
        have h2_gt := Real.log_two_gt_d9
        linarith only [hhi_ml, h14_val, h2_gt, hmono11, hml11, hadd]
  let E₁ := E.filter (fun d ↦ d + d = 0); let E₂ := E.filter (fun d ↦ d + d ≠ 0)
  let D₁ := D.filter (fun c ↦ (c - c₀) + (c - c₀) = 0)
  let D₂ := D.filter (fun c ↦ (c - c₀) + (c - c₀) ≠ 0)
  have hE_part : ∑ d ∈ E, Real.negMulLog (Zdiff d).toReal =
      ∑ d ∈ E₁, Real.negMulLog (Zdiff d).toReal + ∑ d ∈ E₂, Real.negMulLog (Zdiff d).toReal :=
    (Finset.sum_filter_add_sum_filter_not E (fun d ↦ d + d = 0) _).symm
  have hE₁_sum :
      ∑ c ∈ D₁, ((16 / 15 : ℝ) * Real.negMulLog (z c) - (1 / 16 : ℝ) * z c) ≤
        ∑ d ∈ E₁, Real.negMulLog (Zdiff d).toReal := by
    have hmap : Finset.image (fun c ↦ c - c₀) D₁ ⊆ E₁ := by
      intro d hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hcD, hc2⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcD), hc2⟩
    have hinj : Set.InjOn (fun c : Q ↦ c - c₀) (D₁ : Set Q) := fun _ _ _ _ h ↦ sub_left_inj.mp h
    have hterm_nonneg : ∀ d ∈ E₁,
        0 ≤ (16 / 15 : ℝ) * Real.negMulLog (z (c₀ + d)) - (1 / 16 : ℝ) * z (c₀ + d) := by
      intro d hdE1; have hd0 := hE_ne0 d (Finset.mem_filter.mp hdE1).1
      have hac : c₀ + d ≠ c₀ := fun h ↦ hd0 (add_left_cancel (h.trans (add_zero c₀).symm))
      rcases eq_or_lt_of_le (hz_nonneg (c₀ + d)) with hz0 | hz_pos
      · simp [← hz0]
      · by_cases hm : c₀ + d ∈ SZ
        · have hlogc := two_mul_log_two_le_neg_log hz_pos
            ((hz_le_r (c₀ + d) (Finset.mem_erase.mpr ⟨hac, hm⟩)).trans hr4)
          have h2_gt := Real.log_two_gt_d9; simp only [Real.negMulLog]
          nlinarith only [hlogc, h2_gt, hz_pos]
        · rw [hz_not_mem (c₀ + d) hm]; simp
    calc ∑ c ∈ D₁, ((16 / 15 : ℝ) * Real.negMulLog (z c) - (1 / 16 : ℝ) * z c)
        = ∑ d ∈ D₁.image (fun c ↦ c - c₀),
            ((16 / 15 : ℝ) * Real.negMulLog (z (c₀ + d)) - (1 / 16 : ℝ) * z (c₀ + d)) := by
          rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun c _ ↦ by rw [add_sub_cancel]
      _ ≤ ∑ d ∈ E₁,
            ((16 / 15 : ℝ) * Real.negMulLog (z (c₀ + d)) - (1 / 16 : ℝ) * z (c₀ + d)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun d hd _ ↦ hterm_nonneg d hd)
      _ ≤ ∑ d ∈ E₁, Real.negMulLog (Zdiff d).toReal := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨hdE, hd2⟩ := Finset.mem_filter.mp hd
          have hb := hE_bound d hdE; simp only [hd2, ↓reduceIte] at hb; exact hb
  have hE₂_sum :
      ∑ c ∈ D₂, (2 * Real.negMulLog ((1 - r) * z c) - 2 * Real.log 2 * (1 - r) * z c) ≤
        ∑ d ∈ E₂, Real.negMulLog (Zdiff d).toReal := by
    have hmap_add : D₂.image (fun c ↦ c - c₀) ⊆ E₂ := by
      intro d hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hcD, hc2⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcD), hc2⟩
    have hmap_sub : D₂.image (fun c ↦ c₀ - c) ⊆ E₂ := by
      intro d hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hcD, hc2⟩ := Finset.mem_filter.mp hc
      have h2' : (c₀ - c) + (c₀ - c) ≠ 0 := fun h ↦ hc2 (by
        have hneg_eq : (c - c₀) + (c - c₀) = -((c₀ - c) + (c₀ - c)) := by abel
        rw [hneg_eq, h, neg_zero])
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcD), h2'⟩
    have hinj1 : Set.InjOn (fun c : Q ↦ c - c₀) (D₂ : Set Q) := fun _ _ _ _ h ↦ sub_left_inj.mp h
    have hinj2 : Set.InjOn (fun c : Q ↦ c₀ - c) (D₂ : Set Q) := fun _ _ _ _ h ↦ sub_right_inj.mp h
    let f : Q → ℝ := fun a ↦ Real.negMulLog ((1 - r) * z a) - Real.log 2 * (1 - r) * z a
    have hf_nonneg : ∀ a ≠ c₀, 0 ≤ f a := fun a hac ↦ by
      dsimp only [f]; rcases eq_or_lt_of_le (hz_nonneg a) with ha0 | ha_pos
      · simp [← ha0]
      · by_cases hm : a ∈ SZ
        · have ha_le4 : z a ≤ 1 / 4 := (hz_le_r a (Finset.mem_erase.mpr ⟨hac, hm⟩)).trans hr4
          have hprod_pos : 0 < (1 - r) * z a := mul_pos (by linarith only [hr4]) ha_pos
          have hlog_le := two_mul_log_two_le_neg_log hprod_pos
            (by nlinarith only [hr0, hr4, ha_pos, ha_le4])
          have h2_gt := Real.log_two_gt_d9; simp only [Real.negMulLog]
          nlinarith only [hlog_le, h2_gt, hprod_pos]
        · rw [hz_not_mem a hm]; simp
    have hsum1 : ∑ c ∈ D₂, f c ≤ ∑ d ∈ E₂, f (c₀ + d) := by
      calc ∑ c ∈ D₂, f c = ∑ d ∈ D₂.image (fun c ↦ c - c₀), f (c₀ + d) := by
            rw [Finset.sum_image hinj1]; exact Finset.sum_congr rfl fun c _ ↦ by rw [add_sub_cancel]
        _ ≤ ∑ d ∈ E₂, f (c₀ + d) := Finset.sum_le_sum_of_subset_of_nonneg hmap_add fun d hd _ ↦
            hf_nonneg (c₀ + d) fun h ↦ hE_ne0 d (Finset.mem_filter.mp hd).1
              (add_left_cancel (h.trans (add_zero c₀).symm))
    have hsum2 : ∑ c ∈ D₂, f c ≤ ∑ d ∈ E₂, f (c₀ - d) := by
      calc ∑ c ∈ D₂, f c = ∑ d ∈ D₂.image (fun c ↦ c₀ - c), f (c₀ - d) := by
            rw [Finset.sum_image hinj2]; exact Finset.sum_congr rfl fun c _ ↦ by rw [sub_sub_cancel]
        _ ≤ ∑ d ∈ E₂, f (c₀ - d) := Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun d hd _ ↦
            hf_nonneg (c₀ - d) fun h ↦ hE_ne0 d (Finset.mem_filter.mp hd).1 (sub_eq_self.mp h)
    calc ∑ c ∈ D₂, (2 * Real.negMulLog ((1 - r) * z c) - 2 * Real.log 2 * (1 - r) * z c)
        = ∑ c ∈ D₂, f c + ∑ c ∈ D₂, f c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [f]; ring
      _ ≤ ∑ d ∈ E₂, f (c₀ + d) + ∑ d ∈ E₂, f (c₀ - d) := add_le_add hsum1 hsum2
      _ = ∑ d ∈ E₂, (f (c₀ + d) + f (c₀ - d)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ d ∈ E₂, Real.negMulLog (Zdiff d).toReal := by
          refine Finset.sum_le_sum fun d hd ↦ ?_; obtain ⟨hdE, hd2⟩ := Finset.mem_filter.mp hd
          have hb := hE_bound d hdE; simp only [hd2, ↓reduceIte] at hb
          have hring : f (c₀ + d) + f (c₀ - d) =
              Real.negMulLog ((1 - r) * z (c₀ + d)) + Real.negMulLog ((1 - r) * z (c₀ - d)) -
                Real.log 2 * ((1 - r) * (z (c₀ + d) + z (c₀ - d))) := by dsimp only [f]; ring
          linarith only [hb, hring]
  have hD₂_expand :
      ∑ c ∈ D₂, (2 * Real.negMulLog ((1 - r) * z c) - 2 * Real.log 2 * (1 - r) * z c) =
        2 * (1 - r) * ∑ c ∈ D₂, Real.negMulLog (z c) +
          (2 * Real.negMulLog (1 - r) - 2 * Real.log 2 * (1 - r)) * ∑ c ∈ D₂, z c := by
    have hterm : ∀ c ∈ D₂,
        2 * Real.negMulLog ((1 - r) * z c) - 2 * Real.log 2 * (1 - r) * z c =
          (2 * (1 - r)) * Real.negMulLog (z c) +
            (2 * Real.negMulLog (1 - r) - 2 * Real.log 2 * (1 - r)) * z c := fun c _ ↦ by
      rw [Real.negMulLog_mul]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hD_part_ml :=
    (Finset.sum_filter_add_sum_filter_not D (fun c ↦ (c - c₀) + (c - c₀) = 0)
      (fun c ↦ Real.negMulLog (z c))).symm
  have hD_part_z :=
    (Finset.sum_filter_add_sum_filter_not D (fun c ↦ (c - c₀) + (c - c₀) = 0) z).symm
  let r₁ : ℝ := ∑ c ∈ D₁, z c; let r₂ : ℝ := ∑ c ∈ D₂, z c
  have hr1_nonneg : 0 ≤ r₁ := Finset.sum_nonneg fun c _ ↦ hz_nonneg c
  have hr2_nonneg : 0 ≤ r₂ := Finset.sum_nonneg fun c _ ↦ hz_nonneg c
  have hr12 : r₁ + r₂ = r := by dsimp only [r₁, r₂]; linarith only [hD_part_z, hr_sum]
  have hD₂_ml_lo : 2 * Real.log 2 * r₂ ≤ ∑ c ∈ D₂, Real.negMulLog (z c) := by
    calc 2 * Real.log 2 * r₂ = ∑ c ∈ D₂, (2 * Real.log 2) * z c := by
          dsimp only [r₂]; rw [Finset.mul_sum]
      _ ≤ ∑ c ∈ D₂, Real.negMulLog (z c) := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rcases eq_or_lt_of_le (hz_nonneg c) with hz0 | hz_pos
          · simp [← hz0]
          · have hlogc := two_mul_log_two_le_neg_log hz_pos
              ((hz_le_r c (Finset.mem_filter.mp hc).1).trans hr4)
            simp only [Real.negMulLog]; nlinarith only [hlogc, hz_pos]
  have hHZ_eq : entropyPMF Z = Real.negMulLog (1 - r) + ∑ c ∈ D, Real.negMulLog (z c) := by
    rw [entropyPMF_eq_sum hZ, ← Finset.add_sum_erase SZ (fun c ↦ Real.negMulLog (z c)) hc₀_mem]
    have h1r : z c₀ = 1 - r := by dsimp only [r]; ring
    rw [h1r]
  have h1r_le := negMulLog_one_sub_le hr0 (by linarith only [hr4])
  have h1r_nn : 0 ≤ Real.negMulLog (1 - r) :=
    Real.negMulLog_nonneg (by linarith only [hr4]) (by linarith only [hr0])
  have h2_gt := Real.log_two_gt_d9; have h2_lt := Real.log_two_lt_d9
  have hD₁_expand :
      ∑ c ∈ D₁, ((16 / 15 : ℝ) * Real.negMulLog (z c) - (1 / 16 : ℝ) * z c) =
        (16 / 15 : ℝ) * ∑ c ∈ D₁, Real.negMulLog (z c) - (1 / 16 : ℝ) * r₁ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmain_ent : (16 / 15 : ℝ) * entropyPMF Z ≤ entropyPMF Zdiff := by
    have hD₂_excess :=
      mul_le_mul_of_nonneg_left hD₂_ml_lo (by linarith only [hr4] : 0 ≤ 14 / 15 - 2 * r)
    have hr2_le_r : r₂ ≤ r := by linarith only [hr12, hr1_nonneg]
    have hpoly : (16 / 15 : ℝ) * Real.negMulLog (1 - r) ≤
        (2 * r - 4 * r ^ 2 - 2 * r ^ 3) - (1 / 16 : ℝ) * r₁ +
          ((14 / 15 : ℝ) - 2 * r) * (2 * Real.log 2 * r₂) +
          (2 * Real.negMulLog (1 - r) - 2 * Real.log 2 * (1 - r)) * r₂ := by
      have hterm1 : (16 / 15 : ℝ) * Real.negMulLog (1 - r) ≤ (16 / 15 : ℝ) * (r₁ + r₂) := by
        linarith only [h1r_le, hr12]
      have hterm2 : ((14 / 15 : ℝ) - 2 * r) * (2 * Real.log 2 * r₂) +
          (2 * Real.negMulLog (1 - r) - 2 * Real.log 2 * (1 - r)) * r₂ =
          (2 * Real.negMulLog (1 - r) - (2 / 15 : ℝ) * Real.log 2 - 2 * Real.log 2 * r) * r₂ := by
        ring
      have hstep1 :
          (2 * Real.negMulLog (1 - r) - (2 / 15 : ℝ) * Real.log 2 - 2 * Real.log 2 * r) * r₂ ≥
            (-(2 / 15 : ℝ) * Real.log 2 - 2 * Real.log 2 * r) * r₂ := by
        nlinarith only [h1r_nn, hr2_nonneg]
      have hquad : (4 * r ^ 2 + 2 * r ^ 3) + 2 * Real.log 2 * r * r₂ ≤
          ((2 : ℝ) - 16 / 15 - 1 / 16) * r₁ +
            ((2 : ℝ) - 16 / 15 - (2 / 15 : ℝ) * Real.log 2) * r₂ := by
        have hq_r : 4 * r ^ 2 + 2 * r ^ 3 + 2 * Real.log 2 * r ^ 2 ≤
            ((2 : ℝ) - 16 / 15 - (2 / 15 : ℝ) * Real.log 2) * r := by
          nlinarith only [hr0, hr11, h2_gt, h2_lt]
        have hr2_sq : r * r₂ ≤ r ^ 2 := by nlinarith only [hr0, hr2_le_r]
        have h12_cmp : ((2 : ℝ) - 16 / 15 - (2 / 15 : ℝ) * Real.log 2) * r ≤
            ((2 : ℝ) - 16 / 15 - 1 / 16) * r₁ +
              ((2 : ℝ) - 16 / 15 - (2 / 15 : ℝ) * Real.log 2) * r₂ := by
          nlinarith only [hr12, hr1_nonneg, h2_gt]
        nlinarith only [hq_r, hr2_sq, h12_cmp, h2_gt]
      linarith only [hterm1, hterm2, hstep1, hquad, hr12]
    have hring : 2 * (1 - r) * ∑ c ∈ D₂, Real.negMulLog (z c) =
        (16 / 15 : ℝ) * ∑ c ∈ D₂, Real.negMulLog (z c) +
          ((14 / 15 : ℝ) - 2 * r) * ∑ c ∈ D₂, Real.negMulLog (z c) := by ring
    have hstep_z : (16 / 15 : ℝ) * entropyPMF Z ≤ Real.negMulLog (Zdiff 0).toReal +
        ∑ d ∈ E₁, Real.negMulLog (Zdiff d).toReal + ∑ d ∈ E₂, Real.negMulLog (Zdiff d).toReal := by
      rw [hHZ_eq, hD_part_ml, mul_add, mul_add]
      linarith only [hpoly, hD₁_expand, hD₂_expand, hD₂_excess, hring, hneg_p0, hE₁_sum, hE₂_sum]
    linarith only [hstep_z, hZdiff_ge_split, hE_part]
  have hdist_Z := (entropyPMF_diffPMF_sub_eq Z).symm
  linarith only [hmain_ent, hdist_Z]

end EntropyElemBounds

section CollisionEnergy

variable {G : Type*} [AddCommGroup G]

omit [AddCommGroup G] in
/-- Collision energy $E_0 = \sum_x p(x)^2$ of a finitely supported distribution. -/
noncomputable def collisionEnergy (p : PMF G) (hp : IsFinSupp p) : ℝ :=
  ∑ x ∈ hp.toFinset, (p x).toReal ^ 2

omit [AddCommGroup G] in
/-- Definitional unfolding of `collisionEnergy`. -/
theorem collisionEnergy_def (p : PMF G) (hp : IsFinSupp p) :
    collisionEnergy p hp = ∑ x ∈ hp.toFinset, (p x).toReal ^ 2 := by
  unfold collisionEnergy; rfl

omit [AddCommGroup G] in
/-- Collision energy of any finitely supported `PMF` is strictly positive. -/
lemma collisionEnergy_pos {p : PMF G} (hp : IsFinSupp p) : 0 < collisionEnergy p hp := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hx₀_pos : 0 < (p x₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)
  have hle := Finset.single_le_sum (fun x _ ↦ sq_nonneg (p x).toReal) (hp.mem_toFinset.mpr hx₀)
  dsimp only [collisionEnergy]; nlinarith [sq_pos_of_pos hx₀_pos]

/-- Mass of `diffPMF p` at `0` equals `collisionEnergy p hp`. -/
lemma diffPMF_apply_zero_toReal {p : PMF G} (hp : IsFinSupp p) :
    ((diffPMF p) 0).toReal = collisionEnergy p hp := by
  rw [diffPMF_apply_toReal hp 0]; dsimp only [collisionEnergy]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [sq]

/-- Exact $L^2$ shift energy identity in terms of `collisionEnergy` and `diffPMF`. -/
lemma l2_shift_energy_identity [DecidableEq G] {p : PMF G} (hp : IsFinSupp p) (h : G)
    {s : Finset G} (hs1 : hp.toFinset ⊆ s) (hs2 : hp.toFinset.image (· + h) ⊆ s) :
    ∑ x ∈ s, ((p x).toReal - (p (x - h)).toReal) ^ 2 =
      2 * collisionEnergy p hp - 2 * ((diffPMF p) h).toReal := by
  have hp0 : ∀ x ∉ hp.toFinset, (p x).toReal = 0 := fun x hx ↦ by
    simp [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)]
  have hsum_sq1 : ∑ x ∈ s, (p x).toReal ^ 2 = collisionEnergy p hp := by
    dsimp only [collisionEnergy]
    exact (Finset.sum_subset hs1 fun x _ hx ↦ by rw [hp0 x hx, sq, zero_mul]).symm
  have hsum_sq2 : ∑ x ∈ s, (p (x - h)).toReal ^ 2 = collisionEnergy p hp := by
    have hsub_eq : ∑ x ∈ s, (p (x - h)).toReal ^ 2 =
        ∑ x ∈ hp.toFinset.image (· + h), (p (x - h)).toReal ^ 2 :=
      (Finset.sum_subset hs2 fun x _ hx ↦ by
        have hxh : x - h ∉ hp.toFinset := fun hm ↦
          hx (Finset.mem_image.mpr ⟨x - h, hm, sub_add_cancel x h⟩)
        rw [hp0 (x - h) hxh, sq, zero_mul]).symm
    have hinj : Set.InjOn (· + h) (hp.toFinset : Set G) := fun _ _ _ _ heq ↦ add_right_cancel heq
    rw [hsub_eq, Finset.sum_image hinj]; dsimp only [collisionEnergy]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [add_sub_cancel_right]
  have hsum_cross : ∑ x ∈ s, (p x).toReal * (p (x - h)).toReal = ((diffPMF p) h).toReal := by
    rw [diffPMF_apply_toReal hp h]
    exact (Finset.sum_subset hs1 fun x _ hx ↦ by rw [hp0 x hx, zero_mul]).symm
  have hexp : ∀ x ∈ s, ((p x).toReal - (p (x - h)).toReal) ^ 2 =
      (p x).toReal ^ 2 + (p (x - h)).toReal ^ 2 - 2 * ((p x).toReal * (p (x - h)).toReal) :=
    fun x _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum_sq1, hsum_sq2, hsum_cross]; ring

/-- Every value of `diffPMF p` is bounded above by the collision energy at `0`. -/
lemma diffPMF_apply_toReal_le {p : PMF G} (hp : IsFinSupp p) (h : G) :
    ((diffPMF p) h).toReal ≤ collisionEnergy p hp := by
  classical
  let s := hp.toFinset ∪ hp.toFinset.image (· + h)
  have hid := l2_shift_energy_identity hp h Finset.subset_union_left Finset.subset_union_right
  have hnonneg : 0 ≤ ∑ x ∈ s, ((p x).toReal - (p (x - h)).toReal) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  dsimp only [s] at hid hnonneg; linarith only [hid, hnonneg]

omit [AddCommGroup G] in
/-- Rényi-2 lower bound `-log E₀(p) ≤ H[p]` on Shannon entropy. -/
lemma neg_log_collisionEnergy_le {p : PMF G} (hp : IsFinSupp p) :
    -Real.log (collisionEnergy p hp) ≤ entropyPMF p := by
  have hE0 := collisionEnergy_pos hp
  have hterm : ∀ x ∈ hp.toFinset,
      (p x).toReal * Real.log (p x).toReal - (p x).toReal * Real.log (collisionEnergy p hp) ≤
        (p x).toReal ^ 2 / collisionEnergy p hp - (p x).toReal := fun x hx ↦ by
    have hx_pos : 0 < (p x).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff x).mp (hp.mem_toFinset.mp hx)) (p.apply_ne_top x)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos hE0)
    rw [Real.log_div hx_pos.ne' hE0.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hdist : (p x).toReal * (Real.log (p x).toReal - Real.log (collisionEnergy p hp)) =
        (p x).toReal * Real.log (p x).toReal - (p x).toReal * Real.log (collisionEnergy p hp) :=
      mul_sub _ _ _
    have hsq : (p x).toReal * ((p x).toReal / collisionEnergy p hp - 1) =
        (p x).toReal ^ 2 / collisionEnergy p hp - (p x).toReal := by ring
    linarith only [hm, hdist, hsq]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    sum_toReal_toFinset hp] at hsum_le
  change ∑ x ∈ hp.toFinset, (p x).toReal * Real.log (p x).toReal -
    1 * Real.log (collisionEnergy p hp) ≤ collisionEnergy p hp / collisionEnergy p hp - 1 at hsum_le
  rw [div_self hE0.ne', sub_self, one_mul] at hsum_le
  have hent_neg : -(∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal) =
      ∑ x ∈ hp.toFinset, (p x).toReal * Real.log (p x).toReal := by
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [entropyPMF_eq_sum hp]; linarith only [hsum_le, hent_neg]

private lemma psi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t - 1 - Real.log t := by
  linarith only [Real.log_le_sub_one_of_pos ht]

private lemma psi_le_sq_div {t : ℝ} (ht : 0 < t) :
    t - 1 - Real.log t ≤ (t - 1) ^ 2 / t := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
  rw [one_div, Real.log_inv] at h
  have hid : t - 1 - (1 - t⁻¹) = (t - 1) ^ 2 / t := by field_simp
  linarith only [h, hid]

private lemma psi_ge_sq_div {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 ≤ 2 * (t + 1) * (t - 1 - Real.log t) := by
  set s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t ≤ 2 * (s - 1) := by
    rw [← hs_sq, Real.log_pow]; norm_num; linarith only [Real.log_le_sub_one_of_pos hs]
  have h1 : (s - 1) ^ 2 ≤ t - 1 - Real.log t := by nlinarith only [hs_sq, hlog]
  have h2 : (s + 1) ^ 2 ≤ 2 * (t + 1) := by nlinarith only [hs_sq, sq_nonneg (s - 1)]
  have hprod : (t - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by rw [← hs_sq]; ring
  nlinarith only [hprod, h1, h2, sq_nonneg (s - 1), ht]

/-- Lower bound on symmetrized `ψ`-divergence `ψ(u / a) + ψ(u / b)`. -/
lemma psi_symm_lower {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    Real.log ((a + b) ^ 2 / (4 * a * b)) ≤
      (u / a - 1 - Real.log (u / a)) + (u / b - 1 - Real.log (u / b)) := by
  have hab : 0 < a + b := add_pos ha hb
  have hpsi := psi_nonneg (div_pos (mul_pos hu hab) (mul_pos two_pos (mul_pos ha hb)))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hab.ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_mul ha.ne' hb.ne'] at hpsi
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hb.ne', Real.log_mul (by norm_num) ha.ne',
    Real.log_div hu.ne' ha.ne', Real.log_div hu.ne' hb.ne']
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have halg : 2 * (u * (a + b) / (2 * (a * b))) = u / a + u / b := by field_simp; ring
  linarith only [hpsi, h4, halg]

/-- If `t > 0` satisfies `t - 1 - log t ≤ 1 / 6`, then `1 / 2 < t < 2`. -/
lemma psi_le_sixth_bounds {t : ℝ} (ht : 0 < t) (hpsi : t - 1 - Real.log t ≤ 1 / 6) :
    1 / 2 < t ∧ t < 2 := by
  have h2_gt := Real.log_two_gt_d9; have h2_lt := Real.log_two_lt_d9
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht)
    rw [Real.log_mul (by norm_num) ht.ne'] at hlog
    linarith only [hpsi, hlog, h2_gt, hle]
  · by_contra hge; push Not at hge
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div ht.ne' (by norm_num)] at hlog
    linarith only [hpsi, hlog, h2_lt, hge]

/-- Positivity of `(diffPMF p) (x - y)` for `x, y` in the support of `p`. -/
lemma diffPMF_apply_pos_of_mem {p : PMF G} (hp : IsFinSupp p) {x y : G}
    (hx : x ∈ hp.toFinset) (hy : y ∈ hp.toFinset) :
    0 < ((diffPMF p) (x - y)).toReal := by
  have hpx : 0 < (p x).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x).mp (hp.mem_toFinset.mp hx)) (p.apply_ne_top x)
  have hpy : 0 < (p y).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff y).mp (hp.mem_toFinset.mp hy)) (p.apply_ne_top y)
  have hle : (p x).toReal * (p y).toReal ≤ ((diffPMF p) (x - y)).toReal := by
    rw [diffPMF_apply_toReal hp (x - y)]
    have ht := Finset.single_le_sum (f := fun z ↦ (p z).toReal * (p (z - (x - y))).toReal)
      (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hx
    rwa [sub_sub_self] at ht
  exact lt_of_lt_of_le (mul_pos hpx hpy) hle

/-- Reindexing a sum over `diffPMF p` support shifts `x - h` back to `hp.toFinset`. -/
lemma sum_diff_sub_eq {p : PMF G} (hp : IsFinSupp p) (x : G)
    (hx : x ∈ hp.toFinset) {f : G → ℝ} (hf : ∀ z ∉ hp.toFinset, f z = 0) :
    ∑ h ∈ (isFinSupp_diffPMF hp).toFinset, f (x - h) = ∑ y ∈ hp.toFinset, f y := by
  classical
  let sp := hp.toFinset; let hpdiff := isFinSupp_diffPMF hp; let Sdiff := hpdiff.toFinset
  let img := sp.image (fun y ↦ x - y)
  have hinj : Set.InjOn (fun y : G ↦ x - y) (sp : Set G) := fun _ _ _ _ h ↦ sub_right_inj.mp h
  have hsub : img ⊆ Sdiff := by
    intro h hh; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh
    refine hpdiff.mem_toFinset.mpr (((diffPMF p).mem_support_iff (x - y)).mpr fun h0 ↦ ?_)
    have hpos := diffPMF_apply_pos_of_mem hp hx hy
    rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  have heq : ∑ h ∈ Sdiff, f (x - h) = ∑ h ∈ img, f (x - h) :=
    (Finset.sum_subset hsub fun h _ hnot ↦ hf (x - h) fun hm ↦
      hnot (Finset.mem_image.mpr ⟨x - h, hm, sub_sub_self x h⟩)).symm
  rw [heq, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_sub_self]

/-- Double-sum `ψ`-divergence upper bound by `2 * d[p; -p]`. -/
lemma ruzsaDist_self_double_sum {p : PMF G} (hp : IsFinSupp p) :
    ∑ x ∈ hp.toFinset, ∑ y ∈ hp.toFinset,
      (p x).toReal * (p y).toReal *
        ((((diffPMF p) (x - y)).toReal / (p x).toReal - 1 -
            Real.log (((diffPMF p) (x - y)).toReal / (p x).toReal)) +
          (((diffPMF p) (x - y)).toReal / (p y).toReal - 1 -
            Real.log (((diffPMF p) (x - y)).toReal / (p y).toReal))) ≤
      2 * ruzsaDistPMF p (p.map Neg.neg) := by
  classical
  let sp := hp.toFinset; let hpdiff := isFinSupp_diffPMF hp; let Sdiff := hpdiff.toFinset
  let u : G → ℝ := fun h ↦ ((diffPMF p) h).toReal
  have hp_pos : ∀ x ∈ sp, 0 < (p x).toReal := fun x hx ↦
    ENNReal.toReal_pos ((p.mem_support_iff x).mp (hp.mem_toFinset.mp hx)) (p.apply_ne_top x)
  have hp0 : ∀ x ∉ sp, (p x).toReal = 0 := fun x hx ↦ by
    rw [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm), ENNReal.toReal_zero]
  have h1 : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal *
      (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) ≤
      ruzsaDistPMF p (p.map Neg.neg) := by
    have hterm : ∀ x ∈ sp, ∀ y ∈ sp,
        (p x).toReal * (p y).toReal *
          (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) =
          (p y).toReal * u (x - y) - (p x).toReal * (p y).toReal +
            ((p x).toReal * Real.log (p x).toReal) * (p y).toReal -
            ((p x).toReal * (p y).toReal) * Real.log (u (x - y)) := fun x hx y hy ↦ by
      rw [Real.log_div (diffPMF_apply_pos_of_mem hp hx hy).ne' (hp_pos x hx).ne']
      have hpx := (hp_pos x hx).ne'; field_simp; ring
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ x ∈ sp, ∑ y ∈ sp, (p y).toReal * u (x - y) ≤ 1 := by
      rw [Finset.sum_comm]
      have hrow : ∀ y ∈ sp, ∑ x ∈ sp, (p y).toReal * u (x - y) ≤ (p y).toReal := fun y hy ↦ by
        rw [← Finset.mul_sum]
        have hu1 : ∑ x ∈ sp, u (x - y) ≤ 1 := by
          have hinj : Set.InjOn (fun x : G ↦ x - y) (sp : Set G) :=
            fun _ _ _ _ h ↦ sub_left_inj.mp h
          have hsub : sp.image (fun x ↦ x - y) ⊆ Sdiff := by
            intro h hh; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
            refine hpdiff.mem_toFinset.mpr (((diffPMF p).mem_support_iff (x - y)).mpr fun h0 ↦ ?_)
            have hpos := diffPMF_apply_pos_of_mem hp hx hy
            rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
          rw [← Finset.sum_image (f := u) (g := fun x ↦ x - y) hinj, ← sum_toReal_toFinset hpdiff]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
        exact mul_le_of_le_one_right (hp_pos y hy).le hu1
      exact (Finset.sum_le_sum hrow).trans_eq (sum_toReal_toFinset hp)
    have hs2 : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal = 1 := by
      dsimp only [sp]; simp_rw [← Finset.mul_sum, sum_toReal_toFinset hp, mul_one]
      exact sum_toReal_toFinset hp
    have hs3 : ∑ x ∈ sp, ∑ y ∈ sp, ((p x).toReal * Real.log (p x).toReal) * (p y).toReal =
        -entropyPMF p := by
      dsimp only [sp]; simp_rw [← Finset.mul_sum, sum_toReal_toFinset hp, mul_one,
        entropyPMF_eq_sum hp, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have hs4 : ∑ x ∈ sp, ∑ y ∈ sp, ((p x).toReal * (p y).toReal) * Real.log (u (x - y)) =
        -entropyPMF (diffPMF p) := by
      rw [← Finset.sum_product
        (f := fun q : G × G ↦ ((p q.1).toReal * (p q.2).toReal) * Real.log (u (q.1 - q.2)))]
      have hmaps : ∀ q ∈ sp ×ˢ sp, q.1 - q.2 ∈ Sdiff := fun q hq ↦ by
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hq
        exact hpdiff.mem_toFinset.mpr (((diffPMF p).mem_support_iff (q.1 - q.2)).mpr fun h0 ↦ by
          have := diffPMF_apply_pos_of_mem hp hx hy
          rw [h0, ENNReal.toReal_zero] at this; exact lt_irrefl 0 this)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (g := fun q : G × G ↦ q.1 - q.2)
        (f := fun q : G × G ↦ ((p q.1).toReal * (p q.2).toReal) * Real.log (u (q.1 - q.2)))]
      have hfib : ∀ h ∈ Sdiff,
          ∑ q ∈ (sp ×ˢ sp).filter (fun q ↦ q.1 - q.2 = h),
            ((p q.1).toReal * (p q.2).toReal) * Real.log (u (q.1 - q.2)) =
            u h * Real.log (u h) := fun h _ ↦ by
        have hconst : ∀ q ∈ (sp ×ˢ sp).filter (fun q ↦ q.1 - q.2 = h),
            ((p q.1).toReal * (p q.2).toReal) * Real.log (u (q.1 - q.2)) =
              ((p q.1).toReal * (p q.2).toReal) * Real.log (u h) := fun q hq ↦ by
          rw [(Finset.mem_filter.mp hq).2]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]; congr 1
        let fib := (sp ×ˢ sp).filter (fun q ↦ q.1 - q.2 = h)
        have hbij : fib = (sp.filter (fun x ↦ x - h ∈ sp)).image (fun x ↦ (x, x - h)) := by
          ext ⟨a, b⟩; simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          refine ⟨fun ⟨⟨ha, hb⟩, hab⟩ ↦ ⟨a, ⟨ha, by rw [← hab, sub_sub_cancel]; exact hb⟩,
              Prod.ext rfl (by rw [← hab, sub_sub_cancel])⟩,
            fun ⟨x, ⟨hx, hxh⟩, hprod⟩ ↦ ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod; exact ⟨⟨hx, hxh⟩, sub_sub_self x h⟩
        have hinj : Set.InjOn (fun x : G ↦ (x, x - h))
            ((sp.filter (fun x ↦ x - h ∈ sp) : Finset G) : Set G) :=
          fun _ _ _ _ h ↦ (Prod.mk.inj h).1
        change ∑ q ∈ fib, (p q.1).toReal * (p q.2).toReal = u h
        rw [hbij, Finset.sum_image hinj]; dsimp only [u]; rw [diffPMF_apply_toReal hp h]
        change ∑ x ∈ sp.filter (fun x ↦ x - h ∈ sp), (p x).toReal * (p (x - h)).toReal =
          ∑ x ∈ sp, (p x).toReal * (p (x - h)).toReal
        exact Finset.sum_subset (Finset.filter_subset (fun x ↦ x - h ∈ sp) sp) fun x hx hnot ↦ by
          rw [hp0 (x - h) fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hx, hm⟩), mul_zero]
      rw [Finset.sum_congr rfl hfib, entropyPMF_eq_sum hpdiff]
      simp only [Sdiff, u, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have hdiff := entropyPMF_diffPMF_sub_eq p
    linarith only [hs1, hs2, hs3, hs4, hdiff]
  have h2 : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal *
      (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal)) ≤
      ruzsaDistPMF p (p.map Neg.neg) := by
    rw [Finset.sum_comm]
    have hswap : ∀ y ∈ sp, ∀ x ∈ sp, (p x).toReal * (p y).toReal *
        (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal)) =
        (p y).toReal * (p x).toReal *
          (u (y - x) / (p y).toReal - 1 - Real.log (u (y - x) / (p y).toReal)) := fun y _ x _ ↦ by
      have huneg : u (y - x) = u (x - y) := by
        rw [← neg_sub x y]; exact congrArg ENNReal.toReal (diffPMF_apply_neg p (x - y))
      rw [huneg]; ring
    rw [Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x hx ↦ hswap y hy x hx]
    exact h1
  have hsplit : ∀ x ∈ sp, ∀ y ∈ sp,
      (p x).toReal * (p y).toReal *
        ((u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) +
          (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal))) =
        (p x).toReal * (p y).toReal *
          (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) +
        (p x).toReal * (p y).toReal *
          (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal)) := fun _ _ _ _ ↦ by
    ring
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hsplit x hx y hy]
  simp only [Finset.sum_add_distrib]; linarith only [h1, h2]

/-- Bound on collision-energy KL-divergence when `p` has bounded density ratio on its support. -/
lemma kl_collision_sum_le_of_uniform {p : PMF G} (hp : IsFinSupp p)
    (hunif : ∀ x ∈ hp.toFinset,
      (1 / 17 : ℝ) * collisionEnergy p hp ≤ (p x).toReal ∧
        (p x).toReal ≤ 17 * collisionEnergy p hp) :
    ∑ h ∈ (isFinSupp_diffPMF hp).toFinset,
      ((diffPMF p) h).toReal * Real.log (collisionEnergy p hp / ((diffPMF p) h).toReal) ≤
      44065 * ruzsaDistPMF p (p.map Neg.neg) := by
  classical
  let sp := hp.toFinset; let hpdiff := isFinSupp_diffPMF hp; let Sdiff := hpdiff.toFinset
  let u : G → ℝ := fun h ↦ ((diffPMF p) h).toReal; let E₀ := collisionEnergy p hp
  have hE0 := collisionEnergy_pos hp
  have hd_nn : 0 ≤ ruzsaDistPMF p (p.map Neg.neg) := ruzsaDistPMF_nonneg hp (hp.map Neg.neg)
  have hp_pos : ∀ x ∈ sp, 0 < (p x).toReal := fun x hx ↦
    ENNReal.toReal_pos ((p.mem_support_iff x).mp (hp.mem_toFinset.mp hx)) (p.apply_ne_top x)
  have hu_pos : ∀ h ∈ Sdiff, 0 < u h := fun h hh ↦
    ENNReal.toReal_pos (((diffPMF p).mem_support_iff h).mp (hpdiff.mem_toFinset.mp hh))
      ((diffPMF p).apply_ne_top h)
  have hkl_id : ∑ h ∈ Sdiff, u h * Real.log (E₀ / u h) =
      ruzsaDistPMF p (p.map Neg.neg) + (entropyPMF p + Real.log E₀) := by
    have hterm : ∀ h ∈ Sdiff, u h * Real.log (E₀ / u h) =
        u h * Real.log E₀ + Real.negMulLog (u h) := fun h hh ↦ by
      rw [Real.log_div hE0.ne' (hu_pos h hh).ne']; simp only [Real.negMulLog]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_toReal_toFinset hpdiff, one_mul, ← entropyPMF_eq_sum hpdiff,
      ← entropyPMF_diffPMF_sub_eq p]; ring
  have hent_psi : entropyPMF p + Real.log E₀ =
      ∑ x ∈ sp, (p x).toReal * ((p x).toReal / E₀ - 1 - Real.log ((p x).toReal / E₀)) := by
    have hlin : ∑ x ∈ sp, (p x).toReal * ((p x).toReal / E₀ - 1) = 0 := by
      have hterm : ∀ x ∈ sp, (p x).toReal * ((p x).toReal / E₀ - 1) =
          (p x).toReal ^ 2 / E₀ - (p x).toReal := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
        sum_toReal_toFinset hp]
      change (∑ x ∈ hp.toFinset, (p x).toReal ^ 2) / E₀ - 1 = 0
      rw [← collisionEnergy_def p hp, show collisionEnergy p hp = E₀ from rfl,
        div_self hE0.ne', sub_self]
    have hterm2 : ∀ x ∈ sp, (p x).toReal * ((p x).toReal / E₀ - 1 - Real.log ((p x).toReal / E₀)) =
        (p x).toReal * ((p x).toReal / E₀ - 1) + Real.negMulLog (p x).toReal +
          (p x).toReal * Real.log E₀ := fun x hx ↦ by
      rw [Real.log_div (hp_pos x hx).ne' hE0.ne']; simp only [Real.negMulLog]; ring
    rw [Finset.sum_congr rfl hterm2, Finset.sum_add_distrib, Finset.sum_add_distrib, hlin,
      zero_add, ← Finset.sum_mul, sum_toReal_toFinset hp, one_mul, entropyPMF_eq_sum hp]
  have hquad_p : entropyPMF p + Real.log E₀ ≤
      (17 / E₀ ^ 2) * ∑ x ∈ sp, (p x).toReal * ((p x).toReal - E₀) ^ 2 := by
    rw [hent_psi, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_
    have hpsi := psi_le_sq_div (div_pos (hp_pos x hx) hE0)
    have h1 : (p x).toReal * ((p x).toReal / E₀ - 1 - Real.log ((p x).toReal / E₀)) ≤
        ((p x).toReal - E₀) ^ 2 / E₀ := by
      have hm := mul_le_mul_of_nonneg_left hpsi (hp_pos x hx).le
      have halg : (p x).toReal * (((p x).toReal / E₀ - 1) ^ 2 / ((p x).toReal / E₀)) =
          ((p x).toReal - E₀) ^ 2 / E₀ := by
        have hpx := (hp_pos x hx).ne'; dsimp only [E₀] at hpx ⊢; field_simp
      linarith only [hm, halg]
    have h2 : ((p x).toReal - E₀) ^ 2 / E₀ ≤
        (17 / E₀ ^ 2) * (p x).toReal * ((p x).toReal - E₀) ^ 2 := by
      have hcoeff : 1 / E₀ ≤ (17 / E₀ ^ 2) * (p x).toReal := by
        rw [div_le_iff₀ hE0]
        have halg : (17 / E₀ ^ 2) * (p x).toReal * E₀ = 17 * ((p x).toReal / E₀) := by
          field_simp
        dsimp only [E₀] at halg ⊢; rw [halg]
        have hdiv : (1 / 17 : ℝ) ≤ (p x).toReal / collisionEnergy p hp :=
          (le_div_iff₀ hE0).mpr (hunif x hx).1
        linarith only [hdiv]
      rw [show ((p x).toReal - E₀) ^ 2 / E₀ = (1 / E₀) * ((p x).toReal - E₀) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith only [h1, h2]
  have hd_pair : ∀ x ∈ sp, ∀ y ∈ sp,
      ((p x).toReal - u (x - y)) ^ 2 ≤
        36 * E₀ * (p x).toReal *
          (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) := fun x hx y hy ↦ by
    have hge := psi_ge_sq_div (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos x hx))
    have hpsi_nn := psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos x hx))
    have h1 : ((p x).toReal - ((diffPMF p) (x - y)).toReal) ^ 2 =
        (p x).toReal ^ 2 * (((diffPMF p) (x - y)).toReal / (p x).toReal - 1) ^ 2 := by
      have hpx := (hp_pos x hx).ne'; field_simp; ring
    have h2 : (p x).toReal ^ 2 * (2 * (((diffPMF p) (x - y)).toReal / (p x).toReal + 1)) =
        2 * (p x).toReal * (((diffPMF p) (x - y)).toReal + (p x).toReal) := by
      have hpx := (hp_pos x hx).ne'; field_simp
    have h1' := (mul_le_mul_of_nonneg_left hge (sq_nonneg (p x).toReal)).trans_eq' h1.symm
    rw [← mul_assoc, h2] at h1'
    have hcoeff : 2 * (p x).toReal * (((diffPMF p) (x - y)).toReal + (p x).toReal) ≤
        36 * E₀ * (p x).toReal := by
      nlinarith only [(hunif x hx).2, diffPMF_apply_toReal_le hp (x - y), hp_pos x hx]
    dsimp only [u]; exact h1'.trans (mul_le_mul_of_nonneg_right hcoeff hpsi_nn)
  have hsum_xy : ∑ x ∈ sp, ∑ y ∈ sp,
      (p x).toReal * (p y).toReal * ((p x).toReal - u (x - y)) ^ 2 ≤
      1224 * E₀ ^ 2 * ruzsaDistPMF p (p.map Neg.neg) := by
    have hterm : ∀ x ∈ sp, ∀ y ∈ sp,
        (p x).toReal * (p y).toReal * ((p x).toReal - u (x - y)) ^ 2 ≤
          612 * E₀ ^ 2 * ((p x).toReal * (p y).toReal *
            ((u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal)) +
              (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal)))) :=
      fun x hx y hy ↦ by
        have h1 := hd_pair x hx y hy
        have hpsi_y := psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos y hy))
        have hmul_w : (p x).toReal * (p y).toReal * ((p x).toReal - u (x - y)) ^ 2 ≤
            (17 * E₀) * (p y).toReal * (36 * E₀ * (p x).toReal *
              (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hunif x hx).2 (hp_pos y hy).le) h1
            (sq_nonneg _) (mul_nonneg (by positivity) (hp_pos y hy).le)
        have hnn_y : 0 ≤ 612 * E₀ ^ 2 * ((p x).toReal * (p y).toReal *
            (u (x - y) / (p y).toReal - 1 - Real.log (u (x - y) / (p y).toReal))) := by
          dsimp only [u]
          exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hp_pos x hx).le (hp_pos y hy).le) hpsi_y)
        have hring_rhs : (17 * E₀) * (p y).toReal * (36 * E₀ * (p x).toReal *
            (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal))) =
            612 * E₀ ^ 2 * ((p x).toReal * (p y).toReal *
              (u (x - y) / (p x).toReal - 1 - Real.log (u (x - y) / (p x).toReal))) := by ring
        linarith only [hmul_w, hnn_y, hring_rhs]
    have hle := Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hterm x hx y hy
    simp_rw [← Finset.mul_sum] at hle
    have h2d := mul_le_mul_of_nonneg_left (ruzsaDist_self_double_sum hp)
      (by positivity : (0 : ℝ) ≤ 612 * E₀ ^ 2)
    linarith only [hle, h2d]
  have hvar_p : ∑ x ∈ sp, (p x).toReal * ((p x).toReal - E₀) ^ 2 ≤
      2592 * E₀ ^ 2 * ruzsaDistPMF p (p.map Neg.neg) := by
    have hsum_p2 : ∑ x ∈ sp, (p x).toReal ^ 2 = E₀ := (collisionEnergy_def p hp).symm
    have hsum_p1 : ∑ x ∈ sp, (p x).toReal = 1 := sum_toReal_toFinset hp
    have hvar_id : 2 * ∑ x ∈ sp, (p x).toReal * ((p x).toReal - E₀) ^ 2 =
        ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal * ((p x).toReal - (p y).toReal) ^ 2 := by
      have hlhs : ∑ x ∈ sp, (p x).toReal * ((p x).toReal - E₀) ^ 2 =
          (∑ x ∈ sp, (p x).toReal ^ 3) - E₀ ^ 2 := by
        have ht : ∀ x ∈ sp, (p x).toReal * ((p x).toReal - E₀) ^ 2 =
            (p x).toReal ^ 3 - 2 * E₀ * (p x).toReal ^ 2 + E₀ ^ 2 * (p x).toReal :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsum_p2, hsum_p1]
        ring
      have hrhs : ∑ x ∈ sp, ∑ y ∈ sp,
          (p x).toReal * (p y).toReal * ((p x).toReal - (p y).toReal) ^ 2 =
          2 * ((∑ x ∈ sp, (p x).toReal ^ 3) - E₀ ^ 2) := by
        have ht : ∀ x ∈ sp, ∀ y ∈ sp,
            (p x).toReal * (p y).toReal * ((p x).toReal - (p y).toReal) ^ 2 =
              (p x).toReal ^ 3 * (p y).toReal -
                2 * ((p x).toReal ^ 2 * (p y).toReal ^ 2) +
                (p x).toReal * (p y).toReal ^ 3 := fun _ _ _ _ ↦ by ring
        rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ht x hx y hy]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal ^ 3 * (p y).toReal =
            ∑ x ∈ sp, (p x).toReal ^ 3 := by
          simp_rw [← Finset.mul_sum, hsum_p1, mul_one]
        have hs2 : ∑ x ∈ sp, ∑ y ∈ sp, 2 * ((p x).toReal ^ 2 * (p y).toReal ^ 2) = 2 * E₀ ^ 2 := by
          simp_rw [← Finset.mul_sum, hsum_p2]
          rw [← Finset.sum_mul, hsum_p2]; ring
        have hs3 : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal ^ 3 =
            ∑ y ∈ sp, (p y).toReal ^ 3 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, hsum_p1, one_mul]
        rw [hs1, hs2, hs3]; ring
      rw [hlhs, hrhs]
    have htri : ∀ x ∈ sp, ∀ y ∈ sp,
        (p x).toReal * (p y).toReal * ((p x).toReal - (p y).toReal) ^ 2 ≤
          2 * ((p x).toReal * (p y).toReal * ((p x).toReal - u (x - y)) ^ 2) +
            2 * ((p x).toReal * (p y).toReal * ((p y).toReal - u (x - y)) ^ 2) :=
      fun x hx y hy ↦ by
        have hw : 0 ≤ (p x).toReal * (p y).toReal := mul_nonneg (hp_pos x hx).le (hp_pos y hy).le
        have hsq : ((p x).toReal - (p y).toReal) ^ 2 ≤
            2 * ((p x).toReal - u (x - y)) ^ 2 + 2 * ((p y).toReal - u (x - y)) ^ 2 := by
          nlinarith [sq_nonneg (((p x).toReal - u (x - y)) + ((p y).toReal - u (x - y)))]
        nlinarith only [hw, hsq]
    have hsum_tri := Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htri x hx y hy
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_tri
    have hsym : ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal * ((p y).toReal - u (x - y)) ^ 2 =
        ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal * ((p x).toReal - u (x - y)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have huneg : u (x - y) = u (y - x) := by
        rw [← neg_sub y x]; exact congrArg ENNReal.toReal (diffPMF_apply_neg p (y - x))
      rw [huneg]; ring
    have he0_dd : 0 ≤ E₀ ^ 2 * ruzsaDistPMF p (p.map Neg.neg) :=
      mul_nonneg (sq_nonneg E₀) hd_nn
    linarith only [hvar_id, hsum_tri, hsym, hsum_xy, he0_dd]
  have hcancel : (17 / E₀ ^ 2) * (2592 * E₀ ^ 2 * ruzsaDistPMF p (p.map Neg.neg)) =
      44064 * ruzsaDistPMF p (p.map Neg.neg) := by
    have hne : E₀ ≠ 0 := hE0.ne'
    calc (17 / E₀ ^ 2) * (2592 * E₀ ^ 2 * ruzsaDistPMF p (p.map Neg.neg))
        = (44064 * ruzsaDistPMF p (p.map Neg.neg)) * (E₀ ^ 2 / E₀ ^ 2) := by ring
      _ = 44064 * ruzsaDistPMF p (p.map Neg.neg) := by rw [div_self (pow_ne_zero 2 hne), mul_one]
  have hmul_p := mul_le_mul_of_nonneg_left hvar_p (by positivity : (0 : ℝ) ≤ 17 / E₀ ^ 2)
  linarith only [hkl_id, hquad_p, hmul_p, hcancel]

/-- Quadratic triangle inequality for $L^2$ shift energies of `p`. -/
lemma l2_shift_triangle {p : PMF G} (hp : IsFinSupp p) (h₁ h₂ : G) :
    2 * collisionEnergy p hp - 2 * ((diffPMF p) (h₁ - h₂)).toReal ≤
      2 * (2 * collisionEnergy p hp - 2 * ((diffPMF p) h₂).toReal) +
        2 * (2 * collisionEnergy p hp - 2 * ((diffPMF p) h₁).toReal) := by
  classical
  let sp := hp.toFinset
  let U₀ := sp ∪ sp.image (· + h₁) ∪ sp.image (· - h₂) ∪ sp.image (· + (h₁ - h₂))
  let T := U₀ ∪ U₀.image (· - h₂)
  have hT_sp : sp ⊆ T := by intro x hx; simp [T, U₀, hx]
  have hT_neg_h2 : sp.image (· + (-h₂)) ⊆ T := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [T, U₀, Finset.mem_union, Finset.mem_image, ← sub_eq_add_neg]
    exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have hT_h12 : sp.image (· + (h₁ - h₂)) ⊆ T := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [T, U₀, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  have hT2_sp : sp ⊆ T.image (· + h₂) := fun y hy ↦
    Finset.mem_image.mpr ⟨y - h₂, by
      simp only [T, U₀, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)), sub_add_cancel y h₂⟩
  have hT2_h1 : sp.image (· + h₁) ⊆ T.image (· + h₂) := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(x + h₁) - h₂, ?_, sub_add_cancel (x + h₁) h₂⟩
    simp only [T, U₀, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨x + h₁, Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)), rfl⟩
  have hid12 := l2_shift_energy_identity hp (h₁ - h₂) hT_sp hT_h12
  have hid2 := l2_shift_energy_identity hp (-h₂) hT_sp hT_neg_h2
  have hid1 := l2_shift_energy_identity hp h₁ hT2_sp hT2_h1
  have hinj : Set.InjOn (· + h₂) (T : Set G) := fun _ _ _ _ h ↦ add_right_cancel h
  have hrew1 : ∑ y ∈ T.image (· + h₂), ((p y).toReal - (p (y - h₁)).toReal) ^ 2 =
      ∑ x ∈ T, ((p (x + h₂)).toReal - (p (x - (h₁ - h₂))).toReal) ^ 2 := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [show (x + h₂) - h₁ = x - (h₁ - h₂) by abel]
  have hpoint : ∀ x ∈ T,
      ((p x).toReal - (p (x - (h₁ - h₂))).toReal) ^ 2 ≤
        2 * ((p x).toReal - (p (x - (-h₂))).toReal) ^ 2 +
          2 * ((p (x + h₂)).toReal - (p (x - (h₁ - h₂))).toReal) ^ 2 := fun x _ ↦ by
    rw [sub_neg_eq_add]; nlinarith [sq_nonneg (((p x).toReal - (p (x + h₂)).toReal) -
      ((p (x + h₂)).toReal - (p (x - (h₁ - h₂))).toReal))]
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hid12, hid2, ← hrew1, hid1,
    diffPMF_apply_neg p h₂] at hsum_le
  linarith only [hsum_le]

end CollisionEnergy

end Papers.arxiv_2404_02244

end
